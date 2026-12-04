import S8S10.CompiledInput
import S8S10.SourceHistoryLog
import S8S10.GroupedSourceBinding
import S8S10.CompiledIdentityBinding

namespace S8S10.PortOrigin.ReferenceWindows

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (initial run log)
open RepeatedLocalHistory (subtree)
open SourceWindowBinding (Recorded)

/-- Event indices refer to the source address script, and the path is
    relative to the complete marked source just after that event. -/
structure WindowAt where
  event : Nat
  path : Addr
  deriving DecidableEq, Repr

private def states (source : Term) (moves : List Addr) :=
  log (fun _ _ u => some u) (initial source) moves

private def lookup (post : List Marked) (w : WindowAt) : Option Marked := do
  subtree (← post[w.event]?) w.path

private def fromSource (source : Term) (moves : List Addr) (refs : List WindowAt) := do
  let post ← states source moves
  refs.mapM (lookup post)

/-- Validate one whole source script, then select its subtrees in the
    requested order. Invalid steps, indices and subtree paths fail. -/
def extract (r : RefState) (moves : List Addr) (refs : List WindowAt) : Option (List Marked) := do
  fromSource (← r.source?) moves refs

private theorem mapped_iff {α β : Type} (f : α → Option β) (ys : List β) :
    (∃ xs : List α, xs.mapM f = some ys) ↔ ∀ y ∈ ys, ∃ x, f x = some y := by
  constructor
  · rintro ⟨xs,hit⟩
    induction xs generalizing ys with
    | nil => cases hit; simp
    | cons x xs ih =>
      rw [List.mapM_cons] at hit
      obtain ⟨a,hx,tailHit⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp tailHit
      cases eq
      intro y hy
      rcases List.mem_cons.mp hy with rfl | later
      · exact ⟨x,hx⟩
      · exact ih _ rest y later
  · induction ys with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons y ys ih =>
      intro all
      obtain ⟨x,hx⟩ := all y (.head _)
      obtain ⟨xs,rest⟩ := ih (fun z hz => all z (.tail _ hz))
      exact ⟨x::xs,by simp [List.mapM_cons,hx,rest]⟩

/-- Exactly the existing semantic notion of a recorded list of windows,
    including repeated windows and empty observations of legal runs. -/
theorem extract_iff (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    (∃ refs, extract r moves refs = some windows) ↔ Recorded t moves windows := by
  have source := RefState.source_of_steps closed pre
  have legal := FiniteSourceHistory.log_legal (emit := fun _ _ u => some u) moves (initial t)
  change (states t moves).isSome = _ at legal
  cases hs : states t moves with
  | none =>
    simp [extract,fromSource,source,hs]
    intro recorded
    obtain ⟨last,finished⟩ := recorded.legal
    change run (initial t) moves = some last at finished
    rw [hs,finished] at legal
    contradiction
  | some post =>
    simp [extract,fromSource,source,hs]
    rw [mapped_iff]
    constructor
    · intro hits
      refine ⟨Option.isSome_iff_exists.mp (by simpa [hs] using legal.symm),?_⟩
      intro part mem
      obtain ⟨w,hw⟩ := hits part mem
      obtain ⟨after,found,atPath⟩ := Option.bind_eq_some_iff.mp hw
      have member := List.mem_of_getElem? found
      obtain ⟨before,p,tail,atStep,u,split,start,fire,keep⟩ := FiniteSourceHistory.mem_log_iff hs |>.mp member
      cases keep
      exact ⟨before,p,tail,atStep,after,w.path,split,start,fire,atPath⟩
    · intro recorded part mem
      obtain ⟨before,p,tail,atStep,u,path,split,start,fire,atPath⟩ := recorded.event part mem
      have member : u ∈ post := (FiniteSourceHistory.mem_log_iff hs).mpr ⟨before,p,tail,atStep,u,split,start,fire,rfl⟩
      obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp member
      exact ⟨⟨n,path⟩,by simp [lookup,hn,atPath]⟩

/-- The only input syntax available to this observation is recovered from
    the recorded reference run. The selected port groups and source events
    remain independent obligations for an encounter correspondence. -/
def readGroups (r : RefState) (moves : List Addr) (refs : List WindowAt) (pos neg : List Lineage.Port) :
    Option (List SourceWindowBinding.Wire) := do
  let source ← r.source?
  let windows ← fromSource source moves refs
  SourceWindowBinding.readGroups source windows pos neg

/-- No lexical witness is lost or introduced by replacing recorded source
    windows with finite event indices and paths in the recovered input. -/
theorem readGroups_iff (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    (∃ refs, readGroups r moves refs pos neg = some wires) ↔
      ∃ windows, Recorded t moves windows ∧ SourceWindowBinding.readGroups t windows pos neg = some wires := by
  have decoded := RefState.source_of_steps closed pre
  have actual (refs) : extract r moves refs = fromSource t moves refs := by simp [extract,decoded]
  constructor
  · rintro ⟨refs,seen⟩
    unfold readGroups at seen
    rw [decoded] at seen
    change (fromSource t moves refs).bind (fun windows => SourceWindowBinding.readGroups t windows pos neg) =
      some wires at seen
    obtain ⟨windows,got,reading⟩ := Option.bind_eq_some_iff.mp seen
    exact ⟨windows,(extract_iff closed pre).mp ⟨refs,(actual refs).trans got⟩,reading⟩
  · rintro ⟨windows,log,reading⟩
    obtain ⟨refs,got⟩ := (extract_iff closed pre).mpr log
    have out := (actual refs).symm.trans got
    exact ⟨refs,by simp [readGroups,decoded,out,reading]⟩

/-- The same event references serve all four cells of an identity copy,
    regardless of the physical prefix used to recover the input. -/
theorem identity_cells {id : Nat} {cut : Addr}
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fork : Compiler.CompiledForks.rootLookup A t id = some d) (owner : d.owner = cut ++ [.fn])
    (redex : Source.subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0))))
    (apart : ∀ p ∈ moves, SourceDisjointHistory.Apart p cut) (legal : run (initial t) moves = some late) :
    let object := cut ++ [.arg]
    let ports := fun i side => (GroupedRequestMachine.absoluteUses d i).map (IdentityGroupObservation.port object side)
    ∃ refs, ∀ i j, ∃ ws, readGroups r (moves ++ [cut]) refs (ports i .binder) (ports j .body) = some ws ∧
      (ws ≠ [] ↔ i = j) := by
  obtain ⟨refs,got⟩ := (extract_iff closed pre).mpr
    (CompiledIdentityBinding.recorded fork owner redex apart legal)
  have decoded := RefState.source_of_steps closed pre
  simp [extract,decoded] at got
  refine ⟨refs,fun i j => ?_⟩
  obtain ⟨ws,seen,occupied⟩ := CompiledIdentityBinding.source_cells fork redex i j
  exact ⟨ws,by simpa [readGroups,decoded,got,IdentityGroupObservation.cell] using seen,occupied⟩

end S8S10.PortOrigin.ReferenceWindows
