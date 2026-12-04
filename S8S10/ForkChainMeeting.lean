import S8S10.ForkSocketRead
import S8S10.CompilerForkPath
import S8S10.LambdaCopyAncestry
import S8S10.ResidualSourceSpec

namespace S8S10.PortOrigin.ForkChainMeeting

open Source (Addr subtermAt)
open Compiler.CompiledForks (Origin rootLookup)
open ThreeUseResidualBindings (pairBirth)
open Schedule (Steps Trace)

structure Meeting where
  birth : Frame
  older : List Frame
  original : Nat
  branches : List (Nat × Bool)
  cut : Addr
  fork : Origin

private instance (r : RefState) (p n : Nat) : Decidable (HistoryOracle.LiveFan r p n) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

/-- Locate the source binder, then follow its binding wire to the root
    of its use tree. The anchor depends only on the source address and input. -/
def rootFork (g : Net Tag) (src : Term) (owner : Addr) : Option Nat := do
  let binder ← (syntaxLocations g [] (.port 0 0) src).findSome? fun (loc,path) =>
    match loc with
    | .lambda id => if path = owner then some id else none
    | _ => none
  let .port first 0 ← Readback.mate g (.port binder 1) | none
  return first

/-- Read the actual front producer, the lambda-copy ancestry and the
    unmodified compiler forks. No port observations or choice bits are read. -/
def locate (r : RefState) (p n : Nat) : Option Meeting := do
  let (birth,older) ← pairBirth p n r.past
  let (original,branches) ← LambdaCopyAncestry.spine birth.positiveId older
  let t ← r.source?
  let object ← (syntaxLocations r.initialNet [] (.port 0 0) t).lookup (.lambda original)
  let d ← SourcePlacementRecovery.fork? r birth.negativeId
  let cut := object.dropLast
  if HistoryOracle.LiveFan r p n ∧
      (∀ e ∈ older, birth.negativeId ≠ e.positiveId ∧ birth.negativeId ≠ e.negativeId) ∧
      CompilerForkPath.linked r.initialNet (SourcePlacementRecovery.fork? r) branches birth.negativeId = true ∧
      rootFork r.initialNet t d.owner = some (CompilerForkPath.first branches birth.negativeId) ∧
      object = cut ++ [.arg] ∧ d.owner = cut ++ [.fn] ∧
      subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0))) then
    some ⟨birth,older,original,branches,cut,d⟩
  else none

/-- A hit decomposes the actual history and identifies the two addresses
    in the original source. In particular it cannot cut into a different
    use tree merely because two trees have the same branching shape. -/
theorem located (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    pairBirth p n r.past = some (m.birth,m.older) ∧
    LambdaCopyAncestry.spine m.birth.positiveId m.older = some (m.original,m.branches) ∧
    (syntaxLocations (compileRoot A t) [] (.port 0 0) t).lookup (.lambda m.original) = some (m.cut ++ [.arg]) ∧
    rootLookup A t m.birth.negativeId = some m.fork ∧ HistoryOracle.LiveFan r p n ∧
    (∀ e ∈ m.older, m.birth.negativeId ≠ e.positiveId ∧ m.birth.negativeId ≠ e.negativeId) ∧
    CompilerForkPath.linked (compileRoot A t) (rootLookup A t) m.branches m.birth.negativeId = true ∧
    rootFork (compileRoot A t) t m.fork.owner = some (CompilerForkPath.first m.branches m.birth.negativeId) ∧
    m.fork.owner = m.cut ++ [.fn] ∧ subtermAt t m.cut = some (.app (.lam m.fork.body) (.lam (.var 0))) := by
  unfold locate at hit
  obtain ⟨⟨f,older⟩,birth,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨original,branches⟩,spine,rest⟩ := Option.bind_eq_some_iff.mp rest
  simp only [RefState.source_of_steps ct pre,RefState.initialNet_of_steps pre,
    funext (SourcePlacementRecovery.fork_of_steps ct pre)] at rest
  obtain ⟨_,src,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases src
  obtain ⟨object,location,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨d,fork,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i ok
    obtain ⟨live,away,chain,root,suffix,owner,redex⟩ := ok
    obtain rfl := Option.some.inj rest
    exact ⟨birth,spine,location.trans (congrArg some suffix),fork,live,away,chain,root,owner,redex⟩
  · contradiction

theorem root_anchor (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    rootFork (compileRoot A t) t (m.cut ++ [.fn]) = some (CompilerForkPath.first m.branches m.birth.negativeId) := by
  obtain ⟨_,_,_,_,_,_,_,root,owner,_⟩ := located ct pre hit
  exact owner ▸ root

/-- Refactor the supplied execution at the final spread. The ancestry
    consists of actual native steps on its prefix, and every living front
    survives on its suffix. No equality of chronological schedules is used. -/
theorem native_history (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) :
    ∃ later : List Frame, ∃ s u, Trace (RefFire o) m.older.reverse (refInit A t) s ∧ RefFire o s m.birth u ∧
      Trace (RefFire o) later.reverse u r ∧ (∀ e ∈ later, RepeatedRecognition.survived e p n) ∧
      RepeatedRecognition.atBirth m.birth p n ∧
      LambdaCopyAncestry.NativeAncestry o (refInit A t) m.older.reverse s m.birth.positiveId m.original m.branches := by
  obtain ⟨birth,spine,_⟩ := located ct pre hit
  obtain ⟨later,past,kept,born⟩ := ForkSocketRead.history birth
  obtain ⟨fs,run,_⟩ := pre.labels
  have hist : r.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace run
  have order := congrArg List.reverse (hist.symm.trans past)
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at order
  rw [order] at run
  obtain ⟨s,u,beginning,step,tail⟩ := IdentityForkRecognition.split_at _ run
  have atState : s.past = m.older := by simpa [refInit] using FixedReference.past_of_trace beginning
  have principal {v f w} (edge : RefFire o v f w) : (f.positiveId,f.action.positive) ∈ v.net.nodes := by
    cases edge with | fire active patch => exact active.2.1
  have live : (m.birth.positiveId,Tag.lam) ∈ s.net.nodes := born.1 ▸ principal step
  exact ⟨later,s,u,beginning,step,tail,kept,born,(LambdaCopyAncestry.native_iff beginning rfl live).mp (atState ▸ spine)⟩

abbrev table (r : RefState) (p n : Nat) (m : Meeting) :=
  ForkSocketRead.table r m.birth p n m.cut m.fork

def query (r : RefState) (p n : Nat) : Option Bool := do
  let m ← locate r p n
  BindingChoice.select (table r p n m [m.cut] (IdentityForkSourceTable.refs m.cut m.fork 0))

private theorem siblings (hit : pairBirth p n past = some (f,older)) : SiblingRequests.Siblings p n past := by
  obtain ⟨later,eq,kept,born⟩ := ForkSocketRead.history hit
  rw [eq]
  clear hit eq
  induction later with
  | nil => exact .birth born
  | cons e tail ih => exact .keep (kept e (.head _)) (ih (fun x mem => kept x (.tail _ mem)))

/-- Any marked development reaching the intact lexical redex yields the
    same ordered four wire lists. The source event may have changed address. -/
theorem source_wires (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m)
    (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial t) moves = some late)
    (intact : RepeatedLocalHistory.subtree late actual = RepeatedLocalHistory.subtree (FiniteSourceHistory.initial t) m.cut) :
    table r p n m (moves ++ [actual]) (IdentityForkSourceTable.refs actual m.fork moves.length) =
      fun i j => IdentityGroupObservation.cell t (m.cut ++ [.arg]) (CompiledIdentityBinding.sites m.fork)
        (GroupedRequestMachine.absoluteUses m.fork i) (GroupedRequestMachine.absoluteUses m.fork j) := by
  obtain ⟨birth,_,_,fork,_,_,_,_,owner,redex⟩ := located ct pre hit
  exact (ForkSocketRead.table_eq birth).trans (IdentityForkSourceTable.table_eq ct pre
    (IdentityForkSourceTable.extract_relocated ct pre fork owner redex legal intact))

theorem classified (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m) :
    query r p n = some true ∧ FrontCopyFanHistory.compareRequests r p n = true := by
  obtain ⟨birth,_,_,fork,live,_,_,_,owner,redex⟩ := located ct pre hit
  have pick := IdentityForkSourceTable.default_select ct pre fork owner redex
  exact ⟨by simpa [query,hit,table,ForkSocketRead.table_eq birth,IdentityForkSourceTable.defaultTable] using pick,
    FrontCopySourceChoices.siblings ct pre live (siblings birth)⟩

end S8S10.PortOrigin.ForkChainMeeting
