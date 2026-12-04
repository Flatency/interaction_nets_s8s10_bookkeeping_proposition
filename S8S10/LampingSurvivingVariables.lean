import S8S10.LampingCommonExtension
import S8S10.CopiedForkSubdivision

namespace S8S10.PortOrigin.LampingCommonExtension

open Lamping Lambda.Labelled
open Source (Addr)
open FiniteSourceHistory (initial run addresses)
open LampingProjection (encode address direction)
open LampingResidualOrigins (originAt)

/-- Re-stamp the checkpoint with its current addresses so that two dynamic
    calls to the same original lambda start as distinct occurrences. -/
def residualVariables (t : S8S10.Term) (moves : List Addr) (old : Addr) : Option (List Addr) := do
  let image ← run (initial t) moves
  return (addresses image).filter fun v =>
    originAt image v == some old && (Source.subtermAt image.erase v).any (fun x => x matches .var _)

private theorem labelled_var {lab : LTerm} (same : lab.erase = encode t) (v : Addr) :
    ((Source.subtermAt t v).any fun x => x matches .var _) = true ↔
      ∃ stamp k, lab.subterm (v.map direction) = some (.var stamp k) := by
  have eq : (lab.subterm (v.map direction)).map LTerm.erase = (Source.subtermAt t v).map encode := by
    rw [LTerm.erase_subterm,same,LampingProjection.lookup]
  cases h : lab.subterm (v.map direction) with
  | none =>
    cases hs : Source.subtermAt t v <;> simp_all
  | some a =>
    cases hs : Source.subtermAt t v with
    | none => simp_all
    | some b => cases a <;> cases b <;> simp_all [LTerm.erase,encode]

private theorem back (p : Addr) : address (p.map direction) = p := by
  induction p with
  | nil => rfl
  | cons d ps ih => cases d <;> exact congrArg (_ :: ·) ih

/-- The executable list is total for the suffix supplied by the cover.
    Every exact variable preimage appears, and a missing variable really
    has no surviving copy at that endpoint. -/
theorem Extension.residuals (e : Extension target xs s) (old : Lambda.Path) :
    ∃ vs, residualVariables s.erase (e.tail.derivation.paths.map address) (address old) = some vs ∧
      ∀ v, v ∈ vs ↔ ∃ stamp k, target.labels.subterm (v.map direction) = some (.var stamp k) ∧
        BetaNodeHistoryPreimage e.suffixLabels (v.map direction) old := by
  obtain ⟨image,ran,term⟩ := LampingProjection.replay_history (s := initial s.erase)
    e.tail.derivation.valid (congrArg encode (FiniteSourceHistory.initial_erase s.erase))
  have same := target.labelTerm.trans term.symm
  unfold residualVariables
  rw [ran]
  refine ⟨_,rfl,?_⟩
  intro v
  rw [List.mem_filter,Bool.and_eq_true,beq_iff_eq,labelled_var same]
  constructor
  · rintro ⟨_,orig,stamp,k,atV⟩
    exact ⟨stamp,k,atV,(LampingWirePreimages.coordinate_iff e.suffixLabels e.cutTerm ran atV).mpr
      (by simpa only [back] using orig)⟩
  · rintro ⟨stamp,k,atV,pre⟩
    have orig := (LampingWirePreimages.coordinate_iff e.suffixLabels e.cutTerm ran atV).mp pre
    rw [back] at orig
    obtain ⟨m,hm,_⟩ := Option.map_eq_some_iff.mp orig
    exact ⟨SourceMarkWords.address_mem hm,orig,stamp,k,atV⟩

theorem survives_iff (e : Extension target xs s) (old : Lambda.Path) :
    Survives e old ↔ (residualVariables s.erase (e.tail.derivation.paths.map address) (address old)).any
      (fun vs => !vs.isEmpty) = true := by
  obtain ⟨vs,found,members⟩ := e.residuals old
  rw [found]
  change (∃ v : Addr, _) ↔ (!vs.isEmpty) = true
  simp only [← members,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨_,mem⟩ eq
    cases eq
    cases mem
  · exact List.exists_mem_of_ne_nil _

/-- Inspect only the old variable of each reported wire. An erased
    report has no variable descendant at the common endpoint. -/
def anyResidual (t : S8S10.Term) (moves : List Addr) (ws : List (Addr × Addr)) : Bool :=
  ws.any fun w => (residualVariables t moves w.1).any (fun vs => !vs.isEmpty)

def HasLoop (e : Extension target xs s) (ws : List (Addr × Addr)) : Prop :=
  ∃ v b, (∃ edges, LampingBindingCursor.LexicalLoop target.graph.net (.inl ()) v b edges) ∧
    ∃ ov ob, (address ov,address ob) ∈ ws ∧
      BetaNodeHistoryPreimage e.suffixLabels (v.map direction) ov ∧
      BetaNodeHistoryPreimage e.suffixLabels (b.map direction) ob

/-- This computes precisely which occupied cells
    are observable after an actual common extension. The checkpoint
    supplies the correctness of its reported lexical pairs. -/
theorem anyResidual_iff (closed : t.Closed) {target : Target t} (e : Extension target xs s)
    (valid : ∀ v b, (v,b) ∈ ws → Source.binderAt s.erase v = some b) :
    anyResidual s.erase (e.tail.derivation.paths.map address) ws = true ↔ HasLoop e ws := by
  let accept : Addr → Addr → Prop := fun v b => (v,b) ∈ ws
  have endpoint : HasLoop e ws ↔ ∃ v b, Selected e accept v b :=
    exists_congr fun v => exists_congr fun b => (selected_iff closed e accept v b).symm
  rw [endpoint,occupied_iff closed,anyResidual,List.any_eq_true]
  constructor
  · rintro ⟨⟨v,b⟩,mem,seen⟩
    exact ⟨v.map direction,b.map direction,by simpa [accept,back] using mem,
      (LampingWirePreimages.binds_iff e.cutTerm).mpr (valid _ _ mem),
      (survives_iff ..).mpr (by simpa only [back] using seen)⟩
  · rintro ⟨ov,ob,mem,_,seen⟩
    exact ⟨(address ov,address ob),mem,(survives_iff ..).mp seen⟩

/-- Use a single graph for a source fan observation and any other finite
    source prefix. All schedules, sites, cells and competing binders are
    queried after selecting that graph. The extra source steps stay visible. -/
theorem contact (closed : t.Closed) (start : run (initial t) xs = some s)
    (event : FiniteSourceHistory.step s cut = some u) (other : run (initial t) ys = some z) :
    ∃ target : Target t, ∃ e : Extension target (xs ++ [cut]) u,
      Nonempty (Extension target ys z) ∧
      ∀ r p n owner i j ws, CopiedForkSubdivision.read r p n s u cut owner i j = some ws →
        (anyResidual u.erase (e.tail.derivation.paths.map address) ws = true ↔ HasLoop e ws) := by
  have full : run (initial t) (xs ++ [cut]) = some u := by
    rw [FiniteSourceHistory.run_append,start]
    simp [run,event]
  obtain ⟨target,⟨e⟩,extra⟩ := two_scripts closed full other
  refine ⟨target,e,extra,?_⟩
  intro r p n owner i j ws hit
  apply anyResidual_iff closed
  intro v b member
  unfold CopiedForkSubdivision.read at hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,cell⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,parent,_⟩ := Option.bind_eq_some_iff.mp cell
  exact GroupedDynamicBinding.table_bound parent ((CopiedForkSubdivision.cell_mem parent cell).mp member).1 event

end S8S10.PortOrigin.LampingCommonExtension
