import S8S10.CopiedReturnDecisions
import S8S10.LampingCheckpointWires

namespace S8S10.PortOrigin.CopiedWireProjection

open Development (Mark Marked)
open Source (Addr binderAt)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run addresses)
open LampingCheckpointWires (Wires seed after)
open LampingProjection (encode AccessBinds)
open DynamicCopySockets (event root cells)
open ProducerBindingTransport (Key)
open SourceReportSchedules (Reports reader)
open LampingSourceTableReader (markings)
open VariablePortReference (owner)

/-- Query the transported graph wires at two independently located occurrences. -/
def WireAt (u : Marked) (w : Wires) (v b : Addr) : Prop :=
  ∃ x y, markAt u v = some x ∧ markAt u b = some y ∧ w x y

theorem wireAt_iff (ran : run (initial t) ps = some u)
    (known : ∀ x y, w x y ↔ owner u x = some y) :
    WireAt u w v b ↔ binderAt u.erase v = some b := by
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
  constructor
  · rintro ⟨x,y,vx,by_,edge⟩
    obtain ⟨v',b',vx',by',lex⟩ := (VariablePortReference.owner_iff ran).mp ((known ..).mp edge)
    have pos := Option.some.inj ((SourceMarkWords.address_of_read free vx).symm.trans (SourceMarkWords.address_of_read free vx'))
    have lam := Option.some.inj ((SourceMarkWords.address_of_read free by_).symm.trans (SourceMarkWords.address_of_read free by'))
    simpa only [pos,lam] using lex
  · intro lex
    obtain ⟨pos,lam⟩ := LexicalWireMarks.total u lex
    obtain ⟨x,vx⟩ := Option.isSome_iff_exists.mp pos
    obtain ⟨y,by_⟩ := Option.isSome_iff_exists.mp lam
    exact ⟨x,y,vx,by_,(known ..).mpr ((VariablePortReference.owner_iff ran).mpr ⟨v,b,vx,by_,lex⟩)⟩

/-- Specification-level lookup. A wire comes from the supplied graph and copy
    history. No lexical lookup in the final term is used to choose its owner. -/
noncomputable def wireOwner (u : Marked) (w : Wires) (v : Addr) : Option Addr := by
  classical
  exact if h : ∃ b, WireAt u w v b then some h.choose else none

theorem wireOwner_eq (ran : run (initial t) ps = some u)
    (known : ∀ x y, w x y ↔ owner u x = some y) :
    wireOwner u w = binderAt u.erase := by
  funext v
  unfold wireOwner
  split
  · rename_i h
    exact ((wireAt_iff ran known).mp h.choose_spec).symm
  · rename_i h
    cases eq : binderAt u.erase v with
    | none => rfl
    | some a => exact (h ⟨a,(wireAt_iff ran known).mpr eq⟩).elim

/-- Enumerate the same occurrences in the same order as the native report.
    Missing pins still give no cell even if the graph has no bindings there. -/
noncomputable def graphCells (g : Net Tag) (k : Key) (s u : Marked) (cut : Addr)
    (w : Wires) (i j : Bool) : Option (List (Addr × Addr)) := do
  let l ← root g s u cut k.1 i
  let r ← root g s u cut k.2 j
  return (addresses (initial u.erase)).filterMap fun v => do
    let b ← wireOwner u w v
    guard (l.isPrefixOf v && r.isPrefixOf v)
    return (v,b)

theorem graphCells_eq (end_ : run (initial t) xs = some u)
    (known : ∀ x y, w x y ↔ owner u x = some y) :
    graphCells g k s u cut w = cells g k s u cut := by
  funext i j
  simp only [graphCells,wireOwner_eq end_ known,cells,LampingJoinedPorts.boundRows]

/-- One arbitrary actual graph trace provides a checkpoint for all native
    copied pins, all ordinary source continuations, and all four ordered lists.
    Neither replayability of the suffix nor an input normal form is required. -/
theorem projected (ct : t.Closed)
    (G : Lamping.AG.ActualNet (Lamping.AG.Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase))
    (tr : Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) G steps) :
    ∃ pre s, run (initial t) pre = some s ∧ ∀ qs a, run s qs = some a →
      ∀ (g : Net Tag) (k : Key) cut u, event g a k.1 = some (cut,u) →
        graphCells g k a u cut (after (seed s (AccessBinds G.net (.inl ()))) s (qs ++ [cut])) =
          cells g k a u cut := by
  obtain ⟨_,_,s,_,_,ran,_,_,_,edges⟩ := LampingProjection.project ct G tr
  refine ⟨_,s,ran,fun qs a suffix_ g k cut u fired => ?_⟩
  have tail_ : run s (qs ++ [cut]) = some u := by
    simp [FiniteSourceHistory.run_append,suffix_,run,DynamicCopySockets.event_step fired]
  apply graphCells_eq (show run (initial t) (_ ++ (qs ++ [cut])) = some u from by
    rw [FiniteSourceHistory.run_append,ran]; exact tail_)
  apply fun x y => LampingCheckpointWires.after_iff ct ran tail_ ?_
  intro x y
  simp only [seed,edges,VariablePortReference.owner_iff ran]

/-- Keep the original domain of eligible scripts. Only the interpretation of
    the four wires changes, so this is a conservative replacement in a spec. -/
noncomputable def reports : Reports := fun t g k moves rows =>
  ∃ pre s cut u, run (initial t) pre = some s ∧ event g s k.1 = some (cut,u) ∧ moves = pre ++ [cut] ∧
    (∃ h : Lamping.Lambda.ParallelHistory (encode t) (encode u.erase),
      Lamping.Lambda.CompleteDerivation h ∧ h.derivation.paths.map LampingProjection.address = moves) ∧
    let wires := after (LampingCheckpointWires.inputWire t) (initial t) moves
    (∀ i j, (graphCells g k s u cut wires i j).isSome = true) ∧
      rows = markings u (graphCells g k s u cut wires)

theorem initial_cells (ct : t.Closed) (ran : run (initial t) pre = some s)
    (fired : event g s k.1 = some (cut,u)) :
    graphCells g k s u cut (after (LampingCheckpointWires.inputWire t) (initial t) (pre ++ [cut])) =
      cells g k s u cut := by
  have tail_ : run (initial t) (pre ++ [cut]) = some u := by
    simp [FiniteSourceHistory.run_append,ran,run,DynamicCopySockets.event_step fired]
  apply graphCells_eq tail_
  apply fun x y => LampingCheckpointWires.after_iff (ps := []) ct rfl tail_ ?_
  intro x y
  have matched := Lamping.AG.encode_closed_matches (encode t) ((LampingProjection.index_scoped t 0).mpr ct) 0
  have edges (v b : Addr) : AccessBinds (Lamping.AG.ActualNet.initial (encode t)).net (.inl ()) v b ↔
      binderAt t v = some b := LampingProjection.accessBinds_iff _ _ matched
  simp only [LampingCheckpointWires.inputWire,seed,edges,
    VariablePortReference.owner_iff (t := t) (xs := []) rfl,FiniteSourceHistory.initial_erase]

theorem reports_iff (ct : t.Closed) :
    reports t g k xs w ↔ CopiedProducerReports.reports t g k xs w := by
  constructor <;> rintro ⟨pre,s,cut,u,ran,ev,rfl,family,full_,table⟩ <;>
    exact ⟨pre,s,cut,u,ran,ev,rfl,family,by simpa only [initial_cells ct ran ev] using full_,
      by simpa only [initial_cells ct ran ev] using table⟩

/-- Substitution into the public specification keeps the physical machine,
    oracle, all schedules, observer and bound fixed in both directions. -/
theorem specification_iff (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    let G := reader (CopiedReturnReference.extend reports)
    let S := reader CopiedReturnReference.reports
    (ReachableSourceReference.Represents G ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired G) o B I phys F obs) ↔
    (ReachableSourceReference.Represents S ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired S) o B I phys F obs) := by
  have eq {t : Term} (ct : t.Closed) :
      reader (CopiedReturnReference.extend reports) t = reader CopiedReturnReference.reports t := by
    funext r p n xs w
    simp only [reader,CopiedReturnReference.reports,CopiedReturnReference.extend,DescendantWindowSpec.add,reports_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun h => eq h),
    LampingCheckpointWires.transfer_closed (fun h => (eq h).symm)⟩

end S8S10.PortOrigin.CopiedWireProjection
