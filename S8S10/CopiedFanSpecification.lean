import S8S10.CopiedFanReports

namespace S8S10.PortOrigin.CopiedFanSpecification

open CopiedFanReports (Windows site groups restrict direct inherited atWindow)
open SourceReportSchedules (Reports reader)
open ReachableSourceReference (Represents closedInputs)
open DescendantWindowSpec (add)
open CommForkSpecification (graphTable)
open CommForkReport (table)
open Lamping
open LampingProjection (encode AccessBinds address)
open LampingProducerPorts (Replay)
open FiniteSourceHistory (run initial)

/-- Check the initial compilation even when a public reader is queried on
    an arbitrary raw state. This guard succeeds on every compiled closed input. -/
def onInput (R : Reports) : Reports := fun t g k xs w =>
  compileRoot (SourcePlacementRecovery.fromGraph g) t = g ∧ R t g k xs w

theorem on_compilation (ct : t.Closed) : onInput R t (compileRoot A t) k xs w ↔ R t (compileRoot A t) k xs w :=
  ⟨And.right,fun h => ⟨CommForkSubdivision.compile_again ct,h⟩⟩

theorem reports_iff (W : Windows) (ct : t.Closed) :
    onInput (direct W) t g k xs w ↔ onInput (inherited (atWindow W)) t g k xs w := by
  constructor
  · rintro ⟨comp,h⟩
    exact ⟨comp,comp ▸ (CopiedFanReports.compiled_iff W _ ct).mp (comp.symm ▸ h)⟩
  · rintro ⟨comp,h⟩
    exact ⟨comp,comp ▸ (CopiedFanReports.compiled_iff W _ ct).mpr (comp.symm ▸ h)⟩

/-- Independent child-port read versus inheritance from a parent report.
    Windows and the report relation for other contacts remain parameters. -/
theorem specification_iff (W : Windows) (other : Reports) (o : Oracle) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    let D := reader (add (onInput (direct W)) other)
    let R := reader (add (onInput (inherited (atWindow W))) other)
    (Represents D closedInputs o ∧ MeetsSpec (SourceTableReference.paired D) o B I phys F obs) ↔
    (Represents R closedInputs o ∧ MeetsSpec (SourceTableReference.paired R) o B I phys F obs) := by
  have eq {t : Term} (ct : t.Closed) : reader (add (onInput (direct W)) other) t =
      reader (add (onInput (inherited (atWindow W))) other) t := by
    funext r p n xs w
    simp only [reader,add,reports_iff W ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => eq ct),
    LampingCheckpointWires.transfer_closed (fun ct => (eq ct).symm)⟩

/-- Reuse Flatency's finite replay for the entire specified source history.
    Each endpoint may choose its own graph witness. The marked source
    snapshot and graph existence are obtained before choosing a native site. -/
theorem replay (A : Placement) (ct : t.Closed)
    (h : Lambda.ParallelHistory (encode t) (encode u)) (whole : Lambda.CompleteDerivation h) :
    let g := compileRoot A t
    ∃ s, run (initial t) (h.derivation.paths.map address) = some s ∧ s.erase = u ∧
      (∃ z, Replay h z) ∧ ∀ {k par side}, site g k = some (par,side) →
        ∃ arms, groups g k.2 = some arms ∧ ∀ a b, Replay h a → Replay h b →
          graphTable g k s (AccessBinds a.net (.inl ())) =
            restrict arms side (graphTable g par s (AccessBinds b.net (.inl ()))) := by
  obtain ⟨s,ran,term,exists_,_⟩ := LampingMarkedPortSpec.complete_history ct h whole
  refine ⟨s,ran,term,exists_,fun hit => ?_⟩
  obtain ⟨arms,found,eq⟩ := CopiedFanReports.source A ct hit
  refine ⟨arms,found,fun a b ha hb => ?_⟩
  have matching {z} (rep : Replay h z) : AG.Matches z.net (.inl ()) (encode s.erase) :=
    term.symm ▸ (LampingMarkedWireCheck.replay_domain ((LampingProjection.index_scoped t 0).mpr ct) rep).2
  rw [CommForkSpecification.table_eq (matching ha) ran,CommForkSpecification.table_eq (matching hb) ran,eq]

/-- A crossing is justified precisely when every child arm has a live
    variable witness in each selected parent row. This tests parent/source
    bindings and compiler use positions, without testing a child decision. -/
theorem comm_iff (arms : Branches (List Source.Addr)) (side : Bool) (w : FanJointWitness.Cells) :
    BindingChoice.select (restrict arms side w) = some false ↔
      ∀ i j, ∃ xs, w i side = some xs ∧ ∃ pair ∈ xs, pair.1.origin ∈ arms.get j := by
  have iff_ (i j) : BindingChoice.binding (restrict arms side w) i j ↔
      ∃ xs, w i side = some xs ∧ ∃ pair ∈ xs, pair.1.origin ∈ arms.get j := by
    cases eq : w i side with
    | none => simp [BindingChoice.binding,restrict,eq]
    | some xs =>
      simp only [BindingChoice.binding,restrict,eq,Option.map_some,Option.any_some,
        Bool.not_eq_true',List.isEmpty_eq_false_iff,Option.some.injEq,exists_eq_left']
      constructor
      · intro nonempty
        obtain ⟨pair,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
        obtain ⟨inside,test⟩ := List.mem_filter.mp mem
        exact ⟨pair,inside,List.contains_iff_mem.mp test⟩
      · rintro ⟨pair,inside,yes⟩ empty
        have mem : pair ∈ xs.filter (fun e => (arms.get j).contains e.1.origin) :=
          List.mem_filter.mpr ⟨inside,List.contains_iff_mem.mpr yes⟩
        rw [empty] at mem
        exact List.not_mem_nil mem
  constructor
  · intro sel i j
    exact (iff_ i j).mp ((((BindingChoice.select_eq_some_iff ..).mp sel).2 false |>.mpr rfl) i j |>.mp (Patch.supports_comm i j))
  · intro live
    apply BindingChoice.select_by_occupancy false
    · intro i j
      obtain ⟨xs,eq,_⟩ := live i j
      simp [restrict,eq]
    · intro i j
      exact ⟨fun _ => Patch.supports_comm i j,fun _ => (iff_ i j).mpr (live i j)⟩

end S8S10.PortOrigin.CopiedFanSpecification
