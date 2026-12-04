import S8S10.RootRequestAgreement
import S8S10.GroupedReferenceCosts
import S8S10.TerminalObservation
import S8S10.KeyedTerminalNormal

namespace S8S10.PortOrigin.RetainedRoot

open GroupedRequestMachine (Record Node implementation erase)
open GroupedRefinement (CoupledPrefix CorrectAtFans)

/-- An ordinary syntax read already follows negative fan trees. Consult the
    retained request information only if that read is blocked. -/
def atRoot (bare : Graph Tag) (shared : Term → Prop) (v : Term) : Prop :=
  match Readback.graphRoot? bare with
  | some w => w = v
  | none => shared v

theorem ordinary (seen : GraphReadsRoot bare t) :
    atRoot bare shared v ↔ t = v := by
  simp [atRoot,(Readback.graphRoot_spec _ _).mp seen]

private theorem atRoot_unique {shared : Term → Prop}
    (uniq : ∀ {x y}, shared x → shared y → x = y)
    (hv : atRoot bare shared v) (hw : atRoot bare shared w) : v = w := by
  unfold atRoot at hv hw
  split at hv <;> rename_i eqn <;> rw [eqn] at hw
  · exact hv.symm.trans hw
  · exact uniq hv hw

def reference : ReferenceObservation where
  denotes r := atRoot (graphOf r.net) (LineageRootObservation.observation.denotes r)
  unique := fun a b => atRoot_unique LineageRootObservation.observation.unique a b

def physical : Observer Record Empty := fun g =>
  atRoot (Graph.mapLabels GroupedRequestMachine.eraseTag g) (GroupedKeyedObservation.Reads g)

theorem physical_unique (a : physical g v) (b : physical g w) : v = w :=
  atRoot_unique GroupedKeyedObservation.unique a b

/-- For a syntactically readable result both routes ignore all BK records.
    This includes arbitrary negative binder trees in a reified closed term. -/
theorem physical_of_plain {g : Graph Node}
    (seen : GraphReadsRoot (Graph.mapLabels GroupedRequestMachine.eraseTag g) t) :
    physical g v ↔ t = v := ordinary seen

theorem reference_of_plain (seen : ReadsRoot r.net t) : reference.denotes r v ↔ t = v :=
  ordinary (bare := graphOf r.net) seen

theorem terminal_normal (closed : t.Closed) (run : Schedule.Steps (RefStep o) k (refInit A t) r)
    (halt : Schedule.Terminal (RefStep o) r) (seen : reference.denotes r v) : v.normal = true := by
  change atRoot (graphOf r.net) _ v at seen
  cases hit : Readback.graphRoot? (graphOf r.net) with
  | none =>
    exact KeyedTerminalNormal.terminal_normal closed run halt (by simpa [atRoot,hit] using seen)
  | some w =>
    have eq : w = v := by simpa [atRoot,hit] using seen
    exact DemandPhase.terminal_normal closed run halt
      ((Readback.graphRoot_spec (graphOf r.net) v).2 (eq ▸ hit))

/-- Remaining reference obligations for this concrete root interpretation. -/
theorem adequate_iff (meaning : Paired) (o : Oracle) :
    ReferenceAdequate meaning o reference ↔ Answers meaning o ∧
      (∀ {A t k r}, t.Closed → Schedule.Steps (RefStep o) k (refInit A t) r →
        Schedule.Terminal (RefStep o) r →
        ∃ v, reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) →
        ∃ k r, Schedule.Steps (RefStep o) k (refInit allLAPP t) r ∧ Schedule.Terminal (RefStep o) r) :=
  referenceAdequate_iff_conversion meaning o reference terminal_normal

/-- On these prefixes, only fan lookups in a blocked root read require
    alignment. The initial syntax and the entire reference frame sequence
    determine the reference requests independently of the candidate. -/
def TerminalRequestAgreement (o : Oracle) : Prop :=
  ∀ {A t fs raw}, t.Closed → CoupledPrefix o A t fs raw →
    Schedule.Terminal (RefStep o) ⟨erase raw,fs.reverse⟩ →
    Readback.graphRoot? (graphOf (erase raw)) = none →
    let book := Lineage.history ⟨t,.port 0 0,compileRoot A t,[]⟩ fs.reverse
    ∃ encode : Lineage.Request → GroupedStackOrder.Key, Function.Injective encode ∧
      ∀ n, RootRequestAgreement.Queried (erase raw) n →
        GroupedStackOrder.keyAt raw n = (LineageRootObservation.keyAt book n).map encode

theorem agreement (names : TerminalRequestAgreement o) :
    GroupedRefinement.TerminalAgreement o physical reference := by
  rintro r g ⟨A,t,closed,fs,raw,rep,rfl,pre⟩ stop v
  let r : RefState := ⟨erase raw,fs.reverse⟩
  have halted := (GroupedRequestMachine.terminal_erasure o fs.reverse g rep).mp stop
  rw [← rep]
  change atRoot (graphOf (erase raw)) _ v ↔ atRoot (graphOf (erase raw)) _ v
  cases result : Readback.graphRoot? (graphOf (erase raw)) with
  | some w => simp [atRoot,result]
  | none =>
    obtain ⟨encode,inj,align⟩ := names closed pre halted result
    have decoded := LineageRootObservation.input_of_steps closed pre.reference.steps
    have parsed : LineageRootObservation.requests? r =
        some (Lineage.history ⟨t,.port 0 0,compileRoot A t,[]⟩ fs.reverse) := by
      simp [LineageRootObservation.requests?,r,decoded]
    have both := RootRequestAgreement.root_denotes
      (ReachableNodeIds.live_representative g rep) (r := r) rfl parsed encode inj align v
    simpa [atRoot,result,r,reference,physical] using both.symm

/-- A sufficient route to the grouped machine theorem. The terminal
    alignment hypothesis speaks only about fan keys, never root answers. -/
theorem meets_of_requests (base : ReferenceAdequate meaning o reference)
    (binding : CorrectAtFans meaning o) (names : TerminalRequestAgreement o) :
    MeetsSpec meaning o implementation GroupedRefinement.interpretation physical (fun _ u => u) reference :=
  GroupedRefinement.meets_with_observation base binding (agreement names)

open InterleavedErasureCollision (rowsColored columnsColored rowsEnd columnsEnd rowsNF columnsNF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem collision_results :
    physical (graphOf rowsColored) rowsNF ∧ physical (graphOf columnsColored) columnsNF ∧
    reference.denotes rowsEnd rowsNF ∧ reference.denotes columnsEnd columnsNF := by
  have bareR : Readback.graphRoot? (graphOf rowsEnd.net) = none := by decide +kernel
  have bareC := InterleavedErasureCollision.bare_iso ▸ bareR
  have pR : Readback.graphRoot? (graphOf (erase rowsColored)) = none := by decide +kernel
  have pC : Readback.graphRoot? (graphOf (erase columnsColored)) = none := by decide +kernel
  change atRoot (graphOf (erase rowsColored)) _ _ ∧ atRoot (graphOf (erase columnsColored)) _ _ ∧
    atRoot (graphOf rowsEnd.net) _ _ ∧ atRoot (graphOf columnsEnd.net) _ _
  simp only [atRoot,pR,pC,bareR,bareC]
  exact ⟨GroupedKeyedObservation.rows_columns.1,GroupedKeyedObservation.rows_columns.2,
    LineageRootObservation.collision_reads⟩

end S8S10.PortOrigin.RetainedRoot
