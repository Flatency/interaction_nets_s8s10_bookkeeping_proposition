import S8S10.SourceAllowedRuns

namespace S8S10.PortOrigin.LampingAdmissionAudit

open LampingReferencePaths (Observed)
open LampingBinderCut (admissible expose)
open LampingContactReadings (Table)
open SourceHistoryJoin (Contact)
open SourceAllowedRuns (Allowed)
open TraceSourceJoin (contacts)
open ProducerBindingTransport (key Key)
open LampingPortAgreement (Diagonal)
open Schedule (Trace Steps)
open LampingPrefixObservation (Stage)

/-- Whether the two off-diagonal cells contain no lexical wires. The
    separate graph reader must succeed before this can identify a level. -/
private def diagonal (xs : Table) := [false,true].all fun i => (xs i (!i)).all List.isEmpty

private theorem diagonal_iff : diagonal xs = true ↔ Diagonal xs := by
  unfold Diagonal diagonal
  constructor
  · intro off i j ws h nonempty
    cases i <;> cases j <;> try rfl
    · have wrong := List.all_eq_true.mp off false (by simp)
      simp [h,nonempty] at wrong
    · have wrong := List.all_eq_true.mp off true (by simp)
      simp [h,nonempty] at wrong
  · intro diag
    apply List.all_eq_true.mpr
    intro i _
    cases h : xs i (!i) with
    | none => rfl
    | some ws =>
      cases ws with
      | nil => rfl
      | cons a as =>
        have eq := diag i (!i) _ h (by simp)
        cases i <;> contradiction

/-- Test the two source reconstructions at the same history. A successful
    universal audit covers arbitrary lengths by the existing pruning theorem. -/
private def levels (t : Term) (g : Net Tag) (pair : Key) (d : Bool)
    (ps : List Lamping.Lambda.Path) (st : Stage) : Bool :=
  (diagonal (st.cells g pair) == d) &&
    (LampingForkSourceSquare.forkStage t ps g st.before pair).all fun other =>
      diagonal (LampingForkSourceSquare.forkCells g pair other) == d

private theorem read_bit {t : Term} (ct : t.Closed) (s : LampingBindingExperiment.State (LampingProjection.encode t))
    (read : LampingContactAgreement.readState ct s u xs = some (i,j)) :
    decide (i = j) = diagonal xs := Bool.eq_iff_iff.mpr (by
  simpa only [decide_eq_true_eq,diagonal_iff] using LampingContactAgreement.classified_state ct s read)

/-- The current patch is the argument being checked. Its bit never enters
    the reconstruction of the four port sources. -/
def check (t : Term) (fuel : Nat) (c : Contact) : Bool :=
  let name := key c.state c.positive c.negative
  (!name.any (LampingGroupedForks.ready c.state.initialNet) ||
    name.any (fun pair => LampingRebasedHistory.auditHistory t c.state.initialNet pair fuel
      (levels t c.state.initialNet pair c.answer))) &&
    ((GroupedForkSearch.answer c.state c.positive c.negative).all (· == c.answer) &&
      (expose t c.state c.positive c.negative).all fun e => decide (LampingPrefixMeaning.Fits (e.ports.rows t e.next) c.answer))

theorem sound {t : Term} (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) c.state)
    (ok : check t fuel c = true) : admissible ct c.state c.positive c.negative c.answer := by
  obtain ⟨levelsOK,more⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨groups,ports⟩ := Bool.and_eq_true_iff.mp more
  refine ⟨(LampingGroupedForks.permits_iff ct pre).mpr ⟨?_,groups⟩,?_⟩
  · intro xs i j observed
    have ready := LampingGroupedForks.observed_ready observed
    simp only [ready,Bool.not_true,Bool.false_or,Option.any_eq_true] at levelsOK
    obtain ⟨pair,named,audit⟩ := levelsOK
    obtain ⟨u,view,s,read⟩ := observed
    rw [read_bit ct s read]
    rcases view with ⟨k,_,_,st,atNode,_,ran,rfl,_⟩ | ⟨k,_,_,st,atNode,_,origin,rfl,_⟩
    · cases Option.some.inj (named.symm.trans atNode)
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (LampingRebasedHistory.all_histories audit ran)).1
    · cases Option.some.inj (named.symm.trans atNode)
      obtain ⟨_,ran,fork⟩ := LampingForkEndpoint.audited_prefix origin
      have all := (Bool.and_eq_true_iff.mp (LampingRebasedHistory.all_histories audit ran)).2
      simpa only [fork,Option.all_some,beq_iff_eq] using all
  · intro e hit
    simpa only [hit,Option.all_some,decide_eq_true_eq] using ports

/-- Discharge the interface directly from one transcript of checked sites.
    The source audit is evaluated on each pre-state, including in garbage. -/
theorem permitted {t : Term} (ct : t.Closed) (tr : Trace (RefFire o) fs (refInit A t) z)
    (checks : (contacts [] fs).all (check t fuel) = true) :
    Trace (Allowed (admissible ct)) fs (refInit A t) z := by
  have each (c : Contact) (hc : c ∈ contacts [] fs) : admissible ct c.state c.positive c.negative c.answer := by
    obtain ⟨_,reached⟩ := TraceSourceJoin.reached .nil tr c hc
    exact sound ct reached (List.all_eq_true.mp checks c hc)
  apply (SourceAllowedRuns.trace_iff (LampingReferenceTraces.forget tr)).mpr each

end S8S10.PortOrigin.LampingAdmissionAudit
