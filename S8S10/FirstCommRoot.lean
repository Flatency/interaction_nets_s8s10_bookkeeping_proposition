import S8S10.BeforeFirstCommReadback

namespace S8S10.PortOrigin.FirstCommRoot

open SoleFanAncestry (separate)
open FirstCommHistory (locate)
open GroupedRequestMachine (init erase implementation)
open GroupedReferenceProjection (Framed)
open GroupedRefinement (CoupledPrefix)

theorem locate_sound (hit : locate past = some s) :
    past = s.later ++ s.meeting :: s.earlier ∧ BeforeFirstMeeting.noComm s.earlier = true ∧
      s.meeting.action = actionOf .dupPos .dupNeg false ∧ BeforeFirstMeeting.noComm s.later = true := by
  induction past generalizing s with
  | nil => contradiction
  | cons f past ih =>
    unfold locate at hit
    split at hit
    · rename_i one
      obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨eq,before,comm,after_⟩ := ih found
      exact ⟨congrArg (f :: ·) eq,before,comm,Bool.and_eq_true_iff.mpr ⟨one,after_⟩⟩
    · split at hit
      · rename_i both
        cases hit
        exact ⟨rfl,both.2,both.1,rfl⟩
      · contradiction

/-- Exact domain of the computed boundary on newest-first histories. ANN
    steps can occur on both sides of the unique COMM. -/
theorem locate_iff :
    locate past = some s ↔ past = s.later ++ s.meeting :: s.earlier ∧
      BeforeFirstMeeting.noComm s.earlier = true ∧
      s.meeting.action = actionOf .dupPos .dupNeg false ∧ BeforeFirstMeeting.noComm s.later = true := by
  refine ⟨locate_sound,?_⟩
  rintro ⟨rfl,off,comm,sep⟩
  exact FirstCommHistory.locate_single_comm off comm sep

def commCount (past : List Frame) : Nat := past.countP fun f => f.action.pairing == some false

private theorem noComm_iff_zero (past : List Frame) : BeforeFirstMeeting.noComm past = true ↔ commCount past = 0 := by
  simp [BeforeFirstMeeting.noComm,commCount,List.countP_eq_zero,List.all_eq_true]

private theorem comm_shape (edge : RefFire o r f u) (bit : f.action.pairing = some false) :
    f.action = actionOf .dupPos .dupNeg false := by
  cases edge with
  | @fire i j a b rhs enabled patch =>
    have both : a = .dupPos ∧ b = .dupNeg := by
      by_cases h : a = .dupPos ∧ b = .dupNeg
      · exact h
      · simp [frameOf,actionOf,h] at bit
    obtain ⟨rfl,rfl⟩ := both
    simpa [frameOf,actionOf] using bit

private theorem counted (good : ∀ f ∈ past, f.action.pairing = some false → f.action = actionOf .dupPos .dupNeg false) :
    (locate past).isSome = true ↔ commCount past = 1 := by
  induction past with
  | nil => simp [locate,commCount]
  | cons f past ih =>
    by_cases bit : f.action.pairing = some false
    · have tag := good f List.mem_cons_self bit
      have count : commCount (f :: past) = commCount past + 1 := by simp [commCount,bit]
      rw [count]
      cases off : BeforeFirstMeeting.noComm past with
      | true => simp [locate,tag,actionOf,off,(noComm_iff_zero past).mp off]
      | false =>
        have notZero : commCount past ≠ 0 := fun h => Bool.false_ne_true (off.symm.trans ((noComm_iff_zero past).mpr h))
        simp [locate,tag,actionOf,off,notZero]
    · have rest := ih (fun g mem => good g (List.mem_cons_of_mem _ mem))
      have count : commCount (f :: past) = commCount past := by simp [commCount,bit]
      simpa [locate,bit,count] using rest

/-- The history selector succeeds exactly when the executed trace contains
    one COMM. Every number of ANN steps is admitted on both sides. -/
theorem exactly_one (run : Schedule.Trace (RefFire o) fs r u) :
    (locate fs.reverse).isSome = true ↔ commCount fs = 1 := by
  have good : ∀ f ∈ fs, f.action.pairing = some false → f.action = actionOf .dupPos .dupNeg false := by
    induction run with
    | nil => simp
    | cons edge _ ih =>
      intro f mem bit
      rcases List.mem_cons.mp mem with rfl | old
      · exact comm_shape edge bit
      · exact ih f old bit
  simpa only [commCount,List.countP_reverse] using counted (past := fs.reverse)
    (fun f mem => good f (List.mem_reverse.mp mem))

private theorem split_at (pre : List Frame) (run : Schedule.Trace Framed (pre ++ f :: post) initial finalNet) :
    ∃ g h, Schedule.Trace Framed pre initial g ∧ Framed g f h ∧ Schedule.Trace Framed post h finalNet := by
  induction pre generalizing initial with
  | nil =>
    cases run with
    | cons edge tail => exact ⟨_,_,.nil,edge,tail⟩
  | cons e pre ih =>
    cases run with
    | cons edge tail =>
      obtain ⟨g,h,first,one,last⟩ := ih tail
      exact ⟨g,h,.cons edge first,one,last⟩

theorem agreement_located (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) raw)
    (hit : locate fs.reverse = some s) (v : Term) :
    RetainedRoot.physical (graphOf raw) v ↔
      (IntervalRoot.reference FirstCommReadback.keyAt).denotes ⟨erase raw,fs.reverse⟩ v := by
  obtain ⟨history,before,comm,after_⟩ := locate_sound hit
  have sequence : fs = s.earlier.reverse ++ s.meeting :: s.later.reverse := by
    simpa [List.append_assoc] using congrArg List.reverse history
  obtain ⟨g,h,pre,step,post⟩ := split_at s.earlier.reverse (sequence ▸ run)
  rw [history]
  simpa using FirstCommReadback.agreement_through_ann closed pre (by simpa using before) step comm post
    (by simpa using after_) v

variable {K : Type} [DecidableEq K]

/-- The finite native history selects the source reconstruction for its first
    COMM. Remaining histories may use a further source interpretation. -/
def reference (remaining : RefState → Nat → Option K) : ReferenceObservation where
  denotes r v := if (locate r.past).isSome then
    (IntervalRoot.reference FirstCommReadback.keyAt).denotes r v
    else if BeforeFirstMeeting.noComm r.past then
      (IntervalRoot.reference BeforeFirstCommReadback.keyAt).denotes r v
    else (IntervalRoot.reference remaining).denotes r v
  unique := by
    intro r v w
    split
    · exact ReferenceObservation.unique _
    · split <;> exact ReferenceObservation.unique _

variable {remaining : RefState → Nat → Option K}

theorem terminal_normal (closed : t.Closed) (path : Schedule.Steps (RefStep o) k (refInit A t) r)
    (stop : Schedule.Terminal (RefStep o) r) (read : (reference remaining).denotes r v) : v.normal = true := by
  change (if _ then _ else _) at read
  split at read
  · exact IntervalRoot.terminal_normal closed path stop read
  · split at read <;> exact IntervalRoot.terminal_normal closed path stop read

theorem adequate_iff (meaning : Paired) (o : Oracle) :
    ReferenceAdequate meaning o (reference remaining) ↔ Answers meaning o ∧
      (∀ {A t k r}, t.Closed → Schedule.Steps (RefStep o) k (refInit A t) r →
        Schedule.Terminal (RefStep o) r →
        ∃ v, (reference remaining).denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) →
        ∃ k r, Schedule.Steps (RefStep o) k (refInit allLAPP t) r ∧ Schedule.Terminal (RefStep o) r) :=
  referenceAdequate_iff_conversion meaning o (reference remaining) terminal_normal

/-- Only blocked ordinary roots with at least two executed COMMs query the
    remaining keys. -/
def RemainingAgreement (o : Oracle) (keys : RefState → Nat → Option K) : Prop :=
  ∀ {A t fs raw}, t.Closed → CoupledPrefix o A t fs raw →
    Schedule.Terminal (RefStep o) ⟨erase raw,fs.reverse⟩ →
    2 ≤ commCount fs →
    Readback.graphRoot? (graphOf (erase raw)) = none →
    ∃ name : K → GroupedStackOrder.Key, Function.Injective name ∧
      ∀ n, RootRequestAgreement.Queried (erase raw) n →
        GroupedStackOrder.keyAt raw n = (keys ⟨erase raw,fs.reverse⟩ n).map name

theorem agreement (rest : RemainingAgreement o remaining) :
    GroupedRefinement.TerminalAgreement o RetainedRoot.physical (reference remaining) := by
  rintro r g ⟨A,t,closed,fs,raw,rep,rfl,pre⟩ stop v
  have halted := (GroupedRequestMachine.terminal_erasure o fs.reverse g rep).mp stop
  rw [← rep]
  change _ ↔ if (locate fs.reverse).isSome then _ else _
  cases loc : locate fs.reverse with
  | some s => exact agreement_located closed pre.physical loc v
  | none =>
    change _ ↔ if BeforeFirstMeeting.noComm fs.reverse then _ else _
    cases off : BeforeFirstMeeting.noComm fs.reverse with
    | true => exact BeforeFirstCommReadback.agreement closed pre.physical off v
    | false =>
      have sep : separate fs.reverse = false := by
        cases h : separate fs.reverse
        · rfl
        · simp [BeforeFirstMeeting.noComm_of_separate h] at off
      change RetainedRoot.atRoot (graphOf (erase raw)) _ _ ↔ RetainedRoot.atRoot (graphOf (erase raw)) _ _
      unfold RetainedRoot.atRoot
      cases result : Readback.graphRoot? (graphOf (erase raw)) with
      | some => exact Iff.rfl
      | none =>
        have nonzero : commCount fs ≠ 0 := by
          intro h
          have empty := (noComm_iff_zero fs.reverse).mpr (by simpa [commCount] using h)
          simp [off] at empty
        have notOne : commCount fs ≠ 1 := by
          intro h
          have found := (exactly_one pre.reference).mpr h
          simp [loc] at found
        obtain ⟨name,inj,align⟩ := rest closed pre halted (by omega) result
        simp only [IntervalRoot.shared,sep,Bool.false_eq_true,if_false]
        change (∃ k, GroupedKeyedObservation.atFuel (graphOf raw) k = some v) ↔ _
        simp only [GroupedKeyedObservation.representative raw (SoleFanTraceProjection.nodeIds pre.physical)]
        exact ⟨fun ⟨k,h⟩ => ⟨k,(RootRequestAgreement.read_eq raw _ name inj align k [] _ _ (.pin 0)
            (fun _ => rfl)).trans h⟩,
          fun ⟨k,h⟩ => ⟨k,(RootRequestAgreement.read_eq raw _ name inj align k [] _ _ (.pin 0)
            (fun _ => rfl)).symm.trans h⟩⟩

theorem meets_of_remaining (base : ReferenceAdequate meaning o (reference remaining))
    (binding : GroupedRefinement.CorrectAtFans meaning o) (rest : RemainingAgreement o remaining) :
    MeetsSpec meaning o implementation GroupedRefinement.interpretation RetainedRoot.physical
      (fun _ u => u) (reference remaining) :=
  GroupedRefinement.meets_with_observation base binding (agreement rest)

end S8S10.PortOrigin.FirstCommRoot
