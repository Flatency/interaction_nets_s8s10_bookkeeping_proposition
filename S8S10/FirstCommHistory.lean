import S8S10.SoleFanTraceProjection
import S8S10.GroupedReferenceReplay
import S8S10.BeforeFirstMeeting

namespace S8S10.PortOrigin.FirstCommHistory

open SoleFanAncestry (separate)
open GroupedReferenceProjection (Framed)

/-- Both lists use the newest-first convention of RefState. -/
structure Split where
  later : List Frame
  meeting : Frame
  earlier : List Frame

def locate : List Frame → Option Split
  | [] => none
  | f :: past =>
    if f.action.pairing != some false then (locate past).map fun s => {s with later := f :: s.later}
    else if f.action = actionOf .dupPos .dupNeg false ∧ BeforeFirstMeeting.noComm past = true then some ⟨[],f,past⟩
    else none

theorem locate_single_comm (before : BeforeFirstMeeting.noComm past = true) (comm : f.action = actionOf .dupPos .dupNeg false)
    (after_ : BeforeFirstMeeting.noComm later = true) :
    locate (later ++ f :: past) = some ⟨later,f,past⟩ := by
  induction later with
  | nil => simp [locate,comm,actionOf,before]
  | cons g later ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp after_
    simp [locate,one,ih rest]

theorem locate_before_comm (before : BeforeFirstMeeting.noComm past = true) (comm : f.action = actionOf .dupPos .dupNeg false)
    (after_ : separate later = true) :
    locate (later ++ f :: past) = some ⟨later,f,past⟩ :=
  locate_single_comm before comm (BeforeFirstMeeting.noComm_of_separate after_)

theorem locate_eq (before : separate past = true) (comm : f.action = actionOf .dupPos .dupNeg false)
    (after_ : separate later = true) :
    locate (later ++ f :: past) = some ⟨later,f,past⟩ :=
  locate_before_comm (BeforeFirstMeeting.noComm_of_separate before) comm after_

private theorem project_step (edge : RefFire o r f u) (sep : f.action.pairing.isNone = true)
    (bare : r.net = GroupedRequestMachine.erase raw) :
    ∃ h, Framed raw f h ∧ u = ⟨GroupedRequestMachine.erase h, f :: r.past⟩ := by
  obtain ⟨net,past⟩ := r
  change net = _ at bare
  subst net
  apply GroupedReferenceReplay.replay_step edge
  intro pos neg
  cases edge
  simp [frameOf,actionOf] at pos neg sep
  simp_all

/-- Once the COMM has fired, any legal reference suffix containing no fan
    meeting can also run on its physical representative, for every oracle. -/
theorem replay_suffix (path : Schedule.Trace (RefFire o) fs r u) (sep : separate fs = true)
    (bare : r.net = GroupedRequestMachine.erase raw) :
    ∃ h, Schedule.Trace Framed fs raw h ∧ u = ⟨GroupedRequestMachine.erase h,fs.reverse ++ r.past⟩ := by
  induction path generalizing raw with
  | @nil s => exact ⟨raw,.nil,by cases s <;> simp_all⟩
  | cons edge _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp sep
    obtain ⟨g,actual,eq⟩ := project_step edge one bare
    obtain ⟨h,path,final⟩ := ih rest (congrArg RefState.net eq)
    exact ⟨h,.cons actual path,by simpa [congrArg RefState.past eq] using final⟩

end S8S10.PortOrigin.FirstCommHistory
