import S8S10.IntervalRootAgreement
import S8S10.SoleFanReferenceLift

namespace S8S10.PortOrigin.SoleFanTerminalAgreement

open GroupedRequestMachine (init erase implementation)
open GroupedReferenceProjection (Framed)
open Schedule (Steps Trace Terminal MaximalRun)
variable {t : Term} {closed : t.Closed} {A : Placement} {finish : Live implementation}

private theorem lift (closed : t.Closed) (pre : Trace Framed fs (init A t) raw) :
    ∃ u : Live implementation, u.val = graphOf raw ∧
      Trace (LiveFire implementation) (fs.map GroupedReferenceProjection.charge) (start implementation A t closed) u :=
  GroupedChurchCounterexample.lift_trace
    (GroupedReferenceProjection.trace_physical (GroupedReferenceProjection.frames_raw pre)) _ rfl

/-- A single completed witness without fan/fan interactions certifies their
    absence on *every* physical prefix, including prefixes using other redex orders. -/
theorem all_separate (witness : Trace (LiveFire implementation) cs (start implementation A t closed) finish)
    (halt : Terminal (RunStep implementation) finish) (off : ∀ c ∈ cs, c.commit.bind Action.pairing = none) :
    SoleFanReferenceLift.AllSeparate A t := by
  intro fs raw pre
  obtain ⟨_,_,actual⟩ := lift closed pre
  obtain ⟨_,_,perm⟩ := Schedule.LabelDiamond.completePrefix (PhysicalSquare.labelDiamond implementation)
    witness halt actual
  simp only [SoleFanAncestry.separate,List.all_eq_true,List.mem_reverse,Option.isNone_iff_eq_none]
  intro f mem
  exact off _ (perm.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem
    (f := GroupedReferenceProjection.charge) mem)))

/-- The endpoint contains its particular schedule history. Its observations
    and length, including the bindings decoded through retained positive fans,
    agree with the known physical halt on every maximal reference schedule. -/
theorem maximal_reference [DecidableEq K] (afterMeeting : RefState → Nat → Option K)
    (witness : Trace (LiveFire implementation) cs (start implementation A t closed) finish)
    (halt : Terminal (RunStep implementation) finish) (off : ∀ c ∈ cs, c.commit.bind Action.pairing = none)
    (o : Oracle) (schedule : MaximalRun (RefStep o) (refInit A t) outcome) :
    ∃ r, outcome = some (cs.length,r) ∧ ∀ v,
      (IntervalRoot.reference afterMeeting).denotes r v ↔ RetainedRoot.physical finish.val v := by
  have all : SoleFanReferenceLift.AllSeparate A t := fun run => all_separate witness halt off run
  cases schedule with
  | finite path stop =>
    obtain ⟨fs,raw,len,rfl,pre⟩ := SoleFanReferenceLift.steps all path
    obtain ⟨u,eq,trace⟩ := lift closed pre.physical
    have stop' := (GroupedRequestMachine.terminal_erasure o fs.reverse u eq.symm).mpr stop
    obtain ⟨same,perm⟩ := Schedule.LabelDiamond.agrees (PhysicalSquare.labelDiamond implementation)
      witness trace halt stop'
    have size : fs.length = cs.length := by simpa using perm.length_eq.symm
    refine ⟨⟨erase raw,fs.reverse⟩,by rw [← len,size],fun v => ?_⟩
    rw [same,eq]
    exact (IntervalRoot.agreement_before_meeting closed pre.physical (all pre.physical) v).symm
  | infinite inf =>
    obtain ⟨_,path⟩ := inf.prefixOfLength (cs.length+1)
    obtain ⟨fs,raw,len,_,pre⟩ := SoleFanReferenceLift.steps all path
    obtain ⟨_,_,actual⟩ := lift closed pre.physical
    obtain ⟨_,total,_⟩ := Schedule.completePrefix (PhysicalSquare.live_diamond implementation)
      witness.steps halt actual.steps
    simp only [List.length_map] at total
    omega

end S8S10.PortOrigin.SoleFanTerminalAgreement
