import S8S10.GroupedThreeUseRuns

namespace S8S10.PortOrigin.GroupedThreeUseReference

open GroupedThreeUseRuns
open GroupedRequestMachine (Node Record machine erase)
open ThreeUseLocalDomain (source)

/-- Complete the partial source observer to an oracle. The reachable fan cases
    have a defined selection by `every_fan_read`. -/
def oracle (r : RefState) (i j : Nat) : Bool :=
  (BindingChoice.select (ThreeUseResidualBindings.readAtEncounter r.past i j)).getD false

/-- The three-use source audit discharges precisely the fan obligations of
    the general physical-to-reference projection. -/
theorem local_agreement : GroupedReferenceProjection.LocalAgreement oracle initial := by
  intro earlier g f h pre step pos neg
  obtain ⟨_,_,_,d,read,chosen⟩ := every_fan_read pre step pos neg
  simpa [oracle,read] using chosen

theorem reflect_step (pre : Schedule.Trace Framed fs initial g) (step : Framed g f h) :
    RefFire oracle ⟨erase g,fs.reverse⟩ f ⟨erase h,f :: fs.reverse⟩ :=
  GroupedReferenceProjection.reflect_step step (local_agreement pre step)

theorem reflect_frames (run : Schedule.Trace Framed fs initial h) :
    Schedule.Trace (RefFire oracle) fs ⟨compileRoot allLAPP source,[]⟩ ⟨erase h,fs.reverse⟩ := by
  have initial_eq : erase initial = compileRoot allLAPP source := GroupedRequestMachine.erase_decorate ..
  have along := GroupedReferenceProjection.along_of_prefixes local_agreement (.nil (s := initial)) run
  simpa [initial_eq] using GroupedReferenceProjection.reflect_frames run along

abbrev charge := GroupedReferenceProjection.charge

/-- Any raw physical trajectory has one native frame per entire charge,
    in order, with the original physical endpoints at every event. -/
theorem reflect_raw (run : Schedule.Trace RawFire cs initial h) :
    ∃ fs, cs = fs.map charge ∧ Schedule.Trace Framed fs initial h ∧
      Schedule.Trace (RefFire oracle) fs ⟨compileRoot allLAPP source,[]⟩ ⟨erase h,fs.reverse⟩ := by
  obtain ⟨fs,charged,framed,ref,_,_⟩ :=
    GroupedReferenceProjection.project_compiled (A := allLAPP) (t := source) run local_agreement
  exact ⟨fs,charged,framed,ref⟩

theorem frames_raw (run : Schedule.Trace Framed fs g h) : Schedule.Trace RawFire (fs.map charge) g h :=
  GroupedReferenceProjection.frames_raw run

private theorem same_site {o : Oracle} (left : RefFire o r f t) (right : RefFire o r v u)
    (i : f.positiveId = v.positiveId) (j : f.negativeId = v.negativeId)
    (a : f.action.positive = v.action.positive) (b : f.action.negative = v.action.negative) :
    f = v ∧ t = u := by
  cases left with
  | fire _ first =>
    cases right with
    | fire _ second =>
      simp only [frameOf,actionOf] at i j a b
      subst_vars
      cases Option.some.inj (first.symm.trans second)
      exact ⟨rfl,rfl⟩

/-- Lift an arbitrary oracle choice of active site at the corresponding
    physical state. Availability follows from the complete raw schedule tree. -/
theorem replay_step (pre : Schedule.Trace Framed fs initial g)
    (step : RefFire oracle ⟨erase g,fs.reverse⟩ f r) :
    ∃ u, Framed g f u ∧ r = ⟨erase u,f :: fs.reverse⟩ := by
  cases step with
  | @fire i j a b rhs pair native =>
    obtain ⟨p,n,live⟩ := GroupedReferenceProjection.lift_active pair
    let s : Site := ⟨i,j,.core a p,.core b n⟩
    obtain ⟨c,u,hit⟩ := active_fires (frames_raw pre).steps (s := s) live
    obtain ⟨patch,rule,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    obtain ⟨bit,_,rest⟩ := Option.bind_eq_some_iff.mp rule
    obtain ⟨raw,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    let f' : Frame := ⟨erase g,i,j,actionOf a b bit⟩
    have physical : Framed g f' _ := .fire (s := s) live hit rfl
    have projected := reflect_step pre physical
    have ref := RefFire.fire (oracle := oracle) (r := ⟨erase g,fs.reverse⟩) pair native
    obtain ⟨same,post⟩ := same_site projected ref rfl rfl rfl rfl
    exact ⟨_,same ▸ physical,congrArg (fun net => (⟨net,_⟩ : RefState)) (congrArg RefState.net post.symm)⟩

private theorem replay_tail (run : Schedule.Trace (RefFire oracle) fs r t)
    (pre : Schedule.Trace Framed past initial g) (here : r = ⟨erase g,past.reverse⟩) :
    ∃ h, Schedule.Trace Framed fs g h ∧ t = ⟨erase h,fs.reverse ++ past.reverse⟩ := by
  induction run generalizing past g with
  | nil => exact ⟨_,.nil,here⟩
  | cons head _ ih =>
    subst_vars
    obtain ⟨u,framed,next⟩ := replay_step pre head
    obtain ⟨h,tail,last⟩ := ih (pre.append (.cons framed .nil)) (by simpa using next)
    exact ⟨h,.cons framed tail,by simpa using last⟩

abbrev start : RefState := ⟨compileRoot allLAPP source,[]⟩

/-- Reproduce every reference prefix with the very same frame list and one
    physical structural charge per frame. -/
theorem replay_reference (run : Schedule.Trace (RefFire oracle) fs start r) :
    ∃ g, Schedule.Trace Framed fs initial g ∧ Schedule.Trace RawFire (fs.map charge) initial g ∧
      r = ⟨erase g,fs.reverse⟩ := by
  have hi : erase initial = compileRoot allLAPP source := GroupedRequestMachine.erase_decorate ..
  obtain ⟨g,path,last⟩ := replay_tail run (.nil (s := initial)) (by simp [start,hi])
  exact ⟨g,path,frames_raw path,by simpa using last⟩

private theorem steps_trace {E : S → L → S → Prop} (p : Schedule.Steps (Schedule.Unlabelled E) k x y) :
    ∃ ls, Schedule.Trace E ls x y ∧ ls.length = k := by
  induction p with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons head _ ih =>
    obtain ⟨l,step⟩ := head
    obtain ⟨ls,tail,size⟩ := ih
    exact ⟨l::ls,.cons step tail,by simp [size]⟩

theorem reference_prefix_le_twelve (path : Schedule.Steps (RefStep oracle) k start r) : k ≤ 12 := by
  obtain ⟨fs,run,len⟩ := steps_trace path
  obtain ⟨_,_,raw,_⟩ := replay_reference run
  simpa [len] using prefix_le_twelve raw.steps

theorem every_reference_schedule (run : Schedule.MaximalRun (RefStep oracle) start outcome) :
    ∃ r fs g, outcome = some (12,r) ∧ Schedule.Trace (RefFire oracle) fs start r ∧
      Schedule.Terminal (RefStep oracle) r ∧ ReadsRoot r.net nf ∧
      Schedule.Trace RawFire (fs.map charge) initial g ∧ r = ⟨erase g,fs.reverse⟩ ∧
      Cost.work (managerCount initial) (fs.map charge) = 12 := by
  cases run with
  | infinite diverges =>
    obtain ⟨_,path⟩ := diverges.prefixOfLength 13
    exact False.elim (by have := reference_prefix_le_twelve path; omega)
  | finite path halt =>
    obtain ⟨fs,actual,len⟩ := steps_trace path
    obtain ⟨g,pre,raw,rfl⟩ := replay_reference actual
    have stop : Schedule.Terminal RawStep g := by
      rintro u ⟨c,edge⟩
      obtain ⟨f,framed,_⟩ := histories_cover raw.steps edge
      exact halt _ ⟨f,reflect_step pre framed⟩
    obtain ⟨size,reads⟩ := terminal_read raw.steps stop
    have physical := trace_physical raw
    have flen : fs.length = 12 := by simpa using size
    exact ⟨_,fs,g,by rw [← len,flen],actual,halt,reads,raw,rfl,(zeroManager_trace_cost initial physical).trans size⟩

theorem complete :
    ∃ cs fs, cs = fs.map charge ∧ fs.length = 12 ∧
      Schedule.Trace RawFire cs initial afterTwelve ∧
      Schedule.Trace (RefFire oracle) fs ⟨compileRoot allLAPP source,[]⟩ ⟨erase afterTwelve,fs.reverse⟩ ∧
      Schedule.Terminal (RefStep oracle) ⟨erase afterTwelve,fs.reverse⟩ ∧
      ReadsRoot (erase afterTwelve) nf ∧ source.NormalFormOf nf := by
  obtain ⟨cs,played,_,_,_,_,nfsource⟩ := repaired_run
  obtain ⟨raw,size⟩ := replay_trace played
  obtain ⟨fs,charges,_,reference⟩ := reflect_raw raw
  have len : cs.length = 12 := size
  rw [charges,List.length_map] at len
  have passive : (erase afterTwelve).wires.all PassiveGraph.passive := by decide +kernel
  refine ⟨cs,fs,charges,len,raw,reference,?_,?_,nfsource⟩
  · rintro _ ⟨_,step⟩
    cases step with
    | fire pair _ =>
      rcases pair.2.2.2.2.2 with w | w <;> exact Bool.noConfusion ((List.all_eq_true.mp passive) _ w)
  · exact ⟨(erase afterTwelve).nodes.length + 2,by decide +kernel⟩

end S8S10.PortOrigin.GroupedThreeUseReference
