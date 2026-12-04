import S8S10.GroupedReferenceObservation
import S8S10.GroupedPrefixLift

namespace S8S10.PortOrigin.GroupedRefinement

open GroupedRequestMachine (Node Record init machine implementation erase)
open GroupedReferenceProjection (Framed charge)
open GroupedRepresentativeFrames (physical_frame_from agreement_of_sound)

/-- Both runs start with the same compiled input, and every frame of the
    physical history has already been validated as the identical reference frame. -/
structure CoupledPrefix (o : Oracle) (A : Placement) (t : Term) (fs : List Frame) (raw : Net Node) : Prop where
  physical : Schedule.Trace Framed fs (init A t) raw
  reference : Schedule.Trace (RefFire o) fs (refInit A t) ⟨erase raw,fs.reverse⟩

def Coupled (o : Oracle) (r : RefState) (g : Live implementation) : Prop :=
  ∃ A t, t.Closed ∧ ∃ fs raw, graphOf raw = g.val ∧
    r = ⟨erase raw,fs.reverse⟩ ∧ CoupledPrefix o A t fs raw

/-- This assumption only determines the value of a local decision that the
    actual records can make at an enabled fan pair of a common prefix. -/
def FanCorrect (o : Oracle) : Prop :=
  ∀ {A t fs raw}, t.Closed → CoupledPrefix o A t fs raw → ∀ i j p n,
    ActiveAt (cellSignature Record Empty) raw i j (.core .dupPos p) (.core .dupNeg n) →
    ∀ d, GroupedRequestOrigins.decision .dupPos .dupNeg p n = some d → d = o ⟨erase raw,fs.reverse⟩ i j

def Wiring : Prop := ∀ g : Live implementation, ∃ raw, graphOf raw = g.val ∧
  raw.WellFormed (cellSignature Record Empty) [.neg]

/-- Name an actual physical contraction, including the selected principal
    addresses in its frame, both graph representatives, and the entire charge. -/
def site (r : RefState) (g : Graph Node) (c : Charge) (h : Graph Node) (f : Frame) : Prop :=
  ∃ raw next, graphOf raw = g ∧ graphOf next = h ∧ r.net = erase raw ∧
    Framed raw f next ∧ c = charge f

theorem site.occurrence (atSite : site r g c h f) :
    ∃ raw a b patch, graphOf raw = g ∧ r.net = f.before ∧ f.before = erase raw ∧
      ActiveAt (cellSignature Record Empty) raw f.positiveId f.negativeId a b ∧
      machine.rule a b = some patch ∧ patch.commit = some f.action ∧
      c = ⟨patch.commit,managerCount patch.rhs⟩ ∧
      graphOf (contract (cellSignature Record Empty) raw f.positiveId f.negativeId a b patch.rhs) = h := by
  obtain ⟨raw,next,rep,target,erased,frame,rfl⟩ := atSite
  cases frame with
  | fire live fired commit =>
    obtain ⟨patch,rule,eq⟩ := Option.bind_eq_some_iff.mp fired
    cases eq
    exact ⟨raw,_,_,patch,rep,erased,rfl,live,rule,commit,by simpa [charge,noManagers] using commit.symm,target⟩

def represents (g : Graph Node) (native : Graph Tag) : Prop :=
  Graph.mapLabels GroupedRequestMachine.eraseTag g = native

def interpretation : Interpretation Record Empty := ⟨represents,site⟩

theorem Coupled.represents (rel : Coupled o r g) : represents g.val (graphOf r.net) := by
  obtain ⟨_,_,_,_,_,rep,rfl,_⟩ := rel
  rw [← rep]
  rfl

private theorem CoupledPrefix.snoc (pre : CoupledPrefix o A t fs raw) (frame : Framed raw f next)
    (native : RefFire o ⟨erase raw,fs.reverse⟩ f ⟨erase next,f::fs.reverse⟩) :
    CoupledPrefix o A t (fs ++ [f]) next :=
  ⟨pre.physical.append (.cons frame .nil),by simpa using pre.reference.append (.cons native .nil)⟩

private theorem fan_sound (fans : FanCorrect o) (closed : t.Closed) (pre : CoupledPrefix o A t fs raw) (f : Frame) :
    GroupedReferenceReplay.FanSound o ⟨erase raw,fs.reverse⟩ raw f :=
  fun _ _ p n live d answer => fans closed pre _ _ p n live d answer

/-- The physical observer may inspect retained records on the graph. The
    reference observation is fixed independently, before this comparison. -/
def TerminalAgreement (o : Oracle) (read : Observer Record Empty) (obs : ReferenceObservation) : Prop :=
  ∀ {r g}, Coupled o r g → Schedule.Terminal (RunStep implementation) g →
    ∀ v, read g.val v ↔ obs.denotes r v

def buildWithObservation {read : Observer Record Empty} (fans : FanCorrect o) (wiring : Wiring)
    (diamond : Schedule.Diamond (RunStep implementation)) (agreement : TerminalAgreement o read obs) :
    Refinement o implementation read obs where
  enabled := GroupedRuleAvailability.enabled_total
  wiring := wiring
  related := Coupled o
  corresponds r g c h f := site r g.val c h.val f
  initial A t closed := by
    have eraseInit : erase (init A t) = compileRoot A t := GroupedRequestMachine.erase_decorate ..
    refine ⟨A,t,closed,[],init A t,rfl,by simp [refInit,eraseInit],.nil,?_⟩
    simp only [eraseInit,List.reverse_nil]
    exact .nil
  forward := by
    intro r g c h rel step
    obtain ⟨A,t,closed,fs,raw,rep,rfl,pre⟩ := rel
    have sourceStep : Fire machine (graphOf raw) c h.val := rep ▸ step
    obtain ⟨next,f,frame,chargeEq,target⟩ := physical_frame_from closed pre.physical sourceStep
    have native := GroupedReferenceProjection.reflect_step frame (agreement_of_sound frame (fan_sound fans closed pre f))
    refine .inr ⟨f,_,chargeEq ▸ rfl,⟨raw,next,rep,target,rfl,frame,chargeEq⟩,native,?_⟩
    exact ⟨A,t,closed,fs ++ [f],next,target,by simp,pre.snoc frame native⟩
  replay := by
    intro r f target g rel native
    obtain ⟨A,t,closed,fs,raw,rep,rfl,pre⟩ := rel
    have answer := GroupedReferenceReplay.answer_of_reachable closed pre.physical (fan_sound fans closed pre f)
    obtain ⟨next,frame,rfl⟩ := GroupedReferenceReplay.replay_step native answer
    have real := (GroupedReferenceProjection.frame_raw frame).physical
    obtain ⟨h,hRep,fire⟩ := live_admits (s := g) (by simpa only [← rep] using real)
    refine ⟨[],g,charge f,h,.nil,rfl,⟨A,t,closed,fs,raw,rep,rfl,pre⟩,fire,rfl,?_,?_⟩
    · exact ⟨raw,next,rep,hRep.symm,rfl,frame,rfl⟩
    · exact ⟨A,t,closed,fs ++ [f],next,hRep.symm,by simp,pre.snoc frame native⟩
  finish := by
    intro r g rel halted
    obtain ⟨A,t,closed,fs,raw,rep,rfl,pre⟩ := rel
    exact ⟨[],g,.nil,rfl,⟨A,t,closed,fs,raw,rep,rfl,pre⟩,
      (GroupedRequestMachine.terminal_erasure o fs.reverse g rep).mpr halted⟩
  observe := agreement
  diamond := diamond

/-- Specialization for the original observer which erases the records. -/
def build (fans : FanCorrect o) (wiring : Wiring) (diamond : Schedule.Diamond (RunStep implementation)) :
    Refinement o implementation readsDecorated :=
  buildWithObservation fans wiring diamond (by
    intro r g rel _ v
    obtain ⟨_,_,_,_,raw,rep,rfl,_⟩ := rel
    exact GroupedRequestMachine.observes_erasure g (g := raw) rep)

end S8S10.PortOrigin.GroupedRefinement
