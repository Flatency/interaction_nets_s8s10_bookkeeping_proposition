import S8S10.LastCopyDecision
import S8S10.AmbientHistoryObserver

namespace S8S10.PortOrigin.LastCopyTerminalAlias

abbrev source : Term := .app (.lam (.app (.var 0) (.lam (.var 1)))) ReferenceExamples.dupTerm
abbrev seed := refInit allLAPP source

def compressedResult := ReferenceDriver.finish? LastCopyDecision.oracle 29 seed
def compressedEnd := compressedResult.getD seed
def fullResult := ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 31 seed
def fullEnd := fullResult.getD seed

private theorem some_getD (res : Option α) (d : α) (hit : res.isSome = true) :
    res = some (res.getD d) := by cases res <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked :
    compressedResult.isSome = true ∧ fullResult.isSome = true ∧
    compressedEnd.past.length = 29 ∧ fullEnd.past.length = 31 ∧
    Readback.mate compressedEnd.net (.pin 0) = some (.port 34 0) ∧
    Readback.label compressedEnd.net 34 = some .lam ∧
    Readback.mate compressedEnd.net (.port 34 2) = some (.port 46 2) ∧
    Readback.label compressedEnd.net 46 = some .app ∧
    Readback.mate compressedEnd.net (.port 46 1) = some (.port 58 0) ∧
    Readback.label compressedEnd.net 58 = some .eraPos ∧
    Readback.graphRoot? (graphOf compressedEnd.net) = none ∧
    Readback.graphRoot? (graphOf fullEnd.net) = some ReferenceExamples.dupTerm ∧
    AmbientHistoryRead.atFuel fullEnd 4 = some ReferenceExamples.dupTerm := by decide +kernel



theorem completed :
    ReferenceDriver.finish? LastCopyDecision.oracle 29 seed = some compressedEnd ∧
    ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 31 seed = some fullEnd :=
  ⟨some_getD compressedResult seed checked.1,some_getD fullResult seed checked.2.1⟩

attribute [local irreducible] compressedEnd fullEnd

theorem lengths : compressedEnd.past.length = 29 ∧ fullEnd.past.length = 31 :=
  ⟨checked.2.2.1,checked.2.2.2.1⟩

theorem halted : Schedule.Terminal (RefStep LastCopyDecision.oracle) compressedEnd ∧
    Schedule.Terminal (RefStep FrontCopyFanHistory.compareRequests) fullEnd :=
  ⟨(ReferenceDriver.sound completed.1).2,(ReferenceDriver.sound completed.2).2⟩

/-- The lambda body is an application whose argument is wired to an eraser. -/
theorem erased_argument :
    Readback.view compressedEnd.net (.pin 0) = .abstraction 34 ∧
    Readback.view compressedEnd.net (.port 34 2) = .application (.port 46 0) (.port 46 1) ∧
    Readback.mate compressedEnd.net (.port 46 1) = some (.port 58 0) ∧
    Readback.label compressedEnd.net 58 = some .eraPos := by
  obtain ⟨_,_,_,_,root,lam,body,app,arg,erase,_⟩ := checked
  refine ⟨?_,?_,arg,erase⟩ <;> simp [Readback.view,root,lam,body,app] <;> rfl

/-- At the erased argument every environment, copy context and fuel fails. -/
private theorem argument_blocked (fuel env ambient st) :
    AmbientHistoryRead.read compressedEnd fuel env ambient st (.port 46 1) = none := by
  have ⟨_,_,arg,era⟩ := erased_argument
  have stuck : Readback.view compressedEnd.net (.port 46 1) = .stuck := by
    simp [Readback.view,arg,era]; rfl
  cases fuel with
  | zero => rfl
  | succ k => simp [AmbientHistoryRead.read,stuck,arg,era,guard,failure]

theorem all_depths (fuel : Nat) : AmbientHistoryRead.atFuel compressedEnd fuel = none := by
  obtain ⟨root,body,_,_⟩ := erased_argument
  unfold AmbientHistoryRead.atFuel
  cases fuel with
  | zero => rfl
  | succ k =>
    simp only [AmbientHistoryRead.read,root]
    cases k with
    | zero => rfl
    | succ m =>
      simp only [AmbientHistoryRead.read,body,argument_blocked]
      cases AmbientHistoryRead.read compressedEnd m _ _ _ (.port 46 0) <;> rfl

theorem compressed_plain : Readback.graphRoot? (graphOf compressedEnd.net) = none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := checked
  exact h

theorem no_denotation (v : Term) : ¬ AmbientHistoryRead.denotes compressedEnd v := by
  simp [AmbientHistoryRead.denotes,RetainedRoot.atRoot,compressed_plain,all_depths]

/-- The full-request halt has the source normal form already at its bare root. -/
theorem full_plain : Readback.graphRoot? (graphOf fullEnd.net) = some ReferenceExamples.dupTerm := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := checked
  exact h

theorem full_read : AmbientHistoryRead.atFuel fullEnd 4 = some ReferenceExamples.dupTerm := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := checked
  exact h

theorem full_denotes : AmbientHistoryRead.denotes fullEnd ReferenceExamples.dupTerm := by
  simp [AmbientHistoryRead.denotes,RetainedRoot.atRoot,full_plain]

private theorem exact_steps (finished : ReferenceDriver.finish? o fuel seed = some r)
    (len : r.past.length = fuel) : Schedule.Steps (RefStep o) fuel seed r := by
  obtain ⟨⟨n,_,path⟩,_⟩ := ReferenceDriver.sound finished
  obtain ⟨fs,tr,number⟩ := path.labels
  have hist := congrArg List.length (FixedReference.past_of_trace tr)
  have actual : r.past.length = n := by simpa [seed,refInit,number] using hist
  exact (actual.symm.trans len) ▸ path

theorem runs : Schedule.Steps (RefStep LastCopyDecision.oracle) 29 seed compressedEnd ∧
    Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) 31 seed fullEnd :=
  ⟨exact_steps completed.1 lengths.1,exact_steps completed.2 lengths.2⟩

end S8S10.PortOrigin.LastCopyTerminalAlias
