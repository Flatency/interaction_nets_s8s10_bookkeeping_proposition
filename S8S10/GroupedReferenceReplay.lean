import S8S10.GroupedReferenceProjection
import S8S10.GroupedRuleAvailability

namespace S8S10.PortOrigin.GroupedReferenceReplay

open GroupedRequestMachine (Node Record machine implementation init erase)
open GroupedRequestOrigins (decision localNewborn)
open GroupedReferenceProjection (Site Framed charge frames_raw trace_physical)

/-- Compare only the executed fan site, using its actual two resident records. -/
def FanAnswer (o : Oracle) (r : RefState) (g : Net Node) (f : Frame) : Prop :=
  f.action.positive = .dupPos → f.action.negative = .dupNeg → ∀ p n,
    ActiveAt (cellSignature Record Empty) g f.positiveId f.negativeId (.core .dupPos p) (.core .dupNeg n) →
    decision .dupPos .dupNeg p n = some (o r f.positiveId f.negativeId)

/-- This weaker semantic condition constrains the value of an answer when
    there is one. Rule availability will supply its existence on legal runs. -/
def FanSound (o : Oracle) (r : RefState) (g : Net Node) (f : Frame) : Prop :=
  f.action.positive = .dupPos → f.action.negative = .dupNeg → ∀ p n,
    ActiveAt (cellSignature Record Empty) g f.positiveId f.negativeId (.core .dupPos p) (.core .dupNeg n) →
    ∀ d, decision .dupPos .dupNeg p n = some d → d = o r f.positiveId f.negativeId

/-- Preserve the entire original frame, including its principal addresses,
    and exactly the node IDs and wires allocated by the reference contraction. -/
theorem replay_step (step : RefFire o ⟨erase g,past⟩ f target)
    (matching : FanAnswer o ⟨erase g,past⟩ g f) :
    ∃ h, Framed g f h ∧ target = ⟨erase h,f::past⟩ := by
  cases step with
  | @fire i j a b rhs active native =>
    let r : RefState := ⟨erase g,past⟩
    obtain ⟨p,n,live⟩ := GroupedReferenceProjection.lift_active active
    let d := if a = .dupPos ∧ b = .dupNeg then o r i j else false
    have info : decision a b p n = some d ∧ nativeRhs d a b = some rhs ∧
        actionOf a b d = actionOf a b (o r i j) := by
      by_cases fans : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := fans
        simpa [d,r] using And.intro (matching rfl rfl p n live) native
      · have patch : nativeRhs false a b = some rhs := by
          cases bit : o r i j <;> simpa only [r,← bit,oracle_irrelevant_off_fans _ _ fans] using native
        exact ⟨by simp [d,decision,fans],by simpa [d,fans] using patch,by simp [actionOf,fans]⟩
    let born := GroupedRequestMachine.decorate rhs (fun slot _ => localNewborn a b p n rhs slot)
    let s : Site := ⟨i,j,.core a p,.core b n⟩
    let h := contract (cellSignature Record Empty) g i j (.core a p) (.core b n) born
    have chosen : machine.rule (.core a p) (.core b n) =
        some ⟨born,some (actionOf a b (o r i j))⟩ := by
      simp [machine,GroupedRequestMachine.rule,info.1,info.2.1,info.2.2,born]
    have hit : s.fire g = some (⟨some (actionOf a b (o r i j)),0⟩,h) := by
      simp [s,Site.fire,chosen,noManagers,h]
    exact ⟨h,.fire (s := s) live hit rfl,by
      simp only [h,born,GroupedReferenceProjection.erase_contract,GroupedRequestMachine.erase_decorate]⟩

/-- Query just the two records on the named fan pair. -/
def storedAnswer (g : Net Node) (i j : Nat) : Option Bool := do
  let some (.core .dupPos p) := g.nodes.lookup i | none
  let some (.core .dupNeg n) := g.nodes.lookup j | none
  decision .dupPos .dupNeg p n

private theorem lookup_of_member {ns : List (Nat × α)} (unique : (ns.map Prod.fst).Nodup)
    (live : (i,a) ∈ ns) : ns.lookup i = some a := by
  induction ns with
  | nil => cases live
  | cons head tail ih =>
    obtain ⟨k,v⟩ := head
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp live with eq | inside
    · cases eq; simp
    · have idx : i ∈ tail.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) inside
      have ne : i ≠ k := fun eq => fresh (eq ▸ idx)
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih rest inside

/-- For nets with unique node IDs the semantic premise is one concrete
    local lookup. The witness includes the actual charged physical fire. -/
theorem replay_stored (same : r.net = erase g) (unique : (g.nodes.map Prod.fst).Nodup)
    (step : RefFire o r f target)
    (matchFan : f.action.positive = .dupPos → f.action.negative = .dupNeg →
      storedAnswer g f.positiveId f.negativeId = some (o r f.positiveId f.negativeId)) :
    ∃ h, Framed g f h ∧ Fire machine (graphOf g) (charge f) (graphOf h) ∧
      target = ⟨erase h,f :: r.past⟩ := by
  obtain ⟨base,past⟩ := r
  change base = erase g at same
  subst base
  obtain ⟨h,actual,post⟩ := replay_step step (by
    intro pos neg p n live
    simpa [storedAnswer,lookup_of_member unique live.2.1,lookup_of_member unique live.2.2.1] using matchFan pos neg)
  exact ⟨h,actual,(GroupedReferenceProjection.frame_raw actual).physical,post⟩

/-- The condition is requested only after an actual common prefix of the
    supplied reference script. It requires no physical path as input. -/
def Along (o : Oracle) (P : RefState → Net Node → Frame → Prop)
    (r : RefState) (g : Net Node) (fs : List Frame) : Prop :=
  ∀ before f after, fs = before ++ f :: after → ∀ u h,
    Schedule.Trace (RefFire o) before r u → Schedule.Trace Framed before g h → P u h f

theorem replay_trace (run : Schedule.Trace (RefFire o) fs r target) (same : r.net = erase g)
    (agrees : Along o (FanAnswer o) r g fs) :
    ∃ h, Schedule.Trace Framed fs g h ∧ target = ⟨erase h,fs.reverse ++ r.past⟩ := by
  induction run generalizing g with
  | @nil st => exact ⟨g,.nil,by cases st; simp_all⟩
  | @cons r f u tail t step rest ih =>
    obtain ⟨base,past⟩ := r
    change base = erase g at same
    subst base
    obtain ⟨v,framed,next⟩ := replay_step step (agrees [] f tail rfl _ _ .nil .nil)
    obtain ⟨h,body,last⟩ := ih (congrArg RefState.net next) (by
      intro prior head suffix eq mid raw refPre rawPre
      exact agrees (f::prior) head suffix (by simp [eq]) mid raw (.cons step refPre) (.cons framed rawPre))
    exact ⟨h,.cons framed body,by simpa [congrArg RefState.past next] using last⟩

theorem answer_of_reachable (closed : t.Closed) (pre : Schedule.Trace Framed before (init A t) g)
    (sound : FanSound o r g f) : FanAnswer o r g f := by
  intro pos neg p n live
  have path := (trace_physical (frames_raw pre)).steps
  let reached : Live implementation := ⟨graphOf g,A,t,_,closed,path⟩
  obtain ⟨patch,chosen⟩ := GroupedRuleAvailability.enabled_total reached g rfl _ _ _ _ live
  obtain ⟨bit,defined,_⟩ := Option.bind_eq_some_iff.mp chosen
  exact defined.trans (congrArg some (sound pos neg p n live bit defined))

/-- From a compiled closed input the only extra hypothesis concerns the
    semantic value of actual fan answers. Every other rule and availability
    at every reachable pair come from the machine. -/
theorem replay_compiled (closed : t.Closed) (run : Schedule.Trace (RefFire o) fs (refInit A t) target)
    (sound : Along o (FanSound o) (refInit A t) (init A t) fs) :
    ∃ h, Schedule.Trace Framed fs (init A t) h ∧
      Schedule.Trace (Fire machine) (fs.map charge) (graphOf (init A t)) (graphOf h) ∧
      target = ⟨erase h,fs.reverse⟩ ∧ Cost.work (managerCount (init A t)) (fs.map charge) = fs.length := by
  have same : (refInit A t).net = erase (init A t) := (GroupedRequestMachine.erase_decorate ..).symm
  obtain ⟨h,actual,final⟩ := replay_trace run same (by
    intro before f after split r g refPre physPre
    exact answer_of_reachable closed physPre (sound before f after split r g refPre physPre))
  have physical := trace_physical (frames_raw actual)
  exact ⟨h,actual,physical,by simpa [refInit] using final,by
    simpa using zeroManager_trace_cost (init A t) physical⟩

end S8S10.PortOrigin.GroupedReferenceReplay
