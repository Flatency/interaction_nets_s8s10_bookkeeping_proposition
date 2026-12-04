import S8S10.GroupedIncidenceReport
import S8S10.ExecutableProducerSchedule
import S8S10.LampingMarkedSourceExamples

namespace S8S10.PortOrigin.MarkedScheduleCoverage

open SourceTableSemantics (Justifies Fires)
open SourceDecisionView (Inputs)
open ReachableSourceReference (Represents)
open FrontCopyFanHistory (compareRequests)
open ProducerBindingTransport (key Same)
open Schedule (Steps Trace)
open TraceSourceJoin (contacts)
open CofinalProducerSchedules (Prefix Horizon)
abbrev reader := GroupedIncidenceReport.extended

private theorem singleton_named (read : DynamicCopyExtension.reader t r p n ps rows) : (key r p n).isSome = true := by
  rcases read with ((prod | cut) | later) | ⟨⟨pair,h,_⟩,_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := prod; simp [h]
  · obtain ⟨_,_,_,_,h,_⟩ := cut; simp [h]
  · obtain ⟨_,_,_,_,_,_,h,_⟩ := later; simp [h]
  · simp [h]

private theorem named (read : reader t r p n ps rows) : (key r p n).isSome = true := by
  rcases read with prev | ⟨⟨⟨pair,h,_⟩,_⟩,_⟩
  · exact singleton_named prev
  · simp [h]

private theorem same_test {t : Term} (ct : t.Closed)
    (l : Steps (RefStep o) k (refInit A t) r) (h : Steps (RefStep q) m (refInit A t) z)
    (live : HistoryOracle.LiveFan r p n) (other : HistoryOracle.LiveFan z a b) (same : Same r p n z a b) :
    compareRequests r p n = compareRequests z a b := by
  obtain ⟨pair,x,y⟩ := same
  obtain ⟨px,nx⟩ := ProducerBindingTransport.key_iff.mp x
  obtain ⟨py,ny⟩ := ProducerBindingTransport.key_iff.mp y
  have base := (RefState.initialNet_of_steps l).trans (RefState.initialNet_of_steps h).symm
  rw [FrontCopyFanHistory.compare_eq ct l live,FrontCopyFanHistory.compare_eq ct h other]
  simp only [FrontCopyReplay.oracle,SocketCausality.records px,SocketCausality.records nx,
    SocketCausality.records py,SocketCausality.records ny,FrontCopySeed.seed_congr base,base]

/-- Only previously produced native agents identify matching contacts.
    Append the waiting step, then use inclusion of native event multisets.
    The two local answers and the source tables are absent from the match. -/
theorem match_waiting {t : Term} (stage : Nat → Prefix A t) (cover : ∀ h, Horizon (stage h) h)
    (names : ∀ h, ∀ c ∈ contacts [] (stage h).frames, (key c.state c.positive c.negative).isSome = true)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    ∃ c ∈ contacts [] (stage (k+1)).frames, Same c.state c.positive c.negative r p n := by
  obtain ⟨fs,path,rfl⟩ := pre.labels
  let move : Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  let f := frameOf compareRequests r p n .dupPos .dupNeg
  have edge := NativeCoverageTree.next_fire (o := compareRequests) (m := move) ((First.mem_moves ..).mpr live)
  let tr : Trace (RefFire compareRequests) (fs ++ [f]) (refInit A t) _ := path.append (.cons edge .nil)
  have inc := cover (fs.length+1) tr (by simp)
  have hist : fs.reverse = r.past := by simpa [refInit] using (FixedReference.past_of_trace path).symm
  have member : key r p n ∈ CofinalProducerSchedules.Keys (fs ++ [f]) := by
    simp [CofinalProducerSchedules.Keys,ProducerScheduleCoverage.contacts_append,contacts,hist,f,frameOf,actionOf,
      ProducerScheduleCoverage.name]
  obtain ⟨c,mem,eq⟩ := List.mem_map.mp (inc.keys tr (stage _).path _ member)
  obtain ⟨pair,id_⟩ := Option.isSome_iff_exists.mp (names _ c mem)
  exact ⟨c,mem,pair,id_,eq.symm.trans id_⟩

/-- Any marked reader may use this criterion if successful reports refer to
    named agents and its reports are invariant under the producer correspondence
    on the reachable states of the reference being tested. -/
structure Transport (R : SourceTableSemantics.Reader) (P : Inputs) : Prop where
  named : ∀ {A t k r p n ps rows}, P A t → Steps (RefStep compareRequests) k (refInit A t) r →
    HistoryOracle.LiveFan r p n → R t r p n ps rows → (key r p n).isSome = true
  tables : ∀ {A t k r m z p n a b}, P A t → Steps (RefStep compareRequests) k (refInit A t) r →
    Steps (RefStep compareRequests) m (refInit A t) z → HistoryOracle.LiveFan r p n →
    HistoryOracle.LiveFan z a b → Same r p n z a b → R t r p n = R t z a b

theorem transport {P : Inputs} (closed : ∀ {A t}, P A t → t.Closed) : Transport reader P :=
  ⟨fun _ _ _ report => named report,fun input => GroupedIncidenceReport.same_tables (closed input)⟩

/-- The condition checks both bits against all source histories. The stage
    oracle supplies only a test value. The source reader does not query it. -/
def ExactOnFor (R : SourceTableSemantics.Reader) (t : Term) (fs : List Frame) : Prop :=
  ∀ c ∈ contacts [] fs, ∀ d, Justifies R t c.state c.positive c.negative d ↔ c.answer = d

abbrev ExactOn := ExactOnFor reader

/-- Transfer a test of the set of allowed decisions. A successful stage test
    must supply evidence for its recorded bit, so matching never treats two
    failed native names as the same pair. -/
private theorem stage_iff {P : Inputs} {R : SourceTableSemantics.Reader} (closed : ∀ {A t}, P A t → t.Closed)
    (trp : Transport R P)
    (test : (Bool → Prop) → Bool → Prop) (positive : ∀ J b, test J b → J b) :
    (∀ {A t k r p n}, P A t → Steps (RefStep compareRequests) k (refInit A t) r →
      HistoryOracle.LiveFan r p n → test (Justifies R t r p n) (compareRequests r p n)) ↔
    ∀ {A t}, P A t → ∀ h, ∀ c ∈ contacts [] (ExecutableProducerSchedule.chain A t h).frames,
      test (Justifies R t c.state c.positive c.negative) c.answer := by
  constructor
  · intro law A t input h c mem
    let st := ExecutableProducerSchedule.chain A t h
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached (.nil (s := refInit A t)) st.path c mem
    obtain ⟨live,bit⟩ := TraceContactCommit.realized st.path c mem
    exact bit ▸ law input pre live
  · intro all A t k r p n input pre live
    let stage := ExecutableProducerSchedule.chain A t
    have names : ∀ h, ∀ c ∈ contacts [] (stage h).frames, (key c.state c.positive c.negative).isSome = true := by
      intro h c mem
      obtain ⟨_,_,report,_⟩ := positive _ _ (all input h c mem)
      obtain ⟨_,past⟩ := TraceSourceJoin.reached (.nil (s := refInit A t)) (stage h).path c mem
      exact trp.named input past (TraceContactCommit.realized (stage h).path c mem).1 report
    obtain ⟨c,mem,same⟩ := match_waiting stage (ExecutableProducerSchedule.horizon (closed input) A) names pre live
    obtain ⟨_,other⟩ := TraceSourceJoin.reached (.nil (s := refInit A t)) (stage (k+1)).path c mem
    obtain ⟨running,bit⟩ := TraceContactCommit.realized (stage (k+1)).path c mem
    have eq := same_test (closed input) other pre running live same
    have tables := trp.tables input other pre running live same
    have choices : Justifies R t c.state c.positive c.negative = Justifies R t r p n := by
      unfold Justifies; rw [tables]
    exact choices ▸ (bit.symm.trans eq) ▸ (all input (k+1) c mem)

/-- For exact representation test both bits at every finite horizon. -/
theorem represents_iff_chain_for {P : Inputs} (closed : ∀ {A t}, P A t → t.Closed) (trp : Transport R P) :
    Represents R P compareRequests ↔ ∀ {A t}, P A t →
      ∀ h, ExactOnFor R t (ExecutableProducerSchedule.chain A t h).frames := by
  have transfer := stage_iff closed trp (fun J b => ∀ d, J d ↔ b = d) (fun _ _ law => (law _).mpr rfl)
  constructor
  · intro rep
    apply transfer.mp
    intro A t k r p n input pre live d
    obtain ⟨fs,tr,_⟩ := pre.labels
    exact ReachableSourceReference.represents_iff.mp rep
      ⟨A,t,input,fs,r,p,n,(rep input _ _).mp tr,live⟩ d
  · exact fun all => ReachableSourceReference.represents_of_native (transfer.mpr all)

theorem represents_iff_chain {P : Inputs} (closed : ∀ {A t}, P A t → t.Closed) :
    Represents reader P compareRequests ↔ ∀ {A t}, P A t →
      ∀ h, ExactOn t (ExecutableProducerSchedule.chain A t h).frames :=
  represents_iff_chain_for closed (transport closed)

/-- If a reference only has to select one supported decision, positive
    reports suffice. No uniqueness requirement is introduced by the schedule
    test. As in the exact case, all horizons are required. -/
theorem admitted_iff_chain_for {P : Inputs} (closed : ∀ {A t}, P A t → t.Closed) (trp : Transport R P) :
    ReachableSourceReference.Admitted R P compareRequests ↔ ∀ {A t}, P A t → ∀ h,
      SourceTableSemantics.Explained R t (refInit A t) (ExecutableProducerSchedule.chain A t h).frames := by
  exact ReachableSourceReference.admitted_iff.trans (stage_iff closed trp (fun J b => J b) (fun _ _ => id))

theorem admitted_iff_chain {P : Inputs} (closed : ∀ {A t}, P A t → t.Closed) :
    ReachableSourceReference.Admitted reader P compareRequests ↔ ∀ {A t}, P A t → ∀ h,
      SourceTableSemantics.Explained reader t (refInit A t) (ExecutableProducerSchedule.chain A t h).frames :=
  admitted_iff_chain_for closed (transport closed)

/-- The previously established exact references transfer without repeating
    the open example's placement enumeration or the repeated-call proof. -/
theorem examples :
    Represents reader OpenMarkedSourceReference.inputs compareRequests ∧
    Represents reader (fun A t => A = RepeatedTrace.placement ∧ t = RepeatedSource.source) compareRequests :=
  ⟨GroupedIncidenceReport.keeps_oracle (DynamicCopyExtension.keeps_oracle OpenMarkedSourceReference.represents.1),
    GroupedIncidenceReport.keeps_oracle (DynamicCopyExtension.keeps_oracle RepeatedMarkedSourceReference.represents)⟩

def AllStagesFor (R : SourceTableSemantics.Reader) : Prop := ∀ (A : Placement) (t : Term), t.Closed →
  ∀ h, ExactOnFor R t (ExecutableProducerSchedule.chain A t h).frames

abbrev AllStages := AllStagesFor reader

private theorem all_iff (trp : Transport R ReachableSourceReference.closedInputs) :
    Represents R ReachableSourceReference.closedInputs compareRequests ↔ AllStagesFor R := by
  have law := represents_iff_chain_for (P := ReachableSourceReference.closedInputs) (fun ct => ct) trp
  exact ⟨fun rep A t ct => law.mp rep (A := A) (t := t) ct,fun all => law.mpr (fun {A t} ct => all A t ct)⟩

/-- A proof criterion for one possible reference, with no global oracle
    agreement as an assumption. Terminal observation, conservative translation,
    work and the local implementation's scheduling refinement stay separate. -/
theorem meets_iff_for (trp : Transport R ReachableSourceReference.closedInputs)
    (B : Implementation L M) (I : Interpretation L M) (read : Observer L M)
    (F : Cost.Bound) (obs : ReferenceObservation) :
    (Represents R ReachableSourceReference.closedInputs compareRequests ∧
      MeetsSpec (SourceTableReference.paired R) compareRequests B I read F obs) ↔
    AllStagesFor R ∧ ReachableSourceReference.TerminalResult R obs ∧
      ReachableSourceReference.ExpansionClosed R ∧ SourceTableProblem.Work R B F ∧
      ∃ sim : Refinement compareRequests B read obs,
        (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  constructor
  · rintro ⟨rep,sol⟩
    exact ⟨(all_iff trp).mp rep,(rep.meets_observer_iff obs).mp sol⟩
  · rintro ⟨tests,rest⟩
    have rep : Represents R ReachableSourceReference.closedInputs compareRequests := (all_iff trp).mpr tests
    exact ⟨rep,(rep.meets_observer_iff obs).mpr rest⟩

/-- Example specialization. Neither this reader nor the schedule used to
    check it is a required part of a candidate BK implementation. -/
theorem meets_iff (B : Implementation L M) (I : Interpretation L M) (read : Observer L M)
    (F : Cost.Bound) (obs : ReferenceObservation) :
    (Represents reader ReachableSourceReference.closedInputs compareRequests ∧
      MeetsSpec (SourceTableReference.paired reader) compareRequests B I read F obs) ↔
    AllStages ∧ ReachableSourceReference.TerminalResult reader obs ∧
      ReachableSourceReference.ExpansionClosed reader ∧ SourceTableProblem.Work reader B F ∧
      ∃ sim : Refinement compareRequests B read obs,
        (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) :=
  meets_iff_for (R := reader) (transport (P := ReachableSourceReference.closedInputs) (fun ct => ct)) B I read F obs

end S8S10.PortOrigin.MarkedScheduleCoverage
