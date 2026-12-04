import S8S10.TerminalReportTables

namespace S8S10.PortOrigin.TerminalReportTables

open Schedule (Trace Steps Terminal)
open SourceReportSchedules (Reports reader completion)
open SourceTableSemantics (Fires Justifies)
open ReachableSourceReference (Represents closedInputs)
open ProducerPolicySchedules (oracle)
open SourceDecisionView (Site)

theorem Decisions.completion_agrees (cert : Decisions D A t fs z) (ct : t.Closed) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (RefFire (completion D)) (RefFire (oracle (policy D A t))) := by
  intro k r pre f u
  have aligned (p n : Nat) (live : HistoryOracle.LiveFan r p n) :
      completion D r p n = oracle (policy D A t) r p n := by
    obtain ⟨c,mem,_,old,here⟩ := cert.enabled ct pre live
    obtain ⟨_,found,choice⟩ := cert.choices c mem
    cases Option.some.inj (old.symm.trans found)
    have bit := (TraceContactCommit.realized cert.paths.1 c mem).2
    rw [ProducerPolicySchedules.same_answer (choose := policy D A t) ⟨_,found,here⟩] at bit
    have law (b : Bool) : Justifies (reader D) t r p n b ↔ b = c.answer := by
      rw [SharedInputGraphSpec.named _ here,RefState.initialNet_of_steps pre]; exact choice _
    have hit := (SourceTableReference.answer_iff (R := reader D) (b := c.answer) (RefState.source_of_steps ct pre)).mpr
      ⟨(law _).mpr rfl,fun h => (by cases x : c.answer <;> simpa [x] using (law _).mp h)⟩
    simp only [completion,SourcePrefixReplay.completeWith,hit,Option.getD_some,bit]
  exact ⟨fun e => OracleTransport.fire e _ (fun p n live => (aligned p n live).symm),
    fun e => OracleTransport.fire e _ aligned⟩

theorem Decisions.driver (cert : Decisions D A t fs z) (ct : t.Closed) :
    ∃ u, ReferenceDriver.finish? (completion D) fs.length (refInit A t) = some u ∧ graphOf u.net = graphOf z.net := by
  let o := oracle (policy D A t)
  have halt : Terminal (RefStep o) z := (ref_terminal_iff _ _).mpr cert.terminal
  obtain ⟨r,found⟩ := ReferenceDriver.finish_of_bound (o := completion D) (r := refInit A t) (k := fs.length) (by
    intro n r path
    have pre := (SourceAllowedRuns.AgreesFrom.prefixes (cert.completion_agrees ct)).mp path
    obtain ⟨ys,tr,len⟩ := pre.labels
    obtain ⟨_,gs,v,w,first,_,_,perm,_⟩ := KeyedProducerJoin.join (compileRoot_wellFormed A t ct) cert.paths.1 tr
    cases first with
    | cons head _ => exact (halt _ ⟨_,head⟩).elim
    | nil =>
      have size := perm.length_eq
      simp only [NativeProducerJoin.events_length,List.length_append,List.length_nil,Nat.add_zero] at size
      omega)
  obtain ⟨⟨n,_,path⟩,stopped⟩ := ReferenceDriver.sound found
  have native := (SourceAllowedRuns.AgreesFrom.prefixes (cert.completion_agrees ct)).mp path
  have passive : Terminal (RefStep o) r := (ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp stopped)
  obtain ⟨u,eq,_,graph⟩ := ProducerPolicySchedules.all_schedules ct cert.paths.1.steps halt (.finite native passive)
  cases (Prod.mk.inj (Option.some.inj eq)).2
  exact ⟨r,found,graph⟩

/-- With an exact oracle, every actual terminal execution has the weaker
    certificate. No uniqueness of ordered lists is required here. -/
theorem decisions_of_represented (rep : Represents (reader D) closedInputs o) (ct : t.Closed)
    (tr : Trace (RefFire o) fs (refInit A t) z) (stop : NoActivePair nativeSignature z.net) : Decisions D A t fs z := by
  refine ⟨⟨_,tr⟩,stop,?_⟩
  intro c mem
  obtain ⟨_,before⟩ := TraceSourceJoin.reached .nil tr c mem
  obtain ⟨ps,path,_⟩ := before.labels
  obtain ⟨live,bit⟩ := TraceContactCommit.realized tr c mem
  let s : Site (reader D) closedInputs := ⟨A,t,ct,ps,_,_,_,(rep ct _ _).mp path,live⟩
  have law (b) : Justifies (reader D) t c.state c.positive c.negative b ↔ c.answer = b := by
    simpa only [s,SourceDecisionView.Site.allows,bit] using ReachableSourceReference.represents_iff.mp rep s b
  obtain ⟨_,_,⟨k,hit,_⟩,_⟩ := (law c.answer).mpr rfl
  refine ⟨k,hit,fun b => ?_⟩
  have answer := law b
  rw [SharedInputGraphSpec.named _ hit,RefState.initialNet_of_steps before] at answer
  exact answer.trans eq_comm

def HasTerminalCertificates (D : Reports) : Prop := ∀ {t v}, t.Closed → LampingProjection.LampingResult t v →
  ∃ fs z, Decisions D allLAPP t fs z

theorem frozen_iff (rep : Represents (reader D) closedInputs (completion D)) :
    ReportReferenceCriteria.Frozen D ↔ HasTerminalCertificates D := by
  constructor
  · intro frozen t v ct nf
    obtain ⟨_,_,found⟩ := frozen ct nf
    obtain ⟨⟨_,_,pre⟩,stop⟩ := ReferenceDriver.sound found
    obtain ⟨_,tr,_⟩ := pre.labels
    exact ⟨_,_,decisions_of_represented rep ct tr ((ref_terminal_iff _ _).mp stop)⟩
  · intro all t v ct nf
    obtain ⟨_,_,one⟩ := all ct nf
    obtain ⟨_,hit,_⟩ := one.driver ct
    exact ⟨_,_,hit⟩

theorem roots_iff (rep : Represents (reader D) closedInputs (completion D)) (stable : ReportReferenceCriteria.Stable D obs) :
    ReportReferenceCriteria.Roots D obs ↔ ∀ {A t fs z}, t.Closed → Decisions D A t fs z →
      ∃ v, obs.denotes z v ∧ LampingProjection.LampingResult t v := by
  constructor
  · intro roots A t fs z ct cert
    obtain ⟨r,hit,_⟩ := cert.driver ct
    obtain ⟨⟨_,_,path⟩,stop⟩ := ReferenceDriver.sound hit
    obtain ⟨_,tr,_⟩ := path.labels
    obtain ⟨v,read,nf⟩ := roots ct hit
    exact ⟨v,(stable ct cert.paths.2 cert.terminal ((rep ct _ _).mp tr) ((ref_terminal_iff _ _).mp stop) v).mpr read,nf⟩
  · intro all A t fuel r ct hit
    obtain ⟨⟨_,_,pre⟩,stop⟩ := ReferenceDriver.sound hit
    obtain ⟨_,tr,_⟩ := pre.labels
    exact all ct (decisions_of_represented rep ct tr ((ref_terminal_iff _ _).mp stop))

end S8S10.PortOrigin.TerminalReportTables
