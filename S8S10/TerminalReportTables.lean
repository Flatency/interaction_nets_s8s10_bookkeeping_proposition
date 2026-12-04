import S8S10.BinderSocketReports

namespace S8S10.PortOrigin.TerminalReportTables

open Schedule (Trace Steps MaximalRun Terminal Unlabelled)
open TraceSourceJoin (contacts)
open SourceReportSchedules (Reports reader Selects choose)
open SourceTableSemantics (Justifies Fires)
open ProducerBindingTransport (Key key Same)
open ProducerPolicySchedules (oracle)
open FanJointWitness (Cells)

structure Table (D : Reports) (t : Term) (g : Net Tag) (c : SourceHistoryJoin.Contact) where
  name : Key
  named : key c.state c.positive c.negative = some name
  rows : Cells
  exists_script : ∃ xs, D t g name xs rows
  exact_rows : ∀ xs w, D t g name xs w → w = rows
  selects : BindingChoice.select rows = some c.answer

theorem Table.choice {D : Reports} (tab : Table D t g c) :
    Selects D t g tab.name b ↔ b = c.answer := by
  obtain ⟨script,seen⟩ := tab.exists_script
  exact ⟨fun ⟨xs,w,obs,bit⟩ => Option.some.inj (bit.symm.trans ((tab.exact_rows xs w obs) ▸ tab.selects)),
    fun eq => ⟨script,tab.rows,seen,eq ▸ tab.selects⟩⟩

/-- Only the names on this complete witness need reports. A bit used to
    produce that witness is checked after reconstructing the whole table. -/
structure Certificate (D : Reports) (A : Placement) (t : Term) (fs : List Frame) (z : RefState) : Prop where
  raw : ∃ o, Trace (RefFire o) fs (refInit A t) z
  terminal : NoActivePair nativeSignature z.net
  tables : ∀ c ∈ contacts [] fs, Nonempty (Table D t (compileRoot A t) c)

/-- The scheduling argument needs only an affirmative report and a unique
    selected bit. Full four-list uniqueness is optional. -/
structure Decisions (D : Reports) (A : Placement) (t : Term) (fs : List Frame) (z : RefState) : Prop where
  raw : ∃ o, Trace (RefFire o) fs (refInit A t) z
  terminal : NoActivePair nativeSignature z.net
  choices : ∀ c ∈ contacts [] fs, ∃ k, key c.state c.positive c.negative = some k ∧
    ∀ b, Selects D t (compileRoot A t) k b ↔ b = c.answer

theorem Certificate.decisions (cert : Certificate D A t fs z) : Decisions D A t fs z := by
  refine ⟨cert.raw,cert.terminal,?_⟩
  intro c mem
  obtain ⟨tab⟩ := cert.tables c mem
  exact ⟨_,tab.named,fun _ => tab.choice⟩

noncomputable abbrev policy (D : Reports) (A : Placement) (t : Term) := choose D t (compileRoot A t)

theorem Decisions.paths (cert : Decisions D A t fs z) :
    Trace (RefFire (oracle (policy D A t))) fs (refInit A t) z ∧
    Trace (Fires (reader D) t) fs (refInit A t) z := by
  classical
  obtain ⟨_,path⟩ := cert.raw
  constructor
  · apply (LampingReferenceTraces.replay_iff (LampingReferenceTraces.forget path)).mpr
    intro c mem
    obtain ⟨_,named,choice⟩ := cert.choices c mem
    obtain ⟨l,r⟩ := ProducerBindingTransport.key_iff.mp named
    simp only [oracle,l,r,policy,choose]
    cases bit : c.answer with
    | false => exact decide_eq_false (fun alt => Bool.noConfusion (((choice true).mp alt).trans bit))
    | true => exact decide_eq_true ((choice true).mpr bit.symm)
  · apply SourceTableSemantics.realize path
    intro c mem
    obtain ⟨_,named,choice⟩ := cert.choices c mem
    obtain ⟨_,_,rd,sel⟩ := (choice _).mpr rfl
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil path c mem
    exact ⟨_,_,⟨_,named,(RefState.initialNet_of_steps pre).symm ▸ rd⟩,sel⟩

theorem Decisions.enabled (cert : Decisions D A t fs z) (ct : t.Closed)
    (pre : Steps (RefStep (oracle (policy D A t))) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    ∃ c ∈ contacts [] fs, Same c.state c.positive c.negative r p n := by
  obtain ⟨native,full⟩ := cert.paths
  obtain ⟨ps,path,_⟩ := pre.labels
  let o := oracle (policy D A t)
  let m : PortOrigin.Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  let f := frameOf o r p n .dupPos .dupNeg
  have fire := NativeCoverageTree.next_fire (o := o) (m := m) ((First.mem_moves ..).mpr live)
  have extended := path.append (Trace.cons fire .nil)
  have halt := (ref_terminal_iff o z).mpr cert.terminal
  have yes := SourceReportSchedules.admitted_of_complete (compileRoot_wellFormed A t ct) native full halt extended
  have hist : ps.reverse = r.past := by simpa [refInit] using (FixedReference.past_of_trace path).symm
  have mem : (⟨r,p,n,o r p n⟩ : SourceHistoryJoin.Contact) ∈ contacts [] (ps ++ [f]) := by
    simp [ProducerScheduleCoverage.contacts_append,contacts,hist,f,frameOf,actionOf]
  obtain ⟨_,_,⟨id,found,_⟩,_⟩ := SourceReportSchedules.explained yes _ mem
  exact ProducerPolicySchedules.matches_named ct native halt pre live found

theorem Decisions.agrees (cert : Decisions D A t fs z) (ct : t.Closed) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires (reader D) t) (RefFire (oracle (policy D A t))) := by
  intro k r pre f s
  have fixed {p n} (live : HistoryOracle.LiveFan r p n) (b : Bool) :
      Justifies (reader D) t r p n b ↔ b = oracle (policy D A t) r p n := by
    obtain ⟨c,mem,same⟩ := cert.enabled ct pre live
    obtain ⟨_,named,choice⟩ := cert.choices c mem
    obtain ⟨id,old,now⟩ := same
    cases Option.some.inj (old.symm.trans named)
    have eq := (TraceContactCommit.realized cert.paths.1 c mem).2
    rw [ProducerPolicySchedules.same_answer (choose := policy D A t) ⟨_,named,now⟩] at eq
    rw [SharedInputGraphSpec.named _ now,RefState.initialNet_of_steps pre,eq]
    exact choice _
  constructor
  · rintro ⟨⟨_,edge⟩,why⟩
    exact SourcePrefixReplay.switch_step edge fun b bit => ((fixed (SourcePrefixReplay.fan_active edge bit) b).mp (why b bit)).symm
  · intro edge
    apply SourceTableSemantics.of_justified edge
    intro b bit
    apply (fixed (SourcePrefixReplay.fan_active edge bit) b).mpr
    cases edge
    simp only [frameOf,actionOf] at bit ⊢
    split at bit <;> cases bit <;> rfl

theorem Certificate.waiting (cert : Certificate D A t fs z) (ct : t.Closed)
    (pre : Steps (Unlabelled (Fires (reader D) t)) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    ∃ c ∈ contacts [] fs, ∃ tab : Table D t (compileRoot A t) c, key r p n = some tab.name ∧
      (∃ xs, reader D t r p n xs tab.rows) ∧ (∀ xs w, reader D t r p n xs w → w = tab.rows) ∧
      ∀ d, Justifies (reader D) t r p n d ↔ d = c.answer := by
  have path := (SourceAllowedRuns.AgreesFrom.prefixes (cert.decisions.agrees ct)).mp pre
  obtain ⟨c,mem,_,there,here⟩ := cert.decisions.enabled ct path live
  obtain ⟨tab⟩ := cert.tables c mem
  cases Option.some.inj (there.symm.trans tab.named)
  have base := RefState.initialNet_of_steps path
  obtain ⟨xs,rd⟩ := tab.exists_script
  refine ⟨c,mem,tab,here,⟨xs,_,here,base.symm ▸ rd⟩,?_,?_⟩
  · rintro ys w ⟨id,atId,read⟩
    cases Option.some.inj (atId.symm.trans here)
    exact tab.exact_rows _ _ (base ▸ read)
  · intro d
    rw [SharedInputGraphSpec.named _ here,base]
    exact tab.choice

theorem Decisions.maximal (cert : Decisions D A t fs z) (ct : t.Closed)
    (run : MaximalRun (Unlabelled (Fires (reader D) t)) (refInit A t) out) :
    ∃ u, out = some (fs.length,u) ∧ graphOf u.net = graphOf z.net := by
  obtain ⟨u,fin,_,graph⟩ := ProducerPolicySchedules.all_schedules ct cert.paths.1.steps
    ((ref_terminal_iff _ z).mpr cert.terminal) ((SourceAllowedRuns.AgreesFrom.maximal (cert.agrees ct)).mp run)
  exact ⟨u,fin,graph⟩

end S8S10.PortOrigin.TerminalReportTables
