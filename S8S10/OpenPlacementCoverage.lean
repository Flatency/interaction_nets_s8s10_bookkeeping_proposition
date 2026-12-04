import S8S10.OpenPlacementTables
import S8S10.SourceTableWitnessBound

namespace S8S10.PortOrigin.OpenPlacementCoverage

open Source (openSource)
open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)
open OpenPlacementTables (Read check tables audited)
open OpenPlacementResult (closed finish)
open ProducerBindingTransport (key)
open TraceSourceJoin (contacts)
open SourceTableSemantics (Compatible Fires)

private theorem named (ok : check c = true) :
    (key c.state c.positive c.negative).isSome = true := by
  cases hit : key c.state c.positive c.negative <;> simp_all [check]

private theorem choices (ok : check c = true) (hit : key c.state c.positive c.negative = some pair) :
    (∀ rows ∈ tables c.state.initialNet pair, ∀ d, BindingChoice.select rows = some d → d = c.answer) ∧
    ((∃ rows ∈ tables c.state.initialNet pair, BindingChoice.select rows = some c.answer) ∨
      ReplicaEagerMachine.search.lookup 2 c.state c.positive c.negative = some c.answer) := by
  simp only [check,hit,Option.any_some,Bool.and_eq_true,List.all_eq_true,
    Bool.or_eq_true,List.contains_iff_mem,List.mem_map,beq_iff_eq] at ok
  refine ⟨?_,ok.2⟩
  intro rows member d picked
  have allowed := ok.1 (some d) ⟨rows,member,picked⟩
  simpa using allowed

theorem compatible : Compatible Read where
  named _ _ h _ := by
    obtain ⟨_,_,pair,hit,_⟩ := h
    simp [hit]
  transport _ pre post _ active pos neg h := by
    obtain ⟨src,_,pair,here,member⟩ := h
    obtain ⟨px,nx⟩ := ProducerBindingTransport.key_iff.mp here
    have same := (RefState.initialNet_steps post).trans (RefState.initialNet_steps pre).symm
    exact ⟨src,active,pair,ProducerBindingTransport.key_iff.mpr
      ⟨pos.symm.trans px,neg.symm.trans nx⟩,same.symm ▸ member⟩
  agrees := by
    intro A t k r p n xs rows d ct pre h picked
    obtain ⟨rfl,live,pair,here,windows⟩ := h
    obtain ⟨other,member,decision⟩ := OpenPlacementTables.representative windows picked
    obtain ⟨z,found,_⟩ := OpenPlacementResult.certificate A
    have full := LocalTerminalDriver.frames found
    obtain ⟨c,mem,_,donor,there⟩ := ProducerScheduleCoverage.matches_live ct full
      (ReferenceDriver.sound found).2 (fun _ mem => named (audited found mem)) pre live
    cases Option.some.inj (there.symm.trans here)
    obtain ⟨_,old⟩ := TraceSourceJoin.reached (.nil (s := refInit A openSource)) full c mem
    obtain ⟨active,bit⟩ := TraceContactCommit.realized full c mem
    have equal := (OnePrincipalCorrespondence.waiting (side := .pos) ct pre old live active
      (ProducerBindingTransport.key_iff.mp here).1 (ProducerBindingTransport.key_iff.mp donor).1).2
    have same := (RefState.initialNet_steps pre).trans (RefState.initialNet_steps old).symm
    exact equal.trans (bit.trans ((choices (audited found mem) donor).1 other (same ▸ member) d decision).symm)

abbrev reader := SourceTableSemantics.union ReplicaEagerMachine.Read Read

theorem reader_compatible : Compatible reader := ReplicaEagerMachine.compatible.union compatible

/-- A fixed terminating schedule provides a representative for each producer
    pair. Each contact supplies an actual source table with at most two steps. -/
private theorem donor_window (found : finish A = some z) (mem : c ∈ contacts [] z.past.reverse) :
    ∃ xs rows, xs.length ≤ 2 ∧ reader openSource c.state c.positive c.negative xs rows ∧
      BindingChoice.select rows = some c.answer := by
  have full := LocalTerminalDriver.frames found
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (.nil (s := refInit A openSource)) full c mem
  have ok := audited found mem
  obtain ⟨pair,hit⟩ := Option.isSome_iff_exists.mp (named ok)
  rcases (choices ok hit).2 with ⟨rows,member,picked⟩ | lookup
  · exact ⟨OpenLocalHistory.innerFirst,rows,Nat.le_refl 2,.inr ⟨rfl,(TraceContactCommit.realized full c mem).1,
      pair,hit,.inl ⟨rfl,member⟩⟩,picked⟩
  · obtain ⟨xs,rows,len,h,pick⟩ := (ReplicaEagerMachine.search.exact_iff closed pre).mp lookup
    exact ⟨xs,rows,len,.inl h,pick⟩

/-- Arbitrary schedules inherit the entire lexical table, including the
    variable and binder marks, from a matching pair of producing sockets. -/
theorem every_site (pre : Steps (RefStep compareRequests) k (refInit A openSource) r)
    (live : HistoryOracle.LiveFan r p n) :
    ∃ xs rows, xs.length ≤ 2 ∧ reader openSource r p n xs rows ∧
      BindingChoice.select rows = some (compareRequests r p n) := by
  obtain ⟨z,found,_⟩ := OpenPlacementResult.certificate A
  exact SourceTableWitnessBound.of_halt reader_compatible closed (LocalTerminalDriver.frames found)
    ((ReferenceCertificate.stopped_iff ..).mpr (ReferenceDriver.sound found).2) (fun _ mem => donor_window found mem) pre live

theorem local_exact (A : Placement) : SourceDecisionView.Exact reader (fun B t => B = A ∧ t = openSource)
    (LocalFanPatch.view LastSplitDecision.policy) (LocalFanPatch.decision LastSplitDecision.policy) := by
  obtain ⟨z,found,_,_,accept,_⟩ := OpenPlacementResult.certificate A
  have full := LocalTerminalDriver.frames found
  apply LocalFanPatch.exact_of_halt LastSplitDecision.policy reader_compatible closed
    (SourceTableSemantics.realize full ?_) ((ReferenceCertificate.stopped_iff ..).mpr (ReferenceDriver.sound found).2) accept
  intro c mem
  obtain ⟨xs,rows,_,h,pick⟩ := donor_window found mem
  exact ⟨xs,rows,h,pick⟩

open LastSplitDecision (policy)

/-- Before the scheduler chooses a pair, its source window identifies the
    unique patch that preserves the marked binding at the four auxiliaries. -/
theorem waiting (past : Trace (Fires reader openSource) fs (refInit A openSource) r)
    (live : HistoryOracle.LiveFan r p n) :
    ∃ xs rows, xs.length ≤ 2 ∧ reader openSource r p n xs rows ∧
      ∀ d, PreservesBinding (BindingChoice.binding rows) d ↔ LocalFanPatch.oracle policy r p n = d := by
  have pre := ((SourceTableSemantics.explained_iff reader_compatible closed (.nil (s := refInit A openSource))).mp past).1.steps
  obtain ⟨xs,rows,len,h,pick⟩ := every_site pre live
  let site : SourceDecisionView.Site reader (fun B t => B = A ∧ t = openSource) :=
    ⟨A,openSource,⟨rfl,rfl⟩,fs,r,p,n,past,live⟩
  have bit : LocalFanPatch.oracle policy r p n = compareRequests r p n :=
    (local_exact A site _).mp ⟨xs,rows,h,pick⟩
  exact ⟨xs,rows,len,h,fun d => by rw [bit,((BindingChoice.select_eq_some_iff ..).mp pick).2 d]; exact eq_comm⟩

/-- Lift any local execution, including an unfinished prefix. Conversely,
    every strict source-table trace realizes the same charges and endpoint. -/
theorem physical_prefix (A : Placement) (cs : List Charge) (h : Graph (LocalFanPatch.Node LastSplitDecision.Request)) :
    Trace (Fire (LocalFanPatch.machine policy)) cs
      (graphOf ((LocalFanPatch.implementation policy).initial A openSource)) h ↔
    ∃ fs r, Trace (Fires reader openSource) fs (refInit A openSource) r ∧
      cs = fs.map GroupedReferenceProjection.charge ∧ graphOf (LocalFanPatch.decode policy r) = h := by
  have native := SourceDecisionView.exact_iff_traces.mp (local_exact A) (A := A) (t := openSource) ⟨rfl,rfl⟩
  rw [← LocalFanPatch.init_eq policy closed]
  constructor
  · intro actual
    obtain ⟨fs,r,path,fees,rep⟩ := LocalFanPatch.physical_trace policy (r := refInit A openSource)
      (compileRoot_wellFormed A openSource closed) actual
    exact ⟨fs,r,(native fs r).mp path,fees,rep⟩
  · rintro ⟨fs,r,strict,rfl,rfl⟩
    exact LocalFanPatch.native_trace policy ((native fs r).mpr strict)

end S8S10.PortOrigin.OpenPlacementCoverage
