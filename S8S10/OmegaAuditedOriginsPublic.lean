import S8S10.OmegaAuditedOrigins
import S8S10.BilateralPortExample

namespace S8S10.PortOrigin.OmegaAuditedOrigins

open ReferenceExamples (omega)
open OmegaLampingProducerPorts (state)
open OmegaDynamicSource (call)
open ProducerBindingTransport (Key)
open PositiveReportSupport (OffDiagonal)
open BindingChoice (binding select)
open SourceReportSchedules (Selects)
open SourceTableSemantics (Justifies Fires)
open Schedule (Steps Trace)

set_option maxRecDepth 100000
private theorem ct : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

private def copyRows (k : Key) (z : Nat) :=
  LampingSourceTableReader.markings (state (z+1)) (DynamicCopySockets.cells g k (state z) (state (z+1)) [])

private def copyTest (k : Key) (z : Nat) :=
  let owner := (call z).fn.ports.owner
  let occupied := fun i j => (copyRows k z i j).any (fun (xs : List _) => !xs.isEmpty)
  ((DynamicCopySockets.request g k.1).map DynamicBinderPorts.Fork.owner == some owner) &&
    (LampingProducerPorts.movingBinder g k.1 == some owner) && !occupied true false && !occupied false true

private theorem copy_no_cross (ok : copyTest k z = true) :
    ¬ OffDiagonal CopiedProducerReports.reports omega g k := by
  simp only [copyTest,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨request,mover⟩,tr⟩,fl⟩ := ok
  obtain ⟨q,req,owner⟩ := Option.map_eq_some_iff.mp request
  rintro ⟨_,_,⟨pre,s,cut,u,ran,ev,_,_,_,rfl⟩,i,j,diff,occupied⟩
  have same : DynamicCopySockets.event g s k.1 = LampingProducerPorts.event g s k.1 := by
    simp [DynamicCopySockets.event,LampingProducerPorts.event,req,owner,mover]
  obtain ⟨rfl,rfl,rfl⟩ := (OmegaLampingProducerPorts.event_iff mover ran).mp (same ▸ ev)
  cases Option.some.inj (ran.symm.trans (OmegaDynamicSource.source_history z))
  change binding (copyRows k z) i j at occupied
  unfold binding at occupied
  cases i <;> cases j
  · exact diff rfl
  · simp only [occupied,Bool.not_true,Bool.false_eq_true] at fl
  · simp only [occupied,Bool.not_true,Bool.false_eq_true] at tr
  · exact diff rfl

private def lateTest (k : Key) (z : Nat) :=
  (MultiOwnerBodyReturn.fromKey omega g k).isNone && (GroupedLambdaSockets.fromKey g k).isNone &&
    (InputGraphSocketBindings.exposure omega g k).isNone && (LampingBinderCut.window g k).isNone &&
    (GroupedResidualPins.decode g k).isNone && (EagerBodyPins.decode g k).isNone &&
    !BinderSocketSeparation.useBirth omega g k &&
    ((BinderPortExposure.predict omega g k).bind select == some true) && copyTest k z

/-- Even a partial report on an arbitrary legal source script cannot add
    an off-diagonal binding at these later frozen operands. -/
private theorem late_safe (ok : lateTest k z = true) : ¬ OffDiagonal SparseReferenceSchedules.raw omega g k := by
  simp only [lateTest,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ret,group⟩,tree⟩,win⟩,res⟩,eg⟩,birth⟩,pick⟩,copy⟩ := ok
  obtain ⟨image,pred,selected⟩ := Option.bind_eq_some_iff.mp pick
  rintro ⟨ps,w,((((early|copied)|local_)|later)|body)|sp,i,j,diff,occupied⟩
  · change BinderReturnReference.reports omega g k ps w at early
    rw [BinderReturnReference.no_return ct (by simp [MultiOwnerBodyReturn.decode,ret])
      (by simp [IdentityCallerWindow.decode,IdentityCallerWindow.ticket,ret])] at early
    rcases early with ((direct|born)|graph)|grouped
    · have rd : BinderSocketSeparation.reports omega g k ps w := by
        simpa only [BinderSocketSeparation.reports,birth,Bool.false_eq_true,if_false] using direct
      obtain ⟨_,rfl⟩ := (BinderPortExposure.exact ct pred).mp rd
      have h := ((((BindingChoice.select_eq_some_iff _ true).mp selected).2 true).mpr rfl i j).mpr occupied
      exact diff (by simpa [Patch.supports_ann] using h)
    · have required := BinderSocketSeparation.use_of_birth ((BinderSocketBirth.computed_iff ct).mp born)
      simp [birth] at required
    · obtain ⟨_,found,_⟩ := (InputGraphSocketBindings.reports_iff ct).mp graph
      simp [tree] at found
    · obtain ⟨_,_,_,found,_⟩ := (GroupedSocketLamping.reports_iff ct).mp grouped
      simp [group] at found
  · exact copy_no_cross copy ⟨_,_,copied,_,_,diff,occupied⟩
  · obtain ⟨_,_,_,_,found,_⟩ := local_; simp [win] at found
  · obtain ⟨_,_,found,_⟩ := later; simp [res] at found
  · obtain ⟨_,_,_,_,_,found,_⟩ := body; simp [eg] at found
  · exact SparseBindingEvidence.no_decode group sp

def level : Shape → Nat | .crossing n | .operand n _ => n
private def scripts (s : Shape) := [(List.replicate (level s) ([] : Source.Addr),([] : Source.Addr))]

private def test (s : Shape) := s.choice.any fun d =>
  let k := s.producers
  BinderSubtreeReference.known omega g k && BinderAndSubtreeReports.audit omega g k (scripts s) d &&
    (PortHistoryDecoder.decode g k).isNone &&
    (if d then GateBaseCuts.diagonal omega g k || lateTest k (level s)
     else true)

set_option maxHeartbeats 0 in
private theorem checked_nine : nine.all test = true := by decide +kernel

theorem public_selects (member : s ∈ nine) (b : Bool) :
    Selects GeneralPortReference.meaning omega g s.producers b ↔ s.choice = some b := by
  obtain ⟨d,found,ok⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp checked_nine s member)
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨known,audit⟩,extra⟩,safe⟩ := ok
  obtain ⟨ps,w,base,bit⟩ := (BinderSubtreeReference.known_iff ct known).mpr
    ((BinderAndSubtreeReports.audited ct audit).mpr rfl)
  have usable : Selects SparseReferenceSchedules.raw omega g s.producers d :=
    ⟨ps,w,.inl (.inl (.inl (.inl (.inl (.inl base))))),bit⟩
  have picked : Selects GeneralPortReference.meaning omega g s.producers d := by
    rw [GeneralPortReference.silent extra]
    cases d with
    | false => exact PositiveReportSupport.comm_iff.mpr usable
    | true =>
      rcases Bool.or_eq_true_iff.mp safe with gate | other
      · exact GateBaseCuts.ann ct gate
      · exact PositiveReportSupport.ann_iff.mpr ⟨usable,late_safe other⟩
  exact ⟨fun h => (PositiveReportSupport.consistent GeneralPortReference.raw h picked) ▸ found,
    fun choice => (Option.some.inj (found.symm.trans choice)) ▸ picked⟩

abbrev publicReader := CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning)

/-- The public confirmed relation agrees with the four-cell source result
    at all nine audited names, on every native schedule reaching that name. -/
theorem public_at (member : s ∈ nine) (pre : Steps (RefStep o) j seed r)
    (id : CompleteMeetingKeys.key omega r p n = some nm) (shape : Names nm s) :
    Justifies publicReader omega r p n b ↔ s.choice = some b := by
  rw [CompleteKeyDecisions.at_key id,RefState.initialNet_of_steps pre]
  change CompleteMeetingKeys.oldKey (SourcePlacementRecovery.fromGraph g) omega g nm = some s.producers at shape
  change CompleteKeyDecisions.Selects _ omega g nm b ↔ _
  simpa only [CompleteKeyDecisions.Selects,Selects,CompleteKeyReference.lift,shape,Option.some.injEq,exists_eq_left'] using
    public_selects member b

/-- Splice complete-key node identification, finite marked source evidence,
    and the public relation's choice on this input. The Lamping graph at
    the source checkpoint independently verifies dynamic ownership. -/
theorem public_and_lamping (member : s ∈ nine) (pre : Steps (RefStep o) j seed r)
    (live : HistoryOracle.LiveFan r p n) (id : CompleteMeetingKeys.key omega r p n = some nm)
    (name : Names nm s) :
    (∀ xs w, combined omega r p n xs w ↔ xs = s.script ∧ w = s.rows) ∧
    (∀ b, Justifies publicReader omega r p n b ↔ Justifies combined omega r p n b) ∧
    (∃ net, LampingProducerPorts.Replay (OmegaLampingProducerPorts.history (level s + 1)) net) ∧
    ∀ net, LampingProducerPorts.Replay (OmegaLampingProducerPorts.history (level s + 1)) net → ∀ i j candidate,
      LampingMarkedPortSpec.Binds (state (level s + 1)) (LampingProjection.AccessBinds net.net (.inl ()))
        (OmegaGenerationReport.wire (level s) i j).1 (OmegaGenerationReport.wire (level s) candidate j).2 ↔ candidate = i :=
  ⟨fun _ _ => exact_report pre live id name,fun _ => (public_at member pre id name).trans (exact_choice pre live id name).symm,
    OmegaGenerationReport.replay_owner (level s)⟩

/-- Every listed shape has an actually encountered name and exactly one
    public answer on every native prefix exposing it. The answer is
    obtained by selecting from the marked table. -/
theorem nine_public (member : s ∈ nine) :
    ∃ nm d, (∃ c ∈ contacts, recognize c = some s ∧ CompleteMeetingKeys.key omega c.state c.positive c.negative = some nm) ∧
      s.choice = some d ∧ ∀ {o len r p n}, Steps (RefStep o) len seed r → HistoryOracle.LiveFan r p n →
        CompleteMeetingKeys.key omega r p n = some nm →
        (∀ xs w, combined omega r p n xs w ↔ xs = s.script ∧ w = s.rows) ∧
        ∀ b, Justifies publicReader omega r p n b ↔ b = d := by
  obtain ⟨nm,⟨c,hc,id,read⟩,_⟩ := all_schedules member
  obtain ⟨other,id',shape⟩ := recognized hc read
  cases Option.some.inj (id.symm.trans id')
  obtain ⟨d,choose,_⟩ := determined s
  refine ⟨_,d,⟨_,hc,read,id⟩,choose,fun pre live other => ⟨fun _ _ => exact_report pre live other shape,?_⟩⟩
  intro b
  rw [public_at member pre other shape,choose,Option.some.injEq]
  exact eq_comm

/-- The observed choice is compared only after the shape and its four cells
    have been recovered. No past fan on this trace is accepted by default. -/
private def agrees (c : SourceHistoryJoin.Contact) := (recognize c).any (fun s => s.choice == some c.answer)

set_option maxHeartbeats 0 in
private theorem choices_match : contacts.all agrees = true := by decide +kernel

theorem source_trace : Trace (Fires publicReader omega) frames seed stop := by
  apply SourceTableSemantics.realize (OmegaPrefixReplay.conservative_trace 24)
  intro c mem
  obtain ⟨s,seen,agree⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp choices_match c mem)
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp seen
  have member : s ∈ nine := List.mem_of_find?_eq_some found
  obtain ⟨_,id,named⟩ := recognized mem seen
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil (OmegaPrefixReplay.conservative_trace 24) c mem
  exact (public_at member pre id named).mpr (beq_iff_eq.mp agree)

abbrev publicReports := CompleteKeyReference.lift GeneralPortReference.meaning

theorem checked_prefix : CompleteKeyTraceCoverage.Checked publicReports allLAPP omega frames :=
  SourceTraceDecisions.checks_of_consistent
    (SourceTraceDecisions.lift_consistent (PositiveReportSupport.consistent GeneralPortReference.raw)) source_trace

/-- These audited events occur on the canonical cofinal audit chain at
    horizon 24, without asserting that every event in that horizon passes. -/
theorem in_audit_chain :
    NativeAuditChain.Covers (CompleteKeyHorizons.ledger allLAPP omega) frames
      (CompleteKeyHorizons.stagesFor publicReports allLAPP ct 24).frames := by
  apply CompleteKeyHorizons.horizons publicReports allLAPP ct 24
    (SourceTraceDecisions.replay ct (OmegaPrefixReplay.conservative_trace 24) checked_prefix)
  decide +kernel

end S8S10.PortOrigin.OmegaAuditedOrigins
