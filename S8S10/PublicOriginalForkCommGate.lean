import S8S10.NativeFanPublicTrace
import S8S10.GeneralPortReference
import S8S10.CompleteKeyReferenceCore

namespace S8S10.PortOrigin.PublicOriginalForkCommGate
open SourceTableSemantics (Fires)
open SocketCausality (extract atNode)
open ResidualRequests (history advance Descriptor)
variable {id : Nat}

abbrev reader := CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning)

/-- An original source producer could only have survived each logged frame.
Consequently its actual residual request is still the initial request.
This uses the old extractor, not equality of folded readback keys. -/
theorem input_history (saved : extract g fs id tag = some (.input obj)) :
    history base fs id = (base id).map Descriptor.initial := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨away,prior⟩ := SocketCausality.old_input old saved
      simpa only [history,advance,if_pos old,if_neg (not_or_intro away.1 away.2)] using ih prior
    · obtain ⟨_,_,_,_,_,_,_,impossible⟩ := SocketCausality.born old saved
      cases impossible

/-- Reachability supplies existence of the actual request. The retained
source producer then fixes its front flag without evaluating a fixture. -/
theorem input_nonfront (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (live : (id,Tag.dupNeg) ∈ r.net.nodes)
    (saved : atNode r id .dupNeg = some (.input obj)) :
    (ResidualRequests.requestAt r id).map (·.front) = some false := by
  obtain ⟨_,_,d,_,_,request,_⟩ := NativeRetainedFanNames.resident closed pre live (.inr rfl)
  have unchanged := input_history (base := fun i =>
    (SourcePlacementRecovery.fork? r i).bind SourceForkRequests.fromOrigin) saved
  change ResidualRequests.requestAt r id = _ at unchanged
  rw [unchanged] at request ⊢
  cases hit : (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin with
  | none => simp [hit] at request
  | some q => simp [hit,Descriptor.initial]

/-- A raw crossing, even in an incomplete report, contradicts every
confirmed ANN report at the same actual pair. Public permission resolves
all other reports; no global consistency or coverage premise is added. -/
theorem comm_of_raw_cross (edge : Fires reader t r f u)
    (positive : f.action.positive = .dupPos) (negative : f.action.negative = .dupNeg)
    (named : ProducerBindingTransport.key r f.positiveId f.negativeId = some k)
    (cross : PositiveReportSupport.OffDiagonal GeneralPortReference.raw t r.initialNet k) :
    f.action = CommInstalledPorts.comm := by
  obtain ⟨bit,native⟩ := edge.1
  have shape : f.action = actionOf .dupPos .dupNeg bit := by
    cases native with
    | @fire p n a b rhs active rule =>
      change a = .dupPos at positive
      change b = .dupNeg at negative
      subst a; subst b; rfl
  cases bit with
  | false => exact shape
  | true =>
    obtain ⟨ps,rows,⟨full,found,old,oldfound,reported⟩,selected⟩ :=
      edge.2 true (by rw [shape]; rfl)
    have same : k = old := Option.some.inj
      (named.symm.trans ((CompleteMeetingKeys.old_key_eq found).trans oldfound))
    subst old
    exact ((PositiveReportSupport.ann_iff.mp ⟨ps,rows,reported,selected⟩).2 cross).elim

/-- A reusable original D0 class: a raw source crossing at an actual
public fan contact whose negative producer is an original lexical splitter.
The source report determines COMM, while the real producer history supplies
non-frontness. Neither Gate nor an interpreted-key comparison is assumed. -/
theorem gate (closed : t.Closed)
    (pre : Schedule.Trace (Fires reader t) fs (refInit A t) r)
    (edge : Fires reader t r f u)
    (positive : f.action.positive = .dupPos) (negative : f.action.negative = .dupNeg)
    (named : ProducerBindingTransport.key r f.positiveId f.negativeId = some k)
    (original : k.2 = .input (.fork owner divider))
    (cross : PositiveReportSupport.OffDiagonal GeneralPortReference.raw t r.initialNet k) :
    NativeFanPublicTrace.Gate r f := by
  obtain ⟨o,prior,fire⟩ := NativeFanPublicTrace.replay_edge pre edge
  have live : (f.negativeId,Tag.dupNeg) ∈ r.net.nodes := by
    have h : (f.negativeId,f.action.negative) ∈ r.net.nodes := by cases fire; exact ‹ActiveAt _ _ _ _ _ _›.2.2.1
    simpa only [negative] using h
  have saved := (ProducerBindingTransport.key_iff.mp named).2
  rw [original] at saved
  exact NativeFanPublicTrace.gate_comm_nonfront (comm_of_raw_cross edge positive negative named cross)
    (input_nonfront closed prior.steps live saved)

/-- Finite rooted keyed read equivalence for the entire class, including
reads that inspect the retiring fans, for every initial fan context. -/
theorem root_equiv (closed : t.Closed)
    (pre : Schedule.Trace (Fires reader t) fs (refInit A t) r)
    (edge : Fires reader t r f u)
    (positive : f.action.positive = .dupPos) (negative : f.action.negative = .dupNeg)
    (named : ProducerBindingTransport.key r f.positiveId f.negativeId = some k)
    (original : k.2 = .input (.fork owner divider))
    (cross : PositiveReportSupport.OffDiagonal GeneralPortReference.raw t r.initialNet k)
    (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    NativeCommReachableRoot.Reads r ctx term ↔ NativeCommReachableRoot.Reads u ctx term :=
  NativeFanPublicTrace.root_equiv_step closed pre
    ⟨edge,gate closed pre edge positive negative named original cross⟩ ctx
/-- Original source-birth reports are included in the unchanged raw union.
This is the literal inclusion used by the existing public birth witness. -/
theorem birth_raw (birth : BinderSocketBirth.computed t g k xs rows) :
    GeneralPortReference.raw t g k xs rows := by
  have early : BinderReturnReference.reports t g k xs rows :=
    .inl (.inl (.inl (.inr birth)))
  exact .inl (.inl (.inl (.inl (.inl (.inl early)))))

/-- A source birth table selecting COMM is already full support; arbitrary
other legal reports, including partial ones, cannot conflict after original
confirmation. This conclusion is permission, not just exclusion of ANN. -/
theorem birth_choices (birth : BinderSocketBirth.computed t g k xs rows)
    (select : BindingChoice.select rows = some false) :
    SourceReportSchedules.Selects GeneralPortReference.meaning t g k d ↔ d = false := by
  have yes : SourceReportSchedules.Selects GeneralPortReference.meaning t g k false :=
    PositiveReportSupport.comm_iff.mpr ⟨xs,rows,birth_raw birth,select⟩
  exact ⟨fun other => PositiveReportSupport.consistent GeneralPortReference.raw other yes,
    fun eq => eq ▸ yes⟩

/-- Specialize the generic class directly to an original birth witness.
All source terms, placements, source scripts, use groups, positive producers,
public prefixes and fan contexts remain parameters. No literal ID is used. -/
theorem birth_root_equiv (closed : t.Closed)
    (pre : Schedule.Trace (Fires reader t) fs (refInit A t) r)
    (edge : Fires reader t r f u)
    (positive : f.action.positive = .dupPos) (negative : f.action.negative = .dupNeg)
    (named : ProducerBindingTransport.key r f.positiveId f.negativeId = some k)
    (original : k.2 = .input (.fork owner divider))
    (birth : BinderSocketBirth.computed t r.initialNet k xs rows)
    (select : BindingChoice.select rows = some false)
    (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    NativeCommReachableRoot.Reads r ctx term ↔ NativeCommReachableRoot.Reads u ctx term :=
  root_equiv closed pre edge positive negative named original
    (PositiveReportSupport.comm_off ⟨xs,rows,birth_raw birth,select⟩) ctx

end S8S10.PortOrigin.PublicOriginalForkCommGate
