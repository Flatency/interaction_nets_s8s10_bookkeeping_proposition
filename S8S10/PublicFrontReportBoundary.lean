import S8S10.PublicCopiedSplitterGate

namespace S8S10.PortOrigin.PublicFrontReportBoundary
open FrozenSocketOrigins (Origin locate)
open NativeBinderSocketRead (Arms)
open SourceTableSemantics (Fires)
open PublicOriginalForkCommGate (reader)

/-- Exactly the original raw union's branches other than the two native
binder/birth readers. This is a disjunction of original predicates, not a
replacement report or altered confirmation rule. -/
def OtherReports : SourceReportSchedules.Reports := fun t g k xs w =>
  InputGraphSocketBindings.computed t g k xs w ∨
  BinderSubtreeReference.graphRows t g k xs w ∨
  BinderReturnReference.returns t g k xs w ∨
  CopiedProducerReports.reports t g k xs w ∨
  LocalCutHistory.reports t g k xs w ∨
  GroupedResidualReports.reports t g k xs w ∨
  BodyReportExtension.fresh t g k xs w ∨
  SparseBindingEvidence.allRows t g k xs w ∨
  GeneralPortReference.extra t g k xs w

theorem raw_partition : GeneralPortReference.raw t g k xs w ↔
    NativeBinderSocketRead.computed t g k xs w ∨
    BinderSocketBirth.computed t g k xs w ∨ OtherReports t g k xs w := by
  simp only [GeneralPortReference.raw,SparseReferenceSchedules.raw,BodyReportExtension.raw,
    GroupedResidualReports.raw,LocalCutHistory.combined,ResidualCutReference.base,
    CopiedReturnReference.reports,CopiedReturnReference.extend,CopiedReturnReference.base,
    BinderReturnReference.reports,BinderSubtreeReference.reports,BinderSubtreeReference.base,
    BinderSocketBirth.combined,DescendantWindowSpec.add,OtherReports,or_assoc]

/-- Exclude every original birth report at an actual front=true resident,
including partial or nonselecting reports and arbitrary source scripts. -/
theorem birth_decode_none (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (live : (neg,Tag.dupNeg) ∈ r.net.nodes)
    (saved : SocketCausality.atNode r neg .dupNeg = some k.2)
    (front : (ResidualRequests.requestAt r neg).map (·.front) = some true) :
    BinderSocketBirth.decode t r.initialNet k = none := by
  cases dec : BinderSocketBirth.decode t r.initialNet k with
  | none => rfl
  | some pins =>
    obtain ⟨q,located⟩ := PublicCopiedSplitterGate.birth_negative dec
    exact (PublicCopiedSplitterGate.front_not_splitter closed pre live saved front located).elim

theorem no_birth (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (live : (neg,Tag.dupNeg) ∈ r.net.nodes)
    (saved : SocketCausality.atNode r neg .dupNeg = some k.2)
    (front : (ResidualRequests.requestAt r neg).map (·.front) = some true) :
    ¬ BinderSocketBirth.computed t r.initialNet k xs w := by
  rintro ⟨_,_,_,_,_,dec,_⟩
  rw [birth_decode_none closed pre live saved front] at dec
  cases dec

private theorem negative_cases (hit : NativeBinderSocketRead.negative t origin = some vars) :
    (∃ q, origin = .object (.splitter q)) ∨
    ∃ h aux q, origin = .front (.node .lapp h) aux q ∧ aux < 2 := by
  cases origin with
  | object obj => cases obj with
    | node => cases hit
    | splitter q => exact .inl ⟨q,rfl⟩
  | front obj aux q => cases obj with
    | splitter => cases hit
    | node tag h =>
      cases tag <;> try cases hit
      by_cases small : aux < 2
      · exact .inr ⟨h,aux,q,rfl,small⟩
      · simp [NativeBinderSocketRead.negative,small,guard,failure,Option.bind] at hit

/-- Direct native reports on a real front request must use the original
LAPP-variable branch, with its original decoder guards left intact. -/
theorem native_front_geometry (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (live : (neg,Tag.dupNeg) ∈ r.net.nodes)
    (saved : SocketCausality.atNode r neg .dupNeg = some k.2)
    (front : (ResidualRequests.requestAt r neg).map (·.front) = some true)
    (decoded : NativeBinderSocketRead.decode t r.initialNet k = some a) :
    ∃ h aux q, locate r.initialNet k.2 = some (.front (.node .lapp h) aux q) ∧ aux < 2 ∧
      NativeBinderSocketRead.negative t (.front (.node .lapp h) aux q) = some a.variables := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨⟨binders,scope⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨origin,located,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vars,negative,eq⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj eq
  rcases negative_cases negative with ⟨q,rfl⟩ | ⟨hist,aux,q,rfl,small⟩
  · exact (PublicCopiedSplitterGate.front_not_splitter closed pre live saved front located).elim
  · exact ⟨hist,aux,q,located,small,negative⟩

/-- Occupied cells are actual owner observations, not merely presence of
candidate names. This also applies to incomplete tables. -/
theorem cell_binding {a : Arms} {owner : Development.Mark → Option Development.Mark} (yes : BindingChoice.binding (a.cells owner) i j) :
    ∃ b ∈ a.binders.get i, ∃ x ∈ a.variables.get j,
      a.accepts x = true ∧ owner x = some b := by
  simp only [BindingChoice.binding,NativeBinderSocketRead.Arms.cells,Option.any_some,
    Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,List.mem_flatMap,List.mem_filterMap] at yes
  obtain ⟨_,b,hb,x,hx,test⟩ := yes
  split at test
  next accepted =>
    obtain ⟨scope,owned⟩ := Bool.and_eq_true_iff.mp accepted
    exact ⟨b,hb,x,hx,scope,beq_iff_eq.mp owned⟩
  next => contradiction

/-- One-way soundness of an observed input-graph answer, using the
actual realized history. No missing-answer or decoder-totality premise. -/
private theorem answer_sound (ct : t.Closed) (valid : VariableHistorySearch.Valid t xs st)
    (answered : VariableHistorySeed.answer (InputGraphBindingLookup.input t ct) st x = some b) :
    VariablePortReference.owner st.term x = some b := by
  obtain ⟨h,head,rest⟩ := Option.bind_eq_some_iff.mp answered
  obtain ⟨a,base,eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨real,varEq⟩ := valid.sound x h (List.mem_of_head? head)
  obtain ⟨actual,bound,owned⟩ := real.sound ct
  have transport_all (v : SourceVariableHistory.History) :
      (Source.binderAt t v.variable.origin).map (VariableHistorySeed.transport v) = v.binding t := by
    induction v with
    | source => rfl
    | copy m h ih =>
      change (Source.binderAt t h.variable.origin).map _ = (h.binding t).map _
      rw [← ih,Option.map_map]; rfl
  have transport := transport_all h
  rw [varEq,← InputGraphBindingLookup.input_eq ct _,base,Option.map_some] at transport
  have same := (Option.some.inj (transport.trans bound)).symm.trans (Option.some.inj eq)
  rw [varEq,same] at owned
  exact owned

/-- Exact source evidence in the surviving native branch: original
lookup and availability, one valid source history, and real owner bindings
in all four cells. No pending runtime-stack property is included. -/
def NativeWitness (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key)
    (xs : List Source.Addr) (w : FanJointWitness.Cells) : Prop :=
  ∃ (ct : t.Closed) (a : Arms) (st : VariableHistorySearch.State),
    NativeBinderSocketRead.decode t g k = some a ∧
    (∃ h aux q, locate g k.2 = some (.front (.node .lapp h) aux q) ∧ aux < 2 ∧
      NativeBinderSocketRead.negative t (.front (.node .lapp h) aux q) = some a.variables) ∧
    VariableHistorySearch.Valid t xs st ∧
    NativeBinderSocketRead.available a st.term (VariableHistorySeed.answer (InputGraphBindingLookup.input t ct) st) = true ∧
    w = a.cells (VariableHistorySeed.answer (InputGraphBindingLookup.input t ct) st) ∧
    ∀ i j, ∃ b ∈ a.binders.get i, ∃ x ∈ a.variables.get j,
      a.accepts x = true ∧ VariablePortReference.owner st.term x = some b

theorem native_witness (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (live : (neg,Tag.dupNeg) ∈ r.net.nodes)
    (saved : SocketCausality.atNode r neg .dupNeg = some k.2)
    (front : (ResidualRequests.requestAt r neg).map (·.front) = some true)
    (report : NativeBinderSocketRead.computed t r.initialNet k xs w)
    (select : BindingChoice.select w = some false) : NativeWitness t r.initialNet k xs w := by
  obtain ⟨ct,a,st,decoded,valid,observed⟩ := report
  have geometry := native_front_geometry closed pre live saved front decoded
  unfold NativeBinderSocketRead.observe at observed
  split at observed <;> try contradiction
  rename_i available
  have table := (Option.some.inj observed).symm
  refine ⟨ct,a,st,decoded,geometry,valid,available,table,?_⟩
  intro i j
  have yes : BindingChoice.binding (a.cells (VariableHistorySeed.answer (InputGraphBindingLookup.input t ct) st)) i j := by
    rw [← table]
    exact ((((BindingChoice.select_eq_some_iff ..).mp select).2 false).mpr rfl i j).mp (Patch.supports_comm i j)
  obtain ⟨b,hb,x,hx,scope,answer⟩ := cell_binding yes
  exact ⟨b,hb,x,hx,scope,answer_sound ct valid answer⟩

/-- Exhaust the actual selected original report of a public front COMM.
Birth is excluded by reachability; every other original branch remains.
This does not assert that such a public edge exists. -/
theorem public_comm_report (closed : t.Closed)
    (pre : Schedule.Trace (Fires reader t) fs (refInit A t) r)
    (edge : Fires reader t r f u) (comm : f.action = CommInstalledPorts.comm)
    (front : (ResidualRequests.requestAt r f.negativeId).map (·.front) = some true) :
    ∃ k xs w, ProducerBindingTransport.key r f.positiveId f.negativeId = some k ∧
      GeneralPortReference.meaning t r.initialNet k xs w ∧ BindingChoice.select w = some false ∧
      (NativeWitness t r.initialNet k xs w ∨ OtherReports t r.initialNet k xs w) := by
  obtain ⟨o,prior,fire⟩ := NativeFanPublicTrace.replay_edge pre edge
  obtain ⟨xs,w,⟨full,found,k,old,reported⟩,selected⟩ := edge.2 false (by rw [comm]; rfl)
  have named := (CompleteMeetingKeys.old_key_eq found).trans old
  have live : (f.negativeId,Tag.dupNeg) ∈ r.net.nodes := by
    have h : (f.negativeId,f.action.negative) ∈ r.net.nodes := by cases fire; exact ‹ActiveAt _ _ _ _ _ _›.2.2.1
    simpa only [comm,CommInstalledPorts.comm,actionOf] using h
  have saved := (ProducerBindingTransport.key_iff.mp named).2
  refine ⟨k,xs,w,named,reported,selected,?_⟩
  rcases raw_partition.mp reported.1 with direct | birth | other
  · exact .inl (native_witness closed prior.steps live saved front direct selected)
  · exact (no_birth closed prior.steps live saved front birth).elim
  · exact .inr other

/-- At the common LAM-front negative shape neither native branch can
supply a front COMM report. A public permission, if present, must come
from one of the nine explicitly retained original report families. -/
theorem public_lam_front_report (closed : t.Closed)
    (pre : Schedule.Trace (Fires reader t) fs (refInit A t) r)
    (edge : Fires reader t r f u) (comm : f.action = CommInstalledPorts.comm)
    (front : (ResidualRequests.requestAt r f.negativeId).map (·.front) = some true)
    (named : ProducerBindingTransport.key r f.positiveId f.negativeId = some k)
    (lam : locate r.initialNet k.2 = some (.front (.node .lam h) aux q)) :
    ∃ xs w, GeneralPortReference.meaning t r.initialNet k xs w ∧
      BindingChoice.select w = some false ∧ OtherReports t r.initialNet k xs w := by
  obtain ⟨old,xs,w,found,confirmed,selected,branch⟩ := public_comm_report closed pre edge comm front
  have same := Option.some.inj (found.symm.trans named)
  subst old
  refine ⟨xs,w,confirmed,selected,?_⟩
  rcases branch with native | other
  · obtain ⟨_,_,_,_,⟨_,_,_,located,_⟩,_⟩ := native
    rw [lam] at located
    cases located
  · exact other

end S8S10.PortOrigin.PublicFrontReportBoundary
