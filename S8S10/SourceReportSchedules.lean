import S8S10.KeyedProducerJoin
import S8S10.SourceFiniteAgreement

namespace S8S10.PortOrigin.SourceReportSchedules

open ProducerBindingTransport (Key key)
open ProducerScheduleCoverage (Event events project)
open SourceTableSemantics (Fires Justifies)
open Schedule (Steps Trace)
open ProducerPolicySchedules (oracle)

/-- A relation on source histories and four-port tables, indexed by the input
    wiring and the producers of the two principals before they interact. -/
abbrev Reports := Term → Net Tag → Key → List Source.Addr → FanJointWitness.Cells → Prop

def reader (D : Reports) : SourceTableSemantics.Reader := fun t r p n ps rows =>
  ∃ k, key r p n = some k ∧ D t r.initialNet k ps rows

def Selects (D : Reports) (t : Term) (g : Net Tag) (k : Key) (b : Bool) :=
  ∃ ps rows, D t g k ps rows ∧ BindingChoice.select rows = some b

/-- Separate from coverage. A key can have no report, or reports which
    select no bit. Different histories can give the same decision. -/
def Consistent (D : Reports) := ∀ {t g k b d}, Selects D t g k b → Selects D t g k d → b = d

/-- Mathematical totalization for testing coverage. A missing answer receives
    a default, and still cannot justify a source step. -/
noncomputable def choose (D : Reports) (t : Term) (g : Net Tag) : ProducerPolicySchedules.Policy := by
  classical
  exact fun p n => match p,n with
    | some a,some b => decide (Selects D t g (a,b) true)
    | _,_ => false

private theorem agrees (ok : Consistent D) (base : r.initialNet = g)
    (hit : Justifies (reader D) t r p n b) : oracle (choose D t g) r p n = b := by
  classical
  obtain ⟨ps,rows,⟨k,named,read⟩,pick⟩ := hit
  obtain ⟨lp,ln⟩ := ProducerBindingTransport.key_iff.mp named
  have yes : Selects D t g k b := ⟨ps,rows,base ▸ read,pick⟩
  simp only [oracle,lp,ln,choose]
  cases b with
  | true => exact decide_eq_true yes
  | false => exact decide_eq_false (fun alt => Bool.noConfusion (ok alt yes))

private theorem replay (ok : Consistent D) (base : r.initialNet = g)
    (tr : Trace (Fires (reader D) t) fs r u) : Trace (RefFire (oracle (choose D t g))) fs r u := by
  induction tr with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨_,step⟩ := head.1
    exact .cons (SourcePrefixReplay.switch_step step (fun b bit => agrees ok base (head.2 b bit)))
      (ih (step.initialNet_eq.trans base))

def Supported (D : Reports) (t : Term) (g : Net Tag) (e : Event) : Prop :=
  ∀ b, (e.charge.commit.bind Action.pairing) = some b →
    ∃ k, project e = some (some k) ∧ Selects D t g k b

private theorem one (base : r.initialNet = g) (edge : RefFire o r f u) :
    (∀ b, f.action.pairing = some b → Justifies (reader D) t r f.positiveId f.negativeId b) ↔
    Supported D t g ((events r.past [f]).head (by simp [events])) := by
  cases edge with
  | @fire i j a b rhs live rule =>
    by_cases both : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := both
      change (∀ d, some (o r i j) = some d → Justifies (reader D) t r i j d) ↔
        ∀ d, some (o r i j) = some d → ∃ k, some (key r i j) = some (some k) ∧ Selects D t g k d
      constructor
      · intro all d hit
        obtain ⟨ps,rows,⟨k,atK,report⟩,pick⟩ := all d hit
        exact ⟨k,congrArg some atK,ps,rows,base ▸ report,pick⟩
      · intro all d hit
        obtain ⟨k,id_,ps,rows,report,pick⟩ := all d hit
        exact ⟨ps,rows,⟨k,Option.some.inj id_,base.symm ▸ report⟩,pick⟩
    · simp [Supported,events,GroupedReferenceProjection.charge,frameOf,actionOf,both]

private theorem supported (base : r.initialNet = g) (tr : Trace (Fires (reader D) t) fs r u) :
    ∀ e ∈ events r.past fs, Supported D t g e := by
  induction tr with
  | nil => simp [events]
  | cons head _ ih =>
    obtain ⟨_,edge⟩ := head.1
    have past := FixedReference.past_of_trace (Trace.cons edge .nil)
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at past
    simp only [events,← past,List.forall_mem_cons]
    exact ⟨(one base edge).mp head.2,ih (edge.initialNet_eq.trans base)⟩

private theorem realize (base : r.initialNet = g) (tr : Trace (RefFire o) fs r u)
    (all : ∀ e ∈ events r.past fs, Supported D t g e) : Trace (Fires (reader D) t) fs r u := by
  induction tr with
  | nil => exact .nil
  | @cons r f s fs u edge rest ih =>
    have past : s.past = f :: r.past := by cases edge; rfl
    specialize ih (edge.initialNet_eq.trans base)
    have step := one (D := D) (t := t) base edge
    simp only [events,List.head_cons] at step
    simp only [events,← past,List.forall_mem_cons] at all
    exact .cons (SourceTableSemantics.of_justified edge (step.mpr all.1)) (ih all.2)

/-- Compare accepted finite schedules after any accepted common prefix.
    Residuals carry the full parent records and charges of an ordered sublist
    of opposing events. There is no total oracle or normalization premise. -/
theorem join_at (ok : Consistent D) (wf : s.net.WellFormed nativeSignature [.neg])
    (left : Trace (Fires (reader D) t) xs s r) (right : Trace (Fires (reader D) t) ys s u) :
    ∃ fs gs v w, Trace (Fires (reader D) t) fs r v ∧ Trace (Fires (reader D) t) gs u w ∧
      graphOf (ProducerHistoryMachine.decode v) = graphOf (ProducerHistoryMachine.decode w) ∧
      (events s.past (xs ++ fs)).Perm (events s.past (ys ++ gs)) ∧
      (events r.past fs).Sublist (events s.past ys) ∧ (events u.past gs).Sublist (events s.past xs) := by
  have base : s.initialNet = s.initialNet := rfl
  have l := replay ok base left
  have h := replay ok base right
  obtain ⟨fs,gs,v,w,a,b,eq,perm,sl,sr⟩ := KeyedProducerJoin.join wf l h
  exact ⟨fs,gs,v,w,realize ((RefState.initialNet_steps l.steps).trans base) a
      (fun e mem => supported base right e (sl.subset mem)),
    realize ((RefState.initialNet_steps h.steps).trans base) b
      (fun e mem => supported base left e (sr.subset mem)),eq,perm,sl,sr⟩

theorem join (ok : Consistent D) (ct : t.Closed)
    (pre : Steps (Schedule.Unlabelled (Fires (reader D) t)) n (refInit A t) s)
    (left : Trace (Fires (reader D) t) xs s r) (right : Trace (Fires (reader D) t) ys s u) :
    ∃ fs gs v w, Trace (Fires (reader D) t) fs r v ∧ Trace (Fires (reader D) t) gs u w ∧
      graphOf (ProducerHistoryMachine.decode v) = graphOf (ProducerHistoryMachine.decode w) ∧
      (events s.past (xs ++ fs)).Perm (events s.past (ys ++ gs)) ∧
      (events r.past fs).Sublist (events s.past ys) ∧ (events u.past gs).Sublist (events s.past xs) := by
  obtain ⟨_,tr,_⟩ := pre.labels
  exact join_at ok (reference_compiled_wellFormed ct (replay ok rfl tr).steps) left right

private theorem actions (past fs : List Frame) :
    (events past fs).filterMap (fun e => e.charge.commit) = fs.map Frame.action := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih => simp [events,GroupedReferenceProjection.charge,ih]

theorem law (ok : Consistent D) : SourceFiniteAgreement.Law (reader D) := by
  intro t ct A n s pre xs ys r u l h
  obtain ⟨fs,gs,v,w,left,right,_,perm,sl,sr⟩ := join ok ct pre l h
  exact ⟨fs,gs,v,w,left,right,by simpa only [actions] using perm.filterMap (fun e => e.charge.commit),
    by simpa only [actions] using sl.filterMap (fun e => e.charge.commit),
    by simpa only [actions] using sr.filterMap (fun e => e.charge.commit)⟩

/-- Forget the native event while retaining the complete relation on marked
    developments and four-port reports. Unnamed or ordinary events are omitted. -/
def queries (D : Reports) (t : Term) (g : Net Tag) (e : Event) :=
  (project e).join.map (D t g)

theorem binding_sublists (ok : Consistent D) (ct : t.Closed)
    (pre : Steps (Schedule.Unlabelled (Fires (reader D) t)) n (refInit A t) s)
    (left : Trace (Fires (reader D) t) xs s r) (right : Trace (Fires (reader D) t) ys s u) :
    let q := queries D t s.initialNet
    ∃ fs gs v w, Trace (Fires (reader D) t) fs r v ∧ Trace (Fires (reader D) t) gs u w ∧
      ((events s.past (xs ++ fs)).filterMap q).Perm ((events s.past (ys ++ gs)).filterMap q) ∧
      ((events r.past fs).filterMap q).Sublist ((events s.past ys).filterMap q) ∧
      ((events u.past gs).filterMap q).Sublist ((events s.past xs).filterMap q) := by
  obtain ⟨fs,gs,v,w,l,h,_,perm,sl,sr⟩ := join ok ct pre left right
  exact ⟨fs,gs,v,w,l,h,perm.filterMap _,sl.filterMap _,sr.filterMap _⟩

/-- An enabled, justified event is identifiable in the opposing prefix, or
    in a continuation of at most one justified step. The event is named
    before any comparison of reports. -/
theorem carry (ok : Consistent D) (wf : s.net.WellFormed nativeSignature [.neg])
    (edge : Fires (reader D) t s f r) (other : Trace (Fires (reader D) t) ys s u) :
    ∃ gs w, Trace (Fires (reader D) t) gs u w ∧ gs.length ≤ 1 ∧
      ∀ e ∈ events s.past [f], e ∈ events s.past ys ∨ e ∈ events u.past gs := by
  obtain ⟨fs,gs,v,w,_,right,_,perm,_,small⟩ := join_at ok wf (Trace.cons edge .nil) other
  have single := replay ok rfl (Trace.cons edge .nil)
  have prefix_ := replay ok rfl other
  rw [NativeProducerJoin.events_append single,NativeProducerJoin.events_append prefix_] at perm
  exact ⟨gs,w,right,by simpa only [NativeProducerJoin.events_length,List.length_singleton] using small.length_le,
    fun e mem => List.mem_append.mp (perm.mem_iff.mp (List.mem_append_left _ mem))⟩

theorem events_append (ok : Consistent D) (tr : Trace (Fires (reader D) t) fs r u) (ys : List Frame) :
    events r.past (fs ++ ys) = events r.past fs ++ events u.past ys :=
  NativeProducerJoin.events_append (replay ok rfl tr) ys

/-- Recover actual pre-interaction principals for a named event and transfer
    the whole report relation. A bit selected by any such report is the bit
    actually committed there. No equality of port tables is supplied. -/
theorem lookup_contact (ok : Consistent D) (tr : Trace (Fires (reader D) t) fs r u)
    (mem : e ∈ events r.past fs) (query : queries D t r.initialNet e = some Q) :
    ∃ c ∈ TraceSourceJoin.contacts r.past fs,
      HistoryOracle.LiveFan c.state c.positive c.negative ∧
      project e = some (key c.state c.positive c.negative) ∧
      reader D t c.state c.positive c.negative = Q ∧
      ∀ ps rows b, Q ps rows → BindingChoice.select rows = some b → c.answer = b := by
  have path := replay ok rfl tr
  obtain ⟨k,named,rfl⟩ := Option.map_eq_some_iff.mp query
  have found : project e = some (some k) := by
    cases h : project e with
    | none => simp [h] at named
    | some v => exact congrArg some (by simpa [h] using named)
  have ink : some k ∈ (events r.past fs).filterMap project := List.mem_filterMap.mpr ⟨e,mem,found⟩
  rw [ProducerScheduleCoverage.project_trace path] at ink
  obtain ⟨c,hit,id_⟩ := List.mem_map.mp ink
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil path c hit
  have base := RefState.initialNet_steps pre
  obtain ⟨live,answer⟩ := TraceContactCommit.realized path c hit
  change key c.state c.positive c.negative = some k at id_
  have eq : reader D t c.state c.positive c.negative = D t r.initialNet k := by
    funext ps rows
    simp only [reader,id_,Option.some.injEq,exists_eq_left',base]
  refine ⟨c,hit,live,found.trans (congrArg some id_.symm),eq,fun ps rows b rep sel => answer.symm.trans ?_⟩
  exact agrees ok base ⟨ps,rows,eq ▸ rep,sel⟩

theorem explained {R : SourceTableSemantics.Reader} (left : Trace (Fires R t) xs s r) :
    SourceTableSemantics.Explained R t s xs := by
  have path : Trace LampingReferenceTraces.AnyFire xs s r ∧
      Trace (SourceAllowedRuns.Allowed (Justifies R t)) xs s r := by
    induction left with
    | nil => exact ⟨.nil,.nil⟩
    | cons head _ ih =>
      obtain ⟨_,raw⟩ := head.1
      exact ⟨.cons ⟨_,raw⟩ ih.1,.cons ⟨⟨_,raw⟩,head.2⟩ ih.2⟩
  exact (SourceAllowedRuns.trace_iff path.1).mp path.2

/-- All fan commitments of a specified finite run can be found together
    after one extension of any competing admitted prefix. Identify the two
    earlier producers before transferring the actual reports or bit. -/
theorem match_contacts (ok : Consistent D) (wf : s.net.WellFormed nativeSignature [.neg])
    (left : Trace (Fires (reader D) t) xs s r) (other : Trace (Fires (reader D) t) ys s u) :
    ∃ gs w, Trace (Fires (reader D) t) gs u w ∧ gs.length ≤ xs.length ∧
      ∀ c ∈ TraceSourceJoin.contacts s.past xs,
        ∃ a ∈ TraceSourceJoin.contacts s.past (ys ++ gs),
          ProducerBindingTransport.Same c.state c.positive c.negative a.state a.positive a.negative ∧
          a.answer = c.answer ∧ reader D t a.state a.positive a.negative = reader D t c.state c.positive c.negative := by
  have native := replay ok rfl left
  obtain ⟨fs,gs,v,w,_,after_,_,perm,_,sub⟩ := join_at ok wf left other
  rw [events_append ok left] at perm
  refine ⟨gs,w,after_,by simpa only [NativeProducerJoin.events_length] using sub.length_le,?_⟩
  intro c inC
  obtain ⟨ps,rows,⟨k,id_,read⟩,bit⟩ := explained left c inC
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil native c inC
  have base := RefState.initialNet_steps pre
  have named : some k ∈ (events s.past xs).filterMap project := by
    rw [ProducerScheduleCoverage.project_trace native]
    exact List.mem_map.mpr ⟨c,inC,id_⟩
  obtain ⟨e,mem,tag⟩ := List.mem_filterMap.mp named
  have query : queries D t s.initialNet e = some (D t s.initialNet k) := by simp [queries,tag]
  obtain ⟨a,hit,_,name,rowsAt,answer⟩ := lookup_contact ok (other.append after_)
    (perm.mem_iff.mp (List.mem_append_left _ mem)) query
  refine ⟨a,hit,⟨k,id_,Option.some.inj (name.symm.trans tag)⟩,answer ps rows _ (base ▸ read) bit,?_⟩
  rw [rowsAt]
  funext ps out
  simp only [reader,id_,Option.some.injEq,exists_eq_left',base]

theorem reference_iff (D : Reports) (ok : Consistent D) (o : Oracle) (view : RefState → V)
    (rep : ReachableSourceReference.Represents (reader D) ReachableSourceReference.closedInputs o) :
    (∃ read : VisibleTerminalReference.Reading V,
      ReferenceAdequate (SourceTableReference.paired (reader D)) o (read.observe view)) ↔
      VisibleTerminalReference.Separates view o ∧
      (∀ {t}, t.Closed → ∀ A fuel r, ReferenceDriver.finish? o fuel (refInit A t) = some r →
        ∃ v, LampingProjection.LampingResult t v) ∧
      (∀ {t v}, t.Closed → LampingProjection.LampingResult t v →
        ∃ fuel r, ReferenceDriver.finish? o fuel (refInit allLAPP t) = some r) :=
  SourceFiniteAgreement.reference_iff _ o view rep (law ok)

/-- For these reports a total, exact reference costs one additional source
    obligation: every waiting site on an admitted prefix has a selecting
    report. This is required even for a fan in disconnected garbage. -/
theorem determined_iff (ok : Consistent D) :
    ReachableSourceReference.Determined (reader D) P ↔ SourceDecisionView.Covered (reader D) P := by
  constructor
  · intro exactAt s
    obtain ⟨d,eq⟩ := exactAt s
    exact ⟨d,(eq d).mpr rfl⟩
  · intro cover s
    obtain ⟨d,wit⟩ := cover s
    refine ⟨d,fun b => ⟨fun other => (agrees ok rfl wit).symm.trans (agrees ok rfl other),?_⟩⟩
    rintro rfl
    exact wit

/-- Outside the admitted prefixes the completion value has no obligations.
    The fallback has no effect on covered inputs. -/
noncomputable def completion (D : Reports) : Oracle :=
  SourcePrefixReplay.completeWith (SourceTableReference.answer (reader D)) (fun _ _ _ => false)

theorem covered_reference_iff (D : Reports) (ok : Consistent D) (view : RefState → V) :
    (ReachableSourceReference.Represents (reader D) ReachableSourceReference.closedInputs (completion D) ∧
      ∃ read : VisibleTerminalReference.Reading V,
        ReferenceAdequate (SourceTableReference.paired (reader D)) (completion D) (read.observe view)) ↔
      SourceDecisionView.Covered (reader D) ReachableSourceReference.closedInputs ∧
      VisibleTerminalReference.Separates view (completion D) ∧
      (∀ {t}, t.Closed → ∀ A fuel r, ReferenceDriver.finish? (completion D) fuel (refInit A t) = some r →
        ∃ v, LampingProjection.LampingResult t v) ∧
      (∀ {t v}, t.Closed → LampingProjection.LampingResult t v →
        ∃ fuel r, ReferenceDriver.finish? (completion D) fuel (refInit allLAPP t) = some r) := by
  constructor
  · rintro ⟨rep,adequate⟩
    exact ⟨(determined_iff ok).mp ((ReachableSourceReference.exists_iff (fun ct => ct)).mp ⟨_,rep⟩),
      (reference_iff D ok _ view rep).mp adequate⟩
  · rintro ⟨cover,checks⟩
    have rep : ReachableSourceReference.Represents (reader D) ReachableSourceReference.closedInputs (completion D) :=
      ((determined_iff ok).mpr cover).represents (fun ct => ct) (fun _ _ _ => false)
    exact ⟨rep,(reference_iff D ok _ view rep).mpr checks⟩

/-- One fully justified, natively terminal run of a producer-tree policy
    certifies all finite prefixes of that policy on the same input. All
    events, even those in discarded subnets, occur on the complete run. -/
theorem admitted_of_complete {policy : ProducerPolicySchedules.Policy}
    (wf : s.net.WellFormed nativeSignature [.neg])
    (native : Trace (RefFire (oracle policy)) xs s z) (full : Trace (Fires (reader D) t) xs s z)
    (stop : Schedule.Terminal (RefStep (oracle policy)) z)
    (other : Trace (RefFire (oracle policy)) ys s u) : Trace (Fires (reader D) t) ys s u := by
  obtain ⟨fs,hs,v,w,tail,_,_,perm,_,_⟩ := KeyedProducerJoin.join wf native other
  cases tail with
  | cons head _ => exact (stop _ ⟨_,head⟩).elim
  | nil =>
    rw [List.append_nil,NativeProducerJoin.events_append other] at perm
    exact realize rfl other (fun e mem => supported rfl full e (perm.mem_iff.mpr (List.mem_append_left _ mem)))

/-- The policy used to witness exactness is picked from the source reports.
    The caller supplies only a source-supported terminal path and a raw
    terminality test, with no total selector or pair-coverage assumption. -/
theorem exact_of_complete (ok : Consistent D) (wf : s.net.WellFormed nativeSignature [.neg])
    (full : Trace (Fires (reader D) t) xs s z) (stop : Schedule.Terminal (RefStep any) z) :
    ∃ policy : ProducerPolicySchedules.Policy,
      ∀ ys u, Trace (RefFire (oracle policy)) ys s u ↔ Trace (Fires (reader D) t) ys s u := by
  let policy := choose D t s.initialNet
  have halt : Schedule.Terminal (RefStep (oracle policy)) z := (ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp stop)
  exact ⟨policy,fun _ _ => ⟨admitted_of_complete wf (replay ok rfl full) full halt, replay ok rfl⟩⟩

/-- An event found on an admitted prefix carries a source report for its
    actual bit. A native prefix containing only such events is admitted. -/
theorem admitted_of_events (known : Trace (Fires (reader D) t) xs s z) (path : Trace (RefFire o) ys s u)
    (inc : ∀ e ∈ events s.past ys, e ∈ events s.past xs) : Trace (Fires (reader D) t) ys s u :=
  realize rfl path (fun e mem => supported rfl known e (inc e mem))

theorem canonical_trace (ok : Consistent D) (path : Trace (Fires (reader D) t) fs r u) :
    Trace (RefFire (oracle (choose D t r.initialNet))) fs r u := replay ok rfl path

/-- Coverage is needed on admitted prefixes only. It makes the default
    in the canonical totalization irrelevant to every reachable step. -/
theorem canonical_of_covered (ok : Consistent D) (cover : SourceDecisionView.Covered (reader D) P) (input : P A t) :
    ∀ fs u, Trace (RefFire (oracle (choose D t (refInit A t).initialNet))) fs (refInit A t) u ↔
      Trace (Fires (reader D) t) fs (refInit A t) u := by
  let o := oracle (choose D t (refInit A t).initialNet)
  have same : SourceAllowedRuns.AgreesFrom (refInit A t) (RefFire o) (Fires (reader D) t) := by
    intro k r reached f u
    obtain ⟨fs,pre,_⟩ := reached.labels
    have hist := RefState.initialNet_steps (canonical_trace ok pre).steps
    constructor
    · intro step
      apply SourceTableSemantics.of_justified step
      intro d bit
      have live := SourcePrefixReplay.fan_active step bit
      obtain ⟨a,wit⟩ := cover ⟨A,t,input,fs,r,_,_,pre,live⟩
      have eq := (agrees ok hist wit).symm.trans (SourceTableReference.recorded step bit)
      exact eq ▸ wit
    · rintro ⟨⟨_,step⟩,supported_⟩
      exact SourcePrefixReplay.switch_step step (fun d hit => agrees ok hist (supported_ d hit))
  exact fun _ _ => same.traces .nil

end S8S10.PortOrigin.SourceReportSchedules
