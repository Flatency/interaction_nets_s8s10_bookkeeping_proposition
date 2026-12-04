import S8S10.SourceReportSchedules

namespace S8S10.PortOrigin.ReachableReportAgreement

open SourceReportSchedules (Reports reader Selects Consistent)
open SourceDecisionView (Inputs Site Covered)
open ReachableSourceReference (closedInputs Determined Represents)
open SourceTableSemantics (Fires Justifies)
open ProducerBindingTransport (key)
open ProducerScheduleCoverage (events)
open Schedule (Steps Trace Unlabelled)
open SourceAllowedRuns (AgreesFrom)

/-- Only a live pair after a source-admitted prefix has to agree with
    itself. Several scripts and different four-port tables may justify it.
    A gap in the partial reader does not violate this condition. -/
def UniqueAt (D : Reports) (P : Inputs) := ∀ s : Site (reader D) P,
  ∀ {a b}, s.allows a → s.allows b → a = b

theorem determined_iff :
    Determined (reader D) P ↔ Covered (reader D) P ∧ UniqueAt D P := by
  constructor
  · intro h
    refine ⟨fun s => ?_,fun s a b ha hb => ?_⟩
    · obtain ⟨d,one⟩ := h s
      exact ⟨d,(one d).mpr rfl⟩
    · obtain ⟨_,one⟩ := h s
      exact ((one a).mp ha).symm.trans ((one b).mp hb)
  · rintro ⟨cov,un⟩ s
    obtain ⟨a,ok⟩ := cov s
    exact ⟨a,fun b => ⟨fun h => un s ok h,fun eq => eq ▸ ok⟩⟩

/-- Discard a selecting report if the same key also has finite evidence
    for the opposite choice. Unselecting tables are retained unchanged. -/
def restrict (D : Reports) : Reports := fun t g k ps w =>
  D t g k ps w ∧ ∀ d, BindingChoice.select w = some d → ¬ Selects D t g k (!d)

theorem consistent (D : Reports) : Consistent (restrict D) := by
  rintro t g k a b ⟨xs,v,⟨first,excl⟩,picked⟩ ⟨ys,w,⟨second,_⟩,other⟩
  apply Classical.byContradiction
  intro ne
  have opposite : (!a) = b := by cases a <;> cases b <;> simp_all
  exact excl _ picked ⟨ys,w,second,opposite.symm ▸ other⟩

theorem site_reports (ok : UniqueAt D P) (s : Site (reader D) P) :
    reader (restrict D) s.term s.state s.positive s.negative ps w ↔ reader D s.term s.state s.positive s.negative ps w := by
  constructor
  · rintro ⟨k,named,h,_⟩; exact ⟨k,named,h⟩
  · rintro ⟨k,named,h⟩
    refine ⟨k,named,h,?_⟩
    rintro d sel ⟨ys,v,other,pick⟩
    have eq : d = !d := ok s ⟨ps,w,⟨k,named,h⟩,sel⟩ ⟨ys,v,⟨k,named,other⟩,pick⟩
    cases d <;> contradiction

theorem agrees (ok : UniqueAt D P) (input : P A t) :
    AgreesFrom (refInit A t) (Fires (reader (restrict D)) t) (Fires (reader D) t) := by
  intro m r reached f u
  obtain ⟨fs,path,_⟩ := reached.labels
  constructor
  · rintro ⟨raw,adm⟩; refine ⟨raw,fun d bit => ?_⟩
    obtain ⟨xs,w,⟨k,hit,old,_⟩,sel⟩ := adm d bit
    exact ⟨xs,w,⟨k,hit,old⟩,sel⟩
  · rintro ⟨raw,adm⟩; refine ⟨raw,fun d bit => ?_⟩
    obtain ⟨_,one⟩ := raw
    obtain ⟨xs,w,read,sel⟩ := adm d bit
    let s : Site (reader D) P := ⟨A,t,input,fs,r,_,_,path,SourcePrefixReplay.fan_active one bit⟩
    exact ⟨xs,w,(site_reports ok s).mpr read,sel⟩

private theorem afterTrace {E : RefState → Frame → RefState → Prop} (pre : Steps (Unlabelled E) n seed s) (tr : Trace E fs s r) :
    ∃ k, Steps (Unlabelled E) k seed r := by
  obtain ⟨_,path,_⟩ := pre.labels
  exact ⟨_,(path.append tr).steps⟩

/-- Compare arbitrary finite schedules on a possibly divergent input.
    Native histories need not be equal at the two endpoints. Every added
    event is drawn in order from the other branch, with its producers. -/
theorem join (ok : UniqueAt D P) (input : P A t) (ct : t.Closed)
    (pre : Steps (Unlabelled (Fires (reader D) t)) n (refInit A t) s)
    (left : Trace (Fires (reader D) t) xs s r) (right : Trace (Fires (reader D) t) ys s u) :
    ∃ fs gs v w, Trace (Fires (reader D) t) fs r v ∧ Trace (Fires (reader D) t) gs u w ∧
      graphOf (ProducerHistoryMachine.decode v) = graphOf (ProducerHistoryMachine.decode w) ∧
      (events s.past (xs ++ fs)).Perm (events s.past (ys ++ gs)) ∧
      (events r.past fs).Sublist (events s.past ys) ∧ (events u.past gs).Sublist (events s.past xs) := by
  have eq : AgreesFrom (refInit A t) (Fires (reader (restrict D)) t) (Fires (reader D) t) := agrees ok input
  obtain ⟨_,pastL⟩ := afterTrace pre left
  obtain ⟨_,pastR⟩ := afterTrace pre right
  obtain ⟨fs,gs,v,w,l,h,more⟩ := SourceReportSchedules.join (consistent D) ct (eq.prefixes.mpr pre)
    ((eq.traces pre).mpr left) ((eq.traces pre).mpr right)
  exact ⟨fs,gs,v,w,(eq.traces pastL).mp l,(eq.traces pastR).mp h,more⟩

theorem law (ok : UniqueAt D closedInputs) : SourceFiniteAgreement.Law (reader D) := by
  intro t ct A
  exact (SourceFiniteAgreement.at_congr (agrees ok (A := A) ct)).mp (SourceReportSchedules.law (consistent D) ct A)

end S8S10.PortOrigin.ReachableReportAgreement
