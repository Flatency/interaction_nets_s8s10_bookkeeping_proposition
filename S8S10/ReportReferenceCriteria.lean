import S8S10.NamedFanAgreement

namespace S8S10.PortOrigin.ReportReferenceCriteria

open SourceReportSchedules (Reports reader completion)
open SourceTableSemantics (Fires)
open SourceTableReference (paired)
open ReachableSourceReference (Represents closedInputs)
open ReachableReportAgreement (UniqueAt)
open LampingProjection (LampingResult)
open NamedFanAgreement (Reconciles)
open Schedule (Trace Terminal Steps)

def Roots (D : Reports) (obs : ReferenceObservation) : Prop :=
  ∀ {A t fuel r}, t.Closed → ReferenceDriver.finish? (completion D) fuel (refInit A t) = some r →
    ∃ v, obs.denotes r v ∧ LampingResult t v

def Frozen (D : Reports) : Prop :=
  ∀ {t v}, t.Closed → LampingResult t v →
    ∃ fuel r, ReferenceDriver.finish? (completion D) fuel (refInit allLAPP t) = some r

/-- The public observer may inspect native history. It must agree on what
    it returns at two whole-net halts of the same annotated compilation. -/
def Stable (D : Reports) (obs : ReferenceObservation) : Prop :=
  ∀ {A t xs ys r u}, t.Closed →
    Trace (Fires (reader D) t) xs (refInit A t) r → NoActivePair nativeSignature r.net →
    Trace (Fires (reader D) t) ys (refInit A t) u → NoActivePair nativeSignature u.net →
    ∀ v, obs.denotes r v ↔ obs.denotes u v

/-- A sufficient condition that can be discharged without any
    readback/NF theorem. At two genuine halts neither join tail can move. -/
theorem terminal_graphs (ok : UniqueAt D closedInputs) (ct : t.Closed)
    (left : Trace (Fires (reader D) t) xs (refInit A t) r) (stopL : NoActivePair nativeSignature r.net)
    (right : Trace (Fires (reader D) t) ys (refInit A t) u) (stopR : NoActivePair nativeSignature u.net) :
    graphOf (ProducerHistoryMachine.decode r) = graphOf (ProducerHistoryMachine.decode u) := by
  obtain ⟨_,_,_,_,tailL,tailR,eq,_⟩ := ReachableReportAgreement.join ok ct ct .nil left right
  cases tailL with
  | cons head _ =>
    obtain ⟨_,native⟩ := head.1
    exact ((ref_terminal_iff _ _).mpr stopL _ ⟨_,native⟩).elim
  | nil =>
    cases tailR with
    | cons head _ =>
      obtain ⟨_,native⟩ := head.1
      exact ((ref_terminal_iff _ _).mpr stopR _ ⟨_,native⟩).elim
    | nil => exact eq

theorem graph_observer (ok : UniqueAt D closedInputs)
    (read : VisibleTerminalReference.Reading (Graph ProducerHistoryMachine.Node)) :
    Stable D (read.observe (fun r => graphOf (ProducerHistoryMachine.decode r))) := by
  intro A t xs ys r u ct l hl h hh v
  exact Iff.of_eq (congrArg (fun g => read.denotes g v) (terminal_graphs ok ct l hl h hh))

theorem exists_policy_iff : (∃ o, Represents (reader D) closedInputs o) ↔
    SourceDecisionView.Covered (reader D) closedInputs ∧ Reconciles D closedInputs := by
  rw [ReachableSourceReference.exists_iff (fun ct => ct),ReachableReportAgreement.determined_iff,
    NamedFanAgreement.iff_unique (fun ct => ct)]

theorem exact_policy (cov : SourceDecisionView.Covered (reader D) closedInputs) (agree : Reconciles D closedInputs) :
    Represents (reader D) closedInputs (completion D) :=
  (ReachableReportAgreement.determined_iff.mpr ⟨cov,NamedFanAgreement.necessary agree⟩).represents
    (fun ct => ct) (fun _ _ _ => false)

private theorem unique_result (ct : t.Closed) (l : LampingResult t v) (r : LampingResult t w) : v = w :=
  ((LampingProjection.lampingResult_iff ct).mp l).unique ((LampingProjection.lampingResult_iff ct).mp r)

/-- Conditions on all reachable sites plus one deterministic native driver.
    The compiler, observer and cost baseline do not change. No policy is
    supplied as an input and no closed source is assumed normalizable. -/
structure Checks (D : Reports) (obs : ReferenceObservation) : Prop where
  coverage : SourceDecisionView.Covered (reader D) closedInputs
  agreement : Reconciles D closedInputs
  stable : Stable D obs
  roots : Roots D obs
  frozen : Frozen D

theorem reference_iff (D : Reports) (obs : ReferenceObservation) :
    (Represents (reader D) closedInputs (completion D) ∧ ReferenceAdequate (paired (reader D)) (completion D) obs) ↔
      Checks D obs := by
  constructor
  · rintro ⟨rep,adequate⟩
    obtain ⟨cov,agree⟩ := exists_policy_iff.mp ⟨_,rep⟩
    have law : StructuralReferenceSchedules.FiniteAgreement (completion D) := (SourceFiniteAgreement.law_iff rep).mp (ReachableReportAgreement.law (NamedFanAgreement.necessary agree))
    obtain ⟨_,sound,complete⟩ := (LampingProjection.referenceAdequate_iff_lamping _ _ _).mp adequate
    refine ⟨cov,agree,?_,?_,?_⟩
    · intro A t xs ys r u ct left stopL right stopR v
      obtain ⟨a,ra,na⟩ := sound ct ((rep ct _ _).mpr left).steps ((ref_terminal_iff _ _).mpr stopL)
      obtain ⟨b,rb,nb⟩ := sound ct ((rep ct _ _).mpr right).steps ((ref_terminal_iff _ _).mpr stopR)
      cases unique_result ct na nb
      exact ⟨fun rv => obs.unique ra rv ▸ rb,fun uv => obs.unique rb uv ▸ ra⟩
    · intro A t fuel r ct hit
      obtain ⟨⟨_,_,path⟩,stop⟩ := ReferenceDriver.sound hit
      exact sound ct path stop
    · intro t v ct res
      obtain ⟨_,_,path,stop,_⟩ := complete ct res
      exact ⟨_,law.driver ct path stop⟩
  · intro checked
    have rep : Represents (reader D) closedInputs (completion D) := exact_policy checked.coverage checked.agreement
    have law : StructuralReferenceSchedules.FiniteAgreement (completion D) := (SourceFiniteAgreement.law_iff rep).mp
      (ReachableReportAgreement.law (NamedFanAgreement.necessary checked.agreement))
    refine ⟨rep,(LampingProjection.referenceAdequate_iff_lamping _ _ _).mpr ⟨rep.answers,?_,?_⟩⟩
    · intro A t k r ct path stop
      obtain ⟨fs,left,_⟩ := path.labels
      obtain ⟨u,found⟩ := law.driver ct path stop
      obtain ⟨⟨_,_,steps⟩,halt⟩ := ReferenceDriver.sound found
      obtain ⟨gs,right,_⟩ := steps.labels
      obtain ⟨v,seen,res⟩ := checked.roots ct found
      exact ⟨v,(checked.stable ct ((rep ct _ _).mp left) ((ref_terminal_iff _ _).mp stop)
        ((rep ct _ _).mp right) ((ref_terminal_iff _ _).mp halt) v).mpr seen,res⟩
    · intro t v ct nf
      obtain ⟨fuel,r,end_⟩ := checked.frozen ct nf
      obtain ⟨w,read,res⟩ := checked.roots ct end_
      obtain ⟨⟨k,_,path⟩,stop⟩ := ReferenceDriver.sound end_
      exact ⟨k,r,path,stop,(unique_result ct res nf) ▸ read⟩

end S8S10.PortOrigin.ReportReferenceCriteria
