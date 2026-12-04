import S8S10.GroupedResidualOrigins

namespace S8S10.PortOrigin.GroupedResidualAgreement

open GroupedSelfLive (src place)
open GroupedSelfConsequences (seed)
open GroupedSelfBlocked (pair)
open GroupedResidualSource (cells rowTicket colTicket variableOrigin)
open GroupedResidualReports (interpretation raw)
open GroupedResidualOrigins (normalized Triple earlyState earlyScript)
open SourceReportSchedules (reader)
open SourceTableSemantics (Fires)
open ProducerBindingTransport (key)
open BindingChoice (binding)

set_option maxRecDepth 100000

theorem confirmed_iff (b : Bool) : interpretation src seed.net (pair b) ps w ↔
    raw src seed.net (pair b) ps w ∧ ∀ j, binding w j j := by
  constructor
  · intro h
    refine ⟨h.1,fun j => h.2 _ _ (GroupedResidualReports.observed b GroupedResidualSource.ran) j j ?_⟩
    simp [GroupedResidualReports.completeTable,binding,GroupedResidualSource.full]
  · rintro ⟨rd,diags⟩
    refine ⟨rd,fun _ _ hit i j yes => ?_⟩
    exact (GroupedResidualReports.diagonal b hit yes) ▸ diags j

/-- The driver never enters the identifier: producer trees determine the
    key. Ordered raw mark lists may still differ between the source scripts. -/
def expected (b i j : Bool) : Option (List Triple) :=
  some (if i = j then [(variableOrigin,rowTicket j,colTicket b j)] else [])

theorem origins (b : Bool) (rd : interpretation src seed.net (pair b) ps w) : normalized b w = expected b := by
  obtain ⟨s,ran,rfl,all_⟩ := (GroupedResidualReports.at_pair b).mp rd.1
  have diag := ((confirmed_iff b).mp rd).2
  funext i j
  obtain ⟨ws,hits⟩ := Option.isSome_iff_exists.mp (all_ i j)
  rw [GroupedResidualOrigins.normalized_cell ran hits]
  by_cases eq : i = j
  · subst i
    have present := diag j
    simp only [binding,hits,Option.any_some,Bool.not_eq_true'] at present
    simp [expected,present]
  · have no := GroupedResidualSource.off b ran eq
    simp [expected,eq,show ws.isEmpty = true by simpa [binding,hits] using no]

/-- For arbitrary reachable prefixes of the reference on this translation,
    a matching producer on each side is enough. Neither the four source
    rows nor the order/length of the source or native runs must coincide. -/
theorem cross_schedule {b : Bool}
    (left : Schedule.Steps (Schedule.Unlabelled (Fires (reader interpretation) src)) n seed r)
    (right : Schedule.Steps (Schedule.Unlabelled (Fires (reader interpretation) src)) m seed u)
    (lp : key r a c = some (pair b)) (rp : key u d e = some (pair b))
    (lw : reader interpretation src r a c ps w) (rw_ : reader interpretation src u d e qs v) :
    normalized b w = normalized b v := by
  obtain ⟨_,tl,_⟩ := left.labels
  obtain ⟨_,tr,_⟩ := right.labels
  obtain ⟨_,named,L⟩ := lw
  obtain ⟨_,other,R⟩ := rw_
  cases Option.some.inj (named.symm.trans lp)
  cases Option.some.inj (other.symm.trans rp)
  rw [DynamicCopyExtension.initial_on_trace tl] at L
  rw [DynamicCopyExtension.initial_on_trace tr] at R
  exact (origins b L).trans (origins b R).symm

theorem early (b : Bool) : interpretation src seed.net (pair b) earlyScript (cells earlyState rowTicket (colTicket b)) := by
  apply (confirmed_iff b).mpr
  refine ⟨(GroupedResidualReports.at_pair b).mpr ⟨earlyState,GroupedResidualOrigins.early_ran,rfl,?_⟩,?_⟩
  · intro i j
    rw [GroupedResidualOrigins.early_full]
    rfl
  · intro j
    simp [binding,GroupedResidualOrigins.early_full]

theorem not_literal (b : Bool) : ∃ ps qs w v, interpretation src seed.net (pair b) ps w ∧
    interpretation src seed.net (pair b) qs v ∧ w ≠ v ∧ normalized b w = normalized b v :=
  ⟨_,_,_,_,early b,(GroupedResidualReports.two_orders b).1,GroupedResidualOrigins.different b,
    (origins b (early b)).trans (origins b (GroupedResidualReports.two_orders b).1).symm⟩

/-- The fixed placement has exactly these three kinds of waiting producer
    pair, even if two sites are simultaneously live and neither has fired. -/
theorem waiting (pre : Schedule.Steps (Schedule.Unlabelled (Fires (reader interpretation) src)) n seed r)
    (active : HistoryOracle.LiveFan r p q) :
    key r p q = some GroupedSelfLive.pair ∨ ∃ b, key r p q = some (pair b) := by
  have cert := GroupedResidualReports.certificate
  have rawPre := (SourceAllowedRuns.AgreesFrom.prefixes (cert.agrees GroupedSelfLive.closed)).mp pre
  obtain ⟨c,mem,k,there,here⟩ := cert.enabled GroupedSelfLive.closed rawPre active
  have inList : (some k,c.answer) ∈ (TraceSourceJoin.contacts [] (GroupedSelfConsequences.frames false)).map
      GroupedResidualCertificate.entry := by
    have e : GroupedResidualCertificate.entry c = (some k,c.answer) := congrArg (·,c.answer) there
    exact e ▸ List.mem_map_of_mem mem
  rw [GroupedResidualCertificate.entries] at inList
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Option.some.injEq] at inList
  rcases inList with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact Or.inl here
  · exact Or.inr ⟨false,here⟩
  · exact Or.inr ⟨true,here⟩

end S8S10.PortOrigin.GroupedResidualAgreement
