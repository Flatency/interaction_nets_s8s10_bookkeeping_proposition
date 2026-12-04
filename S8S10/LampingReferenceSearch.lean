import S8S10.LampingCommCriterion
import S8S10.OneTraceReference

namespace S8S10.PortOrigin.LampingReferenceSearch

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (initial run redexAddresses step)
open CompletePortLamping (PortMap)
open CompleteMeetingKeys (Key)
open CompleteKeyDecisions (Selects)
open LampingCommCriterion (reports reader)
open Schedule (Trace)
open SourceTableSemantics (Fires Justifies)

/-- All legal source prefixes of bounded length, keeping distinct scripts that
    reach the same marked term. The port interpreter may look at their history. -/
def scripts : Nat → Marked → List (List Addr)
  | 0, _ => [[]]
  | n+1, s => [] :: (redexAddresses s).flatMap fun p =>
      (step s p).toList.flatMap fun u => (scripts n u).map (p :: ·)

theorem mem_scripts {xs : List Addr} :
    xs ∈ scripts n s ↔ xs.length ≤ n ∧ ∃ u, run s xs = some u := by
  induction n generalizing s xs with
  | zero =>
    cases xs <;> simp [scripts, run]
  | succ n ih =>
    cases xs with
    | nil => simp [scripts, run]
    | cons p ps =>
      simp only [scripts, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap,
        Option.mem_toList, List.mem_map, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨q, _, u, go, tail, mem, rfl, rfl⟩
        obtain ⟨bound, v, rest⟩ := ih.mp mem
        exact ⟨bound, v, by simp [run,go,rest]⟩
      · rintro ⟨bound, v, path⟩
        obtain ⟨u, go, rest⟩ := Option.bind_eq_some_iff.mp path
        exact ⟨p, FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,go⟩, u, go, ps,
          ih.mpr ⟨bound,v,rest⟩, rfl, rfl⟩

private def sees (P : PortMap) (t : Term) (g : Net Tag) (k : Key) (n : Nat) (d : Bool) : Bool :=
  (scripts n (initial t)).any fun xs =>
    (CommHistorySearch.tables P t g k xs).any fun w => BindingChoice.select w == some d

private theorem report_legal {t : Term} (h : CommRowSourceHistory.reports P t g k xs w) :
    ∃ u, run (initial t) xs = some u := by
  obtain ⟨u,_,arms,_⟩ := h
  exact ⟨u,arms.legal⟩

private theorem sees_iff (ct : t.Closed) :
    sees P t g k n d = true ↔ ∃ xs w, xs.length ≤ n ∧
      CommRowSourceHistory.reports P t g k xs w ∧ BindingChoice.select w = some d := by
  simp only [sees, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨xs, path, w, mem, pick⟩
    exact ⟨xs,w,(mem_scripts.mp path).1,(CommHistorySearch.mem_tables ct).mp mem,pick⟩
  · rintro ⟨xs,w,sz,raw,pick⟩
    obtain ⟨u,ran⟩ := report_legal raw
    exact ⟨xs,mem_scripts.mpr ⟨sz,u,ran⟩,w,(CommHistorySearch.mem_tables ct).mpr raw,pick⟩

/-- A positive square can close a crossing at any depth. A diagonal square
    is accepted only after all competing source branches have been checked. -/
def choice (P : PortMap) (t : Term) (g : Net Tag) (k : Key) (n : Nat) : Option Bool :=
  if sees P t g k n false then some false
  else if sees P t g k n true &&
      FinitePortCompletion.check (CommHistoryCompatibility.noCrossAt P t g k) [] (initial t) n then some true
  else none

theorem choice_comm (ct : t.Closed) : choice P t g k n = some false ↔
    ∃ xs w, xs.length ≤ n ∧ CommRowSourceHistory.reports P t g k xs w ∧ BindingChoice.select w = some false := by
  rw [← sees_iff ct]
  simp only [choice]
  split <;> simp_all

theorem choice_ann (ct : t.Closed) : choice P t g k n = some true ↔
    FiniteSourceHistory.check (fun _ => true) n (initial t) = true ∧ Selects (reports P) t g k true := by
  let raw := CommRowSourceHistory.reports P t g k
  have clean : FinitePortCompletion.check (CommHistoryCompatibility.noCrossAt P t g k) [] (initial t) n = true ↔
      FiniteSourceHistory.check (fun _ => true) n (initial t) = true ∧ ¬ BindingReportSupport.OffDiagonal raw := by
    rw [FinitePortCertificateScope.exact_depth, ← CommHistoryCompatibility.no_cross_iff ct]
    simp only [List.nil_append]
  constructor
  · intro answer
    unfold choice at answer
    split at answer
    · contradiction
    split at answer
    · rename_i both
      obtain ⟨hit,test⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨xs,w,_,rd,pick⟩ := (sees_iff ct).mp hit
      exact ⟨(clean.mp test).1,BindingReportSupport.ann_iff.mpr ⟨⟨xs,w,rd,pick⟩,(clean.mp test).2⟩⟩
    · contradiction
  · rintro ⟨bounded,selected⟩
    obtain ⟨⟨xs,w,rd,pick⟩,absent⟩ := BindingReportSupport.ann_iff.mp selected
    have noComm : sees P t g k n false = false := by
      cases h : sees P t g k n false with
      | false => rfl
      | true =>
        obtain ⟨ys,z,_,r,c⟩ := (sees_iff ct).mp h
        exact (absent (BindingReportSupport.comm_off ⟨ys,z,r,c⟩)).elim
    obtain ⟨u,ran⟩ := report_legal rd
    have yes := (sees_iff (P := P) ct).mpr ⟨xs,w,SourceExhaustion.length_of_check bounded ran,rd,pick⟩
    simp [choice,noComm,yes,clean.mpr ⟨bounded,absent⟩]

theorem choice_sound (ct : t.Closed) (found : choice P t g k n = some d) : Selects (reports P) t g k d := by
  cases d with
  | false =>
    obtain ⟨xs,w,_,rd,pick⟩ := (choice_comm ct).mp found
    exact BindingReportSupport.comm_iff.mpr ⟨xs,w,rd,pick⟩
  | true => exact ((choice_ann ct).mp found).2

/-- One source depth works simultaneously for every port map, annotation,
    native prefix and complete fan key on this strongly normalizing input. -/
theorem exact_at_depth (ct : t.Closed) (bounded : FiniteSourceHistory.check (fun _ => true) n (initial t) = true) :
    choice P t g k n = some d ↔ Selects (reports P) t g k d := by
  refine ⟨choice_sound ct,?_⟩
  intro picked
  cases d with
  | false =>
    obtain ⟨xs,w,rd,pick⟩ := BindingReportSupport.comm_iff.mp picked
    obtain ⟨u,ran⟩ := report_legal rd
    exact (choice_comm ct).mpr ⟨xs,w,SourceExhaustion.length_of_check bounded ran,rd,pick⟩
  | true => exact (choice_ann ct).mpr ⟨bounded,picked⟩

theorem strongly_normalizing (ct : t.Closed) (sn : ¬ Schedule.InfiniteRun Term.Beta t) :
    ∃ n, ∀ (P : PortMap) (g : Net Tag) (k : Key) (d : Bool),
      choice P t g k n = some d ↔ Selects (reports P) t g k d := by
  obtain ⟨n,bounded⟩ := (SourceExhaustion.exists_check_iff (initial t)).mpr
    (by simpa only [FiniteSourceHistory.initial_erase] using sn)
  exact ⟨n,fun _ _ _ _ => exact_at_depth ct bounded⟩

def lookup (P : PortMap) (t : Term) (depth : Nat) : SourcePrefixReplay.Lookup := fun r p n => do
  let k ← CompleteMeetingKeys.key t r p n
  choice P t r.initialNet k depth

theorem lookup_sound (ct : t.Closed) (found : lookup P t n r p q = some d) :
    Justifies (reader P) t r p q d := by
  obtain ⟨k,named,answer⟩ := Option.bind_eq_some_iff.mp found
  exact (CompleteKeyDecisions.at_key named).mpr (choice_sound ct answer)

/-- Independently validate a native driver's proposal, including contacts in
    garbage. Its oracle is used to generate a candidate trace only. -/
def checked? (P : PortMap) (o : Oracle) (A : Placement) (t : Term) (depth fuel : Nat) : Option RefState :=
  (ReferenceDriver.finish? o fuel (refInit A t)).filter
    fun z => SourcePrefixReplay.accepts (lookup P t depth) [] z.past.reverse

theorem checked_sound (ct : t.Closed) (hit : checked? P o A t n fuel = some z) :
    CompleteKeySpecification.Halt (reports P) A t z.past.reverse z ∧ z.past.length ≤ fuel := by
  obtain ⟨raw,checked⟩ := Option.filter_eq_some_iff.mp hit
  obtain ⟨⟨count,le,path⟩,stop⟩ := ReferenceDriver.sound raw
  obtain ⟨fs,tr,len⟩ := path.labels
  have hist : z.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace tr
  simp only [hist,List.reverse_reverse] at checked ⊢
  refine ⟨⟨SourceTableSemantics.realize tr ?_,(ref_terminal_iff _ _).mp stop⟩,by simpa [len] using le⟩
  exact fun c hc => lookup_sound ct ((TraceSourceJoin.accepts_iff_contacts _ _ _).mp checked c hc)

/-- The same source search can also generate the native proposal itself. -/
def finish? (P : PortMap) (A : Placement) (t : Term) (depth fuel : Nat) : Option RefState :=
  checked? P (SourcePrefixReplay.completeWith (lookup P t depth) (fun _ _ _ => false)) A t depth fuel

theorem finish_sound (ct : t.Closed) (hit : finish? P A t n fuel = some z) :
    CompleteKeySpecification.Halt (reports P) A t z.past.reverse z ∧ z.past.length ≤ fuel :=
  checked_sound ct hit

private theorem unique_on (tr : Trace (Fires (reader P) t) fs (refInit A t) z) :
    SourceTraceDecisions.Unambiguous (reports P) A t fs :=
  (SourceTraceDecisions.checks tr).mp
    (SourceTraceDecisions.checks_of_consistent (fun a b => BindingReportSupport.unique a b) tr)

/-- Every permitted maximal schedule reaches the same retained terminal graph in
    the same number of native steps as the result of this successful search. -/
theorem schedules (ct : t.Closed) (hit : checked? P o A t n fuel = some z)
    (run : Schedule.MaximalRun (Schedule.Unlabelled (Fires (reader P) t)) (refInit A t) out) :
    ∃ u, out = some (z.past.length,u) ∧ LampingPublicCriterion.retained u = LampingPublicCriterion.retained z ∧
      graphOf u.net = graphOf z.net := by
  have halt := (checked_sound ct hit).1
  obtain ⟨u,eq,decor,bare⟩ := SourceTraceMeetings.schedules ct halt (unique_on halt.1) run
  refine ⟨u,by simpa using eq,?_,bare⟩
  subst out
  cases run with
  | finite path _ =>
    obtain ⟨_,other,_⟩ := path.labels
    rw [LampingPublicCriterion.retained_on_prefix ct other,LampingPublicCriterion.retained_on_prefix ct halt.1]
    exact decor

/-- A waiting contact at *any* permitted prefix is identifiable on the witness
    trace. Every legal source script and all four ordered cells are preserved.
    The same answer has an upstream graph report after any prior AG trace. -/
theorem contact (ct : t.Closed) (hit : checked? P o A t n fuel = some z)
    (pre : Trace (Fires (reader P) t) ps (refInit A t) r) (live : HistoryOracle.LiveFan r p q)
    {g : LampingReferenceFactor.GraphFor t} (ag : Lamping.AG.GraphTrace (LampingReferenceFactor.initial t) g ss) :
    ∃ k d, CompleteMeetingKeys.key t r p q = some k ∧
      BindingReportSupport.Selects (BindingReportSupport.confirmed (LampingCommCriterion.graphReports P r.initialNet k ag)) d ∧
      ∃ e : SourceTraceMeetings.Occurs (reports P) A t z.past.reverse z k d, ∀ xs rows,
        reader P t r p q xs rows ↔ reader P t e.before e.frame.positiveId e.frame.negativeId xs rows := by
  have halt := (checked_sound ct hit).1
  obtain ⟨k,d,name,law,ev,same⟩ := SourceTraceMeetings.find ct halt (unique_on halt.1) pre live
  refine ⟨k,d,name,?_,ev,same⟩
  have eq : LampingCommCriterion.graphReports P r.initialNet k ag = CommRowSourceHistory.reports P t r.initialNet k :=
    funext fun _ => funext fun _ => propext (LampingCommCriterion.graph_reports_iff ct ag)
  rw [eq]
  exact (CompleteKeyDecisions.at_key name).mp ((law d).mpr rfl)

theorem lookup_exact (ct : t.Closed) (bounded : FiniteSourceHistory.check (fun _ => true) n (initial t) = true) :
    lookup P t n r p q = some d ↔ Justifies (reader P) t r p q d := by
  refine ⟨lookup_sound ct,?_⟩
  rintro ⟨xs,w,⟨k,named,report⟩,picked⟩
  exact Option.bind_eq_some_iff.mpr ⟨k,named,(exact_at_depth ct bounded).mpr ⟨xs,w,report,picked⟩⟩

/-- With exhaustive source fuel, a source-admitted halt supplies enough
    native fuel for the deterministic driver. It can choose a different
    schedule from the witness, including before its first fan-fan contact. -/
theorem finish_of_halt (ct : t.Closed) (bounded : FiniteSourceHistory.check (fun _ => true) n (initial t) = true)
    (one : CompleteKeySpecification.Halt (reports P) A t fs z) :
    ∃ u, finish? P A t n fs.length = some u := by
  let q := lookup P t n
  let o := SourcePrefixReplay.completeWith q (fun _ _ _ => false)
  let fixed := CompleteKeyDecisions.fixed (reports P) A t
  have single := unique_on one.1
  obtain ⟨full,agree⟩ := SourceTraceDecisions.policy_free ct one single
  have synced : SourceAllowedRuns.AgreesFrom (refInit A t) (RefFire o) (RefFire fixed) := by
    intro k r pre f u
    have equiv {p s} (live : HistoryOracle.LiveFan r p s) : o r p s = fixed r p s := by
      have justified := (CompleteKeyTraceCoverage.waiting (A := A)
        (pick := CompleteKeyDecisions.choose (reports P) t (compileRoot A t)) ct full one.2
        ((SourceTraceDecisions.checks one.1).mpr single) pre live (fixed r p s)).mpr rfl
      have found : q r p s = some (fixed r p s) := (lookup_exact ct bounded).mpr justified
      simp only [o, SourcePrefixReplay.completeWith,found,Option.getD_some]
    exact ⟨fun h => SourcePrefixReplay.switch_step h (fun _ bit =>
      (equiv (SourcePrefixReplay.fan_active h bit)).symm.trans (SourceTableReference.recorded h bit)),
      fun h => SourcePrefixReplay.switch_step h (fun _ bit =>
        (equiv (SourcePrefixReplay.fan_active h bit)).trans (SourceTableReference.recorded h bit))⟩
  obtain ⟨u,done_⟩ := ReferenceDriver.finish_of_bound (o := o) (r := refInit A t) (k := fs.length)
    (fun _ _ pre => TotalProducerPolicy.prefix_bound (g := compileRoot A t)
      (base := CompleteKeySpecification.seed A t) (choose := CompleteKeyDecisions.choose (reports P) t (compileRoot A t))
      (r := refInit A t) (compileRoot_wellFormed A t ct) full
      ((ref_terminal_iff _ _).mpr one.2) (synced.prefixes.mp pre))
  obtain ⟨⟨_,_,path⟩,_⟩ := ReferenceDriver.sound done_
  obtain ⟨hs,tr,_⟩ := path.labels
  have recorded := (agree.traces .nil).mpr ((synced.traces .nil).mp tr)
  have hist : u.past = hs.reverse := by simpa [refInit] using FixedReference.past_of_trace tr
  refine ⟨u,Option.filter_eq_some_iff.mpr ⟨done_,?_⟩⟩
  simp only [hist,List.reverse_reverse]
  exact (TraceSourceJoin.accepts_iff_contacts _ _ _).mpr fun c hc =>
    (lookup_exact ct bounded).mpr (SourceReportSchedules.explained recorded c hc)

/-- For a strongly normalizing source there is a single source-search depth
    that works for every native placement and port interpretation. No
    ability of a port interpreter to cover a new contact is postulated. -/
theorem searches_all_halts (ct : t.Closed) (sn : ¬ Schedule.InfiniteRun Term.Beta t) :
    ∃ n, ∀ (P : PortMap) (A : Placement), OneTraceReference.HasHalt (reports P) A t ↔
      ∃ fuel z, finish? P A t n fuel = some z := by
  obtain ⟨n,bounded⟩ := (SourceExhaustion.exists_check_iff (initial t)).mpr
    (by simpa only [FiniteSourceHistory.initial_erase] using sn)
  refine ⟨n,fun P A => ⟨?_,?_⟩⟩
  · rintro ⟨fs,z,one⟩
    exact ⟨fs.length,finish_of_halt ct bounded one⟩
  · rintro ⟨fuel,z,hit⟩
    exact ⟨_,z,(finish_sound ct hit).1⟩

end S8S10.PortOrigin.LampingReferenceSearch
