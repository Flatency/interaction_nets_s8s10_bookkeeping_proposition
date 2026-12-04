import S8S10.GatePlacementCoverage

namespace S8S10.PortOrigin.GatePlacementCoverage

open ProducerScheduleCoverage (Event events project)
open ProducerBindingTransport (Key key)
open ProducerHistoryMachine (Record labels machine)
open Schedule (Trace Terminal Steps MaximalRun Unlabelled)
open FrontCopyFanHistory (compareRequests)
open TraceSourceJoin (contacts)
open GroupedResidualCertificate (entry)
open GroupedSelfLive (src nf closed)
open SourceReportSchedules (Reports Selects reader)
open SourceTableSemantics (Fires)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


/-- Exact choices on the signed entries of one terminal trace are
    equivalent to agreement on all reachable labelled steps. This also
    tests negative information: a second admitted bit breaks agreement. -/
theorem agrees_iff_choices {D : Reports} (ct : t.Closed)
    (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires (reader D) t) (RefFire compareRequests) ↔
      ∀ e ∈ (contacts [] fs).map entry, ∃ id, e.1 = some id ∧
        ∀ b, Selects D t (compileRoot A t) id b ↔ b = e.2 := by
  constructor
  · intro same e member
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp member
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil full c mem
    obtain ⟨live,ans⟩ := TraceContactCommit.realized full c mem
    have admitted := (same.traces .nil).mpr full
    obtain ⟨xs,w,⟨id,named,read⟩,sel⟩ := SourceReportSchedules.explained admitted c mem
    refine ⟨id,named,fun b => ⟨?_,?_⟩⟩
    · intro choice
      have yes : SourceTableSemantics.Justifies (reader D) t c.state c.positive c.negative b := by
        rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps pre]
        exact choice
      let o : Oracle := fun _ _ _ => b
      let m : PortOrigin.Trace.Move := ⟨c.positive,c.negative,.dupPos,.dupNeg⟩
      have edge := NativeCoverageTree.next_fire (o := o) (m := m) ((First.mem_moves ..).mpr live)
      have alt := SourceTableSemantics.of_justified edge (R := reader D) (t := t) (by
        intro d bit
        exact Option.some.inj bit ▸ yes)
      have native := (same pre).mp alt
      have paid {r f u d} (fire : RefFire compareRequests r f u) (bit : f.action.pairing = some d) :
          compareRequests r f.positiveId f.negativeId = d := by
        cases fire
        simp only [frameOf,actionOf] at bit ⊢
        split at bit <;> cases bit <;> rfl
      exact (paid native (d := b) rfl).symm.trans ans
    · rintro rfl
      exact ⟨xs,w,RefState.initialNet_of_steps pre ▸ read,sel⟩
  · intro each k r pre f s
    have fixed {p n} (live : HistoryOracle.LiveFan r p n) (b : Bool) :
        SourceTableSemantics.Justifies (reader D) t r p n b ↔ b = compareRequests r p n := by
      obtain ⟨ps,path,_⟩ := pre.labels
      let m : PortOrigin.Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
      let f := frameOf compareRequests r p n .dupPos .dupNeg
      have edge := NativeCoverageTree.next_fire (o := compareRequests) (m := m) ((First.mem_moves ..).mpr live)
      obtain ⟨tail,perm⟩ := prefix_entries ct full halt (path.append (Trace.cons edge .nil))
      have hist : ps.reverse = r.past := by simpa [refInit] using (FixedReference.past_of_trace path).symm
      have mem : (key r p n,compareRequests r p n) ∈ (contacts [] (ps ++ [f])).map entry := by
        simp [ProducerScheduleCoverage.contacts_append,contacts,hist,f,entry,frameOf,actionOf]
      obtain ⟨id,named,exact_⟩ := each _ (perm.mem_iff.mpr (List.mem_append_left tail mem))
      rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps pre]
      exact exact_ b
    constructor
    · rintro ⟨⟨_,edge⟩,why⟩
      exact SourcePrefixReplay.switch_step edge fun b bit =>
        ((fixed (SourcePrefixReplay.fan_active edge bit) b).mp (why b bit)).symm
    · intro edge
      apply SourceTableSemantics.of_justified edge
      intro b bit
      apply (fixed (SourcePrefixReplay.fan_active edge bit) b).mpr
      cases edge
      simp only [frameOf,actionOf] at bit ⊢
      split at bit <;> cases bit <;> rfl

/-- For this entire six-application input, exact agreement needs only
    the signed entries belonging to its three inner marks. Report queries
    still use the full compiled input graph. -/
theorem all_choices_iff (D : Reports) (A : Placement) :
    SourceAllowedRuns.AgreesFrom (refInit A src) (Fires (reader D) src) (RefFire compareRequests) ↔
      ∀ e ∈ table (core A), ∃ id, e.1 = some id ∧
        ∀ b, Selects D src (compileRoot A src) id b ↔ b = e.2 := by
  obtain ⟨z,_,path,stop,_,_,perm⟩ := witness A
  apply (agrees_iff_choices closed path stop).trans
  exact ⟨fun ok e h => ok e (perm.mem_iff.mpr h),fun ok e h => ok e (perm.mem_iff.mp h)⟩

/-- Cost, retained root and the complete multiset of signed producer keys
    on every native maximal schedule at every placement. -/
theorem native_maximal (A : Placement)
    (run : MaximalRun (RefStep compareRequests) (refInit A src) out) :
    ∃ u, out = some (cost A,u) ∧ Readback.graphRoot? (graphOf u.net) = some nf ∧
      (entries u).Perm (table (core A)) ∧
      ∀ v, ResidualRequestReadback.observation.denotes u v ↔ v = nf := by
  obtain ⟨z,found,path,stop,time,root,keys⟩ := witness A
  obtain ⟨n,_,pre,all⟩ := NativeDriverBound.maximal_length closed found
  obtain ⟨fs,tr,len⟩ := pre.labels
  have number : z.past.length = n := by simp [FixedReference.past_of_trace tr,refInit,len]
  obtain ⟨u,rfl⟩ := all run
  cases run with
  | finite other halted =>
    have eq := ThreeCallsTerminal.terminal_graphs closed other halted path.steps stop
    have rd := (congrArg Readback.graphRoot? eq).trans root
    obtain ⟨ps,run',_⟩ := other.labels
    have hist : u.past.reverse = ps := by simp [FixedReference.past_of_trace run',refInit]
    have signed_ := (complete_entries closed path stop run' halted).symm.trans keys
    exact ⟨u,by rw [← number,time],rd,by simpa [entries,hist] using signed_,fun v => by
      change RetainedRoot.atRoot _ _ _ ↔ _
      simp [RetainedRoot.atRoot,rd,eq_comm]⟩

theorem report_maximal (A : Placement) {D : Reports}
    (choices : ∀ e ∈ table (core A), ∃ id, e.1 = some id ∧
      ∀ b, Selects D src (compileRoot A src) id b ↔ b = e.2)
    (run : MaximalRun (Unlabelled (Fires (reader D) src)) (refInit A src) out) :
    ∃ u, out = some (cost A,u) ∧ Readback.graphRoot? (graphOf u.net) = some nf ∧
      (entries u).Perm (table (core A)) ∧
      ∀ v, ResidualRequestReadback.observation.denotes u v ↔ v = nf :=
  native_maximal A ((SourceAllowedRuns.AgreesFrom.maximal ((all_choices_iff D A).mpr choices)).mp run)


/-- The same finite inputs suffice for source coverage and for the
    required retained observation on every reachable native halt. -/
theorem input_sound (A : Placement) {D : Reports}
    (choices : ∀ e ∈ table (core A), ∃ id, e.1 = some id ∧
      ∀ b, Selects D src (compileRoot A src) id b ↔ b = e.2) :
    EagerBodyCriterion.InputSound D A src ResidualRequestReadback.observation := by
  have same : SourceAllowedRuns.AgreesFrom (refInit A src) (Fires (reader D) src) (RefFire compareRequests) := (all_choices_iff D A).mpr choices
  constructor
  · intro fs r p n path live
    let m : PortOrigin.Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
    have edge := NativeCoverageTree.next_fire (o := compareRequests) (m := m) ((First.mem_moves ..).mpr live)
    have pre := (SourceAllowedRuns.AgreesFrom.prefixes same).mp path.steps
    have yes := (same pre).mpr edge
    exact ⟨_,yes.2 _ rfl⟩
  · intro fs z path stop
    have halt : Terminal (Unlabelled (Fires (reader D) src)) z := by
      rintro w ⟨f,⟨b,e⟩,_⟩
      exact (ref_terminal_iff (fun _ _ _ => b) _).mpr stop w ⟨f,e⟩
    obtain ⟨u,fin,_,_,read⟩ := report_maximal A choices (.finite path.steps halt)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj fin)
    exact ⟨nf,(read _).mpr rfl,(LampingProjection.lampingResult_iff closed).mpr GroupedSelfLive.normalized⟩

end S8S10.PortOrigin.GatePlacementCoverage




namespace S8S10.PortOrigin.GatePlacementCoverage

/-- The two extreme costs each determine the marks at all six application
    occurrences. Marks at other addresses remain unrestricted. -/
theorem extremes (A : Placement) :
    (24 ≤ cost A ∧ cost A ≤ 61) ∧
    (cost A = 24 ↔ core A = (true,true,true) ∧ ∀ p ∈ outer, A p = true) ∧
    (cost A = 61 ↔ core A = (false,false,false) ∧ ∀ p ∈ outer, A p = false) := by
  have bounds (c : Core) : 24 ≤ baseCost c ∧ baseCost c ≤ 58 ∧
      (baseCost c = 24 ↔ c = (true,true,true)) ∧
      (baseCost c = 58 ↔ c = (false,false,false)) := by
    rcases c with ⟨a,b,d⟩
    cases a <;> cases b <;> cases d <;> decide
  let n := outer.countP (fun p => !(A p))
  have top : n ≤ 3 := List.countP_le_length
  obtain ⟨lo,hi,min_,max_⟩ := bounds (core A)
  have spec : cost A = baseCost (core A) + n := rfl
  have zero : n = 0 ↔ ∀ p ∈ outer, A p = true := by simp [n,List.countP_eq_zero]
  have three : n = 3 ↔ ∀ p ∈ outer, A p = false := by
    change outer.countP _ = outer.length ↔ _
    simp [List.countP_eq_length]
  refine ⟨⟨by omega,by omega⟩,⟨fun h => ⟨min_.mp (by omega),zero.mp (by omega)⟩,?_⟩,
    ⟨fun h => ⟨max_.mp (by omega),three.mp (by omega)⟩,?_⟩⟩
  · rintro ⟨m,o⟩
    rw [spec,min_.mpr m,zero.mpr o]
  · rintro ⟨m,o⟩
    rw [spec,max_.mpr m,three.mpr o]
end S8S10.PortOrigin.GatePlacementCoverage
