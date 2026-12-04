import S8S10.ProducerOmegaPeriod
import S8S10.CofinalProducerSchedules

namespace S8S10.PortOrigin.ProducerOmegaCofinal

open ReferenceExamples (omega)
open FrontCopyFanHistory (compareRequests)
open OmegaAuditedOrigins (seed Shape)
open ProducerOmegaPeriod (checkpoint shapes)
open FrontCopyOmegaLoop (generation)
open ProducerHistoryMachine (Record machine)
open ProducerScheduleCoverage (events name Event)
open ProducerEventDiamond (Edge Formed)
open Schedule (Steps Trace)
open CofinalProducerSchedules (Prefix Includes Horizon)
open SourceTableSemantics (Fires Justifies)

private abbrev reader := CompleteKeyReference.reader ProducerEventFamilies.reports
private theorem closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Scoped,Term.Closed]
private abbrev base := OmegaPrefixReplay.conservative 10
private abbrev cp (k : Nat) := checkpoint (generation k) (k+1)

private theorem at_site {book : Nat → Tag → Record}
    (live : ActiveAt (cellSignature Record Empty) (ProducerHistoryMachine.decorate base.net book) i j p n) :
    i = 13 ∧ j = 22 ∧ p = .core .lam (book 13 .lam) ∧ n = .core .dupNeg (book 22 .dupNeg) := by
  obtain ⟨ij,pi,nj,positive,negative,wire⟩ := live
  obtain ⟨⟨i',a⟩,old,eq⟩ := List.mem_map.mp pi
  obtain ⟨⟨j',b⟩,other,eq'⟩ := List.mem_map.mp nj
  cases eq
  cases eq'
  have active : ActiveAt nativeSignature base.net i j a b := ⟨ij,old,other,positive,negative,wire⟩
  have onlyMove : First.moves base.net = [⟨13,22,.lam,.dupNeg⟩] := by decide +kernel
  have found := (First.mem_moves base.net ⟨i,j,a,b⟩).mpr active
  rw [onlyMove,List.mem_singleton] at found
  cases found
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem forced_on (book : Nat → Tag → Record)
    (one : Edge machine (graphOf (ProducerHistoryMachine.decorate base.net book)) e x)
    (two : Edge machine (graphOf (ProducerHistoryMachine.decorate base.net book)) f y) : e = f ∧ x = y := by
  have wf := ProducerHistoryMachine.decorate_wf base.net book [.neg]
  have declared := RepresentativeFire.PortsDeclared.of_wellFormed
    (wf.trans (reference_compiled_wellFormed closed (OmegaPrefixReplay.conservative_trace 10).steps))
  obtain ⟨a,b,c⟩ := e
  obtain ⟨m,n,d⟩ := f
  obtain ⟨i,j,p,live,rule,paid,end_⟩ := ProducerEventDiamond.lift declared one
  obtain ⟨u,v,q,active,other,cost,finish⟩ := ProducerEventDiamond.lift declared two
  obtain ⟨rfl,rfl,rfl,rfl⟩ := at_site live
  obtain ⟨rfl,rfl,rfl,rfl⟩ := at_site active
  cases Option.some.inj (rule.symm.trans other)
  have cd : c = d := paid.trans cost.symm
  exact ⟨cd ▸ rfl,end_.symm.trans finish⟩

/-- At a six-node checkpoint the copied lambda and the returning request
    form the only active pair. A competitor must take the identical event. -/
theorem forced (one : Edge machine (cp k) e x) (two : Edge machine (cp k) f y) : e = f ∧ x = y :=
  forced_on _ one two

private def LegalNames (fs : List Frame) : Prop :=
  ∀ c ∈ TraceSourceJoin.contacts [] fs, ∃ s : Shape, name c = some s.producers

private structure Stage (k : Nat) extends Prefix allLAPP omega where
  graph : graphOf (ProducerHistoryMachine.decode last) = cp k
  visible : Trace (Fires reader omega) frames seed last
  names : LegalNames frames

set_option maxRecDepth 65536 in
private def start : Stage 0 where
  frames := base.past.reverse
  last := base
  path := OmegaPrefixReplay.conservative_trace 10
  graph := rfl
  visible := ProducerEventFamilies.trace ProducerPortFamilyExamples.ten_steps
  names := by
    have list : (TraceSourceJoin.contacts [] base.past.reverse).map name =
        (shapes 0).map (fun z => some z.producers) := by decide +kernel
    intro c mem
    have where_ := List.mem_map_of_mem (f := name) mem
    rw [list] at where_
    obtain ⟨s,_,same⟩ := List.mem_map.mp where_
    exact ⟨s,same.symm⟩

private theorem extend (s : Stage k) :
    ∃ t : Stage (k+1), ∃ fs, Trace (RefFire compareRequests) fs s.last t.last ∧
      t.frames = s.frames ++ fs ∧ fs.length = 7 := by
  obtain ⟨fs,u,native,visible,graph,length,order⟩ := ProducerOmegaPeriod.period k s.path.steps s.graph
  have names : LegalNames (s.frames ++ fs) := by
    intro c mem
    have past : s.last.past = s.frames.reverse ++ [] := FixedReference.past_of_trace s.path
    rw [ProducerScheduleCoverage.contacts_append,← past] at mem
    rcases List.mem_append.mp mem with early | late
    · exact s.names _ early
    · have where_ := List.mem_map_of_mem (f := name) late
      rw [order] at where_
      obtain ⟨shape,_,same⟩ := List.mem_map.mp where_
      exact ⟨shape,same.symm⟩
  exact ⟨⟨⟨s.frames++fs,u,s.path.append native⟩,graph,s.visible.append visible,names⟩,fs,native,rfl,length⟩

private noncomputable def stage : (k : Nat) → Stage k
  | 0 => start
  | k+1 => (extend (stage k)).choose

noncomputable def prefixAt (k : Nat) : Prefix allLAPP omega := (stage k).toPrefix

private theorem append_events (path : Trace (RefFire compareRequests) xs seed r) (ys : List Frame) :
    events [] (xs ++ ys) = events [] xs ++ events r.past ys := NativeProducerJoin.events_append path ys

private theorem first_step {E : α → β → α → Prop} (path : Trace E (a::as) s u) :
    ∃ t, E s a t ∧ Trace E as t u := by cases path with | cons e tail => exact ⟨_,e,tail⟩

private theorem after_checkpoint (k : Nat) {ys : List Event}
    (other : Trace (Edge machine) ys (cp k) y) (nonempty : ys ≠ []) :
    ∃ us vs z, Trace (Edge machine) us (cp (k+1)) z ∧
      ((events [] (stage (k+1)).frames) ++ us).Perm (events [] (stage k).frames ++ ys ++ vs) ∧ us.length < ys.length := by
  obtain ⟨fs,path,app,size⟩ := (extend (stage k)).choose_spec
  change Trace (RefFire compareRequests) fs (stage k).last (stage (k+1)).last at path
  change (stage (k+1)).frames = _ at app
  have main := ProducerScheduleCoverage.detailed closed (stage k).path.steps path
  have wf : Formed [.neg] (graphOf (ProducerHistoryMachine.decode (stage k).last)) := ⟨_,rfl,(ProducerHistoryMachine.decorate_wf ..).trans
    (reference_compiled_wellFormed closed (stage k).path.steps)⟩
  rw [(stage k).graph,(stage (k+1)).graph] at main
  rw [(stage k).graph] at wf
  generalize eq : events (stage k).last.past fs = xs at main
  have length : xs.length = 7 := by rw [←eq,NativeProducerJoin.events_length,size]
  rw [app,append_events (stage k).path,eq]
  cases xs with
  | nil => contradiction
  | cons a xs' =>
    obtain ⟨m,head,rest⟩ := first_step main
    cases ys with
    | nil => contradiction
    | cons b ys' =>
      obtain ⟨n,step,tail⟩ := first_step other
      obtain ⟨rfl,rfl⟩ := forced head step
      have formed := (ProducerEventDiamond.formedTrace (Trace.cons head .nil) wf).choose
      obtain ⟨z,us,vs,left,_,perm,small,_⟩ := ProducerEventDiamond.machine_join formed rest tail
      refine ⟨us,vs,z,left,?_,by simp; omega⟩
      simpa only [List.append_assoc,List.cons_append] using ((perm.cons a).append_left (events [] (stage k).frames))

private theorem absorb (h k : Nat) {ys : List Event} (rest : Trace (Edge machine) ys (cp k) y)
    (limit : ys.length ≤ h) :
    ∃ extra, (events [] (stage (k+h)).frames).Perm (events [] (stage k).frames ++ ys ++ extra) := by
  induction h generalizing k y ys with
  | zero =>
    have empty : ys = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],by simp [empty]⟩
  | succ h ih =>
    by_cases empty : ys = []
    · obtain ⟨fs,path,app,_⟩ := (extend (stage (k+h))).choose_spec
      change (stage ((k+h)+1)).frames = _ at app
      obtain ⟨tail,perm⟩ := ih k rest (by simp [empty])
      refine ⟨tail ++ events (stage (k+h)).last.past fs,?_⟩
      rw [show k+(h+1) = k+h+1 by omega,app,append_events (stage (k+h)).path]
      simpa only [List.append_assoc] using perm.append_right (events (stage (k+h)).last.past fs)
    · obtain ⟨us,vs,z,more,perm,short⟩ := after_checkpoint k rest empty
      obtain ⟨ext,finish⟩ := ih (k+1) more (by omega)
      refine ⟨vs++ext,?_⟩
      rw [show k+(h+1) = (k+1)+h by omega]
      exact finish.trans (by simpa only [List.append_assoc] using perm.append_right ext)

/-- The physical event multiset by time 10+7h includes every finite native
    prefix with at most h events, including steps unrelated to readback. -/
theorem horizon (h : Nat) : Horizon (prefixAt h) h := by
  intro fs u alternate limit
  have donor := NativeProducerJoin.detailed closed (stage 0).path alternate
  obtain ⟨left,right,l,r,extra,_,_,permutation,bounded,_⟩ := donor
  have work := ProducerScheduleCoverage.detailed closed (stage 0).path.steps extra
  rw [(stage 0).graph] at work
  obtain ⟨ys,finish⟩ := absorb h 0 work (Nat.le_trans bounded.length_le
    (by simpa only [NativeProducerJoin.events_length] using limit))
  rw [Nat.zero_add] at finish
  rw [append_events (stage 0).path,append_events alternate] at permutation
  exact ⟨events u.past right ++ ys,finish.trans (by simpa only [List.append_assoc] using permutation.append_right ys)⟩

theorem nested (k : Nat) : CofinalProducerSchedules.Extends (prefixAt k) (prefixAt (k+1)) := by
  obtain ⟨fs,path,app,_⟩ := (extend (stage k)).choose_spec
  exact ⟨fs,path,app⟩

theorem frame_count (k : Nat) : (prefixAt k).frames.length = 10+7*k := by
  change (stage k).frames.length = _
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    obtain ⟨fs,_,app,size⟩ := (extend (stage k)).choose_spec
    change (stage (k+1)).frames = _ at app
    rw [app,List.length_append,ih,size,Nat.mul_succ,Nat.add_assoc]

theorem visible (k : Nat) : Trace (Fires reader omega) (prefixAt k).frames seed (prefixAt k).last := (stage k).visible

/-- Fire the waiting pair once in the competing reference schedule and use
    the horizon to find its producers on the single sequence of checkpoints. -/
theorem classify (pre : Steps (RefStep compareRequests) j seed r) (live : HistoryOracle.LiveFan r p n) :
    ∃ s : Shape, ProducerBindingTransport.key r p n = some s.producers := by
  obtain ⟨fs,path,_⟩ := pre.labels
  let m : PortOrigin.Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  let f := frameOf compareRequests r p n .dupPos .dupNeg
  have fire : RefFire compareRequests r f (NativeCoverageTree.next compareRequests r m) :=
    NativeCoverageTree.next_fire ((First.mem_moves r.net m).mpr live)
  have both := path.append (.cons fire .nil)
  have subset := (horizon _ both (Nat.le_refl _)).keys both (prefixAt (fs++[f]).length).path
  have past : fs.reverse ++ [] = r.past := (FixedReference.past_of_trace path).symm
  have mem : ProducerBindingTransport.key r p n ∈ CofinalProducerSchedules.Keys (fs++[f]) := by
    simp [CofinalProducerSchedules.Keys,ProducerScheduleCoverage.contacts_append,past,TraceSourceJoin.contacts,
      f,frameOf,actionOf,name]
  obtain ⟨c,atC,same⟩ := List.mem_map.mp (subset _ mem)
  obtain ⟨shape,found⟩ := (stage (fs++[f]).length).names c atC
  exact ⟨shape,same.symm.trans found⟩

theorem waiting (pre : Steps (RefStep compareRequests) j seed r) (live : HistoryOracle.LiveFan r p n) :
    ∀ b, Justifies reader omega r p n b ↔ b = compareRequests r p n := by
  obtain ⟨s,shape⟩ := classify pre live
  obtain ⟨nm,here,code,_⟩ := ProducerOmegaPeriod.actual_name pre live shape
  obtain ⟨k,member⟩ : ∃ k, s ∈ shapes k := by
    cases s with
    | crossing k => exact ⟨k,by simp [shapes]⟩
    | operand k c => exact ⟨k,by cases c <;> simp [shapes]⟩
  obtain ⟨_,_,_,_,_,nm',_,_,_,_,other,_,uniform⟩ := ProducerOmegaPeriod.all_generations k s member
  cases Option.some.inj (code.symm.trans other)
  have actual : s.choice = some (compareRequests r p n) := by
    obtain ⟨pos,neg⟩ := ProducerBindingTransport.key_iff.mp shape
    cases s with
    | crossing h =>
      have loc := OmegaDynamicCoverage.locate_iff.mpr ⟨RefState.source_of_steps closed pre,live,pos,neg⟩
      rw [(OmegaDynamicCoverage.observed closed pre loc).2.2.2]
      rfl
    | operand h c =>
      have coords := OmegaFrozenHistory.coordinates_iff.mpr ⟨pos,neg⟩
      have picked := (OmegaFrozenHistory.query_iff (moves := List.replicate h []) (bit := true) pre live coords).mpr
        ⟨rfl,rfl,rfl⟩
      rw [(FanBindingSearch.agreement closed pre ⟨_,picked⟩).2]
      cases c <;> rfl
  intro b
  constructor
  · rintro ⟨xs,w,reported⟩
    exact Option.some.inj (((uniform pre here _ _ _).mp reported).2.2.symm.trans actual)
  · rintro rfl
    exact ⟨_,_,(uniform pre here _ _ _).mpr ⟨rfl,rfl,actual⟩⟩

theorem agreement :
    SourceAllowedRuns.AgreesFrom seed (Fires reader omega) (RefFire compareRequests) := by
  intro k r pre f u
  constructor
  · rintro ⟨⟨_,edge⟩,just⟩
    exact SourcePrefixReplay.switch_step edge fun b bit =>
      ((waiting pre (SourcePrefixReplay.fan_active edge bit) b).mp (just b bit)).symm
  · intro edge
    exact SourceTableSemantics.of_justified edge fun b bit =>
      (waiting pre (SourcePrefixReplay.fan_active edge bit) b).mpr (SourceTableReference.recorded edge bit).symm

theorem all_schedules :
    ∀ {fs u}, Trace (Fires reader omega) fs seed u ↔ Trace (RefFire compareRequests) fs seed u :=
  fun {_ _} => agreement.traces .nil

theorem all_maximal_diverge :
    Schedule.InfiniteRun (Schedule.Unlabelled (Fires reader omega)) seed ∧
    ∀ {out}, Schedule.MaximalRun (Schedule.Unlabelled (Fires reader omega)) seed out → out = none :=
  ⟨ProducerOmegaPeriod.infinite,fun run => FrontCopyOmegaLoop.reference_all_diverge.2 (agreement.maximal.mp run)⟩

end S8S10.PortOrigin.ProducerOmegaCofinal
