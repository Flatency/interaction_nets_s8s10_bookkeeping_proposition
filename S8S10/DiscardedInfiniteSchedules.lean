import S8S10.DiscardedHaltSpectrum
import S8S10.FiniteScheduleEnumeration

namespace S8S10.PortOrigin.DiscardedInfiniteSchedules

open Schedule (Steps Trace InfiniteRun Unlabelled)
open LampingReferenceTraces (AnyFire)
open DiscardedArgumentReference (closed overhead)
open DiscardedSourceHistories (program)
open NativeCoverageTree (next)

abbrev Raw := Unlabelled AnyFire

private def successors (r : RefState) := (First.moves r.net).flatMap fun m =>
  [next (FixedReference.oracle false) r m,next (FixedReference.oracle true) r m]

private theorem successor_iff (r s : RefState) : Raw r s ↔ s ∈ successors r := by
  constructor
  · rintro ⟨f,o,e⟩
    obtain ⟨m,mem,_,rfl⟩ := FiniteScheduleEnumeration.fire_iff.mp e
    refine List.mem_flatMap.mpr ⟨m,mem,?_⟩
    cases h : o r m.i m.j <;> simp [next,frameOf,FixedReference.oracle,h]
  · intro h
    obtain ⟨m,mem,which⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp which with rfl | last
    · exact ⟨_,_,NativeCoverageTree.next_fire (o := FixedReference.oracle false) mem⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨_,_,NativeCoverageTree.next_fire (o := FixedReference.oracle true) mem⟩

def Unbounded (s : RefState) : Prop := ∀ bound : Nat, ∃ n z, Steps Raw n s z ∧ bound < n

/-- A finitely branching native run tree has an infinite branch precisely
    when it has arbitrarily long finite paths, with both fan choices admitted. -/
theorem infinite_iff (s : RefState) : InfiniteRun Raw s ↔ Unbounded s := by
  classical
  constructor
  · intro path k
    obtain ⟨z,steps⟩ := path.prefixOfLength (k+1)
    exact ⟨_,z,steps,Nat.lt_succ_self _⟩
  · intro long
    have advance {r} (infinite : Unbounded r) : ∃ u, Raw r u ∧ Unbounded u := by
      apply Classical.byContradiction
      intro no
      have bounded (u : RefState) (mem : u ∈ successors r) :
          ∃ m, ∀ {k z}, Steps Raw k u z → k ≤ m := by
        have small : ¬ Unbounded u := fun big => no ⟨_,(successor_iff ..).mpr mem,big⟩
        obtain ⟨m,out⟩ := Classical.not_forall.mp small
        exact ⟨m,fun {k z} trace => Nat.le_of_not_gt (fun above => out ⟨k,z,trace,above⟩)⟩
      have uniform (xs : List RefState) (ok : ∀ u ∈ xs, u ∈ successors r) :
          ∃ m, ∀ u ∈ xs, ∀ {k z}, Steps Raw k u z → k ≤ m := by
        induction xs with
        | nil => exact ⟨0,by simp⟩
        | cons u xs ih =>
          obtain ⟨m,first⟩ := bounded u (ok _ List.mem_cons_self)
          obtain ⟨n,rest⟩ := ih (fun y h => ok y (List.mem_cons_of_mem _ h))
          refine ⟨max m n,fun y hy k z path => ?_⟩
          rcases List.mem_cons.mp hy with rfl | mem
          · exact Nat.le_trans (first path) (Nat.le_max_left ..)
          · exact Nat.le_trans (rest y mem path) (Nat.le_max_right ..)
      obtain ⟨m,all_⟩ := uniform (successors r) (fun _ h => h)
      obtain ⟨n,z,path,len⟩ := infinite (m+1)
      cases path with
      | nil => omega
      | cons one tail =>
        have bound := all_ _ ((successor_iff ..).mp one) tail
        omega
    let grow (r : {u // Unbounded u}) : {u // Unbounded u} := ⟨_,(advance r.property).choose_spec.2⟩
    let seq : Nat → {u // Unbounded u} := Nat.rec ⟨s,long⟩ (fun _ r => grow r)
    exact ⟨fun n => (seq n).val,rfl,fun n => (advance (seq n).property).choose_spec.1⟩

/-- An infinite raw path, including all concrete chronological frames,
    is realizable by a single history-dependent native oracle. -/
theorem one_oracle (s : RefState) : InfiniteRun Raw s ↔ ∃ o, InfiniteRun (RefStep o) s := by
  classical
  constructor
  · rintro ⟨path,start,steps⟩
    let f (k : Nat) := (steps k).choose
    let o (k : Nat) := ((steps k).choose_spec).choose
    have edge (k : Nat) : RefFire (o k) (path k) (f k) (path (k+1)) := ((steps k).choose_spec).choose_spec
    have nextSize (k : Nat) : (path (k+1)).past.length = (path k).past.length+1 := by
      have frame {o r f z} (h : RefFire o r f z) : z.past = f :: r.past := by cases h; rfl
      rw [frame (edge k),List.length_cons]
    have size (k) : (path k).past.length = s.past.length+k := by
      induction k with
      | zero => simp [start]
      | succ k ih => rw [nextSize,ih,Nat.add_assoc]
    let oracle : Oracle := fun r _ _ => (f (r.past.length - s.past.length)).action.pairing.getD false
    refine ⟨oracle,path,start,fun k => ⟨f k,SourcePrefixReplay.switch_step (edge k) ?_⟩⟩
    intro d bit
    simp [oracle,size,bit]
  · rintro ⟨o,path,start,steps⟩
    exact ⟨path,start,fun k => (steps k).elim fun f edge => ⟨f,o,edge⟩⟩

/-- Arbitrarily long body schedules remain so in the wrapper; arbitrarily
    long wrapper schedules must contain arbitrarily long body schedules,
    since the eraser block pays at most its initial wire count. -/
theorem unbounded_iff (cb : b.Closed) (ca : a.Closed) :
    Unbounded (refInit allLAPP (program b a)) ↔ Unbounded (refInit allLAPP b) := by
  constructor
  · intro big m
    obtain ⟨n,z,path,len⟩ := big (overhead a + m)
    obtain ⟨fs,raw,count⟩ := path.labels
    obtain ⟨o,native⟩ := FiniteNativeReplay.raw_iff.mp raw
    obtain ⟨one,two⟩ := FrozenHeadSchedule.reference o (closed cb ca)
    rcases (one.trace two).mp native with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨tail,rfl,run⟩
    · simp [overhead] at count len; omega
    · simp [overhead] at count len; omega
    · obtain ⟨v⟩ := DiscardedScheduleProjection.«prefix» cb ca run
      have limit := v.deadBound
      have total := v.totalLength
      have wires := FrozenGarbage.source_cost ca
      refine ⟨_,v.body,(LampingReferenceTraces.forget v.bodyTrace).steps,?_⟩
      simp only [List.length_cons] at count
      unfold overhead at len
      omega
  · intro small m
    obtain ⟨n,z,body,len⟩ := small m
    obtain ⟨fs,input,count⟩ := body.labels
    obtain ⟨pre,tail,z',run,_,views,_⟩ := DiscardedArgumentReference.native cb ca input
    have size : tail.length = fs.length := by simpa using congrArg List.length views
    exact ⟨_,z',run.steps,by simp only [List.length_append]; omega⟩

/-- This equivalence quantifies over native choices before fixing a source
    report. The oracle witnesses on the two sides can have different logs. -/
theorem diverges_iff (cb : b.Closed) (ca : a.Closed) :
    (∃ o, InfiniteRun (RefStep o) (refInit allLAPP (program b a))) ↔
      ∃ o, InfiniteRun (RefStep o) (refInit allLAPP b) := by
  rw [← one_oracle,← one_oracle,infinite_iff,infinite_iff,unbounded_iff cb ca]

end S8S10.PortOrigin.DiscardedInfiniteSchedules
