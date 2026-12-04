import S8S10.FiniteSourceHistory
import S8S10.AffineBeta

namespace S8S10.PortOrigin.SourceExhaustion

open Development (Marked)
open Source (Addr)
open FiniteSourceHistory (run step check successors mem_successors)
open Schedule (Steps InfiniteRun)

/-- A successful check certifies the whole tree down to terminal leaves.
    Its fuel bounds every legal script, for any acceptance predicate. -/
theorem length_of_check (ok : check accept fuel s = true) (leg : run s xs = some u) :
    xs.length ≤ fuel := by
  induction fuel generalizing s xs with
  | zero =>
    obtain ⟨_,done_⟩ := Bool.and_eq_true_iff.mp ok
    cases xs with
    | nil => exact Nat.zero_le _
    | cons p ps =>
      obtain ⟨v,h,_⟩ := Option.bind_eq_some_iff.mp leg
      have mem := mem_successors.mpr ⟨p,h⟩
      simp [List.isEmpty_iff.mp done_] at mem
  | succ fuel ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons p ps =>
      obtain ⟨v,h,tail⟩ := Option.bind_eq_some_iff.mp leg
      exact Nat.succ_le_succ (ih (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 v
        (mem_successors.mpr ⟨p,h⟩)) tail)

theorem check_iff_scripts {s : Marked} {fuel : Nat} :
    check (fun _ => true) fuel s = true ↔
      ∀ {xs u}, run s xs = some u → xs.length ≤ fuel := by
  refine ⟨fun ok _ _ => length_of_check ok,?_⟩
  intro bound
  induction fuel generalizing s with
  | zero =>
    simp only [check,Bool.true_and,List.isEmpty_iff]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u mem
    obtain ⟨p,edge⟩ := mem_successors.mp mem
    have tooLong := bound (xs := [p]) (u := u) (by simp [run,edge])
    contradiction
  | succ fuel ih =>
    simp only [check,Bool.true_and,List.all_eq_true]
    intro u mem
    obtain ⟨p,edge⟩ := mem_successors.mp mem
    apply ih
    intro xs v tail
    exact Nat.le_of_succ_le_succ (bound (xs := p :: xs) (u := v) (by simp [run,edge,tail]))

/-- Replay and erasure preserve the number of contextual contractions. -/
theorem beta_of_run (leg : run s xs = some u) : Steps Term.Beta xs.length s.erase u.erase := by
  induction xs generalizing s with
  | nil => cases leg; exact .nil
  | cons p ps ih =>
    obtain ⟨v,edge,rest⟩ := Option.bind_eq_some_iff.mp leg
    exact .cons (FiniteSourceHistory.step_beta edge) (ih rest)

/-- Lift a complete finite β schedule from any starting marking. -/
theorem run_of_beta (s : Marked) (path : Steps Term.Beta n s.erase t) :
    ∃ xs u, run s xs = some u ∧ xs.length = n ∧ u.erase = t := by
  generalize eq : s.erase = v at path
  induction path generalizing s with
  | nil => exact ⟨[],s,rfl,rfl,eq⟩
  | cons edge _ ih =>
    obtain ⟨p,u,fire,marked⟩ := FiniteSourceHistory.lift_beta s (eq ▸ edge)
    obtain ⟨xs,z,rest,len,last⟩ := ih u marked
    exact ⟨p :: xs,z,by simp [run,fire,rest],by simp [len],last⟩

theorem check_iff_beta {s : Marked} {fuel : Nat} :
    check (fun _ => true) fuel s = true ↔
      ∀ {n t}, Steps Term.Beta n s.erase t → n ≤ fuel := by
  rw [check_iff_scripts]
  constructor
  · intro bound n t path
    obtain ⟨xs,u,leg,rfl,_⟩ := run_of_beta s path
    exact bound leg
  · intro bound xs u leg
    exact bound (beta_of_run leg)

private def Bounded (s : Marked) := ∃ k, check (fun _ => true) k s = true

/-- Take the maximum of finitely many bounds on legal continuations. -/
private theorem uniform (ts : List Marked) (each : ∀ u ∈ ts, Bounded u) :
    ∃ k, ∀ u ∈ ts, check (fun _ => true) k u = true := by
  induction ts with
  | nil => exact ⟨0,by simp⟩
  | cons u us ih =>
    obtain ⟨m,first⟩ := each u (by simp)
    obtain ⟨n,later⟩ := ih (fun v mem => each v (List.mem_cons_of_mem _ mem))
    refine ⟨max m n,fun v mem => check_iff_scripts.mpr (fun leg => ?_)⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.le_trans (length_of_check first leg) (Nat.le_max_left ..)
    · exact Nat.le_trans (length_of_check (later v rest) leg) (Nat.le_max_right ..)

/-- An unbounded root has an unbounded immediate successor because the
    list of redex addresses in a finite source term is finite. -/
private theorem unbounded_successor {s : Marked} (unbounded : ¬ Bounded s) :
    ∃ u, u ∈ successors s ∧ ¬ Bounded u := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨k,all⟩ := uniform (successors s) (fun u mem =>
    Classical.byContradiction (fun bad => no ⟨u,mem,bad⟩))
  exact unbounded ⟨k+1,by simpa [check] using all⟩

/-- When every fuel is exhausted with a live frontier, recursively choose a
    successor with the same property, then erase that infinite marked path. -/
theorem exists_check_iff (s : Marked) :
    (∃ k, check (fun _ => true) k s = true) ↔ ¬ InfiniteRun Term.Beta s.erase := by
  constructor
  · rintro ⟨k,ok⟩ inf
    obtain ⟨_,path⟩ := inf.prefixOfLength (k+1)
    have := check_iff_beta.mp ok path
    omega
  · intro finite
    classical
    apply Classical.byContradiction
    intro bad
    let U := {v : Marked // ¬ Bounded v}
    have next (v : U) : ∃ u : U, Term.Beta v.val.erase u.val.erase := by
      obtain ⟨u,mem,unbounded⟩ := unbounded_successor v.property
      obtain ⟨_,edge⟩ := mem_successors.mp mem
      exact ⟨⟨u,unbounded⟩,FiniteSourceHistory.step_beta edge⟩
    let branch : Nat → U := Nat.rec ⟨s,bad⟩ (fun _ v => (next v).choose)
    exact finite ⟨fun n => (branch n).val.erase,rfl,fun n => (next (branch n)).choose_spec⟩

/-- The affine size decrease certifies this concrete depth even on open terms. -/
theorem affine_check {s : Marked} (aff : s.erase.Affine) :
    check (fun _ => true) ((s.erase.treeSize - 1) / 3) s = true := by
  apply check_iff_beta.mpr
  intro n t path
  have := aff.beta_steps_bound path
  have := Term.treeSize_pos t
  omega

end S8S10.PortOrigin.SourceExhaustion
