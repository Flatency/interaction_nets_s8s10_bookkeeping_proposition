import S8S10.FinitePortCompletion

namespace S8S10.PortOrigin.FinitePortCertificateScope

open FiniteSourceHistory (run redexAddresses initial)
open FinitePortCompletion (check)
open Development (Marked)
open Source (Addr)

private theorem bounded (ok : check test ps s n = true) (ran : run s xs = some u) : xs.length ≤ n := by
  induction n generalizing s ps xs with
  | zero =>
    obtain ⟨_,dead⟩ := Bool.and_eq_true_iff.mp ok
    cases xs with
    | nil => exact Nat.zero_le _
    | cons q qs =>
      obtain ⟨v,go,_⟩ := Option.bind_eq_some_iff.mp ran
      have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨v,go⟩
      simp [List.isEmpty_iff.mp dead] at mem
  | succ n ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons q qs =>
      obtain ⟨v,go,more⟩ := Option.bind_eq_some_iff.mp ran
      have next := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 q
        (FiniteSourceHistory.mem_redexAddresses.mpr ⟨v,go⟩)
      simp only [go,Option.all_some] at next
      exact Nat.succ_le_succ (ih next more)

/-- A successful scan means exactly that the budget bounds all source
    histories and that each actual history passes its script-sensitive test. -/
theorem exact_depth (test : List Addr → Marked → Bool) (ps : List Addr) (s : Marked) (n : Nat) :
    check test ps s n = true ↔ FiniteSourceHistory.check (fun _ => true) n s = true ∧
      ∀ {xs u}, run s xs = some u → test (ps ++ xs) u = true := by
  constructor
  · intro ok
    exact ⟨SourceExhaustion.check_iff_scripts.mpr (bounded ok),fun leg => FinitePortCompletion.check_sound ok leg⟩
  · rintro ⟨bound,all_⟩
    have lengths : ∀ {xs u}, run s xs = some u → xs.length ≤ n :=
      fun ran => SourceExhaustion.check_iff_scripts.mp bound ran
    clear bound
    induction n generalizing ps s with
    | zero =>
      apply Bool.and_eq_true_iff.mpr
      refine ⟨by simpa using all_ (xs := []) rfl,List.isEmpty_iff.mpr ?_⟩
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q mem
      obtain ⟨u,go⟩ := FiniteSourceHistory.mem_redexAddresses.mp mem
      have no := lengths (xs := [q]) (u := u) (by simp [run,go])
      contradiction
    | succ n ih =>
      apply Bool.and_eq_true_iff.mpr
      refine ⟨by simpa using all_ (xs := []) rfl,List.all_eq_true.mpr ?_⟩
      intro q mem
      obtain ⟨v,go⟩ := FiniteSourceHistory.mem_redexAddresses.mp mem
      simp only [go,Option.all_some]
      apply ih
      · intro xs u path
        simpa using all_ (xs := q::xs) (u := u) (by simp [run,go,path])
      · intro xs u path
        exact Nat.le_of_succ_le_succ (lengths (xs := q::xs) (u := u) (by simp [run,go,path]))

theorem finite_certificate (test : List Addr → Marked → Bool) (ps : List Addr) (s : Marked) :
    (∃ n, check test ps s n = true) ↔
      (¬ Schedule.InfiniteRun Term.Beta s.erase) ∧ ∀ {xs u}, run s xs = some u → test (ps ++ xs) u = true := by
  constructor
  · rintro ⟨n,ok⟩
    obtain ⟨lim,all_⟩ := (exact_depth ..).mp ok
    exact ⟨(SourceExhaustion.exists_check_iff s).mp ⟨n,lim⟩,all_⟩
  · rintro ⟨finite,all_⟩
    obtain ⟨n,lim⟩ := (SourceExhaustion.exists_check_iff s).mpr finite
    exact ⟨n,(exact_depth ..).mpr ⟨lim,all_⟩⟩

end S8S10.PortOrigin.FinitePortCertificateScope
