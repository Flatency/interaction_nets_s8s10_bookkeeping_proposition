import S8S10.CompiledDemandPhase
import S8S10.DemandPhaseFire
import S8S10.DemandPhaseRead
import S8S10.ReferenceCertificate

namespace S8S10.DemandPhase

/-- The phase annotation is a reachable-state invariant for every placement
    and every sequence of fan answers. It lives entirely on the proof side. -/
theorem reachable (closed : t.Closed) (run : Schedule.Steps (RefStep o) k (refInit A t) r) :
    Colored r.net :=
  let wf := compileRoot_wellFormed A t closed
  colored_steps run (compiled A closed) (ReachableNodeIds.of_wellFormed wf) (ReachableSlots.of_wf wf)

/-- Every successful read at a globally stopped reference state is beta
    normal, including conservative compilation and arbitrary mixed placements. -/
theorem terminal_normal (closed : t.Closed) (run : Schedule.Steps (RefStep o) k (refInit A t) r)
    (halt : Schedule.Terminal (RefStep o) r) (read : ReadsRoot r.net v) : v.normal = true :=
  normal_of_colored (reachable closed run) ((ref_terminal_iff o r).mp halt) read

/-- At a readable terminal, preservation of beta conversion suffices to
    recover a directed source reduction, and hence a finite source witness. -/
theorem certificate_iff_conversion (closed : t.Closed)
    (run : Schedule.Steps (RefStep o) k (refInit A t) r)
    (halt : Schedule.Terminal (RefStep o) r) (read : ReadsRoot r.net v) :
    (∃ moves, ReferenceCertificate.check r moves = some v) ↔ Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  rw [ReferenceCertificate.exists_check_iff closed run,Term.churchRosser]
  constructor
  · rintro ⟨_,_,h,_⟩
    exact ⟨_,h,.refl _⟩
  · rintro ⟨u,tu,vu⟩
    have normal := terminal_normal closed run halt read
    have eq : v = u := by
      cases vu with
      | refl => rfl
      | step edge _ => exact False.elim ((Term.normal_iff_no_beta _).mp normal _ edge)
    exact ⟨halt,read,eq ▸ tu,normal⟩

/-- The public reference obligation can use conversion instead of a source
    reduction script. NFRC traversal and global terminality supply normality. -/
theorem adequate_iff_conversion (meaning : Paired) (o : Oracle) :
    ReferenceAdequate meaning o ↔ Answers meaning o ∧
      (∀ {A t k r}, t.Closed → Schedule.Steps (RefStep o) k (refInit A t) r →
        Schedule.Terminal (RefStep o) r →
        ∃ v, ReadsRoot r.net v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) →
        ∃ k r, Schedule.Steps (RefStep o) k (refInit allLAPP t) r ∧ Schedule.Terminal (RefStep o) r) := by
  rw [ReferenceCertificate.adequate_iff]
  constructor
  · rintro ⟨answers,certifies,complete⟩
    refine ⟨answers,?_,complete⟩
    intro A t k r ht run halt
    obtain ⟨moves,v,cert⟩ := certifies ht run halt
    have read := ((ReferenceCertificate.exists_check_iff ht run).mp ⟨moves,cert⟩).2.1
    exact ⟨v,read,(certificate_iff_conversion ht run halt read).mp ⟨moves,cert⟩⟩
  · rintro ⟨answers,sound,complete⟩
    refine ⟨answers,?_,complete⟩
    intro A t k r ht run halt
    obtain ⟨v,read,eq⟩ := sound ht run halt
    obtain ⟨moves,cert⟩ := (certificate_iff_conversion ht run halt read).mpr eq
    exact ⟨moves,v,cert⟩

end S8S10.DemandPhase
