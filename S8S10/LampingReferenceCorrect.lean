import S8S10.LampingReadingSpec
import S8S10.LampingFanRoutes

namespace S8S10.PortOrigin.LampingReadingSpec

open Schedule (Steps Terminal)

/-- Test proposed Lamping indices against all the source readings of
    this native contact. Crosses is reachability through the isolated
    indexed fan pair, with existential endpoint contexts. -/
theorem indexed_contact_iff (i j : Nat) :
    LampingContactReadings.Allows t r p n (decide (i = j)) ↔
      ∀ xs, LampingContactReadings.Observed t r p n xs →
        ∀ x y, (xs x y).isSome = true →
          (BindingChoice.binding xs x y ↔ LampingFanRoutes.Crosses i j x y) := by
  constructor
  · intro allowed xs read x y resolved
    exact (allowed xs read x y resolved).symm.trans (LampingFanRoutes.native_support i j x y)
  · intro aligns xs read
    exact LampingFanRoutes.fit_of_routes (aligns xs read)

/-- The reference obligations in source language terms. The observer may
    use the final reference history to interpret residual sharing. -/
structure ReferenceCorrect (o : Oracle) (obs : ReferenceObservation) : Prop where
  contacts : Respects o
  sound : ∀ {A t k r}, t.Closed → Steps (RefStep o) k (refInit A t) r → Terminal (RefStep o) r →
    ∃ v, obs.denotes r v ∧ t.NormalFormOf v
  frozenComplete : ∀ {t v}, t.Closed → t.NormalFormOf v →
    ∃ k r, Steps (RefStep o) k (refInit allLAPP t) r ∧ Terminal (RefStep o) r ∧ obs.denotes r v

/-- Finite Lamping readback and inverse closure for one leftmost source
    beta suffice to express exactly the same reference contract. -/
theorem referenceCorrect_iff (o : Oracle) (obs : ReferenceObservation) : ReferenceCorrect o obs ↔
    Respects o ∧
    (∀ {A t k r}, t.Closed → Steps (RefStep o) k (refInit A t) r → Terminal (RefStep o) r →
      ∃ v, obs.denotes r v ∧ LampingProjection.LampingResult t v) ∧
    LampingFrozenCompleteness.ExpansionClosed o := by
  constructor
  · intro h
    refine ⟨h.contacts,fun ct pre stop => (h.sound ct pre stop).imp
      (fun _ seen => ⟨seen.1,(LampingProjection.lampingResult_iff ct).mpr seen.2⟩),?_⟩
    intro t u ct cut halted
    obtain ⟨k,r,pre,stop⟩ := halted
    have beta := Term.nextBeta_sound cut
    obtain ⟨v,_,nf⟩ := h.sound (beta.scoped ct) pre stop
    obtain ⟨n,s,path,halt,_⟩ := h.frozenComplete ct (show t.NormalFormOf v from ⟨.step beta nf.1,nf.2⟩)
    exact ⟨n,s,path,halt⟩
  · rintro ⟨contacts,result,expands⟩
    have sound {A t k r} (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (stop : Terminal (RefStep o) r) :=
      (result ct pre stop).imp fun _ seen => And.intro seen.1 ((LampingProjection.lampingResult_iff ct).mp seen.2)
    refine ⟨contacts,sound,?_⟩
    intro t v ct nf
    obtain ⟨k,r,pre,stop⟩ := LampingFrozenCompleteness.halts_of_expansion expands ct nf
    obtain ⟨w,reads,wnf⟩ := sound ct pre stop
    exact ⟨k,r,pre,stop,wnf.unique nf ▸ reads⟩

theorem meets_iff_reference {B : Implementation R M} {read : Observer R M} :
    Meets o B I read F obs ↔ ReferenceCorrect o obs ∧ CostBound o B F ∧
      ∃ sim : Refinement o B read obs,
        (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  rw [referenceCorrect_iff]
  simp only [Meets,and_assoc]

end S8S10.PortOrigin.LampingReadingSpec
