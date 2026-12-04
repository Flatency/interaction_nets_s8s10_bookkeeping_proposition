import S8S10.LampingResidualSocketMeaning
import S8S10.LampingFrozenCompleteness

namespace S8S10.PortOrigin.LampingBindingContract

open LampingResidualSocketMeaning (meaning CompatibleChoice)
open LampingPrefixMeaning (TableChoice)
open ProducerBindingTransport (key)
open Schedule (Steps Terminal)

open Classical in
private noncomputable def fromEvidence (P : Bool → Prop) : Option Bool :=
  if P true then some true else if P false then some false else none

/-- A proof-side partial answer, obtained from the reference observations.
    The unresolved case has no default bit here. -/
noncomputable def verdict (t : Term) (r : RefState) (p n : Nat) : Option Bool :=
  fromEvidence (TableChoice t r p n) <|> ((key r p n).bind fun pair =>
    LampingContactAudit.common t r.initialNet pair <|> fromEvidence (CompatibleChoice t r p n pair))

private theorem from_evidence_some (h : fromEvidence P = some d) : P d := by
  classical
  by_cases yes : P true <;> by_cases no : P false <;> simp_all [fromEvidence]

theorem verdict_source (h : verdict t r p n = some d) :
    TableChoice t r p n d ∨ ∃ pair, key r p n = some pair ∧
      (LampingContactAudit.common t r.initialNet pair = some d ∨ CompatibleChoice t r p n pair d) := by
  cases a : fromEvidence (TableChoice t r p n) with
  | some bit =>
    have eq : bit = d := by simpa [verdict,a] using h
    exact .inl (eq ▸ from_evidence_some a)
  | none =>
    cases k : key r p n with
    | none => simp [verdict,a,k] at h
    | some pair =>
      refine .inr ⟨pair,rfl,?_⟩
      cases c : LampingContactAudit.common t r.initialNet pair with
      | some bit => exact .inl (by simpa [verdict,a,k,c] using h)
      | none => exact .inr (from_evidence_some (by simpa [verdict,a,k,c] using h))

private def accepts (default : Prop) : Option Bool → Prop
  | some d => d = true
  | none => default

private theorem from_evidence (P : Bool → Prop) (default : Prop) :
    accepts default (fromEvidence P) ↔ P true ∨ ((¬ ∃ d, P d) ∧ default) := by
  classical
  by_cases ann : P true <;> by_cases comm : P false <;>
    simp [fromEvidence,ann,comm,accepts,Bool.exists_bool] at *

private theorem alternative (default : Prop) (a b : Option Bool) :
    accepts default (a <|> b) ↔ accepts (accepts default b) a := by cases a <;> rfl

private theorem interprets (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    meaning remaining r p n ↔ accepts (remaining r p n) (verdict t r p n) := by
  rw [verdict,alternative,from_evidence]
  simp only [meaning,LampingPrefixMeaning.meaning,RefState.source_of_steps ct pre,
    Option.some.injEq,exists_eq_left',← LampingPrefixMeaning.certified_iff_reference ct]
  apply or_congr_right
  apply and_congr_right
  intro _
  simp only [LampingContactAudit.supplement,RefState.source_of_steps ct pre,Option.bind_some]
  cases h : key r p n with
  | none => simp [accepts,LampingResidualSocketMeaning.supplement,RefState.source_of_steps ct pre,h]
  | some pair =>
    cases c : LampingContactAudit.common t r.initialNet pair with
    | some bit => simp [c,accepts]
    | none =>
      simpa [c,LampingResidualSocketMeaning.supplement,RefState.source_of_steps ct pre,h] using
        (from_evidence (CompatibleChoice t r p n pair) (remaining r p n)).symm

/-- Exactly the fixed choices are independent of every completion of the
    outstanding fan cases. -/
theorem fixed_iff (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    verdict t r p n = some d ↔ ∀ rem : Paired, meaning rem r p n ↔ d = true := by
  simp only [interprets ct pre]
  cases v : verdict t r p n with
  | some bit => cases bit <;> cases d <;> simp [accepts]
  | none =>
    refine ⟨by simp,fun all => ?_⟩
    exact False.elim (((all (fun _ _ _ => False)).mpr ((all (fun _ _ _ => True)).mp trivial)))

theorem unresolved_iff (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    verdict t r p n = none ↔ ∀ rem : Paired, meaning rem r p n ↔ rem r p n := by
  simp only [interprets ct pre]
  cases v : verdict t r p n with
  | none => simp [accepts]
  | some bit =>
    refine ⟨by simp,fun all => ?_⟩
    exact False.elim (((all (fun _ _ _ => False)).mp ((all (fun _ _ _ => True)).mpr trivial)))

/-- State the public obligations with the source verdict, graph readback
    and inverse source-beta closure, retaining the candidate's full cost
    and physical refinement requirements. -/
theorem meetsSpec_iff (rem : Paired) (o : Oracle) (B : Implementation R M) (I : Interpretation R M)
    (read : Observer R M) (F : Cost.Bound) (obs : ReferenceObservation) :
    MeetsSpec (meaning rem) o B I read F obs ↔
      (∀ {A t k r p n}, t.Closed → Steps (RefStep o) k (refInit A t) r → HistoryOracle.LiveFan r p n →
        (match verdict t r p n with
         | some bit => o r p n = bit
         | none => o r p n = true ↔ rem r p n)) ∧
      (∀ {A t k r}, t.Closed → Steps (RefStep o) k (refInit A t) r → Terminal (RefStep o) r →
        ∃ v, obs.denotes r v ∧ LampingProjection.LampingResult t v) ∧
      LampingFrozenCompleteness.ExpansionClosed o ∧ CostBound o B F ∧
      ∃ sim : Refinement o B read obs,
        (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  have contact {A t k r p n} (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
      (o r p n = true ↔ meaning rem r p n) ↔ (match verdict t r p n with
      | some bit => o r p n = bit | none => o r p n = true ↔ rem r p n) := by
    rw [interprets ct pre]
    cases verdict t r p n with
    | none => rfl
    | some bit => cases bit <;> cases o r p n <;> simp [accepts]
  constructor
  · rintro ⟨base,cost,sim⟩
    exact ⟨fun ct pre live => (contact ct pre).mp (base.answers ct pre live),
      fun ct pre stop => (base.sound ct pre stop).imp fun _ h => ⟨h.1,(LampingProjection.lampingResult_iff ct).mpr h.2⟩,
      ((LampingFrozenCompleteness.adequate_of_sound_iff _ _ _ base.sound).mp base).2,cost,sim⟩
  · rintro ⟨answers,sound,expands,cost,sim⟩
    have normal {A t k r} (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (stop : Terminal (RefStep o) r) :=
      (sound ct pre stop).imp fun _ h => And.intro h.1 ((LampingProjection.lampingResult_iff ct).mp h.2)
    exact ⟨(LampingFrozenCompleteness.adequate_of_sound_iff _ _ _ normal).mpr
      ⟨fun ct pre live => (contact ct pre).mpr (answers ct pre live),expands⟩,cost,sim⟩

end S8S10.PortOrigin.LampingBindingContract
