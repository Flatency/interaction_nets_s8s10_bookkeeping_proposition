import S8S10.LampingLinearPrefix
import S8S10.LampingBindingContract

namespace S8S10.PortOrigin.LampingLinearContract

open ProducerBindingTransport (key)
open LampingPrefixMeaning (Fits)
open Schedule (Steps Terminal)

/-- The new witness must also fit every cell already read by either earlier
    reference interpretation, even if that earlier table was incomplete. -/
def Evidence (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  ∃ pair, key r p n = some pair ∧ LampingLinearPrefix.Certified t r.initialNet pair d ∧
    (∀ xs, LampingPrefixMeaning.ReferenceTable t r p n xs → Fits xs d) ∧
    (∀ xs, LampingResidualSocketMeaning.Observed t r.initialNet pair xs → Fits xs d)

theorem Evidence.unique (a : Evidence t r p n d) (b : Evidence t r p n e) : d = e := by
  obtain ⟨pair,one,left,_⟩ := a
  obtain ⟨_,two,right,_⟩ := b
  cases Option.some.inj (one.symm.trans two)
  exact left.unique right

open Classical in
private noncomputable def extra (t : Term) (r : RefState) (p n : Nat) : Option Bool :=
  if Evidence t r p n true then some true else if Evidence t r p n false then some false else none

private theorem extra_of (h : Evidence t r p n d) : extra t r p n = some d := by
  cases d with
  | true => simp [extra,h]
  | false =>
    have off : ¬ Evidence t r p n true := fun ann => Bool.noConfusion (h.unique ann)
    simp [extra,h,off]

noncomputable def verdict (t : Term) (r : RefState) (p n : Nat) : Option Bool :=
  LampingBindingContract.verdict t r p n <|> extra t r p n

theorem verdict_source (h : verdict t r p n = some d) :
    LampingBindingContract.verdict t r p n = some d ∨ Evidence t r p n d := by
  classical
  cases old : LampingBindingContract.verdict t r p n with
  | some bit => exact .inl (by simpa [verdict,old] using h)
  | none =>
    right
    by_cases yes : Evidence t r p n true <;> by_cases no : Evidence t r p n false <;>
      simp_all [verdict,extra]

def accepts (rest : Prop) : Option Bool → Prop
  | some bit => bit = true
  | none => rest

private noncomputable def supplement (rem : Paired) : Paired := fun r p n =>
  accepts (rem r p n) (r.source?.bind fun t => extra t r p n)

noncomputable def meaning (rem : Paired) := LampingResidualSocketMeaning.meaning (supplement rem)

theorem keeps (old : LampingBindingContract.verdict t r p n = some d) : verdict t r p n = some d := by
  simp [verdict,old]

theorem fills (gap : LampingBindingContract.verdict t r p n = none) (h : Evidence t r p n d) :
    verdict t r p n = some d := by simp [verdict,gap,extra_of h]

theorem interprets (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    meaning rem r p n ↔ accepts (rem r p n) (verdict t r p n) := by
  cases old : LampingBindingContract.verdict t r p n with
  | some d =>
    rw [keeps old]
    exact (LampingBindingContract.fixed_iff ct pre).mp old (supplement rem)
  | none =>
    rw [meaning,(LampingBindingContract.unresolved_iff ct pre).mp old,verdict,old]
    simp [supplement,RefState.source_of_steps ct pre]

/-- Exact boundary of the partial specification on a reachable contact.
    This theorem does not require a physical implementation. -/
theorem fixed_iff (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    verdict t r p n = some d ↔ ∀ rem : Paired, meaning rem r p n ↔ d = true := by
  simp only [interprets ct pre]
  cases found : verdict t r p n with
  | some bit => cases bit <;> cases d <;> simp [accepts]
  | none =>
    refine ⟨by simp,fun h => ?_⟩
    exact False.elim (((h (fun _ _ _ => False)).mpr ((h (fun _ _ _ => True)).mp trivial)))

/-- On a fixed bit the oracle must agree. On an unresolved contact the
    independently supplied completion remains an explicit obligation. -/
theorem meetsSpec_iff (rem : Paired) (o : Oracle) (B : Implementation R M) (I : Interpretation R M)
    (read : Observer R M) (F : Cost.Bound) (obs : ReferenceObservation) :
    MeetsSpec (meaning rem) o B I read F obs ↔
      (∀ {A t k r p n}, t.Closed → Steps (RefStep o) k (refInit A t) r → HistoryOracle.LiveFan r p n →
        (match verdict t r p n with
         | some d => o r p n = d
         | none => o r p n = true ↔ rem r p n)) ∧
      (∀ {A t k r}, t.Closed → Steps (RefStep o) k (refInit A t) r → Terminal (RefStep o) r →
        ∃ v, obs.denotes r v ∧ LampingProjection.LampingResult t v) ∧
      LampingFrozenCompleteness.ExpansionClosed o ∧ CostBound o B F ∧
      ∃ sim : Refinement o B read obs,
        (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  rw [meaning,LampingBindingContract.meetsSpec_iff]
  apply and_congr_left
  intro _
  have same {A t k r p n} (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
      (match LampingBindingContract.verdict t r p n with
       | some d => o r p n = d | none => o r p n = true ↔ supplement rem r p n) ↔
      (match verdict t r p n with | some d => o r p n = d | none => o r p n = true ↔ rem r p n) := by
    cases old : LampingBindingContract.verdict t r p n with
    | some d => rw [keeps old]
    | none =>
      simp only [verdict,old,supplement,RefState.source_of_steps ct pre,Option.bind_some]
      cases extra t r p n with
      | none => rfl
      | some d => cases d <;> cases o r p n <;> simp [accepts]
  constructor
  · intro h A t k r p n ct pre live
    exact (same ct pre).mp (h ct pre live)
  · intro h A t k r p n ct pre live
    exact (same ct pre).mpr (h ct pre live)

end S8S10.PortOrigin.LampingLinearContract
