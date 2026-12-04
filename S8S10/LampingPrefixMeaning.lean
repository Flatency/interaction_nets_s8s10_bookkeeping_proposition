import S8S10.LampingPrefixObservation
import S8S10.LampingNormalResult
import S8S10.OracleSpecTransport

namespace S8S10.PortOrigin.LampingPrefixMeaning

open LampingPrefixObservation (Cells AtContact Forces)
open Schedule (Steps)

/-- Every successfully read cell constrains the patch, even when the
    other three ports have yielded no observation. -/
def Fits (xs : Cells α) (d : Bool) : Prop :=
  ∀ i j, (xs i j).isSome = true → (Patch.supports d i j = true ↔ BindingChoice.binding xs i j)

instance (xs : Cells α) (d : Bool) : Decidable (Fits xs d) := by
  unfold Fits BindingChoice.binding
  infer_instance

theorem fits_of_select (h : BindingChoice.select xs = some d) : Fits xs d :=
  fun i j _ => (((BindingChoice.select_eq_some_iff ..).mp h).2 d).mpr rfl i j

theorem unique_of_select (h : BindingChoice.select xs = some d) (fits : Fits xs other) : other = d := by
  obtain ⟨total,choice⟩ := (BindingChoice.select_eq_some_iff ..).mp h
  exact (choice other).mp (fun i j => fits i j (total i j))

/-- Once one patch fits the observations, a resolved off-diagonal is
    necessary and sufficient for those observations to exclude its rival. -/
theorem unique_fit_iff (fit : Fits xs d) :
    (∀ e, Fits xs e → e = d) ↔ ∃ i j, i ≠ j ∧ (xs i j).isSome = true := by
  constructor
  · intro unique
    apply Classical.byContradiction
    intro no
    have rival : Fits xs (!d) := by
      intro i j defined
      have same : i = j := Classical.byContradiction fun neq => no ⟨i,j,neq,defined⟩
      subst j
      cases d <;> simpa [Patch.supports_ann,Patch.supports_comm] using fit i i defined
    have eq := unique _ rival
    cases d <;> contradiction
  · rintro ⟨i,j,apart,defined⟩ e other
    have eq := (other i j defined).trans (fit i j defined).symm
    cases d <;> cases e <;> simp_all [Patch.supports_ann,Patch.supports_comm]

/-- One fully resolved observation singles out a patch. Every resolved
    cell of every finite observation must agree with it. -/
def Certified (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  (∃ xs marks, AtContact t r p n xs marks ∧ BindingChoice.select xs = some d) ∧
    ∀ xs marks, AtContact t r p n xs marks → Fits xs d

/-- A source table has witnesses in two residual developments replayed on
    a common reachable Lamping graph. No choice of patch or BK is an input. -/
def ReferenceTable (t : Term) (r : RefState) (p n : Nat) (xs : Cells (Source.Addr × Source.Addr)) : Prop :=
  ∃ key, ProducerBindingTransport.key r p n = some key ∧
    ∃ (mid : Lamping.Lambda.Term) (past : Lamping.Lambda.ParallelHistory (LampingProjection.encode t) mid), ∃ s,
      Lamping.Lambda.CompleteDerivation past ∧ LampingJoinedPorts.ReadsAt past r.initialNet s key xs

theorem referenceTable_iff (ct : t.Closed) : ReferenceTable t r p n xs ↔ ∃ marks, AtContact t r p n xs marks := by
  constructor
  · rintro ⟨key,named,mid,past,s,whole,read⟩
    obtain ⟨st,found,cells⟩ := Option.map_eq_some_iff.mp (LampingPrefixObservation.of_reads read)
    exact ⟨_,key,named,mid,past,st,whole,found,cells,rfl⟩
  · rintro ⟨_,seen⟩
    exact seen.reference ct

def TableChoice (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  (∃ xs, ReferenceTable t r p n xs ∧ BindingChoice.select xs = some d) ∧
    ∀ xs, ReferenceTable t r p n xs → Fits xs d

theorem certified_iff_reference (ct : t.Closed) : Certified t r p n d ↔ TableChoice t r p n d := by
  constructor
  · rintro ⟨⟨xs,m,seen,bit⟩,agree⟩
    refine ⟨⟨xs,(referenceTable_iff ct).mpr ⟨m,seen⟩,bit⟩,?_⟩
    intro ys ref
    obtain ⟨m',seen'⟩ := (referenceTable_iff ct).mp ref
    exact agree ys m' seen'
  · rintro ⟨⟨xs,ref,bit⟩,agree⟩
    obtain ⟨m,seen⟩ := (referenceTable_iff ct).mp ref
    exact ⟨⟨xs,m,seen,bit⟩,fun ys m' seen' => agree ys ((referenceTable_iff ct).mpr ⟨m',seen'⟩)⟩

theorem of_forces (h : Forces t r p n d) : Certified t r p n d := by
  obtain ⟨xs,marks,seen⟩ := h.1
  exact ⟨⟨xs,marks,seen,h.2 _ _ seen⟩,fun _ _ obs => fits_of_select (h.2 _ _ obs)⟩

theorem Certified.unique (a : Certified t r p n d) (b : Certified t r p n d') : d = d' := by
  obtain ⟨xs,marks,seen,bit⟩ := b.1
  exact unique_of_select bit (a.2 _ _ seen)

/-- Compare the entire set of observations, allowing the two native
    schedules to use independently chosen source prefixes. -/
theorem at_same (pre : Steps (RefStep o) k (refInit A t) r)
    (other : Steps (RefStep o') k' (refInit A t) r') (same : ProducerBindingTransport.Same r p n r' p' n') :
    AtContact t r p n = AtContact t r' p' n' := by
  obtain ⟨key,one,two⟩ := same
  funext xs marks
  simp only [AtContact,one,two,RefState.initialNet_of_steps pre,RefState.initialNet_of_steps other]

theorem certified_at_same (pre : Steps (RefStep o) k (refInit A t) r)
    (other : Steps (RefStep o') k' (refInit A t) r') (same : ProducerBindingTransport.Same r p n r' p' n') :
    Certified t r p n d ↔ Certified t r' p' n' d := by
  simp only [Certified,at_same pre other same]

/-- Public partial specification. Once a choice is certified, its bit is
    fixed; the remaining source meaning is an explicit parameter. -/
def meaning (remaining : Paired) : Paired := fun r p n =>
  ∃ t, r.source? = some t ∧ (Certified t r p n true ∨ ((¬ ∃ d, Certified t r p n d) ∧ remaining r p n))

theorem at_certified (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (h : Certified t r p n d) : meaning remaining r p n ↔ d = true := by
  simp only [meaning,RefState.source_of_steps ct pre,Option.some.injEq,exists_eq_left']
  constructor
  · rintro (yes | ⟨off,_⟩)
    · exact h.unique yes
    · exact (off ⟨d,h⟩).elim
  · rintro rfl
    exact .inl h

theorem answers_iff (remaining : Paired) (o : Oracle) :
    Answers (meaning remaining) o ↔ ∀ {r p n A t k}, t.Closed → Steps (RefStep o) k (refInit A t) r →
      HistoryOracle.LiveFan r p n →
      (∀ d, Certified t r p n d → o r p n = d) ∧
      ((¬ ∃ d, Certified t r p n d) → (o r p n = true ↔ remaining r p n)) := by
  have outside {r p n A t k} (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
      (off : ¬ ∃ d, Certified t r p n d) : meaning remaining r p n ↔ remaining r p n := by
    have no : ¬ Certified t r p n true := fun h => off ⟨_,h⟩
    simp only [meaning,RefState.source_of_steps ct pre,Option.some.injEq,exists_eq_left',no,off,false_or,not_false_eq_true,true_and]
  constructor
  · intro h r p n A t k ct pre live
    have ans := h ct pre live
    refine ⟨fun d cert => ?_,fun off => ans.trans (outside ct pre off)⟩
    have eq := ans.trans (at_certified ct pre cert)
    cases d <;> simpa using eq
  · intro h r p n A t k ct pre live
    obtain ⟨bits,rest⟩ := h ct pre live
    by_cases has : ∃ d, Certified t r p n d
    · obtain ⟨d,cert⟩ := has
      rw [bits d cert,at_certified ct pre cert]
    · exact (rest has).trans (outside ct pre has).symm

open Classical in
noncomputable def oracle (remaining : Paired) : Oracle := fun r p n => decide (meaning remaining r p n)

theorem answers (remaining : Paired) : Answers (meaning remaining) (oracle remaining) := by
  intro r p n A t k ct pre live
  simp [oracle]

/-- Agreement on the oracle's own reachable states suffices to transfer
    traces and the public specification with OracleSpecTransport. -/
theorem answers_agree (h : Answers (meaning remaining) o) : OracleTransport.AgreeOnRuns o (oracle remaining) := by
  intro A t r k ct pre p n live
  have iff := h ct pre live
  classical
  simp [oracle,← iff]

/-- Agreement on one compiled input and its reachable fan contacts
    suffices for every subsequent labelled frame. -/
theorem traces_at_input {base other : Oracle} (agree : ∀ {j s p n}, Steps (RefStep base) j seed s → HistoryOracle.LiveFan s p n →
    other s p n = base s p n) (pre : Steps (RefStep base) k seed r) :
    Schedule.Trace (RefFire other) fs r u ↔ Schedule.Trace (RefFire base) fs r u := by
  constructor
  · intro path
    induction path generalizing k with
    | nil => exact .nil
    | cons edge _ ih =>
      have next := OracleTransport.fire edge base (fun _ _ live => (agree pre live).symm)
      exact .cons next (ih (pre.snoc ⟨_,next⟩))
  · intro path
    exact OracleTransport.trace path pre (fun reach _ _ live => agree reach live)

theorem covered_traces (ct : t.Closed) (remaining : Paired)
    (cover : ∀ {k r p n}, Steps (RefStep base) k (refInit A t) r → HistoryOracle.LiveFan r p n →
      Certified t r p n (base r p n))
    (pre : Steps (RefStep base) k (refInit A t) r) :
    Schedule.Trace (RefFire (oracle remaining)) fs r u ↔ Schedule.Trace (RefFire base) fs r u := by
  apply traces_at_input _ pre
  intro j s p n reach fan
  have iff := at_certified (remaining := remaining) ct reach (cover reach fan)
  classical
  simp [oracle,iff]

/-- The public reference contract stated entirely with Lamping tables
    and terminal readback. The remaining pairing interpretation is fixed
    independently of candidates wherever the tables give no certificate. -/
structure GraphReference (remaining : Paired) (o : Oracle) (obs : ReferenceObservation) : Prop where
  contacts : ∀ {r p n A t k}, t.Closed → Steps (RefStep o) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    (∀ d, TableChoice t r p n d → o r p n = d) ∧
    ((¬ ∃ d, TableChoice t r p n d) → (o r p n = true ↔ remaining r p n))
  sound : ∀ {A t k r}, t.Closed → Steps (RefStep o) k (refInit A t) r → Schedule.Terminal (RefStep o) r →
    ∃ v, obs.denotes r v ∧ LampingProjection.LampingResult t v
  frozenComplete : ∀ {t v}, t.Closed → LampingProjection.LampingResult t v → ∃ k r,
    Steps (RefStep o) k (refInit allLAPP t) r ∧ Schedule.Terminal (RefStep o) r ∧ obs.denotes r v

theorem reference_iff : ReferenceAdequate (meaning remaining) o obs ↔ GraphReference remaining o obs := by
  rw [LampingProjection.referenceAdequate_iff_lamping,answers_iff]
  constructor
  · rintro ⟨h,sound,complete⟩
    refine ⟨fun ct pre live => ?_,sound,complete⟩
    simpa only [← certified_iff_reference ct] using h ct pre live
  · intro spec
    refine ⟨fun ct pre live => ?_,spec.sound,spec.frozenComplete⟩
    simpa only [certified_iff_reference ct] using spec.contacts ct pre live

/-- A candidate's refinement identifies the physical commit with a
    reference fan. A certificate for that fan fixes the physical bit. -/
theorem physical {B : Implementation R M} {read : Observer R M} {g h : Live B}
    (sim : Refinement o B read obs) (answers : Answers (meaning remaining) o)
    (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (coupled : sim.related r g)
    (fire : LiveFire B g charge h) (fan : charge.commit = some (actionOf .dupPos .dupNeg bit)) :
    ∃ e, sim.corresponds r g charge h e ∧ HistoryOracle.LiveFan r e.positiveId e.negativeId ∧
      ∀ d, Certified t r e.positiveId e.negativeId d → bit = d := by
  obtain ⟨e,site,live,law⟩ := sim.fan_answer answers ct pre coupled fire fan
  refine ⟨e,site,live,fun d cert => ?_⟩
  have eq := law.trans (at_certified ct pre cert)
  cases bit <;> cases d <;> simp_all

end S8S10.PortOrigin.LampingPrefixMeaning
