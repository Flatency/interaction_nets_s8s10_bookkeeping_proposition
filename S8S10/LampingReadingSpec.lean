import S8S10.LampingContactReadings

namespace S8S10.PortOrigin.LampingReadingSpec

open Schedule (Steps Trace Terminal Unlabelled)
open LampingContactReadings (Allows)

/-- A reference oracle must respect every observed cell at every live
    fan on its own reachable prefixes. -/
def Respects (o : Oracle) : Prop :=
  ∀ {A t k r p n}, t.Closed → Steps (RefStep o) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    Allows t r p n (o r p n)

/-- The source, the readings, the observer and the bound specify the
    obligations. There is no user-supplied completion for a missing table. -/
def Meets (o : Oracle) (B : Implementation R M) (I : Interpretation R M)
    (read : Observer R M) (F : Cost.Bound) (obs : ReferenceObservation) : Prop :=
  Respects o ∧
  (∀ {A t k r}, t.Closed → Steps (RefStep o) k (refInit A t) r → Terminal (RefStep o) r →
    ∃ v, obs.denotes r v ∧ LampingProjection.LampingResult t v) ∧
  LampingFrozenCompleteness.ExpansionClosed o ∧ CostBound o B F ∧
  ∃ sim : Refinement o B read obs,
    (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
    (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e)

/-- The earlier contract may be completed exactly when its fixed bits are
    honored. Requiring all readings to fit adds the missing cross-check. -/
theorem meets_iff {read : Observer R M} : Meets o B I read F obs ↔ Respects o ∧
    ∃ rem, MeetsSpec (LampingLinearContract.meaning rem) o B I read F obs := by
  constructor
  · rintro ⟨respect,rest⟩
    refine ⟨respect,fun r p n => o r p n = true,(LampingLinearContract.meetsSpec_iff ..).mpr ⟨?_,rest⟩⟩
    intro A t k r p n ct pre live
    cases h : LampingLinearContract.verdict t r p n with
    | none => rfl
    | some d => exact LampingContactReadings.agrees_with_verdict h (respect ct pre live)
  · rintro ⟨respect,rem,h⟩
    exact ⟨respect,((LampingLinearContract.meetsSpec_iff ..).mp h).2⟩

/-- Each physical fan commit must fit all four readings at the reference
    occurrence identified by the refinement, including partial tables. -/
theorem physical {B : Implementation R M} {read : Observer R M} {g h : Live B} (sim : Refinement o B read obs)
    (respect : Respects o) (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (related : sim.related r g) (fire : LiveFire B g charge h)
    (fan : charge.commit = some (actionOf .dupPos .dupNeg d)) :
    ∃ e, sim.corresponds r g charge h e ∧ HistoryOracle.LiveFan r e.positiveId e.negativeId ∧
      Allows t r e.positiveId e.negativeId d := by
  have ans : Answers (fun s i j => o s i j = true) o := by intro _ _ _ _ _ _ _ _ _; rfl
  obtain ⟨e,site,live,bit⟩ := sim.fan_answer ans ct pre related fire fan
  have eq : d = o r e.positiveId e.negativeId := by
    cases d <;> cases val : o r e.positiveId e.negativeId <;> simp_all
  exact ⟨e,site,live,eq ▸ respect ct pre live⟩

/-- A source-constrained edge. Both rewrites can be explored whenever the
    observed cells permit both. The frame identifies the particular fan. -/
def PermittedFire (t : Term) (r : RefState) (f : Frame) (s : RefState) : Prop :=
  (∃ o, RefFire o r f s) ∧ ∀ d, f.action.pairing = some d → Allows t r f.positiveId f.negativeId d

/-- Existence of a choice is a separate obligation for *each* enabled
    pair, including ones not fired yet on this prefix. -/
def Feasible : Prop :=
  ∀ {A t k r p n}, t.Closed → Steps (Unlabelled (PermittedFire t)) k (refInit A t) r →
    HistoryOracle.LiveFan r p n → ∃ d, Allows t r p n d

/-- Failure of coverage has a finite native prefix and at most two
    conflicting, graph-backed source-cell observations. -/
theorem infeasible_iff : ¬ Feasible ↔ ∃ A t k r p n, t.Closed ∧
    Steps (Unlabelled (PermittedFire t)) k (refInit A t) r ∧ HistoryOracle.LiveFan r p n ∧
    (LampingContactReadings.EmptyDiagonal t r p n ∨
      (LampingContactReadings.OffDiagonal t r p n true ∧ LampingContactReadings.OffDiagonal t r p n false)) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro absent
    apply h
    intro A t k r p n ct pre live
    exact Classical.byContradiction fun bad =>
      absent ⟨A,t,k,r,p,n,ct,pre,live,LampingContactReadings.no_choice_iff.mp bad⟩
  · rintro ⟨_,_,_,_,_,_,ct,pre,live,bad⟩ feasible
    exact (LampingContactReadings.no_choice_iff.mpr bad) (feasible ct pre live)

theorem site_enabled (active : ActiveAt nativeSignature r.net i j a b)
    (atFan : a = .dupPos → b = .dupNeg → ∃ d, Allows t r i j d) :
    ∃ f u, PermittedFire t r f u ∧ f.positiveId = i ∧ f.negativeId = j := by
  have go (d : Bool) (law : ∀ bit, (actionOf a b d).pairing = some bit → Allows t r i j bit) :
      ∃ f u, PermittedFire t r f u ∧ f.positiveId = i ∧ f.negativeId = j := by
    have total := nativeRhs_total a b active.2.2.2.1 active.2.2.2.2.1 d
    obtain ⟨rhs,patch⟩ := Option.isSome_iff_exists.mp total
    let o : Oracle := fun _ _ _ => d
    exact ⟨_,_,⟨⟨o,.fire active patch⟩,law⟩,rfl,rfl⟩
  by_cases fan : a = .dupPos ∧ b = .dupNeg
  · obtain ⟨rfl,rfl⟩ := fan
    obtain ⟨d,allowed⟩ := atFan rfl rfl
    exact go d (fun _ bit => (Option.some.inj bit) ▸ allowed)
  · exact go false (by simp [actionOf,fan])

/-- Feasibility keeps every native redex available, including in garbage.
    No permitted terminal can then owe its halt to missing fan choices. -/
theorem terminal_iff_clear (feasible : Feasible) (ct : t.Closed)
    (pre : Steps (Unlabelled (PermittedFire t)) k (refInit A t) r) :
    Terminal (Unlabelled (PermittedFire t)) r ↔ NoActivePair nativeSignature r.net := by
  constructor
  · intro halt i j a b active
    obtain ⟨f,u,edge,_⟩ := site_enabled active (fun ha hb => feasible ct pre (by cases ha; cases hb; exact active))
    exact halt u ⟨f,edge⟩
  · rintro clear s ⟨_,⟨⟨o,fire⟩,_⟩⟩
    exact (ref_terminal_iff o r).mpr clear s ⟨_,fire⟩

private theorem allowed_edge (edge : RefFire o r f s)
    (all : ∀ p n, HistoryOracle.LiveFan r p n → Allows t r p n (o r p n)) : PermittedFire t r f s := by
  refine ⟨⟨o,edge⟩,?_⟩
  cases edge with
  | @fire i j a b rhs enabled _ =>
    intro d
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan
      simpa [frameOf,actionOf] using (fun (eq : o _ i j = d) => eq ▸ all i j enabled)
    · simp [frameOf,actionOf,fan]

theorem permits_trace (respect : Respects o) (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (run : Trace (RefFire o) fs r s) : Trace (PermittedFire t) fs r s := by
  induction run generalizing k with
  | nil => exact .nil
  | cons edge _ after =>
    exact .cons (allowed_edge edge (fun _ _ live => respect ct pre live)) (after (pre.snoc ⟨_,edge⟩))

open Classical in
noncomputable def select (prefer : Oracle) : Oracle := fun r p n =>
  let d := prefer r p n
  match r.source? with
  | none => d
  | some t => if Allows t r p n d then d else !d

theorem follows (src : r.source? = some t) (ok : Allows t r p n (prefer r p n)) :
    select prefer r p n = prefer r p n := by simp [select,src,ok]

private theorem select_allowed (src : r.source? = some t) (existsBit : ∃ d, Allows t r p n d) :
    Allows t r p n (select prefer r p n) := by
  classical
  by_cases ok : Allows t r p n (prefer r p n)
  · rwa [follows src ok]
  · obtain ⟨d,h⟩ := existsBit
    have ne : d ≠ prefer r p n := fun eq => ok (eq ▸ h)
    cases bit : prefer r p n <;> cases d <;> simp_all [select]

theorem respects_select (feasible : Feasible) (prefer : Oracle) : Respects (select prefer) := by
  intro A t k r p n ct pre live
  have aux {s z fs j} (prior : Steps (RefStep (select prefer)) j (refInit A t) s)
      (legal : Steps (Unlabelled (PermittedFire t)) j (refInit A t) s)
      (run : Trace (RefFire (select prefer)) fs s z) : Trace (PermittedFire t) fs s z := by
    induction run generalizing j with
    | nil => exact .nil
    | cons edge _ after =>
      have permitted := allowed_edge edge (fun _ _ active =>
        select_allowed (RefState.source_of_steps ct prior) (feasible ct legal active))
      exact .cons permitted (after (prior.snoc ⟨_,edge⟩) (legal.snoc ⟨_,permitted⟩))
  obtain ⟨fs,tr,rfl⟩ := pre.labels
  exact select_allowed (RefState.source_of_steps ct pre) (feasible ct (aux .nil .nil tr).steps live)

theorem switch_at (edge : RefFire o r f s)
    (answers : ∀ d, f.action.pairing = some d → other r f.positiveId f.negativeId = d) : RefFire other r f s := by
  cases edge with
  | @fire i j a b rhs active patch =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan
      have eq := answers _ rfl
      change other _ i j = o _ i j at eq
      simpa only [frameOf,eq] using (RefFire.fire (oracle := other) active (eq ▸ patch))
    · exact FixedReference.switch_nonfan (.fire active patch) (by simp [frameOf,actionOf,fan]) other

/-- Witness for realizing a specified finite trace. History length advances
    once per structural interaction. No physical node numbers enter the
    choice of a preferred bit. -/
private def recorded (fs : List Frame) : Oracle := fun r _ _ =>
  (fs[r.past.length]?.bind fun f => f.action.pairing).getD false

theorem realize_trace (ct : t.Closed) (tr : Trace (PermittedFire t) fs (refInit A t) s) :
    ∃ prefer, Trace (RefFire (select prefer)) fs (refInit A t) s := by
  refine ⟨recorded fs,?_⟩
  have aux {r z rest k} (past : Steps (RefStep (select (recorded fs))) k (refInit A t) r)
      (suffix : fs.drop r.past.length = rest) (run : Trace (PermittedFire t) rest r z) :
      Trace (RefFire (select (recorded fs))) rest r z := by
    induction run generalizing k with
    | nil => exact .nil
    | @cons r f u tail z edge _ after =>
      obtain ⟨⟨o,raw⟩,fits⟩ := edge
      have atHead : fs[r.past.length]? = some f := by
        simpa [List.head?_drop] using congrArg List.head? suffix
      have fired := switch_at (other := select (recorded fs)) raw (by
        intro d bit
        have chosen : recorded fs r f.positiveId f.negativeId = d := by simp [recorded,atHead,bit]
        exact (follows (RefState.source_of_steps ct past) (chosen ▸ fits d bit)).trans chosen)
      have depth : u.past.length = r.past.length + 1 := by cases raw; rfl
      refine .cons fired (after (past.snoc ⟨_,fired⟩) ?_)
      simpa [depth,List.tail_drop] using congrArg List.tail suffix
  exact aux .nil (by simp [refInit]) tr

/-- Quantifying permitted prefixes gives exactly the condition under which
    *every* preference can be completed to a reference respecting all
    readings. This quantifies the off-diagonal ambiguity independently of
    the choice of a particular total oracle or local implementation. -/
theorem feasible_iff : Feasible ↔ ∀ prefer, Respects (select prefer) := by
  refine ⟨respects_select,?_⟩
  intro all A t k r p n ct pre live
  obtain ⟨fs,run,rfl⟩ := pre.labels
  obtain ⟨prefer,replay⟩ := realize_trace ct run
  exact ⟨_,all prefer ct replay.steps live⟩

/-- With a fixed tie preference the mathematical selection is invariant at
    the same contact on different schedules, even on unresolved contacts. -/
theorem select_at_same (ct : t.Closed) (left : Steps (RefStep o) k (refInit A t) r)
    (right : Steps (RefStep o') k' (refInit A t) s) (same : ProducerBindingTransport.Same r p n s a b)
    (bit : Bool) : select (fun _ _ _ => bit) r p n = select (fun _ _ _ => bit) s a b := by
  have eq := congrFun (LampingContactReadings.allows_at_same left right same) bit
  by_cases h : Allows t s a b bit <;>
    simp [select,RefState.source_of_steps ct left,RefState.source_of_steps ct right,eq,h]

/-- Rigidity is a sufficient property of a particular input and marking.
    Its quantifiers cover every scheduler for the baseline. -/
def Determines (t : Term) (seed : RefState) (base : Oracle) : Prop :=
  ∀ {k r p n}, Steps (RefStep base) k seed r → HistoryOracle.LiveFan r p n →
    ∀ d, Allows t r p n d ↔ d = base r p n

theorem traces_iff (rigid : Determines t seed base) (pre : Steps (RefStep base) k seed r) :
    Trace (PermittedFire t) fs r u ↔ Trace (RefFire base) fs r u := by
  constructor
  · intro tr
    induction tr generalizing k with
    | nil => exact .nil
    | @cons r f u tail z edge _ after =>
      obtain ⟨⟨o,raw⟩,fit⟩ := edge
      have fired := switch_at (other := base) raw (by
        intro d bit
        have live : HistoryOracle.LiveFan r f.positiveId f.negativeId := by
          cases raw with
          | @fire i j a b rhs enabled patch =>
            by_cases fan : a = .dupPos ∧ b = .dupNeg
            · obtain ⟨rfl,rfl⟩ := fan
              exact enabled
            · simp [frameOf,actionOf,fan] at bit
        exact ((rigid pre live d).mp (fit d bit)).symm)
      exact .cons fired (after (pre.snoc ⟨_,fired⟩))
  · intro tr
    induction tr generalizing k with
    | nil => exact .nil
    | cons edge _ after =>
      exact .cons (allowed_edge edge (fun _ _ live => (rigid pre live _).mpr rfl)) (after (pre.snoc ⟨_,edge⟩))

theorem steps_iff (rigid : Determines t seed base) :
    Steps (Unlabelled (PermittedFire t)) k seed r ↔ Steps (RefStep base) k seed r := by
  constructor <;> intro path <;> obtain ⟨fs,tr,rfl⟩ := path.labels
  · exact ((traces_iff rigid .nil).mp tr).steps
  · exact ((traces_iff rigid .nil).mpr tr).steps

private theorem edge_iff (rigid : Determines t seed base) (pre : Steps (RefStep base) k seed r) :
    Unlabelled (PermittedFire t) r s ↔ RefStep base r s := by
  constructor <;> rintro ⟨f,edge⟩
  · have tr := (traces_iff rigid pre).mp (.cons edge .nil)
    cases tr with | cons fire rest => cases rest; exact ⟨_,fire⟩
  · have tr := (traces_iff rigid pre).mpr (.cons edge .nil)
    cases tr with | cons fire rest => cases rest; exact ⟨_,fire⟩

theorem maximal_iff (rigid : Determines t seed base) :
    Schedule.MaximalRun (Unlabelled (PermittedFire t)) seed out ↔ Schedule.MaximalRun (RefStep base) seed out := by
  constructor
  · intro run
    cases run with
    | finite path halt =>
      have pre := (steps_iff rigid).mp path
      exact .finite pre (fun u edge => halt u ((edge_iff rigid pre).mpr edge))
    | infinite h =>
      obtain ⟨f,init,next⟩ := h
      have walk (k : Nat) : Steps (RefStep base) k seed (f k) := by
        induction k with
        | zero => rw [init]; exact .nil
        | succ k ih => exact ih.snoc ((edge_iff rigid ih).mp (next k))
      exact .infinite ⟨f,init,fun k => (edge_iff rigid (walk k)).mp (next k)⟩
  · intro run
    cases run with
    | finite pre halt =>
      exact .finite ((steps_iff rigid).mpr pre) (fun u e => halt u ((edge_iff rigid pre).mp e))
    | infinite h =>
      obtain ⟨f,init,next⟩ := h
      have walk (k : Nat) : Steps (RefStep base) k seed (f k) := by
        induction k with
        | zero => rw [init]; exact .nil
        | succ k ih => exact ih.snoc (next k)
      exact .infinite ⟨f,init,fun k => (edge_iff rigid (walk k)).mpr (next k)⟩

end S8S10.PortOrigin.LampingReadingSpec
