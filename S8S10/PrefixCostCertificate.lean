import S8S10.PhysicalCosts

/-! A per-interaction accounting certificate for the existing public work model.
The potential is proof-only: a physical rule need not compute it. -/
namespace S8S10.PrefixCost

open Schedule

/-- Credit available for one exposed reference commit. Silent firings receive
    no credit, even when they allocate management nodes. -/
def commitCredit (rate : Nat) (c : Charge) : Nat :=
  if c.commit.isSome then rate else 0

/-- Pay for each firing and all manager births, including those on commits.
    The initial budget includes the initial manager allocation. -/
structure Certificate (B : Implementation R M) (budget : Nat → Nat) (rate : Nat) where
  potential : Live B → Nat
  initial : ∀ A t (closed : t.Closed),
    managerCount (B.initial A t) + potential (start B A t closed) ≤
      budget (compileRoot A t).nodes.length
  step : ∀ {g h : Live B} {c}, LiveFire B g c h →
    1 + c.managers + potential h ≤ potential g + commitCredit rate c

variable {B : Implementation R M} {budget : Nat → Nat} {rate : Nat}

private theorem work_cons (m : Nat) (c : Charge) (cs : List Charge) :
    Cost.work m (c :: cs) = (1 + c.managers) + Cost.work m cs := by
  simp only [Cost.work, Cost.ofRun, List.length_cons, List.map_cons, List.sum_cons]
  omega

private theorem credit_cons (c : Charge) (cs : List Charge) :
    rate * ((c :: cs).filterMap Charge.commit).length =
      commitCredit rate c + rate * (cs.filterMap Charge.commit).length := by
  cases eq : c.commit <;>
    simp [commitCredit, eq, Nat.mul_add, Nat.add_comm]

/-- Every finite segment obeys the same budget. In particular this does not
    assume that the input has a normal form or the schedule eventually halts. -/
theorem Certificate.segment (cert : Certificate B budget rate)
    {g h : Live B} (path : Trace (LiveFire B) cs g h) :
    Cost.work 0 cs + cert.potential h ≤
      cert.potential g + rate * (cs.filterMap Charge.commit).length := by
  induction path with
  | nil => simp [Cost.work, Cost.ofRun]
  | cons edge tail ih =>
    have localPay := cert.step edge
    rw [work_cons, credit_cons]
    omega

/-- A segment without any commit can only spend its starting potential.
    In particular it cannot run forever on an unrelated administrative tail. -/
theorem Certificate.silentBound (cert : Certificate B budget rate)
    {g h : Live B} (path : Trace (LiveFire B) cs g h)
    (silent : cs.filterMap Charge.commit = []) :
    cs.length + (cs.map Charge.managers).sum + cert.potential h ≤ cert.potential g := by
  simpa [Cost.work, Cost.ofRun, silent] using cert.segment path

/-- A physical transition with no corresponding reference commit. -/
def SilentStep (B : Implementation R M) (g h : Live B) : Prop :=
  ∃ c, LiveFire B g c h ∧ c.commit = none

private theorem silentLabels {g h : Live B} (path : Steps (SilentStep B) n g h) :
    ∃ cs, Trace (LiveFire B) cs g h ∧ cs.length = n ∧ cs.filterMap Charge.commit = [] := by
  induction path with
  | nil => exact ⟨[], .nil, rfl, rfl⟩
  | cons edge _ ih =>
    obtain ⟨c, fired, none_⟩ := edge
    obtain ⟨cs, run, len, silent⟩ := ih
    exact ⟨c :: cs, .cons fired run, by simp [len], by simp [none_, silent]⟩

/-- The certificate rules out administrative livelock at every reachable
    state, without ruling out genuine divergence of the reference. -/
theorem Certificate.noInfiniteSilent (cert : Certificate B budget rate) (g : Live B) :
    ¬ InfiniteRun (SilentStep B) g := by
  intro infinite
  obtain ⟨h, pre⟩ := infinite.prefixOfLength (cert.potential g + 1)
  obtain ⟨cs, run, len, silent⟩ := silentLabels pre
  have bound := cert.silentBound run silent
  omega

/-- Sanity check for implementations with no management allocation and one
    reference commit per firing. Such machines need no stored credit. -/
def Certificate.unitVisible (zero : NoExtraManagers B)
    (visible : ∀ {g h : Live B} {c}, LiveFire B g c h → c.commit.isSome) :
    Certificate B (fun _ => 0) 1 where
  potential := fun _ => 0
  initial A t ct := by simp [zero.1 A t ct]
  step edge := by simp [commitCredit, zero.2 edge, visible edge]

theorem Certificate.prefix (cert : Certificate B budget rate)
    (ct : t.Closed) {g : Live B}
    (path : Trace (LiveFire B) cs (start B A t ct) g) :
    Cost.work (managerCount (B.initial A t)) cs + cert.potential g ≤
      budget (compileRoot A t).nodes.length + rate * (cs.filterMap Charge.commit).length := by
  have segment := cert.segment path
  have initial := cert.initial A t ct
  unfold Cost.work Cost.ofRun at segment ⊢
  omega

/-- The count used to pay for a prefix is exactly the length of its projected
    reference prefix. The statement quantifies no preferred physical schedule. -/
theorem Certificate.referencePrefix (cert : Certificate B budget rate)
    {read : Observer R M} (sim : Refinement o B read obs)
    (ct : t.Closed) {g : Live B}
    (path : Trace (LiveFire B) cs (start B A t ct) g) :
    ∃ fs r, Trace (RefFire o) fs (refInit A t) r ∧
      cs.filterMap Charge.commit = fs.map Frame.action ∧ sim.related r g ∧
      Cost.work (managerCount (B.initial A t)) cs + cert.potential g ≤
        budget (compileRoot A t).nodes.length + rate * fs.length := by
  obtain ⟨fs, r, ref, commits, related⟩ := sim.project (sim.initial A t ct) path
  refine ⟨fs, r, ref, commits, related, ?_⟩
  simpa only [commits, List.length_map] using cert.prefix ct path

/-- Discharge the repository's existing terminal cost specification using
    the local certificate. Reference and physical schedules may differ. -/
theorem Certificate.costBound (cert : Certificate B budget rate)
    {read : Observer R M} (sim : Refinement o B read obs) :
    CostBound o B (fun n u => budget n + rate * u) := by
  intro A t ct u r cs h ref stop path halt
  obtain ⟨fs, refTrace, len⟩ := ref.labels
  obtain ⟨replayFees, g, replay, commits, rel⟩ := sim.replayTrace refTrace (sim.initial A t ct)
  obtain ⟨endFees, g', finish, silent, _, endStop⟩ := sim.finish rel stop
  have perm := (PhysicalSquare.same_cost path (replay.append finish) halt endStop 0).2.1
  have counts := (perm.filterMap Charge.commit).length_eq
  rw [List.filterMap_append, commits, silent, List.append_nil, List.length_map, len] at counts
  have paid := cert.prefix ct path
  rw [counts] at paid
  exact Nat.le_trans (Nat.le_add_right _ _) paid

theorem Certificate.linearAmortized (cert : Certificate B budget rate)
    {read : Observer R M} (sim : Refinement o B read obs)
    (initialLinear : ∀ n, budget n ≤ rate * (1 + n)) :
    LinearAmortized o B := by
  refine ⟨rate, (cert.costBound sim).weaken ?_⟩
  intro n u
  simpa only [Cost.linear, Nat.mul_add] using Nat.add_le_add_right (initialLinear n) (rate * u)

end S8S10.PrefixCost
