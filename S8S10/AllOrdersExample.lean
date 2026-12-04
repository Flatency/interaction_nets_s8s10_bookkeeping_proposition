import S8S10.ReferenceExamples

namespace S8S10.AllOrdersExample
open ReferenceExamples

private instance (g : Net Tag) (i j : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g i j a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

private def tryPair (o : Oracle) (r : RefState) (left right : Nat × Tag) : Option RefState :=
  let (i,a) := left
  let (j,b) := right
  if ActiveAt nativeSignature r.net i j a b then
    (nativeRhs (o r i j) a b).map fun rhs =>
      ⟨contract nativeSignature r.net i j a b rhs, frameOf o r i j a b :: r.past⟩
  else none

/-- Enumerate every oriented pair of labelled nodes. Each successful physical
interaction retains its own history, even if another order renders the same graph. -/
def children (o : Oracle) (r : RefState) : List RefState :=
  r.net.nodes.flatMap fun left => r.net.nodes.filterMap (tryPair o r left)

/-- No well-formedness or determinism hypothesis is needed for exhaustiveness. -/
theorem mem_children {u r : RefState} {o : Oracle} : u ∈ children o r ↔ RefStep o r u := by
  constructor
  · intro h
    obtain ⟨⟨i,a⟩, _, found⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨j,b⟩, _, hit⟩ := List.mem_filterMap.mp found
    simp only [tryPair] at hit
    split at hit
    next enabled =>
      obtain ⟨rhs, patch, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨_, .fire enabled patch⟩
    next => contradiction
  · rintro ⟨_, step⟩
    cases step with
    | @fire i j a b rhs enabled patch =>
      apply List.mem_flatMap.mpr
      refine ⟨(i,a), enabled.2.1, List.mem_filterMap.mpr ⟨(j,b),enabled.2.2.1,?_⟩⟩
      simp [tryPair,enabled,patch]

/-- Every branch must be live up to the exact depth and terminal with the designated
observation there. The Boolean deliberately rejects a prematurely terminal branch. -/
def checkTree (o : Oracle) (goal : RefState → Bool) : Nat → RefState → Bool
  | 0, r => (children o r).isEmpty && goal r
  | k+1, r => !(children o r).isEmpty && (children o r).all (checkTree o goal k)

private theorem checkedPrefix {o goal d n r u}
    (h : checkTree o goal d r = true) (path : Schedule.Steps (RefStep o) n r u) :
    n ≤ d ∧ (Schedule.Terminal (RefStep o) u → n = d ∧ goal u = true) := by
  induction path generalizing d with
  | nil =>
    refine ⟨Nat.zero_le _, ?_⟩
    intro term
    cases d with
    | zero => exact ⟨rfl, (Bool.and_eq_true_iff.mp h).2⟩
    | succ d =>
      obtain ⟨alive,_⟩ := Bool.and_eq_true_iff.mp h
      have ne := List.isEmpty_eq_false_iff.mp (by simpa only [Bool.not_eq_true'] using alive)
      obtain ⟨child, mem⟩ := List.exists_mem_of_ne_nil _ ne
      exact False.elim (term child (mem_children.mp mem))
  | cons edge _ ih =>
    have mem := mem_children.mpr edge
    cases d with
    | zero =>
      have empty := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).1
      simp [empty] at mem
    | succ d =>
      obtain ⟨bound, finish⟩ := ih ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) _ mem)
      exact ⟨Nat.succ_le_succ bound, fun term =>
        ⟨congrArg Nat.succ (finish term).1, (finish term).2⟩⟩

theorem checkTree_all_maximal {o goal d r out} (h : checkTree o goal d r = true)
    (run : Schedule.MaximalRun (RefStep o) r out) :
    ∃ finish, out = some (d,finish) ∧ goal finish = true := by
  cases run with
  | finite path term =>
    obtain ⟨eq, result⟩ := (checkedPrefix h path).2 term
    exact ⟨_, by rw [eq], result⟩
  | infinite path =>
    obtain ⟨_, prefixRun⟩ := path.prefixOfLength (d+1)
    have bound := (checkedPrefix h prefixRun).1
    omega

def source : Term := .app (.lam idTerm) (.app idTerm idTerm)
def initial : RefState := ⟨compileRoot (fun _ => true) source, []⟩

private def correctLeaf (r : RefState) : Bool :=
  decide (Readback.readAt r.net 3 [] (.pin 0) = some idTerm) &&
  decide (betaCount r = 2)

/-- Every maximal native interaction order ends in six steps with exactly two β events.
Endpoint equality is on the root term, so different orderings retain different histories. -/
theorem allSchedules {outcome} (h : Schedule.MaximalRun (RefStep oracle) initial outcome) :
    ∃ r, outcome = some (6,r) ∧ ReadsRoot r.net idTerm ∧ betaCount r = 2 := by
  have certificate : checkTree oracle correctLeaf 6 initial = true := by decide
  obtain ⟨r, result, leaf⟩ := checkTree_all_maximal certificate h
  simp only [correctLeaf, Bool.and_eq_true, decide_eq_true_eq] at leaf
  exact ⟨r,result,⟨3,leaf.1⟩,leaf.2⟩

/-- The two initially enabled β contractions use disjoint physical node pairs. -/
theorem initialBranches :
    (children oracle initial).map (fun r =>
      r.past.head?.map (fun f => (f.positiveId, f.negativeId, f.action))) =
    [some (2,1,⟨.lam,.app,none⟩), some (6,5,⟨.lam,.app,none⟩)] := by decide

private def tracesAt : Nat → RefState → List (List (Nat × Nat))
  | 0, r => [r.past.reverse.map (fun f => (f.positiveId,f.negativeId))]
  | n+1, r => (children oracle r).flatMap (tracesAt n)

/-- Counting actual named pair sequences also distinguishes orders involving erasure
and the NF witnesses after the two beta redexes are enabled. -/
theorem sixteenOrders :
    (tracesAt 6 initial).length = 16 ∧ (tracesAt 6 initial).Nodup := by decide
end S8S10.AllOrdersExample
