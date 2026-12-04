import S8S10.Machine
import S8S10.Readback

namespace S8S10.ReferenceExamples

/-- A fixed test oracle chooses annihilation at every fan encounter. The certificates
below concern only the stated runs. This oracle has no general correctness claim. -/
def oracle : Oracle := fun _ _ _ => true

private structure Pair where
  i : Nat
  j : Nat
  a : Tag
  b : Tag

private def orient (g : Net Tag) : Wire → Option Pair
  | (.port x 0, .port y 0) => do
    let a ← g.nodes.lookup x
    let b ← g.nodes.lookup y
    if a.principal = .pos then return ⟨x,y,a,b⟩ else return ⟨y,x,b,a⟩
  | _ => none

private instance (g : Net Tag) (i j : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g i j a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

/-- The executable picker yields evidence for an actual RefStep. -/
private def one (r : RefState) : Option {u // RefStep oracle r u} := do
  let p ← r.net.wires.findSome? (orient r.net)
  if h : ActiveAt nativeSignature r.net p.i p.j p.a p.b then
    match hr : nativeRhs (oracle r p.i p.j) p.a p.b with
    | none => none
    | some _ => return ⟨_, ⟨_, RefFire.fire h hr⟩⟩
  else none

private def advance : (n : Nat) → (r : RefState) →
    Option {u // Schedule.Steps (RefStep oracle) n r u}
  | 0, r => some ⟨r,.nil⟩
  | n+1, r => do
    let ⟨u, first⟩ ← one r
    let ⟨v, rest⟩ ← advance n u
    return ⟨v,.cons first rest⟩

private def passive : Wire → Bool
  | (.port _ 0,.port _ 0) => false
  | _ => true

private theorem passive_terminal {r : RefState} (h : r.net.wires.all passive) :
    Schedule.Terminal (RefStep oracle) r := by
  rintro _ ⟨_,step⟩
  cases step with
  | fire enabled _ =>
    rcases enabled with ⟨_,_,_,_,_,wire⟩
    rcases wire with w | w <;> exact Bool.noConfusion ((List.all_eq_true.mp h) _ w)

def betaCount (r : RefState) : Nat :=
  r.past.countP (fun f => f.action.positive == .lam && f.action.negative == .app)

def Complete (p : Placement) (t nf : Term) (n betas : Nat) : Prop :=
  t.NormalFormOf nf ∧ ∃ r,
    Schedule.Steps (RefStep oracle) n ⟨compileRoot p t, []⟩ r ∧
    Schedule.Terminal (RefStep oracle) r ∧
    ReadsRoot r.net nf ∧ r.net.WellFormed nativeSignature [.neg] ∧ betaCount r = betas

private def check (fuel : Nat) (p : Placement) (t nf : Term) (n betas : Nat) : Bool :=
  match advance n ⟨compileRoot p t, []⟩ with
  | none => false
  | some r =>
    decide (Term.normalizeFor fuel t = some nf) &&
    r.val.net.wires.all passive &&
    decide (Readback.readAt r.val.net (r.val.net.nodes.length+2) [] (.pin 0) = some nf) &&
    r.val.net.wellFormedB nativeSignature [.neg] &&
    decide (betaCount r.val = betas)

private theorem ofCheck (fuel : Nat) {p t nf n betas}
    (h : check fuel p t nf n betas = true) : Complete p t nf n betas := by
  unfold check at h
  split at h
  next => contradiction
  next r _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨source,term⟩,read⟩,wf⟩,count⟩ := h
    exact ⟨Term.normalizeFor_sound source,r.val,r.property,passive_terminal term,
      ⟨_,read⟩,wf,count⟩

def idTerm : Term := .lam (.var 0)
def dupTerm : Term := .lam (.app (.var 0) (.var 0))
def omega : Term := .app dupTerm dupTerm

theorem identity : Complete allLAPP idTerm idTerm 2 0 := by apply ofCheck 0; decide
theorem identityApplied : Complete allLAPP (.app idTerm idTerm) idTerm 4 1 := by apply ofCheck 1; decide
theorem duplicateIdentity : Complete allLAPP (.app dupTerm idTerm) idTerm 8 2 := by apply ofCheck 2; decide

/-- The body of Ω contains duplicators and its root is a frozen redex. Only the
discarding function's β is contracted on the certified physical run. -/
theorem erasedOmega : Complete allLAPP (.app (.lam idTerm) omega) idTerm 15 1 := by
  apply ofCheck 1; decide

theorem neutralDuplicate : Complete allLAPP dupTerm dupTerm 6 0 := by
  apply ofCheck 0; decide

/-- The native APP inside the unused argument fires, although the ordinary
source normal form can already be reached with one leftmost outermost step. -/
theorem eagerUnused : Complete (fun _ => true)
    (.app (.lam idTerm) (.app idTerm idTerm)) idTerm 6 2 := by
  apply ofCheck 1; decide

end S8S10.ReferenceExamples
