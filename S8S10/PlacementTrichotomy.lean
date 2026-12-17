import S8S10.ContractSquare
import S8S10.LineageSquare
import S8S10.FrontCopyFanHistory
import S8S10.FrontCopyFanRefinement
import S8S10.FrontCopyTerminal
import S8S10.FrontCopyControls
import S8S10.AmbientCopySpec
import S8S10.AffinePlacements
import S8S10.AffineSchedules
import S8S10.DemandSkeletonTransport
import S8S10.DemandTransparentTerminal
import S8S10.NormalInputReadback
import S8S10.LampingNeededCertificate
import S8S10.LampingFrozenCompleteness
import S8S10.ReachableSourceReference
import S8S10.GroupedChurchCounterexample
import S8S10.TwoCommReadbackExample
import S8S10.ErasedOmegaCertificate
import S8S10.IdentityOperandReduction
import S8S10.NativeDriverBound
import S8S10.CopyStepBound
import S8S10.UnboundedSchedules

/-!
# Placement-Comparison Bridge & `allAPP` / `allLAPP` / `mixedArgGate` Trichotomy

Establishes the complete mathematical bridge between lazy/needed compilation (`allLAPP`),
optimal-sharing eager compilation (`allAPP`), and arbitrary mixed placements (`A : Placement`):
1. **Universal `O1` Church-Rosser Confluence & Keyed-Readback Schedule-Independence for All
   Placements `A : Placement`** (explicitly instantiated to `allAPP`, `allLAPP`, and mixed
   placements), preserving `graphOf`, `CompareBisim`, exact `ActionStats` multisets,
   `ReadsRoot`, `FrontCopyTerminal.fanObservation`, `LampingTerminalPaths.Certificate`, and
   `LampingNeededCertificate.CoversNeeded`, together with the uniform halt/diverge dichotomy.
2. **Universal Affine All-Placement Agreement (`all_placements_agree_on_affine`,
   `allAPP_allLAPP_agree_on_affine`, `affinePlacements_check_always_true`)**:
   proves unconditionally for every closed affine λ-term `t` and every placement `A : Placement`
   that `refInit A t` halts on every schedule/oracle and produces the exact same normal form `v`.
3. **Duplicating Normalizing Terms — Exact Agreement & Exponential Sharing Separation**:
   - Concrete Church benchmarks `C_2 C_2 → C_4` (`25` vs `47` steps, `1` vs `2` COMM),
     `C_2 C_3 → C_9` (`36` vs `50` vs `89` steps, `2` vs `6` COMM),
     `C_3 C_2 → C_8` (`40` vs `114` steps, `2` vs `6` COMM);
   - Parametric `∀ n` sharing chains `commIdChain n` and `selfDoubleChain n`;
   - Parametric `∀ n` exponential sharing separation `sharedIdTower n = D^n I`:
     `allAPP` = **`4n + 2` steps (linear)** vs `allLAPP` = **`12·2^n - 6n - 10` steps
     (exponential)** with exact closed-form `BETA`, `COMM`, `ANN`, and `LAPP×DUP−` counts.
4. **Erasing-Divergence Boundary (`allAPP_not_expansionClosed`) & Grand Placement Trichotomy**:
   - Proves universally that for every closed `f : Term` and every placement `A` compiling `Ω`'s
     three applications eagerly (in particular `allAPP`), every schedule on `refInit A (.app f Ω)`
     diverges, establishing `allAPP_not_expansionClosed` and proving the parametric 3-way
     placement trichotomy `k_sharedIdTower_omega_grand_trichotomy` where `mixedArgGate` strictly
     dominates both `allAPP` and `allLAPP`.
-/

namespace S8S10.PortOrigin.PlacementTrichotomy

open Schedule (Trace Steps Terminal MaximalRun InfiniteRun)
open SourceTableSemantics (Reader Fires Justifies Explained)
open ReachableSourceReference (FrozenHalt closedInputs)
open ContractWire ContractWire.Connectivity ContractWirePath
open RepresentativeFire (Names)
open FrontCopyFanHistory (compareRequests keyAt requestAt)
open FrontCopyTerminal (fanObservation)


/-!
## Section 1: Placements, Benchmark Terms, Invariants, Executable Evaluators & Replay Scripts

All `def`, `abbrev`, `structure`, and `inductive` declarations are consolidated here at the top of
the module so that all subsequent 300+ theorems elaborate in parallel across `-j 4` cores with zero
definition-barrier stalls.
-/

/-- Purely eager / optimal-sharing placement: every application is compiled as active `.app`. -/
def allAPP : Placement := fun _ => true

/-- Mixed demand-gated placement: freezes only the top-level erased argument `[.arg]` as `.lapp`,
    while compiling every other application eagerly as `.app` for optimal sharing. -/
def mixedArgGate : Placement
  | [.arg] => false
  | _ => true

/-- Mixed depth-periodic placement (`p.length % 3 != 0`), matching `FrontCopyControls.Marking.mixed`. -/
def mixedMod3 : Placement := fun p => p.length % 3 != 0

/-- At least one of the three application sites inside an argument `Ω` at `[.arg]` is frozen as `.lapp`. -/
def HasOmegaGate (A : Placement) : Prop :=
  ¬ (A [.arg] = true ∧ A [.arg, .fn, .body] = true ∧ A [.arg, .arg, .body] = true)

/-- Closed identity combinator `λy. y`. -/
def idTerm : Term := .lam (.var 0)

/-- Closed K combinator `λa. λb. a`. -/
def kTerm : Term := .lam (.lam (.var 1))

/-- Self-application combinator `D = λx. x x`. -/
def dupTerm : Term := .lam (.app (.var 0) (.var 0))

/-- Diverging combinator `Ω = D D = (λx. x x) (λx. x x)`. -/
def omegaTerm : Term := .app dupTerm dupTerm

/-- Erased divergence test `K I Ω = ((λa. λb. a) I) Ω`. -/
def kIdOmega : Term := .app (.app kTerm idTerm) omegaTerm

/-- Direct erased divergence test `(λx. I) Ω` (definitionally `ErasedOmegaCertificate.source`). -/
def lamIdOmega : Term := .app (.lam idTerm) omegaTerm

/-- `iter n f x = f (f (... (f x)))`. -/
def iter : Nat → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => .app f (iter n f x)

/-- Church numeral `C_n = λf. λx. f^n x`. -/
def church (n : Nat) : Term := .lam (.lam (iter n (.var 1) (.var 0)))

/-- Identity-equivalent `COMM`-bearing combinator `(C_2 C_2) I`. -/
def commId : Term := .app (.app (church 2) (church 2)) idTerm

/-- `λx. x (x I)`. -/
def doubleId : Term := .lam (.app (.var 0) (.app (.var 0) idTerm))

/-- `D (λx. x (x I))`. -/
def selfDouble : Term := .app dupTerm doubleId

/-- Iterate wrapper application `U (U (... (U t)))`. -/
def iterWrap (U : Term) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => .app U (iterWrap U n t)

/-- Parametric `COMM`-bearing sharing chain `iterWrap ((C_2 C_2) I) n I`. -/
def commIdChain (n : Nat) : Term := iterWrap commId n idTerm

/-- Parametric `selfDouble` sharing chain `iterWrap (D (λx. x (x I))) n I`. -/
def selfDoubleChain (n : Nat) : Term := iterWrap selfDouble n idTerm

/-- Parametric `n`-level self-doubling tower `D^n I = D (D (... (D I)))`. -/
def sharedIdTower : Nat → Term
  | 0 => idTerm
  | n + 1 => .app dupTerm (sharedIdTower n)

/-- Combined trichotomy family `K (D^n I) Ω`. -/
def kTowerOmega (n : Nat) : Term := .app (.app kTerm (sharedIdTower n)) omegaTerm

/-- Combined Church + erased-`Ω` benchmark `K (C_2 C_3) Ω`. -/
def kChurch23Omega : Term := .app (.app kTerm (.app (church 2) (church 3))) omegaTerm

/-- Fine-grained native interaction counts separating `allAPP` (`DUP+ × APP`) from `allLAPP` (`LAPP × DUP−`). -/
structure ActionStats where
  steps : Nat
  betas : Nat
  comms : Nat
  anns : Nat
  dupApps : Nat
  lappDups : Nat
  rotations : Nat
  deriving DecidableEq, Repr

/-- Compute exact `ActionStats` from an action trace. -/
def actionStats (as : List Action) : ActionStats where
  steps := as.length
  betas := as.countP (fun a => a.positive == .lam && a.negative == .app)
  comms := as.countP (fun a => a.pairing == some false)
  anns := as.countP (fun a => a.pairing == some true)
  dupApps := as.countP (fun a => a.positive == .dupPos && a.negative == .app)
  lappDups := as.countP (fun a => a.positive == .lapp && a.negative == .dupNeg)
  rotations := as.countP (fun a => a.positive == .lapp && (a.negative == .nfrcNeg || a.negative == .app))

/-- Absence of positive fans (`DUP+`), sufficient for ordinary readback agreement with keyed readback. -/
def DupPosFree (g : Net Tag) : Prop :=
  ∀ id, (id, Tag.dupPos) ∉ g.nodes

/-- Canonical `FanJointWitness.Cells` encoding of a boolean decision `b`. -/
def diagWitness (b : Bool) : FanJointWitness.Cells :=
  let m : Development.Mark := ⟨[], []⟩
  fun i j => some (if b then (if i == j then [(m, m)] else []) else [(m, m)])

/-- Canonical `SourceTableSemantics.Reader` directly expressing `FrontCopyFanHistory.compareRequests`. -/
def frontCopyReader : Reader := fun _ r p n xs rows =>
  xs = [] ∧ rows = diagWitness (compareRequests r p n)

/-- Placement-parameterized `O4` halting and keyed-readback certificate for any `A : Placement`
    (valid both for shared `allAPP` terminals with surviving `DUP+` fans and for `DupPosFree`
    `allLAPP` terminals). -/
def O4CertAt (A : Placement) (t v : Term) : Prop :=
  ∃ (fs : List Frame) (z : RefState),
    Trace (RefFire compareRequests) fs (refInit A t) z ∧
    NoActivePair nativeSignature z.net ∧
    fanObservation.denotes z v ∧
    ∃ k, FrontCopyTerminal.atFuel z k = some v

/-- Endpoint `e` does not touch any node in list `S`. -/
private def _root_.S8S10.Endpoint.awayList (S : List Nat) : Endpoint → Prop
  | .pin _ => True
  | .port n _ => n ∉ S

/-- Prefix every syntax address inside a `GroupedRequestOrigins.History` by `p`. -/
def mapHistory (p : Source.Addr) : GroupedRequestOrigins.History → GroupedRequestOrigins.History
  | .source a => .source (p ++ a)
  | .copy o sites obj => .copy (mapHistory p o) (sites.map (p ++ ·)) (mapHistory p obj)

/-- Prefix every syntax address inside a `SourceForkRequests.Request` by `p`. -/
def mapRequest (p : Source.Addr) (q : SourceForkRequests.Request) : SourceForkRequests.Request where
  owner := p ++ q.owner
  cut := p ++ q.cut
  left := q.left.map (p ++ ·)
  right := q.right.map (p ++ ·)

/-- Prefix every syntax address inside a `ResidualRequests.Descriptor` by `p`. -/
def mapDescriptor (p : Source.Addr) (d : ResidualRequests.Descriptor) : ResidualRequests.Descriptor where
  base := mapRequest p d.base
  owner := mapHistory p d.owner
  front := d.front

/-- Prefix every syntax address inside a `GroupedStackOrder.Key` by `p`. -/
def mapKey (p : Source.Addr) (k : GroupedStackOrder.Key) : GroupedStackOrder.Key :=
  (mapHistory p k.1, p ++ k.2)

/-- Net-and-history bisimulation modulo node bijection `f : Names` valid for ANY placement `A : Placement`
    (including `allAPP`, `allLAPP`, and mixed placements). -/
structure CompareBisim (t : Term) (A : Placement) (r s : RefState) (f : Names) : Prop where
  wfR : r.net.WellFormed nativeSignature [.neg]
  wfS : s.net.WellFormed nativeSignature [.neg]
  nodes : ∀ m tg, (m, tg) ∈ r.net.nodes ↔ (f.name m, tg) ∈ s.net.nodes
  wires : ∀ x y, r.net.HasWire x y → s.net.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y)
  baseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup A t
  baseS : (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup A t
  reqs : ∀ m tg, (m, tg) ∈ r.net.nodes →
    requestAt s (f.name m) = requestAt r m

/-- Prefix-shifted net-and-history bisimulation modulo node bijection `f : Names` relating a subterm
    compilation `(t₁, A₁)` to its embedded occurrence at syntax address `p` inside `(t₂, A₂)`. -/
structure PrefixBisim (p : Source.Addr) (t₁ t₂ : Term) (A₁ A₂ : Placement)
    (r s : RefState) (f : Names) : Prop where
  wfR : r.net.WellFormed nativeSignature [.neg]
  wfS : s.net.WellFormed nativeSignature [.neg]
  nodes : ∀ m tg, (m, tg) ∈ r.net.nodes ↔ (f.name m, tg) ∈ s.net.nodes
  wires : ∀ x y, r.net.HasWire x y → s.net.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y)
  baseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup A₁ t₁
  baseS : (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup A₂ t₂
  reqs : ∀ m tg, (m, tg) ∈ r.net.nodes → (tg = .dupPos ∨ tg = .dupNeg) →
    requestAt s (f.name m) = (requestAt r m).map (mapDescriptor p)

private inductive ViewStep (g : Net Tag) : Endpoint → Endpoint → Prop
  | abs {e : Endpoint} {n : Nat} : DemandTransparentRead.view g e = .abstraction n → ViewStep g e (.port n 2)
  | appFn {e fn arg : Endpoint} : DemandTransparentRead.view g e = .application fn arg → ViewStep g e fn
  | appArg {e fn arg : Endpoint} : DemandTransparentRead.view g e = .application fn arg → ViewStep g e arg
  | follow {e nxt : Endpoint} : DemandTransparentRead.view g e = .follow nxt → ViewStep g e nxt

private inductive ViewSteps (g : Net Tag) : Nat → Endpoint → Endpoint → Prop
  | nil (e : Endpoint) : ViewSteps g 0 e e
  | cons {d : Nat} {e₁ e₂ e₃ : Endpoint} : ViewStep g e₁ e₂ → ViewSteps g d e₂ e₃ → ViewSteps g (d + 1) e₁ e₃

/-- Bare compiled identity `λy. y` attached to `ext`: single `.lam` node with self-wired aux ports. -/
private structure BareId (g : Net Tag) (lamId : Nat) (ext : Endpoint) : Prop where
  node : (lamId, Tag.lam) ∈ g.nodes
  root : g.HasWire ext (.port lamId 0)
  loop : g.HasWire (.port lamId 1) (.port lamId 2)

/-- Single eager `D`-layer `(a : .app, l : .lam, b : .app, d : .dupNeg)` wrapping an argument at `.port a 1`. -/
private structure AllAppDLayer (g : Net Tag) (a l b d : Nat) (ext : Endpoint) : Prop where
  distinct : a ≠ l ∧ a ≠ b ∧ a ≠ d ∧ l ≠ b ∧ l ≠ d ∧ b ≠ d
  nodeA : (a, Tag.app) ∈ g.nodes
  nodeL : (l, Tag.lam) ∈ g.nodes
  nodeB : (b, Tag.app) ∈ g.nodes
  nodeD : (d, Tag.dupNeg) ∈ g.nodes
  wOut : g.HasWire ext (.port a 2)
  wFn : g.HasWire (.port a 0) (.port l 0)
  wBody : g.HasWire (.port l 2) (.port b 2)
  wBind : g.HasWire (.port l 1) (.port d 0)
  wUse1 : g.HasWire (.port d 1) (.port b 0)
  wUse2 : g.HasWire (.port d 2) (.port b 1)

/-- Inductive eager `allAPP` tower of `k` `D`-layers above a bare `idTerm`, occupying node IDs `S`. -/
private inductive AllAppTower (g : Net Tag) : Nat → Endpoint → List Nat → Prop
  | base {ext : Endpoint} {lamId : Nat} :
      BareId g lamId ext → AllAppTower g 0 ext [lamId]
  | step {k : Nat} {ext : Endpoint} {a l b d : Nat} {S : List Nat} :
      AllAppDLayer g a l b d ext →
      a ∉ S → l ∉ S → b ∉ S → d ∉ S →
      ext.awayList (a :: l :: b :: d :: S) →
      AllAppTower g k (.port a 1) S →
      AllAppTower g (k + 1) ext (a :: l :: b :: d :: S)

/-- Single frozen `D`-layer `(a : .lapp, l : .lam, b : .lapp, f : .dupNeg)` under `allLAPP`. -/
private structure FrozenDLayer (g : Net Tag) (a l b f : Nat) (ext : Endpoint) : Prop where
  distinct : a ≠ l ∧ a ≠ b ∧ a ≠ f ∧ l ≠ b ∧ l ≠ f ∧ b ≠ f
  nodeA : (a, Tag.lapp) ∈ g.nodes
  nodeL : (l, Tag.lam) ∈ g.nodes
  nodeB : (b, Tag.lapp) ∈ g.nodes
  nodeF : (f, Tag.dupNeg) ∈ g.nodes
  wOut : g.HasWire ext (.port a 0)
  wFn : g.HasWire (.port a 2) (.port l 0)
  wBody : g.HasWire (.port l 2) (.port b 0)
  wBind : g.HasWire (.port l 1) (.port f 0)
  wUse1 : g.HasWire (.port f 1) (.port b 2)
  wUse2 : g.HasWire (.port f 2) (.port b 1)

/-- Inductive frozen `allLAPP` tower of height `k`, rooted at `rootId ∈ S` wired to `ext`,
    where every `dupNeg` fork inside `S` has `base.cut.length ≥ minCut` and strictly increases
    downward along the tower! -/
private inductive FrozenTower (r : RefState) : Nat → Endpoint → Nat → List Nat → Nat → Prop
  | base {ext : Endpoint} {lamId minCut : Nat} :
      BareId r.net lamId ext →
      FrozenTower r 0 ext lamId [lamId] minCut
  | step {k : Nat} {ext : Endpoint} {a l b f subRoot minCut : Nat} {S : List Nat}
      (df : ResidualRequests.Descriptor) :
      FrozenDLayer r.net a l b f ext →
      a ∉ S → l ∉ S → b ∉ S → f ∉ S →
      requestAt r f = some df → minCut ≤ df.base.cut.length →
      FrozenTower r k (.port a 1) subRoot S (df.base.cut.length + 1) →
      FrozenTower r (k + 1) ext a (a :: l :: b :: f :: S) minCut

/-- Active eager `Ω = D D` subgraph `(a, l₁, b₁, f₁, l₂, b₂, f₂)` attached to `ext`:
    reproduces itself in 6 native `compareRequests` steps without ever touching `ext`! -/
private structure HasOmegaLoop (r : RefState) (a l₁ b₁ f₁ l₂ b₂ f₂ : Nat)
    (d₁ d₂ : ResidualRequests.Descriptor) (ext : Endpoint) : Prop where
  distinct :
    a ≠ l₁ ∧ a ≠ b₁ ∧ a ≠ f₁ ∧ a ≠ l₂ ∧ a ≠ b₂ ∧ a ≠ f₂ ∧
    l₁ ≠ b₁ ∧ l₁ ≠ f₁ ∧ l₁ ≠ l₂ ∧ l₁ ≠ b₂ ∧ l₁ ≠ f₂ ∧
    b₁ ≠ f₁ ∧ b₁ ≠ l₂ ∧ b₁ ≠ b₂ ∧ b₁ ≠ f₂ ∧
    f₁ ≠ l₂ ∧ f₁ ≠ b₂ ∧ f₁ ≠ f₂ ∧
    l₂ ≠ b₂ ∧ l₂ ≠ f₂ ∧
    b₂ ≠ f₂
  nodeA : (a, Tag.app) ∈ r.net.nodes
  nodeL1 : (l₁, Tag.lam) ∈ r.net.nodes
  nodeB1 : (b₁, Tag.app) ∈ r.net.nodes
  nodeF1 : (f₁, Tag.dupNeg) ∈ r.net.nodes
  nodeL2 : (l₂, Tag.lam) ∈ r.net.nodes
  nodeB2 : (b₂, Tag.app) ∈ r.net.nodes
  nodeF2 : (f₂, Tag.dupNeg) ∈ r.net.nodes
  wOut : r.net.HasWire ext (.port a 2)
  wFn : r.net.HasWire (.port a 0) (.port l₁ 0)
  wArg : r.net.HasWire (.port a 1) (.port l₂ 0)
  wB1 : r.net.HasWire (.port l₁ 2) (.port b₁ 2)
  wF1 : r.net.HasWire (.port l₁ 1) (.port f₁ 0)
  wU11 : r.net.HasWire (.port f₁ 1) (.port b₁ 0)
  wU12 : r.net.HasWire (.port f₁ 2) (.port b₁ 1)
  wB2 : r.net.HasWire (.port l₂ 2) (.port b₂ 2)
  wF2 : r.net.HasWire (.port l₂ 1) (.port f₂ 0)
  wU21 : r.net.HasWire (.port f₂ 1) (.port b₂ 0)
  wU22 : r.net.HasWire (.port f₂ 2) (.port b₂ 1)
  awayExt : ext.awayList [a, l₁, b₁, f₁, l₂, b₂, f₂]
  req1 : requestAt r f₁ = some d₁
  req2 : requestAt r f₂ = some d₂
  keyNe : (d₁.owner, d₁.base.cut) ≠ (d₂.owner, d₂.base.cut)
  groupNe : d₁.base.left ≠ d₁.base.right ∧ d₂.base.left ≠ d₂.base.right

def idNames : Names := ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩

def symmNames (f : Names) : Names := ⟨f.undo, f.name, f.right, f.left⟩

def compNames (f g : Names) : Names :=
  ⟨g.name ∘ f.name, f.undo ∘ g.undo,
   fun i => by simp [f.left, g.left],
   fun i => by simp [f.right, g.right]⟩

private def adjustRange (f : Names) (baseR baseS : Nat) : Nat → Names
  | 0 => f
  | k + 1 =>
    let f' := adjustRange f baseR baseS k
    f'.adjust (f'.name (baseR + k)) (baseS + k)

/-- Precomputed-base equivalent of `FrontCopyFanHistory.compareRequests` for fast kernel replay. -/
def fastCompare (base : Nat → Option SourceForkRequests.Request) (r : RefState) (i j : Nat) : Bool :=
  match FrontCopyFanHistory.history base r.past i, FrontCopyFanHistory.history base r.past j with
  | some p, some n => (p.owner, p.base.cut) == (n.owner, n.base.cut)
  | _, _ => false

/-- Priority-driven deterministic move selector over `PortOrigin.First.moves`. -/
def pickBy (sel : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move)
    (o : Oracle) (r : RefState) : Option RefState := do
  let m ← sel (PortOrigin.First.moves r.net)
  let bit := if m.a == .dupPos && m.b == .dupNeg then o r m.i m.j else false
  let rhs ← nativeRhs bit m.a m.b
  return ⟨contract nativeSignature r.net m.i m.j m.a m.b rhs,
    ⟨r.net, m.i, m.j, actionOf m.a m.b bit⟩ :: r.past⟩

/-- Bounded deterministic scheduler under oracle `o`. -/
def runBy (sel : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move) (o : Oracle) :
    Nat → RefState → Option RefState
  | 0, r => if (PortOrigin.First.moves r.net).isEmpty then some r else none
  | k + 1, r => match pickBy sel o r with
    | none => some r
    | some s => runBy sel o k s

/-- Left-first move selector (`head?`). -/
def selHead : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move := List.head?

/-- Right-first move selector (`getLast?`). -/
def selLast : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move := List.getLast?

/-- Eager-fan-first move selector (prioritizes `DUP+ × DUP−` contacts, otherwise `head?`). -/
def selFanFirst (ms : List PortOrigin.Trace.Move) : Option PortOrigin.Trace.Move :=
  match ms.find? (fun m => m.a == .dupPos && m.b == .dupNeg) with
  | some m => some m
  | none => ms.head?

private def fastAtFuel (base : Nat → Option SourceForkRequests.Request) (r : RefState) (k : Nat) : Option Term :=
  LineageRootObservation.read r.net
    (fun id => (FrontCopyFanHistory.history base r.past id).map fun d => (d.owner, d.base.cut))
    k ⟨[], fun _ => [], .pin 0⟩

private def isPosTag : Tag → Bool
  | .lam | .lapp | .nfrcPos | .eraPos | .dupPos => true
  | _ => false

private def isNegTag : Tag → Bool
  | .app | .frc | .nfrcNeg | .eraNeg | .dupNeg => true
  | _ => false

private def isDupPosTag : Tag → Bool
  | .dupPos => true
  | _ => false

private def isDupNegTag : Tag → Bool
  | .dupNeg => true
  | _ => false

private def beqBranchFast : Branch → Branch → Bool
  | .body, .body | .fn, .fn | .arg, .arg => true
  | _, _ => false

private def beqAddrFast : List Branch → List Branch → Bool
  | [], [] => true
  | a :: as, b :: bs => beqBranchFast a b && beqAddrFast as bs
  | _, _ => false

private def beqAddrListFast : List (List Branch) → List (List Branch) → Bool
  | [], [] => true
  | a :: as, b :: bs => beqAddrFast a b && beqAddrListFast as bs
  | _, _ => false

private def beqHistoryFast : GroupedRequestOrigins.History → GroupedRequestOrigins.History → Bool
  | .source p, .source q => beqAddrFast p q
  | .copy o₁ s₁ b₁, .copy o₂ s₂ b₂ => beqHistoryFast o₁ o₂ && beqAddrListFast s₁ s₂ && beqHistoryFast b₁ b₂
  | _, _ => false

private def beqKeyFast (k₁ k₂ : GroupedStackOrder.Key) : Bool :=
  beqHistoryFast k₁.1 k₂.1 && beqAddrFast k₁.2 k₂.2

private def beqActionStatsFast (a b : ActionStats) : Bool :=
  a.steps == b.steps && a.betas == b.betas && a.comms == b.comms && a.anns == b.anns &&
    a.dupApps == b.dupApps && a.lappDups == b.lappDups && a.rotations == b.rotations

private def initDescMap (A : Placement) (t : Term) : List (Nat × ResidualRequests.Descriptor) :=
  ((compileRoot A t).nodes.filter (fun p => isDupNegTag p.2)).filterMap fun p =>
    (SourceForkRequests.lookup A t p.1).map fun q => (p.1, ResidualRequests.Descriptor.initial q)

private def isFanTag : Tag → Bool
  | .dupPos | .dupNeg => true
  | _ => false

private def hasPrincipalWire (ws : List Wire) (i j : Nat) : Bool :=
  ws.any fun w => match w.1, w.2 with
    | .port n₁ 0, .port n₂ 0 => (n₁ == i && n₂ == j) || (n₁ == j && n₂ == i)
    | _, _ => false

private def noActivePrincipalWire (g : Net Tag) : Bool :=
  g.wires.all fun w => match w.1, w.2 with
    | .port n₁ 0, .port n₂ 0 =>
      match g.nodes.lookup n₁, g.nodes.lookup n₂ with
      | some a, some b => !((isPosTag a && isNegTag b) || (isPosTag b && isNegTag a))
      | _, _ => true
    | _, _ => true

private def isBetaAct (a : Action) : Bool :=
  match a.positive, a.negative with | .lam, .app => true | _, _ => false

private def isCommAct (a : Action) : Bool :=
  match a.pairing with | some false => true | _ => false

private def isAnnAct (a : Action) : Bool :=
  match a.pairing with | some true => true | _ => false

private def isDupAppAct (a : Action) : Bool :=
  match a.positive, a.negative with | .dupPos, .app => true | _, _ => false

private def isLappDupAct (a : Action) : Bool :=
  match a.positive, a.negative with | .lapp, .dupNeg => true | _, _ => false

private def isRotAct (a : Action) : Bool :=
  match a.positive, a.negative with | .lapp, .nfrcNeg | .lapp, .app => true | _, _ => false

private def bumpStats (st : ActionStats) (a : Action) : ActionStats where
  steps := st.steps + 1
  betas := st.betas + if isBetaAct a then 1 else 0
  comms := st.comms + if isCommAct a then 1 else 0
  anns := st.anns + if isAnnAct a then 1 else 0
  dupApps := st.dupApps + if isDupAppAct a then 1 else 0
  lappDups := st.lappDups + if isLappDupAct a then 1 else 0
  rotations := st.rotations + if isRotAct a then 1 else 0

private def stepDescAddedFan (env : List (Nat × ResidualRequests.Descriptor))
    (nextId i j : Nat) (a b : Tag) (bit : Bool) (rhs : Net Tag) :
    List (Nat × ResidualRequests.Descriptor) :=
  let act := actionOf a b bit
  match act.pairing with
  | some true => []
  | some false =>
    match env.lookup i, env.lookup j with
    | some dp, some dn =>
      rhs.nodes.filterMap fun (x : Nat × Tag) =>
        if isFanTag x.2 then (FrontCopyFanHistory.born dp dn x.1).map fun d => (nextId + x.1, d)
        else none
    | _, _ => []
  | none =>
    let src :=
      if isDupPosTag act.positive then (env.lookup i).map ResidualRequests.Descriptor.asFront
      else if isDupNegTag act.negative then (env.lookup j).map ResidualRequests.Descriptor.asFront
      else none
    match src with
    | none => []
    | some d => rhs.nodes.filterMap fun (x : Nat × Tag) =>
        if isFanTag x.2 then some (nextId + x.1, d) else none

private def stepDescMapFan (env : List (Nat × ResidualRequests.Descriptor))
    (nextId i j : Nat) (a b : Tag) (bit : Bool) (rhs : Net Tag) :
    List (Nat × ResidualRequests.Descriptor) :=
  if !(isFanTag a || isFanTag b) then env
  else stepDescAddedFan env nextId i j a b bit rhs ++
    env.filter (fun p => p.1 != i && p.1 != j)

private def fLookup {α} (k : Nat) : List (Nat × α) → Option α
  | [] => none
  | (x, v) :: rest => if Nat.beq x k then some v else fLookup k rest

private def fNextId : List (Nat × Tag) → Nat → Nat
  | [], m => m
  | (i, _) :: ns, m =>
    let i1 := Nat.add i 1
    fNextId ns (if Nat.ble m i1 then i1 else m)

private def fAuxLen : Tag → Nat
  | .lam | .app | .lapp | .dupPos | .dupNeg => 2
  | .frc | .nfrcNeg | .nfrcPos => 1
  | .eraNeg | .eraPos => 0

private def isSocketK (k : Nat) : Joint → Bool
  | .socket n => Nat.beq n k
  | .outer _ => false

private def fSplit (k : Nat) : List Link → List Joint × List Link
  | [] => ([], [])
  | (u, v) :: ws =>
    let r := fSplit k ws
    if isSocketK k u then (v :: r.1, r.2)
    else if isSocketK k v then (u :: r.1, r.2)
    else (r.1, (u, v) :: r.2)

private def fSuppress (k : Nat) (ws : List Link) : List Link :=
  match fSplit k ws with
  | ([u, v], keep) => (u, v) :: keep
  | (_, keep) => keep

private def fFoldSuppress : Nat → Nat → List Link → List Link
  | _, 0, ws => ws
  | k, n + 1, ws => fFoldSuppress (Nat.add k 1) n (fSuppress k ws)

private def fOldEnd (i j width : Nat) : Endpoint → Option Joint
  | .pin k => some (.outer (.pin k))
  | .port n k =>
    if Nat.beq n i then (if Nat.beq k 0 then none else some (.socket (Nat.sub k 1)))
    else if Nat.beq n j then (if Nat.beq k 0 then none else some (.socket (Nat.add width (Nat.sub k 1))))
    else some (.outer (.port n k))

private def isOuterEp (i j : Nat) : Endpoint → Bool
  | .pin _ => true
  | .port n _ => !(Nat.beq n i) && !(Nat.beq n j)

private def partWires (i j width : Nat) : List Wire → List Wire → List Link → List Wire × List Link
  | [], stay, touched => (stay, touched.reverse)
  | (u, v) :: ws, stay, touched =>
    if isOuterEp i j u && isOuterEp i j v then
      partWires i j width ws ((u, v) :: stay) touched
    else
      match fOldEnd i j width u, fOldEnd i j width v with
      | some u', some v' => partWires i j width ws stay ((u', v') :: touched)
      | _, _ => partWires i j width ws stay touched

private def fLeaveAppend : List Link → List Wire → List Wire
  | [], acc => acc
  | (.outer u, .outer v) :: ws, acc => fLeaveAppend ws ((u, v) :: acc)
  | _ :: ws, acc => fLeaveAppend ws acc

private def fFilterNodes (i j : Nat) : List (Nat × Tag) → List (Nat × Tag) → List (Nat × Tag)
  | [], acc => acc
  | (n, t) :: ns, acc =>
    if Nat.beq n i || Nat.beq n j then fFilterNodes i j ns acc
    else fFilterNodes i j ns ((n, t) :: acc)

private def fBornAppend (next : Nat) : List (Nat × Tag) → List (Nat × Tag) → List (Nat × Tag)
  | [], acc => acc
  | (n, x) :: ns, acc => fBornAppend next ns ((Nat.add next n, x) :: acc)

private def fContractPart (g : Net Tag) (next i j : Nat) (a b : Tag) (rhs : Net Tag) : Net Tag :=
  let wa := fAuxLen a
  let wb := fAuxLen b
  let nodes' := fBornAppend next rhs.nodes (fFilterNodes i j g.nodes [])
  let (stay, touched) := partWires i j wa g.wires [] []
  let patch := rhs.wires.map fun (u, v) => (newEnd next u, newEnd next v)
  let wires' := fLeaveAppend (fFoldSuppress 0 (Nat.add wa wb) (touched ++ patch)) stay
  ⟨nodes', wires'⟩

private def isOuterLink : Link → Bool
  | (.outer _, .outer _) => true
  | _ => false

private def eqEpFast : Endpoint → Endpoint → Bool
  | .pin a, .pin b => Nat.beq a b
  | .port n₁ s₁, .port n₂ s₂ => Nat.beq n₁ n₂ && Nat.beq s₁ s₂
  | _, _ => false

private def fMate : List Wire → Endpoint → Option Endpoint
  | [], _ => none
  | (a, b) :: rest, sink =>
    if eqEpFast a sink then some b else if eqEpFast b sink then some a else fMate rest sink

private def fIdxOf (n : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | m :: ms, idx => if Nat.beq m n then some idx else fIdxOf n ms (Nat.add idx 1)

private def fClassify (n slot : Nat) : Tag → Readback.View
  | .lam => if Nat.beq slot 1 then .binder n else if Nat.beq slot 0 then .abstraction n else .stuck
  | .app => if Nat.beq slot 2 then .application (.port n 0) (.port n 1) else .stuck
  | .lapp => if Nat.beq slot 0 then .application (.port n 2) (.port n 1) else .stuck
  | .dupNeg => if Nat.beq slot 1 || Nat.beq slot 2 then .follow (.port n 0) else .stuck
  | _ => .stuck

private def fReadAt (g : Net Tag) : Nat → List Nat → Endpoint → Option Term
  | 0, _, _ => none
  | k + 1, env, sink =>
    match fMate g.wires sink with
    | some (.port n slot) =>
      match fLookup n g.nodes with
      | none => none
      | some tag =>
        match fClassify n slot tag with
        | .stuck => none
        | .binder m => (fIdxOf m env 0).map Term.var
        | .abstraction m => (fReadAt g k (m :: env) (.port m 2)).map Term.lam
        | .application fn arg =>
          match fReadAt g k env fn with
          | none => none
          | some f => (fReadAt g k env arg).map (Term.app f)
        | .follow src => fReadAt g k env src
    | _ => none

private def fHitsStuckPath (g : Net Tag) : List Bool → Nat → Endpoint → Bool
  | _, 0, _ => false
  | path, k + 1, sink =>
    match fMate g.wires sink with
    | some (.port n slot) =>
      match fLookup n g.nodes with
      | none => false
      | some tag =>
        match fClassify n slot tag with
        | .stuck => true
        | .binder _ => false
        | .abstraction m => fHitsStuckPath g path k (.port m 2)
        | .application fn arg =>
          match path with
          | [] => fHitsStuckPath g [] k fn
          | false :: rest => fHitsStuckPath g rest k fn
          | true :: rest => fHitsStuckPath g rest k arg
        | .follow src => fHitsStuckPath g path k src
    | _ => false

private def lookupKeyFast (stk : List (GroupedStackOrder.Key × List Bool)) (k : GroupedStackOrder.Key) : List Bool :=
  match stk with
  | [] => []
  | (k', bs) :: rest => if beqKeyFast k' k then bs else lookupKeyFast rest k

private def fLineageRead (g : Net Tag) (envMap : List (Nat × ResidualRequests.Descriptor)) :
    Nat → List Nat → List (GroupedStackOrder.Key × List Bool) → Endpoint → Option Term
  | 0, _, _, _ => none
  | k + 1, env, stk, sink =>
    match fMate g.wires sink with
    | some (.port n slot) =>
      match fLookup n g.nodes with
      | none => none
      | some tag =>
        match fClassify n slot tag with
        | .binder m => (fIdxOf m env 0).map Term.var
        | .abstraction m => (fLineageRead g envMap k (m :: env) stk (.port m 2)).map Term.lam
        | .application fn arg =>
          match fLineageRead g envMap k env stk fn with
          | none => none
          | some f => (fLineageRead g envMap k env stk arg).map (Term.app f)
        | .follow (.port m 0) =>
          match fLookup m envMap with
          | none => none
          | some d =>
            let key := (d.owner, d.base.cut)
            fLineageRead g envMap k env ((key, Nat.beq slot 2 :: lookupKeyFast stk key) :: stk) (.port m 0)
        | .follow _ => none
        | .stuck =>
          if Nat.beq slot 0 then
            match tag with
            | .dupPos =>
              match fLookup n envMap with
              | none => none
              | some d =>
                let key := (d.owner, d.base.cut)
                match lookupKeyFast stk key with
                | [] => none
                | bit :: tail =>
                  fLineageRead g envMap k env ((key, tail) :: stk) (.port n (if bit then 2 else 1))
            | _ => none
          else none
    | _ => none

private def replayScriptAux (g : Net Tag) (env : List (Nat × ResidualRequests.Descriptor))
    (st : ActionStats) :
    List (Nat × Nat) → Option (Net Tag × List (Nat × ResidualRequests.Descriptor) × ActionStats)
  | [] => if noActivePrincipalWire g then some (g, env, st) else none
  | (i, j) :: rest =>
    match fLookup i g.nodes, fLookup j g.nodes with
    | some a, some b =>
      if isPosTag a && isNegTag b && hasPrincipalWire g.wires i j then
        let bit :=
          if isDupPosTag a && isDupNegTag b then
            match fLookup i env, fLookup j env with
            | some p, some n => beqKeyFast (p.owner, p.base.cut) (n.owner, n.base.cut)
            | _, _ => false
          else false
        match nativeRhs bit a b with
        | none => none
        | some rhs =>
          let next := fNextId g.nodes 0
          replayScriptAux (fContractPart g next i j a b rhs)
            (stepDescMapFan env next i j a b bit rhs)
            (bumpStats st (actionOf a b bit))
            rest
      else none
    | _, _ => none

/-- Fast script-driven trace verifier using fan-only descriptor tracking (`stepDescMapFan`). -/
def replayScript (A : Placement) (t : Term) (script : List (Nat × Nat)) :
    Option (Net Tag × List (Nat × ResidualRequests.Descriptor) × ActionStats) :=
  replayScriptAux (compileRoot A t) (initDescMap A t) ⟨0, 0, 0, 0, 0, 0, 0⟩ script

private def NoFrc (g : Net Tag) : Prop := ∀ n, (n, Tag.frc) ∉ g.nodes

private def NegSink (g : Net Tag) (e : Endpoint) : Prop :=
  (g.portList nativeSignature [.neg]).lookup e = some .neg

private def demandViewClassify (m : Nat) : Tag → Nat → Readback.View
  | .lam, 1 => .binder m
  | .lam, 0 => .abstraction m
  | .app, 2 => .application (.port m 0) (.port m 1)
  | .lapp, 0 => .application (.port m 2) (.port m 1)
  | .dupNeg, 1 | .dupNeg, 2 => .follow (.port m 0)
  | .frc, 0 | .nfrcNeg, 0 | .nfrcPos, 0 => .follow (.port m 1)
  | .frc, 1 | .nfrcNeg, 1 | .nfrcPos, 1 => .follow (.port m 0)
  | _, _ => .stuck

private def liftSubstN : Nat → (Nat → Term) → (Nat → Term)
  | 0, σ => σ
  | d + 1, σ => Term.liftSubst (liftSubstN d σ)

private def EnvAncestors (g : Net Tag) (env : List Nat) (e : Endpoint) : Prop :=
  ∀ m ∈ env, ∃ s d, 1 ≤ d ∧ DemandTransparentRead.view g s = .abstraction m ∧ ViewSteps g d s e

/-- Zero-branching directed witness that ordinary `Readback.readAt` hits a `.stuck` port
    (e.g. a shared `.dupPos`) along a single deterministic path `path : List Bool`, implying
    `∀ w, ¬ ReadsRoot g w` in `O(depth)` kernel time without constructing `graphOf`. -/
private def hitsStuckPath (g : Net Tag) : List Bool → Nat → Endpoint → Bool
  | _, 0, _ => false
  | path, k + 1, e =>
    match Readback.view g e with
    | .stuck => true
    | .binder _ => false
    | .abstraction n => hitsStuckPath g path k (.port n 2)
    | .application fn arg =>
      match path with
      | [] => hitsStuckPath g [] k fn
      | false :: rest => hitsStuckPath g rest k fn
      | true :: rest => hitsStuckPath g rest k arg
    | .follow src => hitsStuckPath g path k src

private abbrev fireTarget {o : Oracle} {r u : RefState} {f : Frame} (_ : RefFire o r f u) : RefState := u

private def copyTowerStats (k : Nat) : ActionStats :=
  ⟨6 * k + 2, 0, k, 2 * k + 1, 0, 2 * k, 0⟩

private def reduceTowerStats (k : Nat) : ActionStats :=
  ⟨12 * 2 ^ k - 6 * k - 12, 2 ^ (k + 1) - 2, 2 ^ k - k - 1,
   3 * 2 ^ k - 2 * k - 3, 0, 2 ^ (k + 1) - 2 * k - 2, 2 ^ (k + 1) - 2⟩

/-- Consumer node driving a frozen `allLAPP` tower: either `.nfrcNeg` (1 aux port) or `.app` (2 aux ports). -/
private def HasConsumer (g : Net Tag) (q : Nat) (isApp : Bool) (ext₁ ext₂ : Endpoint) : Prop :=
  if isApp then (q, Tag.app) ∈ g.nodes ∧ g.HasWire (.port q 1) ext₁ ∧ g.HasWire (.port q 2) ext₂
  else (q, Tag.nfrcNeg) ∈ g.nodes ∧ g.HasWire (.port q 1) ext₁

private def epLtNext (next : Nat) : Endpoint → Prop
  | .pin _ => True
  | .port m _ => m < next

private def rootEntrySlot (A : Placement) : Term → Nat
  | .lam _ => 0
  | .app _ _ => if A [] then 2 else 0
  | .var _ => 0

private def shiftOut (B Δ n : Nat) : Nat := if n < B then n else n + Δ

private def mapEpOut (B Δ : Nat) (eX : Endpoint) : Endpoint → Endpoint
  | .pin k => .pin k
  | .port n s => if n = B then (if s = 0 then eX else .port B s) else .port (shiftOut B Δ n) s

private def shiftEpIn (B : Nat) : Endpoint → Endpoint
  | .pin k => .pin k
  | .port n s => .port (B + n - 1) s

private def OpaqueEmbed (p : Source.Addr) (B K : Nat) (eX : Endpoint)
    (X T₀ T : Term) (A' A : Placement) (r₀ r : RefState) : Prop :=
  let gX := compileRoot A' X
  X.Closed ∧ 1 ≤ K ∧ gX.nextId = K + 1 ∧ (∃ tg, (K, tg) ∈ gX.nodes) ∧
  (∃ sl, eX = .port B sl) ∧
  r₀.net.WellFormed nativeSignature [.neg] ∧ r.net.WellFormed nativeSignature [.neg] ∧
  (B, Tag.lam) ∈ r₀.net.nodes ∧ r₀.net.HasWire (.port B 1) (.port B 2) ∧
  (∀ m tg, (m, tg) ∈ r.net.nodes ↔
    (m < B ∧ (m, tg) ∈ r₀.net.nodes) ∨
    (B ≤ m ∧ m < B + K ∧ (m - B + 1, tg) ∈ gX.nodes) ∨
    (B + K ≤ m ∧ (m - (K - 1), tg) ∈ r₀.net.nodes)) ∧
  (∀ x y, r₀.net.HasWire x y → x ≠ .port B 1 → x ≠ .port B 2 → y ≠ .port B 1 → y ≠ .port B 2 →
    r.net.HasWire (mapEpOut B (K - 1) eX x) (mapEpOut B (K - 1) eX y)) ∧
  (∀ x y, gX.HasWire x y → x ≠ .port 0 0 → y ≠ .port 0 0 → x ≠ .port 0 1 → y ≠ .port 0 1 →
    x ≠ .pin 0 → y ≠ .pin 0 → r.net.HasWire (shiftEpIn B x) (shiftEpIn B y)) ∧
  ((fun id => (SourcePlacementRecovery.fork? r₀ id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup A T₀) ∧
  ((fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup A T) ∧
  (∀ m tg, (m, tg) ∈ r₀.net.nodes → m ≠ B →
    requestAt r (shiftOut B (K - 1) m) = requestAt r₀ m) ∧
  (∀ m tg, (m, tg) ∈ gX.nodes → m ≠ 0 →
    requestAt r (B + m - 1) = (requestAt (refInit A' X) m).map (mapDescriptor p))

private def mkBij (target : Nat → Nat) : Nat → Names
  | 0 => idNames
  | k + 1 =>
    let f := mkBij target k
    f.adjust (f.name k) (target k)

private def eqEndpointFast : Endpoint → Endpoint → Bool
  | .pin a, .pin b => a == b
  | .port n₁ s₁, .port n₂ s₂ => n₁ == n₂ && s₁ == s₂
  | _, _ => false

private def hasWireFast (ws : List Wire) (e₁ e₂ : Endpoint) : Bool :=
  ws.any fun w => (eqEndpointFast w.1 e₁ && eqEndpointFast w.2 e₂) ||
                  (eqEndpointFast w.1 e₂ && eqEndpointFast w.2 e₁)

private def isNfrcNegTag : Tag → Bool | .nfrcNeg => true | _ => false

private def isLamTag : Tag → Bool | .lam => true | _ => false

private def replayPrefixScriptAux (B q : Nat) (g : Net Tag)
    (env : List (Nat × ResidualRequests.Descriptor)) (st : ActionStats) :
    List (Nat × Nat) → Option ActionStats
  | [] =>
    if g.nodes.all (fun x => (x.1 == q && isNfrcNegTag x.2) || (x.1 == B && isLamTag x.2)) &&
       g.nodes.any (fun x => x.1 == q && isNfrcNegTag x.2) &&
       hasWireFast g.wires (.pin 0) (.port q 1) &&
       hasWireFast g.wires (.port q 0) (.port B 0) then
      some st
    else none
  | (i, j) :: rest =>
    if i == B || j == B then none
    else match fLookup i g.nodes, fLookup j g.nodes with
    | some a, some b =>
      if isPosTag a && isNegTag b && hasPrincipalWire g.wires i j then
        let bit :=
          if isDupPosTag a && isDupNegTag b then
            match fLookup i env, fLookup j env with
            | some p, some n => beqKeyFast (p.owner, p.base.cut) (n.owner, n.base.cut)
            | _, _ => false
          else false
        match nativeRhs bit a b with
        | none => none
        | some rhs =>
          let next := fNextId g.nodes 0
          replayPrefixScriptAux B q (fContractPart g next i j a b rhs)
            (stepDescMapFan env next i j a b bit rhs)
            (bumpStats st (actionOf a b bit))
            rest
      else none
    | _, _ => none

private def replayPrefixScript (A : Placement) (t : Term) (B q : Nat) (script : List (Nat × Nat)) :
    Option ActionStats :=
  replayPrefixScriptAux B q (compileRoot A t) (initDescMap A t) ⟨0, 0, 0, 0, 0, 0, 0⟩ script

private def scaleAddIdStats (st : ActionStats) (n : Nat) : ActionStats where
  steps := st.steps * n + 2
  betas := st.betas * n
  comms := st.comms * n
  anns := st.anns * n
  dupApps := st.dupApps * n
  lappDups := st.lappDups * n
  rotations := st.rotations * n

private def lamOmPlace (b0 b1 b2 b3 : Bool) : Placement :=
  fun p => (b0 && beqAddrFast p []) || (b1 && beqAddrFast p [.arg]) ||
           (b2 && beqAddrFast p [.arg, .fn, .body]) || (b3 && beqAddrFast p [.arg, .arg, .body])

private def scriptC22AppHead : List (Nat × Nat) :=
  [(2, 1), (3, 0), (7, 6), (16, 5), (15, 4), (8, 18), (19, 14), (17, 11), (29, 10), (21, 32),
   (28, 9), (37, 22), (33, 36), (13, 27), (37, 31), (36, 35), (41, 43), (20, 26), (46, 30), (45, 34),
   (44, 48), (49, 25), (47, 40), (24, 53), (50, 52)]

private def scriptC22AppLast : List (Nat × Nat) :=
  [(2, 1), (7, 6), (3, 0), (14, 11), (8, 15), (12, 4), (13, 5), (21, 9), (22, 10), (23, 18),
   (17, 20), (24, 19), (30, 26), (25, 33), (34, 29), (38, 28), (39, 32), (41, 27), (42, 31), (47, 44),
   (43, 49), (50, 46), (51, 37), (52, 54), (36, 55)]

private def scriptC22AppFan : List (Nat × Nat) :=
  [(2, 1), (3, 0), (7, 6), (17, 11), (22, 10), (21, 9), (26, 29), (16, 5), (13, 20), (32, 24),
   (31, 28), (36, 38), (15, 4), (8, 18), (30, 43), (42, 25), (41, 19), (43, 23), (42, 27), (39, 45),
   (44, 35), (47, 49), (40, 14), (46, 54), (53, 50)]

private def scriptC22Lapp : List (Nat × Nat) :=
  [(1, 0), (2, 12), (3, 13), (4, 16), (7, 6), (19, 17), (8, 22), (23, 18), (9, 26), (30, 29),
   (10, 32), (25, 38), (21, 11), (43, 39), (42, 33), (5, 40), (42, 34), (20, 45), (48, 46), (24, 51),
   (52, 47), (31, 55), (56, 35), (37, 58), (54, 64), (15, 44), (50, 41), (72, 65), (71, 59), (66, 69),
   (71, 60), (76, 61), (62, 75), (72, 76), (80, 77), (36, 79), (43, 80), (49, 82), (53, 83), (57, 81),
   (67, 70), (84, 82), (89, 83), (63, 88), (85, 89), (93, 90), (28, 92)]

private def scriptC32App : List (Nat × Nat) :=
  [(2, 1), (3, 0), (9, 7), (17, 4), (18, 8), (22, 6), (21, 5), (10, 20), (25, 16), (26, 24),
   (19, 13), (39, 12), (27, 42), (38, 11), (47, 28), (43, 46), (32, 36), (47, 40), (46, 44), (23, 37),
   (53, 41), (34, 56), (52, 45), (61, 35), (57, 60), (15, 51), (61, 55), (60, 59), (65, 67), (33, 50),
   (70, 54), (69, 58), (68, 72), (73, 49), (76, 31), (71, 64), (74, 79), (48, 80), (30, 83), (77, 82)]

private def scriptC32Lapp : List (Nat × Nat) :=
  [(1, 0), (2, 14), (3, 15), (4, 18), (9, 7), (21, 19), (22, 8), (10, 24), (29, 20), (30, 28),
   (11, 32), (40, 35), (41, 39), (12, 42), (31, 52), (51, 48), (38, 56), (23, 13), (61, 53), (60, 43),
   (5, 58), (60, 44), (25, 63), (66, 64), (36, 69), (70, 65), (46, 73), (74, 45), (54, 76), (72, 82),
   (6, 62), (26, 87), (37, 91), (47, 95), (55, 98), (94, 102), (17, 86), (27, 59), (110, 57), (109, 49),
   (90, 108), (112, 103), (111, 99), (68, 107), (114, 83), (113, 77), (84, 111), (113, 78), (88, 116), (119, 117),
   (92, 122), (123, 118), (96, 126), (127, 79), (100, 129), (125, 135), (104, 115), (121, 109), (143, 136), (142, 130),
   (137, 140), (142, 131), (147, 132), (133, 146), (143, 147), (151, 148), (80, 150), (114, 151), (120, 153), (124, 154),
   (128, 152), (138, 141), (155, 153), (160, 154), (134, 159), (156, 160), (164, 161), (50, 163), (61, 164), (67, 166),
   (71, 167), (75, 165), (85, 112), (168, 166), (89, 171), (174, 172), (93, 177), (178, 173), (97, 181), (182, 167),
   (101, 184), (180, 190), (105, 170), (176, 110), (198, 191), (197, 185), (192, 195), (197, 186), (202, 187), (188, 201),
   (198, 202), (206, 203), (81, 205), (169, 206), (175, 208), (179, 209), (183, 207), (193, 196), (210, 208), (215, 209),
   (189, 214), (211, 215), (219, 216), (34, 218)]

private def scriptCommIdApp : List (Nat × Nat) :=
  [(4, 3), (5, 2), (9, 8), (17, 7), (16, 6), (10, 19), (20, 1), (18, 13), (27, 12), (22, 30),
   (26, 11), (35, 23), (31, 34), (14, 25), (35, 29), (34, 33), (36, 37), (21, 24), (34, 28), (33, 32), (35, 36)]

private def scriptCommIdLapp : List (Nat × Nat) :=
  [(1, 0), (2, 16), (3, 18), (4, 20), (5, 21), (6, 19), (9, 8), (22, 20), (10, 25), (26, 21),
   (11, 29), (30, 17), (12, 32), (28, 38), (24, 13), (43, 39), (42, 33), (7, 40), (42, 34), (23, 45),
   (48, 46), (27, 51), (52, 47), (31, 55), (56, 35), (37, 58), (54, 64), (50, 41), (69, 65), (68, 59),
   (14, 44), (68, 66), (72, 60), (70, 71), (74, 75), (62, 61), (73, 74), (36, 75), (43, 76), (49, 78),
   (53, 79), (57, 77), (69, 67), (80, 78), (82, 83), (63, 79), (81, 82)]

private def scriptSelfDoubleApp : List (Nat × Nat) :=
  [(3, 2), (6, 5), (12, 4), (14, 10), (19, 8), (9, 22), (26, 27), (18, 7), (29, 15), (23, 28),
   (13, 16), (29, 20), (28, 26), (30, 17), (35, 21), (25, 38), (42, 43), (34, 27), (45, 31), (39, 44),
   (24, 33), (45, 37), (44, 43), (46, 47), (41, 32), (44, 36), (43, 42), (45, 46), (40, 1)]

private def scriptSelfDoubleLapp : List (Nat × Nat) :=
  [(1, 0), (2, 12), (3, 14), (4, 15), (6, 5), (18, 16), (7, 21), (22, 17), (8, 24), (9, 30),
   (34, 35), (20, 10), (37, 31), (36, 25), (19, 34), (36, 26), (23, 39), (40, 27), (29, 42), (33, 48),
   (52, 53), (38, 35), (55, 49), (54, 43), (28, 52), (54, 44), (37, 57), (60, 58), (41, 63), (64, 59),
   (47, 66), (51, 72), (76, 77), (62, 53), (79, 73), (78, 67), (32, 56), (78, 76), (82, 68), (80, 81),
   (84, 85), (70, 69), (83, 84), (74, 85), (46, 45), (55, 80), (61, 82), (65, 83), (79, 77), (86, 84),
   (88, 89), (71, 85), (87, 88), (75, 89), (50, 81)]

private def scriptKIdOmegaLapp : List (Nat × Nat) :=
  [(1, 0), (2, 14), (3, 16), (4, 17), (7, 5), (8, 17), (9, 19), (18, 10), (23, 20), (22, 21),
   (11, 16), (12, 18), (17, 13), (22, 19), (21, 20)]

private def scriptKIdOmegaMixed : List (Nat × Nat) :=
  [(3, 2), (4, 1), (7, 5), (8, 15), (16, 10), (18, 9), (21, 17), (19, 20), (11, 14), (15, 13),
   (17, 12), (20, 16), (18, 19)]

private def lamOmScript : Bool → Bool → Bool → Bool → List (Nat × Nat)
  | false, false, false, false => [(1, 0), (2, 12), (3, 13), (15, 16), (5, 4), (6, 16), (7, 18), (17, 8), (22, 19), (21, 20), (9, 15), (10, 17), (16, 11), (21, 18), (20, 19)]
  | false, false, false, true  => [(1, 0), (2, 12), (3, 13), (15, 16), (5, 4), (6, 16), (7, 18), (17, 8), (22, 19), (21, 20), (9, 15), (16, 11), (18, 10), (21, 17), (19, 20)]
  | false, false, true,  false => [(1, 0), (2, 12), (3, 13), (15, 16), (5, 4), (6, 16), (17, 8), (19, 7), (22, 18), (20, 21), (9, 15), (10, 17), (16, 11), (21, 18), (20, 19)]
  | false, false, true,  true  => [(1, 0), (2, 12), (3, 13), (15, 16), (5, 4), (6, 16), (17, 8), (19, 7), (22, 18), (20, 21), (9, 15), (16, 11), (18, 10), (21, 17), (19, 20)]
  | false, true,  false, false => [(1, 0), (2, 12), (3, 13), (15, 16), (6, 5), (7, 4), (9, 8), (18, 15), (17, 16), (10, 20), (26, 22), (25, 24), (19, 11), (36, 27), (35, 28), (21, 34), (36, 29), (35, 30), (23, 33), (35, 31), (34, 32)]
  | false, true,  false, true  => [(1, 0), (2, 12), (3, 13), (15, 16), (6, 5), (7, 4), (9, 8), (18, 15), (17, 16), (19, 11), (27, 10), (32, 20), (28, 31), (21, 26), (31, 30), (34, 22), (32, 33), (23, 25), (30, 29), (33, 24), (31, 32)]
  | false, true,  true,  false => [(1, 0), (2, 12), (3, 13), (15, 16), (6, 5), (9, 8), (15, 7), (10, 18), (19, 4), (17, 11), (28, 21), (27, 22), (16, 25), (28, 23), (27, 24), (20, 30), (36, 32), (35, 34), (29, 26), (46, 37), (45, 38), (31, 44), (46, 39), (45, 40), (33, 43), (45, 41), (44, 42)]
  | false, true,  true,  true  => []
  | true,  false, false, false => [(2, 1), (3, 0), (13, 14), (5, 4), (6, 14), (7, 16), (15, 8), (20, 17), (19, 18), (9, 13), (10, 15), (14, 11), (19, 16), (18, 17)]
  | true,  false, false, true  => [(2, 1), (3, 0), (13, 14), (5, 4), (6, 14), (7, 16), (15, 8), (20, 17), (19, 18), (9, 13), (14, 11), (16, 10), (19, 15), (17, 18)]
  | true,  false, true,  false => [(2, 1), (3, 0), (13, 14), (5, 4), (6, 14), (15, 8), (17, 7), (20, 16), (18, 19), (9, 13), (10, 15), (14, 11), (19, 16), (18, 17)]
  | true,  false, true,  true  => [(2, 1), (3, 0), (13, 14), (5, 4), (6, 14), (15, 8), (17, 7), (20, 16), (18, 19), (9, 13), (14, 11), (16, 10), (19, 15), (17, 18)]
  | true,  true,  false, false => [(2, 1), (3, 0), (13, 14), (6, 5), (7, 4), (9, 8), (16, 13), (15, 14), (10, 18), (24, 20), (23, 22), (17, 11), (34, 25), (33, 26), (19, 32), (34, 27), (33, 28), (21, 31), (33, 29), (32, 30)]
  | true,  true,  false, true  => [(2, 1), (3, 0), (13, 14), (6, 5), (7, 4), (9, 8), (16, 13), (15, 14), (17, 11), (25, 10), (30, 18), (26, 29), (19, 24), (29, 28), (32, 20), (30, 31), (21, 23), (28, 27), (31, 22), (29, 30)]
  | true,  true,  true,  false => [(2, 1), (3, 0), (13, 14), (6, 5), (9, 8), (13, 7), (10, 16), (17, 4), (15, 11), (26, 19), (25, 20), (14, 23), (26, 21), (25, 22), (18, 28), (34, 30), (33, 32), (27, 24), (44, 35), (43, 36), (29, 42), (44, 37), (43, 38), (31, 41), (43, 39), (42, 40)]
  | true,  true,  true,  true  => []

/-- Executable full-certificate predicate checked by `certify_script_full`. -/
private def checkScriptFull (A : Placement) (t v : Term) (script : List (Nat × Nat))
    (readFuel : Nat) (expected : ActionStats) (expectDupPos : Bool)
    (stuckPath? : Option (List Bool) := none) : Bool :=
  match replayScript A t script with
  | none => false
  | some (g, env, st) =>
    beqActionStatsFast st expected &&
    (g.nodes.any fun x => isDupPosTag x.2) == expectDupPos &&
    (if expectDupPos then
       fLineageRead g env readFuel [] [] (.pin 0) == some v &&
       (match stuckPath? with | some sp => fHitsStuckPath g sp 20 (.pin 0) | none => true)
     else fReadAt g readFuel [] (.pin 0) == some v)

/-!
## Section 1B: Kernel-Checked Replay & Prefix Decision Certificates (LPT-Ordered)

All pure `decide +kernel` replay certificates depend only on Section 1 definitions and are placed
immediately after Section 1 in longest-processing-time-first (LPT) order so that Lean's parallel
elaborator overlaps the largest replay checks with the symbolic proof sections below.
-/

set_option Elab.async true

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem church32_allLAPP_dec :
    checkScriptFull allLAPP (Term.app (church 3) (church 2)) (church 8)
      scriptC32Lapp 90 ⟨114, 14, 6, 18, 0, 16, 22⟩ false none = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem selfDouble_lapp_pref :
    replayPrefixScript allLAPP (.app selfDouble idTerm) 11 13 scriptSelfDoubleLapp = some ⟨55, 12, 3, 12, 0, 7, 12⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem church22_allLAPP_dec :
    checkScriptFull allLAPP (Term.app (church 2) (church 2)) (church 4)
      scriptC22Lapp 60 ⟨47, 6, 2, 6, 0, 5, 10⟩ false none = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem commId_lapp_pref :
    replayPrefixScript allLAPP (.app commId idTerm) 15 83 scriptCommIdLapp = some ⟨47, 12, 2, 9, 0, 5, 12⟩ := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem church32_allAPP_dec :
    checkScriptFull allAPP (Term.app (church 3) (church 2)) (church 8)
      scriptC32App 90 ⟨40, 8, 2, 6, 4, 0, 0⟩ true none = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem selfDouble_app_pref :
    replayPrefixScript allAPP (.app selfDouble idTerm) 11 0 scriptSelfDoubleApp = some ⟨29, 9, 2, 8, 4, 0, 0⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem church22_allAPP_dec :
    checkScriptFull allAPP (Term.app (church 2) (church 2)) (church 4)
      scriptC22AppHead 60 ⟨25, 5, 1, 3, 2, 0, 0⟩ true (some [true, true]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem church22_allAPP_last_dec :
    (replayScript allAPP (Term.app (church 2) (church 2)) scriptC22AppLast).isSome = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem church22_allAPP_fan_dec :
    (replayScript allAPP (Term.app (church 2) (church 2)) scriptC22AppFan).isSome = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem commId_app_pref :
    replayPrefixScript allAPP (.app commId idTerm) 15 0 scriptCommIdApp = some ⟨21, 9, 1, 5, 2, 0, 0⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem lamOm_check_01 (b2 b3 : Bool) (hGate : ¬ (b2 = true ∧ b3 = true)) :
    (match replayScript (lamOmPlace false true b2 b3) lamIdOmega (lamOmScript false true b2 b3) with
     | none => false
     | some (g, _, _) =>
       g.nodes.all (fun x => !isFanTag x.2) && (fReadAt g 10 [] (.pin 0) == some idTerm)) = true := by
  cases b2 <;> cases b3 <;> first | exact False.elim (hGate ⟨rfl, rfl⟩) | decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem lamOm_check_11 (b2 b3 : Bool) (hGate : ¬ (b2 = true ∧ b3 = true)) :
    (match replayScript (lamOmPlace true true b2 b3) lamIdOmega (lamOmScript true true b2 b3) with
     | none => false
     | some (g, _, _) =>
       g.nodes.all (fun x => !isFanTag x.2) && (fReadAt g 10 [] (.pin 0) == some idTerm)) = true := by
  cases b2 <;> cases b3 <;> first | exact False.elim (hGate ⟨rfl, rfl⟩) | decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem lamOm_check_00 (b2 b3 : Bool) :
    (match replayScript (lamOmPlace false false b2 b3) lamIdOmega (lamOmScript false false b2 b3) with
     | none => false
     | some (g, _, _) =>
       g.nodes.all (fun x => !isFanTag x.2) && (fReadAt g 10 [] (.pin 0) == some idTerm)) = true := by
  cases b2 <;> cases b3 <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem lamOm_check_10 (b2 b3 : Bool) :
    (match replayScript (lamOmPlace true false b2 b3) lamIdOmega (lamOmScript true false b2 b3) with
     | none => false
     | some (g, _, _) =>
       g.nodes.all (fun x => !isFanTag x.2) && (fReadAt g 10 [] (.pin 0) == some idTerm)) = true := by
  cases b2 <;> cases b3 <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem kIdOmega_lapp_pref :
    replayPrefixScript allLAPP kIdOmega 6 15 scriptKIdOmegaLapp = some ⟨15, 2, 0, 0, 0, 0, 2⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem kIdOmega_mixed_pref :
    replayPrefixScript mixedArgGate kIdOmega 6 0 scriptKIdOmegaMixed = some ⟨13, 2, 0, 0, 0, 0, 0⟩ := by
  decide +kernel

/-! ## Section 1: Placements, Combinators, Action Accounting, & Core Primitives -/


theorem actionStats_perm {as bs : List Action} (h : as.Perm bs) : actionStats as = actionStats bs := by
  simp only [actionStats, h.length_eq, h.countP_eq]

theorem actionStats_append (as bs : List Action) :
    actionStats (as ++ bs) =
      { steps := (actionStats as).steps + (actionStats bs).steps
        betas := (actionStats as).betas + (actionStats bs).betas
        comms := (actionStats as).comms + (actionStats bs).comms
        anns := (actionStats as).anns + (actionStats bs).anns
        dupApps := (actionStats as).dupApps + (actionStats bs).dupApps
        lappDups := (actionStats as).lappDups + (actionStats bs).lappDups
        rotations := (actionStats as).rotations + (actionStats bs).rotations } := by
  simp only [actionStats, List.length_append, List.countP_append]

theorem actionStats_reverse (as : List Action) : actionStats as.reverse = actionStats as :=
  actionStats_perm (List.reverse_perm as)

theorem history_actionStats {o : Oracle} {A : Placement} {t : Term} {fs : List Frame} {r : RefState}
    (tr : Trace (RefFire o) fs (refInit A t) r) :
    actionStats (r.past.map Frame.action) = actionStats (fs.map Frame.action) := by
  rw [FixedReference.past_of_trace tr]
  simp only [refInit, List.append_nil, List.map_reverse]
  exact actionStats_reverse _

/-! ### Section 1A: Basic Closedness & Normalization Lemmas -/

theorem idTerm_closed : idTerm.Closed := Nat.zero_lt_succ 0
theorem kTerm_closed : kTerm.Closed := by simp [kTerm, Term.Closed, Term.Scoped]
theorem dupTerm_closed : dupTerm.Closed := by simp [dupTerm, Term.Closed, Term.Scoped]
theorem omegaTerm_closed : omegaTerm.Closed := ⟨dupTerm_closed, dupTerm_closed⟩
theorem kIdOmega_closed : kIdOmega.Closed := ⟨⟨kTerm_closed, idTerm_closed⟩, omegaTerm_closed⟩
theorem lamIdOmega_closed : lamIdOmega.Closed := ⟨by simp [idTerm, Term.Scoped], omegaTerm_closed⟩

private theorem iter_scoped (n : Nat) {f x : Term} {d : Nat} (hf : f.Scoped d) (hx : x.Scoped d) :
    (iter n f x).Scoped d := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact ⟨hf, ih⟩

theorem church_closed (n : Nat) : (church n).Closed :=
  iter_scoped n (by decide : 1 < 2) (by decide : 0 < 2)

theorem commId_closed : commId.Closed := ⟨⟨church_closed 2, church_closed 2⟩, idTerm_closed⟩
theorem doubleId_closed : doubleId.Closed := by simp [doubleId, idTerm, Term.Closed, Term.Scoped]
theorem selfDouble_closed : selfDouble.Closed := ⟨dupTerm_closed, doubleId_closed⟩

theorem iterWrap_closed {U t : Term} (hU : U.Closed) (ht : t.Closed) (n : Nat) :
    (iterWrap U n t).Closed := by
  induction n with
  | zero => exact ht
  | succ _ ih => exact ⟨hU, ih⟩

theorem commIdChain_closed (n : Nat) : (commIdChain n).Closed :=
  iterWrap_closed commId_closed idTerm_closed n

theorem selfDoubleChain_closed (n : Nat) : (selfDoubleChain n).Closed :=
  iterWrap_closed selfDouble_closed idTerm_closed n

theorem sharedIdTower_closed (n : Nat) : (sharedIdTower n).Closed := by
  induction n with
  | zero => exact idTerm_closed
  | succ _ ih => exact ⟨dupTerm_closed, ih⟩

theorem kTowerOmega_closed (n : Nat) : (kTowerOmega n).Closed :=
  ⟨⟨kTerm_closed, sharedIdTower_closed n⟩, omegaTerm_closed⟩

theorem kChurch23Omega_closed : kChurch23Omega.Closed :=
  ⟨⟨kTerm_closed, ⟨church_closed 2, church_closed 3⟩⟩, omegaTerm_closed⟩

theorem reduces_trans {a b c : Term} (h1 : a.Reduces b) (h2 : b.Reduces c) : a.Reduces c := by
  induction h1 with
  | refl _ => exact h2
  | step e _ ih => exact .step e (ih h2)

theorem reduces_lam {b b' : Term} (h : b.Reduces b') : (Term.lam b).Reduces (.lam b') := by
  induction h with
  | refl _ => exact .refl _
  | step e _ ih => exact .step (.body e) ih

theorem reduces_app_fn {f f' a : Term} (h : f.Reduces f') : (Term.app f a).Reduces (.app f' a) := by
  induction h with
  | refl _ => exact .refl _
  | step e _ ih => exact .step (.fn e) ih

theorem reduces_app_arg {f a a' : Term} (h : a.Reduces a') : (Term.app f a).Reduces (.app f a') := by
  induction h with
  | refl _ => exact .refl _
  | step e _ ih => exact .step (.arg e) ih

private theorem rename_closed_eq {t : Term} (ct : t.Closed) (ρ : Nat → Nat) : t.rename ρ = t := by
  have go : ∀ {t : Term} {d : Nat} (ht : t.Scoped d) (ρ : Nat → Nat),
      (∀ i < d, ρ i = i) → t.rename ρ = t := by
    intro t
    induction t with
    | var i => intro d hi ρ hρ; simp [Term.rename, hρ i hi]
    | lam b ih =>
      intro d hb ρ hρ
      simp only [Term.rename, Term.lam.injEq]
      apply ih hb
      intro i hi
      cases i with
      | zero => rfl
      | succ j => simp [Term.liftRename, hρ j (Nat.lt_of_succ_lt_succ hi)]
    | app f a ihf iha =>
      intro d h ρ hρ
      simp only [Term.rename, Term.app.injEq]
      exact ⟨ihf h.1 ρ hρ, iha h.2 ρ hρ⟩
  exact go ct ρ (fun _ hi => False.elim (Nat.not_lt_zero _ hi))

private theorem instantiate_closed_eq {t a : Term} (ct : t.Closed) : t.instantiate a = t := by
  have go : ∀ {t : Term} {d : Nat} (ht : t.Scoped d) (σ : Nat → Term),
      (∀ i < d, σ i = .var i) → t.substitute σ = t := by
    intro t
    induction t with
    | var i => intro d hi σ hσ; exact hσ i hi
    | lam b ih =>
      intro d hb σ hσ
      simp only [Term.substitute, Term.lam.injEq]
      apply ih hb
      intro i hi
      cases i with
      | zero => rfl
      | succ j => simp [Term.liftSubst, hσ j (Nat.lt_of_succ_lt_succ hi), Term.rename]
    | app f a ihf iha =>
      intro d h σ hσ
      simp only [Term.substitute, Term.app.injEq]
      exact ⟨ihf h.1 σ hσ, iha h.2 σ hσ⟩
  exact go ct _ (fun _ hi => False.elim (Nat.not_lt_zero _ hi))

theorem k_beta_reduces {a b : Term} (ca : a.Closed) :
    (Term.app (.app kTerm a) b).Reduces a := by
  have h1 : (Term.app kTerm a).Beta (.lam (a.rename Nat.succ)) := by
    simpa [kTerm, Term.instantiate, Term.substitute, Term.liftSubst] using
      Term.Beta.contract (.lam (.var 1)) a
  rw [rename_closed_eq ca Nat.succ] at h1
  have h2 : (Term.app (.lam a) b).Beta a := by
    have hc := Term.Beta.contract a b
    rwa [instantiate_closed_eq ca] at hc
  exact .step (.fn h1) (.step h2 (.refl a))

theorem church22_normalFormOf : (Term.app (church 2) (church 2)).NormalFormOf (church 4) :=
  Term.normalizeFor_sound (fuel := 12) (by decide +kernel)

theorem church23_normalFormOf : (Term.app (church 2) (church 3)).NormalFormOf (church 9) :=
  Term.normalizeFor_sound (fuel := 24) (by decide +kernel)

theorem church32_normalFormOf : (Term.app (church 3) (church 2)).NormalFormOf (church 8) :=
  Term.normalizeFor_sound (fuel := 30) (by decide +kernel)

theorem commId_reduces_id : commId.Reduces idTerm :=
  (Term.normalizeFor_sound (fuel := 20) (by decide +kernel) : commId.NormalFormOf idTerm).1

theorem selfDouble_reduces_id : selfDouble.Reduces idTerm :=
  (Term.normalizeFor_sound (fuel := 12) (by decide +kernel) : selfDouble.NormalFormOf idTerm).1

theorem iterWrap_reduces_id {U : Term} (hU : U.Reduces idTerm) (n : Nat) :
    (iterWrap U n idTerm).Reduces idTerm := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have h1 : (Term.app U (iterWrap U n idTerm)).Reduces (.app idTerm idTerm) :=
      reduces_trans (reduces_app_fn hU) (reduces_app_arg ih)
    have h2 : (Term.app idTerm idTerm).Beta idTerm := Term.Beta.contract (.var 0) idTerm
    exact reduces_trans h1 (.step h2 (.refl _))

theorem commIdChain_normalFormOf (n : Nat) : (commIdChain n).NormalFormOf idTerm :=
  ⟨iterWrap_reduces_id commId_reduces_id n, rfl⟩

theorem selfDoubleChain_normalFormOf (n : Nat) : (selfDoubleChain n).NormalFormOf idTerm :=
  ⟨iterWrap_reduces_id selfDouble_reduces_id n, rfl⟩

theorem sharedIdTower_normalFormOf (n : Nat) : (sharedIdTower n).NormalFormOf idTerm := by
  refine ⟨?_, rfl⟩
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have h1 : (Term.app dupTerm (sharedIdTower n)).Reduces (.app dupTerm idTerm) :=
      reduces_app_arg ih
    have h2 : (Term.app dupTerm idTerm).Beta (.app idTerm idTerm) :=
      Term.Beta.contract (.app (.var 0) (.var 0)) idTerm
    have h3 : (Term.app idTerm idTerm).Beta idTerm := Term.Beta.contract (.var 0) idTerm
    exact reduces_trans h1 (.step h2 (.step h3 (.refl _)))

theorem kIdOmega_normalFormOf : kIdOmega.NormalFormOf idTerm :=
  ⟨k_beta_reduces idTerm_closed, rfl⟩

theorem lamIdOmega_normalFormOf : lamIdOmega.NormalFormOf idTerm := by
  refine ⟨.step ?_ (.refl _), rfl⟩
  have h := Term.Beta.contract idTerm omegaTerm
  rwa [instantiate_closed_eq idTerm_closed] at h

theorem kTowerOmega_normalFormOf (n : Nat) : (kTowerOmega n).NormalFormOf idTerm :=
  ⟨reduces_trans (k_beta_reduces (sharedIdTower_closed n)) (sharedIdTower_normalFormOf n).1, rfl⟩

theorem kChurch23Omega_normalFormOf : kChurch23Omega.NormalFormOf (church 9) :=
  ⟨reduces_trans (k_beta_reduces ⟨church_closed 2, church_closed 3⟩) church23_normalFormOf.1,
    church23_normalFormOf.2⟩

/-! ### Section 1B: `frontCopyReader`, `DupPosFree`, `O4CertAt`, & `CoversNeeded` Helpers -/


theorem dupPosFree_of_fanFree {g : Net Tag} (h : FanFree g) : DupPosFree g :=
  fun id hm => (h id .dupPos hm).1 rfl

theorem dupPosFree_of_graphOf_eq {g h : Net Tag} (heq : graphOf g = graphOf h) (hdp : DupPosFree g) :
    DupPosFree h := by
  have hpres : ∀ a b : Net Tag, Presentation a b → (DupPosFree a ↔ DupPosFree b) := by
    intro a b p
    cases p with
    | rename f inv hl hr =>
      constructor
      · intro hf id mem
        obtain ⟨⟨i, tg⟩, hi, hEq⟩ := List.mem_map.mp mem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact hf i hi
      · intro hf id mem
        exact hf (f id) (List.mem_map.mpr ⟨(id, .dupPos), mem, rfl⟩)
    | order ns _ =>
      exact ⟨fun hf id mem => hf id (ns.mem_iff.mpr mem),
             fun hf id mem => hf id (ns.mem_iff.mp mem)⟩
    | flip _ _ _ _ => exact Iff.rfl
  let P : Graph Tag → Prop := Quot.lift DupPosFree (fun a b p => propext (hpres a b p))
  have hP : P (graphOf g) := hdp
  rw [heq] at hP
  exact hP

theorem fanFree_of_graphOf_eq {g h : Net Tag} (heq : graphOf g = graphOf h) (hff : FanFree g) :
    FanFree h := by
  have hpres : ∀ a b : Net Tag, Presentation a b → (FanFree a ↔ FanFree b) := by
    intro a b p
    cases p with
    | rename f inv hl hr =>
      constructor
      · intro hf id tag mem
        obtain ⟨⟨i, tg⟩, hi, hEq⟩ := List.mem_map.mp mem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact hf i tg hi
      · intro hf id tag mem
        exact hf (f id) tag (List.mem_map.mpr ⟨(id, tag), mem, rfl⟩)
    | order ns _ =>
      exact ⟨fun hf id tag mem => hf id tag (ns.mem_iff.mpr mem),
             fun hf id tag mem => hf id tag (ns.mem_iff.mp mem)⟩
    | flip _ _ _ _ => exact Iff.rfl
  let P : Graph Tag → Prop := Quot.lift FanFree (fun a b p => propext (hpres a b p))
  have hP : P (graphOf g) := hff
  rw [heq] at hP
  exact hP

theorem noActivePair_of_graphOf_eq {g h : Net Tag}
    (wg : g.WellFormed nativeSignature [.neg]) (wh : h.WellFormed nativeSignature [.neg])
    (heq : graphOf g = graphOf h) (hstop : NoActivePair nativeSignature g) :
    NoActivePair nativeSignature h := by
  have h1 : FixedReference.state ⟨g, []⟩ wg = FixedReference.state ⟨h, []⟩ wh := Subtype.ext heq
  have ht1 : Terminal (Schedule.Unlabelled (FixedReference.Step false)) (FixedReference.state ⟨g, []⟩ wg) :=
    (FixedReference.terminal_iff wg false).mpr ((ref_terminal_iff _ _).mpr hstop)
  rw [h1] at ht1
  exact (ref_terminal_iff _ _).mp ((FixedReference.terminal_iff wh false).mp ht1)


private theorem select_diagWitness (b : Bool) : BindingChoice.select (diagWitness b) = some b := by
  cases b <;> decide


theorem frontCopyReader_represents :
    ReachableSourceReference.Represents frontCopyReader closedInputs compareRequests := by
  apply ReachableSourceReference.represents_of_native
  intro _ _ _ r p n _ _ _ b
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, hSel⟩
    rw [select_diagWitness] at hSel
    exact Option.some.inj hSel
  · intro hEq
    exact ⟨[], diagWitness b, ⟨rfl, by rw [hEq]⟩, select_diagWitness b⟩

theorem trace_compareRequests_to_fires {t : Term} {fs : List Frame} {r u : RefState}
    (tr : Trace (RefFire compareRequests) fs r u) :
    Trace (Fires frontCopyReader t) fs r u := by
  induction tr with
  | nil => exact .nil
  | @cons s f v _ _ edge _ ih =>
    refine .cons (SourceTableSemantics.of_justified edge fun b hPair => ?_) ih
    have hEq : compareRequests s f.positiveId f.negativeId = b :=
      SourceTableReference.recorded edge hPair
    exact ⟨[], diagWitness b, ⟨rfl, by rw [hEq]⟩, select_diagWitness b⟩

theorem coversNeeded_of_atFuel {o : Oracle} {A : Placement} {t v : Term}
    (ct : t.Closed) (nf : t.NormalFormOf v)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire o) fs (refInit A t) z)
    (stop : NoActivePair nativeSignature z.net)
    {k : Nat} (hKeyed : FrontCopyTerminal.atFuel z k = some v) :
    LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) := by
  have hTerm : Terminal (RefStep o) z := (ref_terminal_iff o z).mpr stop
  have hcert : LampingTerminalPaths.Certificate t z.net (keyAt z) :=
    (LampingTerminalPaths.halt_iff (keyAt z) ct tr.steps hTerm).mpr ⟨v, k, hKeyed, nf⟩
  exact (LampingNeededCertificate.certificate_iff (keyAt z) ct tr.steps hTerm).mp hcert

theorem coversNeeded_of_dupPosFree_readsRoot {o : Oracle} {A : Placement} {t v : Term}
    (ct : t.Closed) (nf : t.NormalFormOf v)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire o) fs (refInit A t) z)
    (stop : NoActivePair nativeSignature z.net)
    (hdp : DupPosFree z.net)
    (hread : ReadsRoot z.net v) :
    LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) := by
  obtain ⟨k, hk⟩ := hread
  have hNeg : ∀ n, (n, Tag.dupNeg) ∈ z.net.nodes → keyAt z n ≠ none := by
    intro n hn
    obtain ⟨d, hd, _⟩ := FrontCopyFanHistory.represents ct tr.steps hn (.inr rfl)
    simp [keyAt, hd]
  have hKeyed : FrontCopyTerminal.atFuel z k = some v := by
    unfold FrontCopyTerminal.atFuel
    rw [FanFreeReadback.finite_read (keyAt z) hdp hNeg]
    exact hk
  exact coversNeeded_of_atFuel ct nf tr stop hKeyed


/-! ### Section 1C: Shared Inductive & Structure Declarations (Hoisted for Full Parallel Elaboration) -/


/-! ## Section 2: Universal `O1` Church-Rosser Confluence & Keyed-Readback Schedule-Independence for ALL Placements `A` -/


private theorem renameEndpoint_id (e : Endpoint) : renameEndpoint idNames.name e = e := by
  cases e <;> rfl

private theorem renameEndpoint_comp (f g : Nat → Nat) (e : Endpoint) :
    renameEndpoint (g ∘ f) e = renameEndpoint g (renameEndpoint f e) := by
  cases e <;> rfl

private theorem renameEndpoint_undo (f : Names) (e : Endpoint) :
    renameEndpoint f.undo (renameEndpoint f.name e) = e := by
  cases e <;> simp [renameEndpoint, f.left]

private theorem renameEndpoint_name_undo (f : Names) (e : Endpoint) :
    renameEndpoint f.name (renameEndpoint f.undo e) = e := by
  cases e <;> simp [renameEndpoint, f.right]

private theorem renameEndpoint_inj (f : Names) : Function.Injective (renameEndpoint f.name) := by
  intro x y h
  simpa only [renameEndpoint_undo] using congrArg (renameEndpoint f.undo) h


private theorem adjustRange_spec (f : Names) (baseR baseS n : Nat) :
    (∀ m < baseR, f.name m < baseS → (adjustRange f baseR baseS n).name m = f.name m) ∧
    (∀ j < n, (adjustRange f baseR baseS n).name (baseR + j) = baseS + j) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    let f' := adjustRange f baseR baseS k
    constructor
    · intro m hm hfm
      have hOld := ih.1 m hm hfm
      have h1 : f'.name m ≠ f'.name (baseR + k) := fun h => by have := f'.injective h; omega
      have h2 : f'.name m ≠ baseS + k := by rw [hOld]; omega
      exact (f'.adjust_away _ _ m h1 h2).trans hOld
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; exact f'.adjust_at (baseR + j) (baseS + j)
      · have hjlt : j < k := by omega
        have hPrev := ih.2 j hjlt
        have h1 : f'.name (baseR + j) ≠ f'.name (baseR + k) := fun h => by have := f'.injective h; omega
        have h2 : f'.name (baseR + j) ≠ baseS + k := by rw [hPrev]; omega
        exact (f'.adjust_away _ _ (baseR + j) h1 h2).trans hPrev

private theorem contract_hasWire_rename {g h rhs : Net Tag} {i j : Nat} {a b : Tag} {f f' : Names}
    (wfg : g.WellFormed nativeSignature [.neg]) (wfh : h.WellFormed nativeSignature [.neg])
    (liveG : ActiveAt nativeSignature g i j a b)
    (liveH : ActiveAt nativeSignature h (f.name i) (f.name j) a b)
    (typed : ValidRHS nativeSignature a b rhs)
    (hWires : ∀ x y, g.HasWire x y → h.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y))
    (hOld : ∀ m tg, (m, tg) ∈ g.nodes → f'.name m = f.name m)
    (hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (g.nextId + k) = h.nextId + k) :
    ∀ x y, (contract nativeSignature g i j a b rhs).HasWire x y →
      (contract nativeSignature h (f.name i) (f.name j) a b rhs).HasWire
        (renameEndpoint f'.name x) (renameEndpoint f'.name y) := by
  let hMapJoint : Joint → Joint := fun
    | .socket k => .socket k
    | .outer e => .outer (renameEndpoint f'.name e)
  have hInj : Function.Injective (renameEndpoint f'.name) := renameEndpoint_inj f'
  have hRenEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g.wires →
      renameEndpoint f'.name e = renameEndpoint f.name e := by
    intro e he; cases e with
    | pin _ => rfl
    | port m s =>
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfg).declared he
      simp [renameEndpoint, hOld m tg hm]
  have hOldEnd : ∀ {e : Endpoint} {x : Joint}, e ∈ FanNativeWires.ends g.wires →
      oldEnd i j (nativeSignature.aux a).length e = some x →
      oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length (renameEndpoint f.name e) = some (hMapJoint x) := by
    intro e x he hx; cases e with
    | pin k => simp only [oldEnd, Option.some.injEq] at hx; subst hx; rfl
    | port m s =>
      cases s with
      | zero =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hx
        · by_cases hmj : m = j
          · subst hmj; simp [oldEnd, hmi] at hx
          · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have h2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx; cases hx
            have hEqEnd := hRenEnd he
            simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
            exact (Endpoint.port.inj hEqEnd).1.symm
      | succ s' =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hx; cases hx; simp [renameEndpoint, oldEnd, hMapJoint]
        · by_cases hmj : m = j
          · have hji : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            subst hmj; simp [oldEnd, hmi] at hx; cases hx; simp [renameEndpoint, oldEnd, hji, hMapJoint]
          · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have h2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx; cases hx
            have hEqEnd := hRenEnd he
            simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
            exact (Endpoint.port.inj hEqEnd).1.symm
  have hNewEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends rhs.wires →
      newEnd h.nextId e = hMapJoint (newEnd g.nextId e) := by
    intro e he; cases e with
    | pin _ => rfl
    | port k s =>
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed typed).declared he
      simp [newEnd, hMapJoint, renameEndpoint, hNew k tg hm]
  intro x y hxy
  obtain ⟨hne, walk⟩ := (hasWire_iff wfg liveG typed x y).mp hxy
  apply (hasWire_iff wfh liveH typed _ _).mpr
  refine ⟨fun eq => hne (hInj eq), ?_⟩
  let wsG := staged nativeSignature g i j a rhs
  let wsH := staged nativeSignature h (f.name i) (f.name j) a rhs
  have hEdge : ∀ {u v : Joint}, (u, v) ∈ wsG → Walk wsH (hMapJoint u) (hMapJoint v) := by
    intro u v huv
    rcases List.mem_append.mp huv with hold | hnew
    · obtain ⟨⟨e1, e2⟩, hmem, hboth⟩ := List.mem_filterMap.mp hold
      change both (oldEnd i j (nativeSignature.aux a).length) (e1, e2) = some (u, v) at hboth
      cases ho1 : oldEnd i j (nativeSignature.aux a).length e1 with
      | none => simp [both, ho1] at hboth
      | some u' =>
        cases ho2 : oldEnd i j (nativeSignature.aux a).length e2 with
        | none => simp [both, ho1, ho2] at hboth
        | some v' =>
          simp [both, ho1, ho2] at hboth; obtain ⟨rfl, rfl⟩ := hboth
          have hwH : h.HasWire (renameEndpoint f.name e1) (renameEndpoint f.name e2) := hWires e1 e2 (.inl hmem)
          have h1 := hOldEnd (FanNativeWires.end_of_wire (.inl hmem)) ho1
          have h2 := hOldEnd (FanNativeWires.end_of_wire (.inr hmem)) ho2
          refine hwH.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
            change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h1, h2]⟩)))
            (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
              change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h2, h1]⟩))).symm)
    · obtain ⟨⟨e1, e2⟩, hmem, hEq⟩ := List.mem_map.mp hnew
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rw [← hNewEnd (FanNativeWires.end_of_wire (.inl hmem)), ← hNewEnd (FanNativeWires.end_of_wire (.inr hmem))]
      exact Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(e1, e2), hmem, rfl⟩))
  have hWalk : ∀ {u v : Joint}, Walk wsG u v → Walk wsH (hMapJoint u) (hMapJoint v) := by
    intro u v w; induction w with
    | refl _ => exact .refl _
    | edge m => exact hEdge m
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact hWalk walk

private theorem request_preserved_step {base : Nat → Option SourceForkRequests.Request}
    {o : Oracle} {r u : RefState} {f : Frame}
    (step : RefFire o r f u) {m : Nat} {t : Tag}
    (mem : (m, t) ∈ r.net.nodes) (hmp : m ≠ f.positiveId) (hmn : m ≠ f.negativeId) :
    FrontCopyFanHistory.history base u.past m = FrontCopyFanHistory.history base r.past m := by
  cases step with
  | fire _ _ =>
    have hlt : m < r.net.nextId := r.net.lt_nextId_of_mem mem
    simp only [frameOf] at hmp hmn
    simp [FrontCopyFanHistory.history, FrontCopyFanHistory.advance, frameOf, hlt, hmp, hmn]

private theorem request_born_step {base : Nat → Option SourceForkRequests.Request}
    {o : Oracle} {r u : RefState} {f : Frame}
    (step : RefFire o r f u) (k : Nat) :
    FrontCopyFanHistory.history base u.past (r.net.nextId + k) =
      match f.action.pairing with
      | some true => none
      | some false => do
        let p ← FrontCopyFanHistory.history base r.past f.positiveId
        let n ← FrontCopyFanHistory.history base r.past f.negativeId
        FrontCopyFanHistory.born p n k
      | none =>
        if f.action.positive = .dupPos then
          (FrontCopyFanHistory.history base r.past f.positiveId).map ResidualRequests.Descriptor.asFront
        else if f.action.negative = .dupNeg then
          (FrontCopyFanHistory.history base r.past f.negativeId).map ResidualRequests.Descriptor.asFront
        else none := by
  cases step with
  | fire _ _ =>
    have hge : ¬ (r.net.nextId + k < r.net.nextId) := by omega
    have hsub : r.net.nextId + k - r.net.nextId = k := by omega
    simp only [FrontCopyFanHistory.history, FrontCopyFanHistory.advance, frameOf, hge, ↓reduceIte, hsub]
    rfl

private theorem base_preserved_step {o : Oracle} {r u : RefState} {f : Frame} {t : Term} {A : Placement}
    (step : RefFire o r f u)
    (hBase : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t) :
    (fun id => (SourcePlacementRecovery.fork? u id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
  funext id
  have hinit : u.initialNet = r.initialNet := step.initialNet_eq
  have hfk : SourcePlacementRecovery.fork? u id = SourcePlacementRecovery.fork? r id := by
    simp [SourcePlacementRecovery.fork?, RefState.source?, SourcePlacementRecovery.placement, hinit]
  rw [hfk]; exact congrFun hBase id

private theorem base_of_steps {o : Oracle} {t : Term} {A : Placement} (ct : t.Closed)
    {k : Nat} {r : RefState} (pre : Steps (RefStep o) k (refInit A t) r) :
    (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
  funext id; rw [SourcePlacementRecovery.fork_of_steps ct pre id]; rfl

private theorem nativeRhs_node_ids_lt {a b : Tag} {bit : Bool} {rhs : Net Tag}
    (rule : nativeRhs bit a b = some rhs) {k : Nat} {tg : Tag} (hm : (k, tg) ∈ rhs.nodes) :
    k < rhs.nodes.length := by
  have hAll : ∀ a' b' bit', (nativeRhs bit' a' b').all (fun rhs' =>
      rhs'.nodes.all (fun x => decide (x.1 < rhs'.nodes.length))) = true := by
    intro a' b' bit'; cases a' <;> cases b' <;> cases bit' <;> rfl
  have hr := hAll a b bit; rw [rule] at hr
  exact of_decide_eq_true (List.all_eq_true.mp hr (k, tg) hm)

theorem CompareBisim.refl {o : Oracle} {t : Term} {A : Placement} (ct : t.Closed)
    {k : Nat} {r : RefState} (pre : Steps (RefStep o) k (refInit A t) r) :
    CompareBisim t A r r idNames := by
  have wf := reference_wellFormed pre (compileRoot_wellFormed A t ct)
  have hBase := base_of_steps ct pre
  refine ⟨wf, wf, fun _ _ => Iff.rfl, fun x y h => by simpa [renameEndpoint_id] using h,
    hBase, hBase, fun _ _ _ => rfl⟩

theorem CompareBisim.graphOf_eq {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) : graphOf r.net = graphOf s.net :=
  IdentityOperandReduction.graph_of_forward f h.wfR h.wfS h.nodes h.wires

theorem CompareBisim.keyAt_eq {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) {m : Nat} {tg : Tag} (hm : (m, tg) ∈ r.net.nodes) :
    keyAt s (f.name m) = keyAt r m := by
  simp only [keyAt, h.reqs m tg hm]

theorem CompareBisim.compareRequests_eq {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) {m₁ m₂ : Nat} {tg₁ tg₂ : Tag}
    (h1 : (m₁, tg₁) ∈ r.net.nodes) (h2 : (m₂, tg₂) ∈ r.net.nodes) :
    compareRequests s (f.name m₁) (f.name m₂) = compareRequests r m₁ m₂ := by
  simp only [compareRequests, h.keyAt_eq h1, h.keyAt_eq h2]

private theorem wires_iff_of_bisim {g h : Net Tag} {f : Names}
    (wg : g.WellFormed nativeSignature [.neg]) (wh : h.WellFormed nativeSignature [.neg])
    (nodes : ∀ m tg, (m, tg) ∈ g.nodes ↔ (f.name m, tg) ∈ h.nodes)
    (wires : ∀ x y, g.HasWire x y → h.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y)) :
    ∀ x y, h.HasWire x y → g.HasWire (renameEndpoint f.undo x) (renameEndpoint f.undo y) := by
  have hSlot : ∀ x, x ∈ (h.portList nativeSignature [.neg]).map Prod.fst →
      renameEndpoint f.undo x ∈ (g.portList nativeSignature [.neg]).map Prod.fst := by
    intro x hx; rw [ContractInventory.keys] at hx ⊢
    rcases List.mem_append.mp hx with hpin | hcell
    · obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hpin
      cases x with
      | pin _ => exact List.mem_append_left _ (List.mem_map.mpr ⟨k, hk, hEq⟩)
      | port _ _ => cases hEq
    · obtain ⟨⟨n, a⟩, hm, hslot⟩ := List.mem_flatMap.mp hcell
      obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hslot
      cases x with
      | pin _ => cases hEq
      | port i s =>
        obtain ⟨rfl, rfl⟩ := Endpoint.port.inj hEq
        have hmG : (f.undo n, a) ∈ g.nodes := (nodes (f.undo n) a).mpr (by simpa [f.right] using hm)
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(f.undo n, a), hmG, List.mem_map.mpr ⟨k, hk, rfl⟩⟩)
  intro x y hxy
  have hxMem := hSlot x ((ContractInventory.declared_ends wh).mem_iff.mp (FanNativeWires.end_of_wire hxy))
  obtain ⟨⟨l, r⟩, old, atX⟩ := List.mem_flatMap.mp ((ContractInventory.declared_ends wg).mem_iff.mpr hxMem)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atX
  have mate : ∀ {a b}, g.HasWire a b → h.HasWire (renameEndpoint f.name a) y → b = renameEndpoint f.undo y := by
    intro a b hab hgot
    simpa [renameEndpoint_undo] using congrArg (renameEndpoint f.undo) (unique_mate (ends_unique wh) (wires a b hab) hgot)
  have hxEq : renameEndpoint f.name (renameEndpoint f.undo x) = x := renameEndpoint_name_undo f x
  rcases atX with hEq | hEq
  · rw [hEq] at hxEq; rw [hEq, ← mate (.inl old) (hxEq ▸ hxy)]; exact .inl old
  · rw [hEq] at hxEq; rw [hEq, ← mate (.inr old) (hxEq ▸ hxy)]; exact .inr old

theorem CompareBisim.symm {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) : CompareBisim t A s r (symmNames f) := by
  refine ⟨h.wfS, h.wfR, ?_, wires_iff_of_bisim h.wfR h.wfS h.nodes h.wires, h.baseS, h.baseR, ?_⟩
  · intro m tg; simpa [symmNames, f.right] using (h.nodes (f.undo m) tg).symm
  · intro m tg hm
    have hmR : (f.undo m, tg) ∈ r.net.nodes := (h.nodes (f.undo m) tg).mpr (by simpa [f.right] using hm)
    simpa [symmNames, f.right] using (h.reqs (f.undo m) tg hmR).symm

theorem CompareBisim.trans {t : Term} {A : Placement} {r s u : RefState} {f g : Names}
    (h1 : CompareBisim t A r s f) (h2 : CompareBisim t A s u g) :
    CompareBisim t A r u (compNames f g) := by
  refine ⟨h1.wfR, h2.wfS, fun m tg => (h1.nodes m tg).trans (h2.nodes (f.name m) tg),
    fun x y hxy => by simpa [compNames, renameEndpoint_comp] using h2.wires _ _ (h1.wires x y hxy),
    h1.baseR, h2.baseS, fun m tg hm => (h2.reqs (f.name m) tg ((h1.nodes m tg).mp hm)).trans (h1.reqs m tg hm)⟩

private theorem CompareBisim.mate_eq {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) (e : Endpoint) :
    Readback.mate s.net (renameEndpoint f.name e) = (Readback.mate r.net e).map (renameEndpoint f.name) := by
  have regR := FanNativeWires.Regular.of_wellFormed h.wfR
  have regS := FanNativeWires.Regular.of_wellFormed h.wfS
  cases hm : Readback.mate r.net e with
  | some y =>
    have hwR : r.net.HasWire e y := PassiveReadNormal.mate_wire hm
    exact ReadbackSockets.mate_of_wire regS (h.wires e y hwR)
  | none =>
    cases hs : Readback.mate s.net (renameEndpoint f.name e) with
    | none => rfl
    | some z =>
      have hwS : s.net.HasWire (renameEndpoint f.name e) z := PassiveReadNormal.mate_wire hs
      have hwR := h.symm.wires (renameEndpoint f.name e) z hwS
      simp only [symmNames, renameEndpoint_undo] at hwR
      have hR := ReadbackSockets.mate_of_wire regR hwR
      rw [hm] at hR; cases hR

private theorem CompareBisim.label_eq {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) (m : Nat) :
    Readback.label s.net (f.name m) = Readback.label r.net m := by
  have regR := FanNativeWires.Regular.of_wellFormed h.wfR
  have regS := FanNativeWires.Regular.of_wellFormed h.wfS
  cases hl : Readback.label r.net m with
  | some tg =>
    have hmR : (m, tg) ∈ r.net.nodes := PassiveReadNormal.label_live hl
    exact ReadbackSockets.label_of_mem regS ((h.nodes m tg).mp hmR)
  | none =>
    cases hs : Readback.label s.net (f.name m) with
    | none => rfl
    | some tg =>
      have hmS : (f.name m, tg) ∈ s.net.nodes := PassiveReadNormal.label_live hs
      have hmR : (m, tg) ∈ r.net.nodes := (h.nodes m tg).mpr hmS
      have hR := ReadbackSockets.label_of_mem regR hmR
      rw [hl] at hR; cases hR

/-- **Keyed-Readback Transport for `CompareBisim`**: crucial for shared `allAPP` terminals where
    `DUP+` fans survive in the normal form and `FrontCopyTerminal.atFuel` is the authoritative observer. -/
theorem CompareBisim.atFuel_eq {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) (k : Nat) :
    FrontCopyTerminal.atFuel s k = FrontCopyTerminal.atFuel r k := by
  let mapCur : LineageRootObservation.Cursor GroupedStackOrder.Key →
      LineageRootObservation.Cursor GroupedStackOrder.Key :=
    fun c => ⟨c.env.map f.name, c.branches, renameEndpoint f.name c.sink⟩
  let mapVis : LineageRootObservation.Visit GroupedStackOrder.Key →
      LineageRootObservation.Visit GroupedStackOrder.Key
    | .var i => .var i
    | .lam b => .lam (mapCur b)
    | .app fn a => .app (mapCur fn) (mapCur a)
    | .hop u => .hop (mapCur u)
  have hVisit : ∀ c, LineageRootObservation.visit s.net (keyAt s) (mapCur c) =
      (LineageRootObservation.visit r.net (keyAt r) c).map mapVis := by
    intro c
    have hView : Readback.view s.net (renameEndpoint f.name c.sink) =
        (Readback.view r.net c.sink).rename f.name :=
      Readback.view_transport h.mate_eq h.label_eq c.sink
    simp only [LineageRootObservation.visit, mapCur, hView]
    cases hv : Readback.view r.net c.sink with
    | binder n =>
      simp only [Readback.View.rename]
      have hIdx := congrArg (Option.map Term.var) (Readback.idx_rename (fun eq => f.injective eq) c.env n)
      have hEq : ((c.env.map f.name).finIdxOf? (f.name n)).map (fun i => i.val) =
          (c.env.finIdxOf? n).map (fun i => i.val) := by
        simpa only [List.idxOf?_eq_map_finIdxOf?_val] using Readback.idx_rename (fun eq => f.injective eq) c.env n
      rw [Option.map_map]
      cases h1 : (c.env.map f.name).finIdxOf? (f.name n) <;> cases h2 : c.env.finIdxOf? n <;>
        simp_all [mapVis]
    | abstraction n => rfl
    | application fn arg => rfl
    | follow src =>
      cases src with
      | pin _ => rfl
      | port n slot =>
        cases slot with
        | succ _ => rfl
        | zero =>
          simp only [Readback.View.rename]
          have hGeom := PassiveReadNormal.geometry r.net c.sink
          rw [hv] at hGeom
          cases hGeom with
          | @follow n' sl' hLab hMate =>
            have hLive : (n, .dupNeg) ∈ r.net.nodes := PassiveReadNormal.label_live hLab
            have hK : keyAt s (f.name n) = keyAt r n := h.keyAt_eq hLive
            have hMateR : Readback.mate r.net c.sink = some (.port n sl') :=
              ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed h.wfR) hMate
            have hMateS : Readback.mate s.net (renameEndpoint f.name c.sink) = some (.port (f.name n) sl') := by
              rw [h.mate_eq, hMateR]; rfl
            change (do
              let key ← keyAt s (f.name n)
              let some (.port _ slot) := Readback.mate s.net (renameEndpoint f.name c.sink) | none
              return LineageRootObservation.Visit.hop
                ⟨c.env.map f.name, FanContext.push key (slot == 2) c.branches, .port (f.name n) 0⟩) =
              Option.map mapVis (do
                let key ← keyAt r n
                let some (.port _ slot) := Readback.mate r.net c.sink | none
                return LineageRootObservation.Visit.hop
                  ⟨c.env, FanContext.push key (slot == 2) c.branches, .port n 0⟩)
            rw [hK, hMateS, hMateR]
            cases keyAt r n <;> rfl
    | stuck =>
      simp only [Readback.View.rename]
      change (do
        let some (.port n 0) := Readback.mate s.net (renameEndpoint f.name c.sink) | none
        guard (Readback.label s.net n == some .dupPos)
        let key ← keyAt s n
        let bit :: tail := c.branches key | none
        let rest := fun j => if j = key then tail else c.branches j
        return LineageRootObservation.Visit.hop ⟨c.env.map f.name, rest, .port n (if bit then 2 else 1)⟩) =
        Option.map mapVis (do
          let some (.port n 0) := Readback.mate r.net c.sink | none
          guard (Readback.label r.net n == some .dupPos)
          let key ← keyAt r n
          let bit :: tail := c.branches key | none
          let rest := fun j => if j = key then tail else c.branches j
          return LineageRootObservation.Visit.hop ⟨c.env, rest, .port n (if bit then 2 else 1)⟩)
      rw [h.mate_eq]
      cases hm : Readback.mate r.net c.sink with
      | none => rfl
      | some ep =>
        cases ep with
        | pin _ => rfl
        | port n slot =>
          cases slot with
          | succ _ => rfl
          | zero =>
            simp only [Option.map_some, renameEndpoint, h.label_eq]
            cases hl : Readback.label r.net n with
            | none => rfl
            | some tg =>
              cases tg with
              | dupPos =>
                have hLive : (n, .dupPos) ∈ r.net.nodes := PassiveReadNormal.label_live hl
                rw [h.keyAt_eq hLive]
                simp only [beq_self_eq_true, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
                cases hk : keyAt r n with
                | none => rfl
                | some key =>
                  simp only [Option.bind_some]
                  cases hb : c.branches key with
                  | nil => rfl
                  | cons bit tail => cases bit <;> rfl
              | lam | app | lapp | frc | nfrcNeg | nfrcPos | eraNeg | eraPos | dupNeg => rfl
  have hRead : ∀ k c, LineageRootObservation.read s.net (keyAt s) k (mapCur c) =
      LineageRootObservation.read r.net (keyAt r) k c := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro c
      simp only [LineageRootObservation.read, hVisit c]
      cases LineageRootObservation.visit r.net (keyAt r) c with
      | none => rfl
      | some vis =>
        cases vis with
        | var _ => rfl
        | lam b => simp only [Option.map_some, mapVis, ih b]
        | app fn a => simp only [Option.map_some, mapVis, ih fn, ih a]
        | hop u => simp only [Option.map_some, mapVis, ih u]
  exact hRead k ⟨[], fun _ => [], .pin 0⟩

theorem CompareBisim.fanObservation_iff {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) (v : Term) :
    fanObservation.denotes r v ↔ fanObservation.denotes s v := by
  change RetainedRoot.atRoot (graphOf r.net) (fun w => ∃ k, FrontCopyTerminal.atFuel r k = some w) v ↔
    RetainedRoot.atRoot (graphOf s.net) (fun w => ∃ k, FrontCopyTerminal.atFuel s k = some w) v
  rw [h.graphOf_eq]
  simp only [RetainedRoot.atRoot]
  cases Readback.graphRoot? (graphOf s.net) with
  | some _ => exact Iff.rfl
  | none =>
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, (h.atFuel_eq k).trans hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, (h.atFuel_eq k).symm.trans hk⟩

theorem CompareBisim.step {t : Term} {A : Placement} {r s u : RefState} {f : Names} {fr : Frame}
    (sim : CompareBisim t A r s f) (edge : RefFire compareRequests r fr u) :
    ∃ frS v f', RefFire compareRequests s frS v ∧
      frS.action = fr.action ∧ CompareBisim t A u v f' := by
  cases edge with
  | @fire i j a b rhs live rule =>
    have liveS : ActiveAt nativeSignature s.net (f.name i) (f.name j) a b :=
      ⟨fun h => live.1 (f.injective h), (sim.nodes i a).mp live.2.1, (sim.nodes j b).mp live.2.2.1,
       live.2.2.2.1, live.2.2.2.2.1, sim.wires _ _ live.2.2.2.2.2⟩
    have hCmp := sim.compareRequests_eq live.2.1 live.2.2.1
    have ruleS : nativeRhs (compareRequests s (f.name i) (f.name j)) a b = some rhs := hCmp ▸ rule
    have hActEq : actionOf a b (compareRequests s (f.name i) (f.name j)) =
        actionOf a b (compareRequests r i j) := by rw [hCmp]
    let stepR := RefFire.fire (oracle := compareRequests) live rule
    let stepS := RefFire.fire (oracle := compareRequests) liveS ruleS
    let v : RefState := ⟨contract nativeSignature s.net (f.name i) (f.name j) a b rhs,
      frameOf compareRequests s (f.name i) (f.name j) a b :: s.past⟩
    have hTyped := nativeRhs_valid a b _ rhs rule
    let f' := adjustRange f r.net.nextId s.net.nextId rhs.nodes.length
    have hAdj := adjustRange_spec f r.net.nextId s.net.nextId rhs.nodes.length
    have hOld : ∀ m tg, (m, tg) ∈ r.net.nodes → f'.name m = f.name m := fun m tg hm =>
      hAdj.1 m (r.net.lt_nextId_of_mem hm) (s.net.lt_nextId_of_mem ((sim.nodes m tg).mp hm))
    have hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (r.net.nextId + k) = s.net.nextId + k := fun k tg hm =>
      hAdj.2 k (nativeRhs_node_ids_lt rule hm)
    have hNodes' : ∀ m tg, (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ↔
        (f'.name m, tg) ∈ v.net.nodes := by
      intro m tg
      change (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ↔
        (f'.name m, tg) ∈ (contract nativeSignature s.net (f.name i) (f.name j) a b rhs).nodes
      rw [FanExchangeGraph.contract_member, FanExchangeGraph.contract_member]
      constructor
      · rintro (⟨hm, hmi, hmj⟩ | ⟨k, hk, rfl⟩)
        · rw [hOld m tg hm]
          exact .inl ⟨(sim.nodes m tg).mp hm, fun h => hmi (f.injective h), fun h => hmj (f.injective h)⟩
        · rw [hNew k tg hk]; exact .inr ⟨k, hk, rfl⟩
      · rintro (⟨hmS, hmi, hmj⟩ | ⟨k, hk, hEq⟩)
        · have hmR : (f.undo (f'.name m), tg) ∈ r.net.nodes := (sim.nodes _ tg).mpr (by simpa [f.right] using hmS)
          have hEqM : m = f.undo (f'.name m) := (f'.injective (by rw [hOld _ tg hmR, f.right])).symm
          have hmR' : (m, tg) ∈ r.net.nodes := hEqM.symm ▸ hmR
          refine .inl ⟨hmR', fun h => hmi (by rw [hOld m tg hmR', h]), fun h => hmj (by rw [hOld m tg hmR', h])⟩
        · exact .inr ⟨k, hk, f'.injective (hEq.trans (hNew k tg hk).symm)⟩
    have hWires' := contract_hasWire_rename sim.wfR sim.wfS live liveS hTyped sim.wires hOld hNew
    have hBaseR' := base_preserved_step stepR sim.baseR
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup A t := base_preserved_step stepS sim.baseS
    refine ⟨_, v, f', stepS, hActEq, contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      hNodes', hWires', hBaseR', hBaseS', ?_⟩
    intro m tg hmU; rw [FanExchangeGraph.contract_member] at hmU
    rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
    · rw [hOld m tg hmR]; change requestAt v (f.name m) = _
      simp only [requestAt, hBaseR', hBaseS']
      rw [request_preserved_step stepS ((sim.nodes m tg).mp hmR) (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
          request_preserved_step stepR hmR hmi hmj]
      simpa only [requestAt, sim.baseR, sim.baseS] using sim.reqs m tg hmR
    · rw [hNew k tg hk]; change requestAt v (s.net.nextId + k) = _
      simp only [requestAt, hBaseR', hBaseS']
      rw [request_born_step stepS k, request_born_step stepR k]
      have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) s.past (f.name i) =
          FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i := by
        simpa only [requestAt, sim.baseR, sim.baseS] using sim.reqs i a live.2.1
      have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) s.past (f.name j) =
          FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j := by
        simpa only [requestAt, sim.baseR, sim.baseS] using sim.reqs j b live.2.2.1
      have hPosS : (frameOf compareRequests s (f.name i) (f.name j) a b).positiveId = f.name i := rfl
      have hNegS : (frameOf compareRequests s (f.name i) (f.name j) a b).negativeId = f.name j := rfl
      have hPosR : (frameOf compareRequests r i j a b).positiveId = i := rfl
      have hNegR : (frameOf compareRequests r i j a b).negativeId = j := rfl
      have hFrS : (frameOf compareRequests s (f.name i) (f.name j) a b).action =
          (frameOf compareRequests r i j a b).action := hActEq
      rw [hPosS, hNegS, hPosR, hNegR, hFrS, hP, hN]

theorem CompareBisim.trace {t : Term} {A : Placement} {r s u : RefState} {f : Names} {fs : List Frame}
    (sim : CompareBisim t A r s f) (tr : Trace (RefFire compareRequests) fs r u) :
    ∃ gs v f', Trace (RefFire compareRequests) gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧ CompareBisim t A u v f' := by
  induction tr generalizing s f with
  | nil => exact ⟨[], s, f, .nil, rfl, sim⟩
  | cons edge _ ih =>
    obtain ⟨g, v1, f1, stepS, hAct, sim1⟩ := sim.step edge
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ := ih sim1
    exact ⟨g :: gs, z, f2, .cons stepS tailS, by simp [hAct, hActs], sim2⟩

theorem compareRequests_local_diamond {t : Term} {A : Placement} {r u₁ u₂ : RefState} {f₁ f₂ : Frame}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    (hBaseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t)
    (e₁ : RefFire compareRequests r f₁ u₁)
    (e₂ : RefFire compareRequests r f₂ u₂) :
    (u₁ = u₂ ∧ f₁.action = f₂.action) ∨
    ∃ f₂' w₁ f₁' w₂ φ,
      RefFire compareRequests u₁ f₂' w₁ ∧
      RefFire compareRequests u₂ f₁' w₂ ∧
      f₂'.action = f₂.action ∧ f₁'.action = f₁.action ∧ CompareBisim t A w₁ w₂ φ := by
  cases e₁ with
  | @fire p₁ n₁ a₁ b₁ rhs₁ live₁ rule₁ =>
    cases e₂ with
    | @fire p₂ n₂ a₂ b₂ rhs₂ live₂ rule₂ =>
      rcases live₁.eq_or_disjoint wfR live₂ with ⟨rfl, rfl, rfl, rfl⟩ | apart
      · obtain rfl := Option.some.inj (rule₁.symm.trans rule₂); exact .inl ⟨rfl, rfl⟩
      · right
        have rev : DisjointPair p₂ n₂ p₁ n₁ := ⟨apart.1.symm, apart.2.2.1.symm, apart.2.1.symm, apart.2.2.2.symm⟩
        let step₁ := RefFire.fire (oracle := compareRequests) live₁ rule₁
        let step₂ := RefFire.fire (oracle := compareRequests) live₂ rule₂
        let u1 : RefState := ⟨contract nativeSignature r.net p₁ n₁ a₁ b₁ rhs₁,
          frameOf compareRequests r p₁ n₁ a₁ b₁ :: r.past⟩
        let u2 : RefState := ⟨contract nativeSignature r.net p₂ n₂ a₂ b₂ rhs₂,
          frameOf compareRequests r p₂ n₂ a₂ b₂ :: r.past⟩
        have hBaseU1 : (fun id => (SourcePlacementRecovery.fork? u1 id).bind SourceForkRequests.fromOrigin) =
            SourceForkRequests.lookup A t := base_preserved_step step₁ hBaseR
        have hBaseU2 : (fun id => (SourcePlacementRecovery.fork? u2 id).bind SourceForkRequests.fromOrigin) =
            SourceForkRequests.lookup A t := base_preserved_step step₂ hBaseR
        have hReqP2 : requestAt u1 p₂ = requestAt r p₂ := by
          simp only [requestAt, hBaseU1, hBaseR]
          exact request_preserved_step step₁ live₂.2.1 apart.1 apart.2.1
        have hReqN2 : requestAt u1 n₂ = requestAt r n₂ := by
          simp only [requestAt, hBaseU1, hBaseR]
          exact request_preserved_step step₁ live₂.2.2.1 apart.2.2.1 apart.2.2.2
        have hCmp2 : compareRequests u1 p₂ n₂ = compareRequests r p₂ n₂ := by
          simp only [compareRequests, keyAt, hReqP2, hReqN2]
        have hReqP1 : requestAt u2 p₁ = requestAt r p₁ := by
          simp only [requestAt, hBaseU2, hBaseR]
          exact request_preserved_step step₂ live₁.2.1 rev.1 rev.2.1
        have hReqN1 : requestAt u2 n₁ = requestAt r n₁ := by
          simp only [requestAt, hBaseU2, hBaseR]
          exact request_preserved_step step₂ live₁.2.2.1 rev.2.2.1 rev.2.2.2
        have hCmp1 : compareRequests u2 p₁ n₁ = compareRequests r p₁ n₁ := by
          simp only [compareRequests, keyAt, hReqP1, hReqN1]
        have live2' : ActiveAt nativeSignature u1.net p₂ n₂ a₂ b₂ := live₂.after_disjoint apart
        have live1' : ActiveAt nativeSignature u2.net p₁ n₁ a₁ b₁ := live₁.after_disjoint rev
        have rule2' : nativeRhs (compareRequests u1 p₂ n₂) a₂ b₂ = some rhs₂ := hCmp2 ▸ rule₂
        have rule1' : nativeRhs (compareRequests u2 p₁ n₁) a₁ b₁ = some rhs₁ := hCmp1 ▸ rule₁
        let f2' := frameOf compareRequests u1 p₂ n₂ a₂ b₂
        let f1' := frameOf compareRequests u2 p₁ n₁ a₁ b₁
        let w1 : RefState := ⟨contract nativeSignature u1.net p₂ n₂ a₂ b₂ rhs₂, f2' :: u1.past⟩
        let w2 : RefState := ⟨contract nativeSignature u2.net p₁ n₁ a₁ b₁ rhs₁, f1' :: u2.past⟩
        have step2' : RefFire compareRequests u1 f2' w1 := RefFire.fire live2' rule2'
        have step1' : RefFire compareRequests u2 f1' w2 := RefFire.fire live1' rule1'
        have hAct2' : f2'.action = (frameOf compareRequests r p₂ n₂ a₂ b₂).action := by
          change actionOf a₂ b₂ (compareRequests u1 p₂ n₂) = actionOf a₂ b₂ (compareRequests r p₂ n₂)
          rw [hCmp2]
        have hAct1' : f1'.action = (frameOf compareRequests r p₁ n₁ a₁ b₁).action := by
          change actionOf a₁ b₁ (compareRequests u2 p₁ n₁) = actionOf a₁ b₁ (compareRequests r p₁ n₁)
          rw [hCmp1]
        let P : ResidualAllocation.PairPatch Tag := ⟨p₁, n₁, a₁, b₁, rhs₁⟩
        let Q : ResidualAllocation.PairPatch Tag := ⟨p₂, n₂, a₂, b₂, rhs₂⟩
        have hpt : P.Typed nativeSignature := nativeRhs_valid _ _ _ _ rule₁
        have hqt : Q.Typed nativeSignature := nativeRhs_valid _ _ _ _ rule₂
        obtain ⟨φ, align⟩ := ResidualAllocation.compare nativeSignature r.net P Q live₁ live₂
          (ReachableNodeIds.of_wellFormed wfR) hpt hqt
        have wfU1 := contract_wellFormed wfR live₁ hpt
        have wfU2 := contract_wellFormed wfR live₂ hqt
        have wfW1 := contract_wellFormed wfU1 live2' hqt
        have wfW2 := contract_wellFormed wfU2 live1' hpt
        have hBaseW1 : (fun id => (SourcePlacementRecovery.fork? w1 id).bind SourceForkRequests.fromOrigin) =
            SourceForkRequests.lookup A t := base_preserved_step step2' hBaseU1
        have hBaseW2 : (fun id => (SourcePlacementRecovery.fork? w2 id).bind SourceForkRequests.fromOrigin) =
            SourceForkRequests.lookup A t := base_preserved_step step1' hBaseU2
        have hNodesW : ∀ m tg, (m, tg) ∈ w1.net.nodes ↔ (φ.name m, tg) ∈ w2.net.nodes := by
          intro m tg
          have hPerm := align.nodes.mem_iff (a := (φ.name m, tg))
          change (φ.name m, tg) ∈ (w1.net.renameNodes φ.name).nodes ↔ (φ.name m, tg) ∈ w2.net.nodes at hPerm
          rw [← hPerm]
          constructor
          · intro hm; exact List.mem_map.mpr ⟨(m, tg), hm, rfl⟩
          · intro hm
            obtain ⟨⟨m', tg'⟩, hm', hEq⟩ := List.mem_map.mp hm
            obtain ⟨hM, rfl⟩ := Prod.mk.inj hEq
            have := φ.injective hM; subst this; exact hm'
        have hWiresW : ∀ x y, w1.net.HasWire x y →
            w2.net.HasWire (renameEndpoint φ.name x) (renameEndpoint φ.name y) := by
          intro x y hxy
          have hCol := ContractSquare.colorings (p := P) (q := Q) wfR live₁ live₂ apart hpt hqt align
          obtain ⟨hne, hAll⟩ := (WireObservation.wire_iff_colors (ends_unique wfW1) x y).mp hxy
          apply (WireObservation.wire_iff_colors (ends_unique wfW2) _ _).mpr
          refine ⟨fun eq => hne (renameEndpoint_inj φ eq), fun c hc => ?_⟩
          exact hAll (c ∘ renameEndpoint φ.name) ((hCol c).mpr hc)
        have hReqsW : ∀ m tg, (m, tg) ∈ w1.net.nodes →
            requestAt w2 (φ.name m) = requestAt w1 m := by
          intro m tg hm
          change (m, tg) ∈ (contract nativeSignature u1.net p₂ n₂ a₂ b₂ rhs₂).nodes at hm
          rw [FanExchangeGraph.contract_member] at hm
          rcases hm with ⟨hmU1, hmp2, hmn2⟩ | ⟨k, hk, rfl⟩
          · change (m, tg) ∈ (contract nativeSignature r.net p₁ n₁ a₁ b₁ rhs₁).nodes at hmU1
            rw [FanExchangeGraph.contract_member] at hmU1
            rcases hmU1 with ⟨hmR, hmp1, hmn1⟩ | ⟨k, hk, rfl⟩
            · rw [align.survivor m tg hmR hmp1 hmn1 hmp2 hmn2]
              simp only [requestAt, hBaseW1, hBaseW2]
              have h1 := (request_preserved_step (base := SourceForkRequests.lookup A t) step2'
                (contract_retains_node hmR hmp1 hmn1) hmp2 hmn2).trans
                (request_preserved_step step₁ hmR hmp1 hmn1)
              have h2 := (request_preserved_step (base := SourceForkRequests.lookup A t) step1'
                (contract_retains_node hmR hmp2 hmn2) hmp1 hmn1).trans
                (request_preserved_step step₂ hmR hmp2 hmn2)
              exact h2.trans h1.symm
            · rw [align.first k tg hk]
              simp only [requestAt, hBaseW1, hBaseW2]
              have hBornU1 : (r.net.nextId + k, tg) ∈ u1.net.nodes :=
                List.mem_append_right _ (List.mem_map.mpr ⟨(k, tg), hk, rfl⟩)
              have h1 : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) w1.past (r.net.nextId + k) =
                  FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u1.past (r.net.nextId + k) :=
                request_preserved_step step2' hBornU1
                  (r.net.fresh_disjoint live₂.2.1 k).symm (r.net.fresh_disjoint live₂.2.2.1 k).symm
              change FrontCopyFanHistory.history (SourceForkRequests.lookup A t) w2.past (u2.net.nextId + k) = _
              rw [h1, request_born_step step₁ k, request_born_step step1' k]
              have hP1' : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u2.past p₁ =
                  FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past p₁ := by
                simpa only [requestAt, hBaseU2, hBaseR] using hReqP1
              have hN1' : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u2.past n₁ =
                  FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past n₁ := by
                simpa only [requestAt, hBaseU2, hBaseR] using hReqN1
              have hPId1 : f1'.positiveId = p₁ := rfl
              have hNId1 : f1'.negativeId = n₁ := rfl
              have hPId0 : (frameOf compareRequests r p₁ n₁ a₁ b₁).positiveId = p₁ := rfl
              have hNId0 : (frameOf compareRequests r p₁ n₁ a₁ b₁).negativeId = n₁ := rfl
              rw [hPId1, hNId1, hPId0, hNId0, hAct1', hP1', hN1']
          · change requestAt w2 (φ.name ((P.fire nativeSignature r.net).nextId + k)) = _
            rw [align.second k tg hk]
            simp only [requestAt, hBaseW1, hBaseW2]
            have hBornU2 : (r.net.nextId + k, tg) ∈ u2.net.nodes :=
              List.mem_append_right _ (List.mem_map.mpr ⟨(k, tg), hk, rfl⟩)
            have h2 : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) w2.past (r.net.nextId + k) =
                FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u2.past (r.net.nextId + k) :=
              request_preserved_step step1' hBornU2
                (r.net.fresh_disjoint live₁.2.1 k).symm (r.net.fresh_disjoint live₁.2.2.1 k).symm
            rw [h2, request_born_step step₂ k, request_born_step step2' k]
            have hP2' : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u1.past p₂ =
                FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past p₂ := by
              simpa only [requestAt, hBaseU1, hBaseR] using hReqP2
            have hN2' : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u1.past n₂ =
                FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past n₂ := by
              simpa only [requestAt, hBaseU1, hBaseR] using hReqN2
            have hPId2 : f2'.positiveId = p₂ := rfl
            have hNId2 : f2'.negativeId = n₂ := rfl
            have hPId0 : (frameOf compareRequests r p₂ n₂ a₂ b₂).positiveId = p₂ := rfl
            have hNId0 : (frameOf compareRequests r p₂ n₂ a₂ b₂).negativeId = n₂ := rfl
            rw [hPId2, hNId2, hPId0, hNId0, hAct2', hP2', hN2']
        exact ⟨f2', w1, f1', w2, φ, step2', step1', hAct2', hAct1',
          wfW1, wfW2, hNodesW, hWiresW, hBaseW1, hBaseW2, hReqsW⟩

theorem compareRequests_diamond_one {t : Term} {A : Placement} {r₁ r₂ u₁ u₂ : RefState}
    {f₁ f₂ : Frame} {φ : Names}
    (bisim : CompareBisim t A r₁ r₂ φ)
    (e₁ : RefFire compareRequests r₁ f₁ u₁)
    (e₂ : RefFire compareRequests r₂ f₂ u₂) :
    (f₁.action = f₂.action ∧ ∃ ψ, CompareBisim t A u₁ u₂ ψ) ∨
    ∃ f₂' w₁ f₁' w₂ ψ,
      RefFire compareRequests u₁ f₂' w₁ ∧
      RefFire compareRequests u₂ f₁' w₂ ∧
      f₂'.action = f₂.action ∧ f₁'.action = f₁.action ∧ CompareBisim t A w₁ w₂ ψ := by
  obtain ⟨f₂0, u₂0, ψ0, e₂0, hAct20, hBis0⟩ := bisim.symm.step e₂
  rcases compareRequests_local_diamond bisim.wfR bisim.baseR e₁ e₂0 with ⟨rfl, hAct⟩ |
    ⟨f₂', w₁, f₁0, w₂0, ψ1, st2', st10, hA2', hA10, hBis1⟩
  · exact .inl ⟨hAct.trans hAct20, symmNames ψ0, hBis0.symm⟩
  · obtain ⟨f₁', w₂, ψ2, st1', hA1', hBis2⟩ := hBis0.symm.step st10
    exact .inr ⟨f₂', w₁, f₁', w₂, compNames ψ1 ψ2, st2', st1', hA2'.trans hAct20, hA1'.trans hA10,
      hBis1.trans hBis2⟩

theorem compareRequests_strip_diamond {t : Term} {A : Placement} {r₁ r₂ u₁ u₂ : RefState}
    {f₁ : Frame} {fs₂ : List Frame} {φ : Names}
    (bisim : CompareBisim t A r₁ r₂ φ)
    (e₁ : RefFire compareRequests r₁ f₁ u₁)
    (tr₂ : Trace (RefFire compareRequests) fs₂ r₂ u₂) :
    ∃ gs₁ gs₂ w₁ w₂ ψ,
      Trace (RefFire compareRequests) gs₁ u₁ w₁ ∧
      Trace (RefFire compareRequests) gs₂ u₂ w₂ ∧
      gs₁.length ≤ fs₂.length ∧
      gs₂.length ≤ 1 ∧
      CompareBisim t A w₁ w₂ ψ ∧
      graphOf w₁.net = graphOf w₂.net ∧
      ((f₁ :: gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action) := by
  induction tr₂ generalizing r₁ u₁ f₁ φ with
  | nil =>
    obtain ⟨f₁', w₂, ψ, st1', hAct1', hBis'⟩ := bisim.step e₁
    exact ⟨[], [f₁'], u₁, w₂, ψ, .nil, .cons st1' .nil, Nat.le_refl 0, Nat.le_refl 1,
      hBis', hBis'.graphOf_eq, by simp [hAct1']⟩
  | @cons s₂ f₂ s₂' rest u₂' e₂ tail ih =>
    rcases compareRequests_diamond_one bisim e₁ e₂ with ⟨hAct, ψ0, hBis0⟩ |
      ⟨f₂', v₁, f₁', v₂, ψ0, st2', st1', hA2', hA1', hBis0⟩
    · obtain ⟨gs₁, w₁, ψ1, tr1, hActs1, hBis1⟩ := hBis0.symm.trace tail
      have hLen : gs₁.length = rest.length := by
        have h := congrArg List.length hActs1; simpa using h
      exact ⟨gs₁, [], w₁, u₂', symmNames ψ1, tr1, .nil, by simp [hLen], Nat.zero_le 1,
        hBis1.symm, hBis1.symm.graphOf_eq, by simp [hAct, hActs1]⟩
    · have hId : CompareBisim t A s₂' s₂' idNames := by
        have wf := FixedReference.wellFormed bisim.wfS e₂
        have hb := base_preserved_step e₂ bisim.baseS
        exact ⟨wf, wf, fun _ _ => Iff.rfl, fun x y h => by simpa [renameEndpoint_id] using h,
          hb, hb, fun _ _ _ => rfl⟩
      obtain ⟨gs1', gs₂, w₂', w₂, ψ2, tr1', tr2', hL1', hL2', hBis2, _, hPerm'⟩ := ih hId st1'
      obtain ⟨gs1Tail, w₁, ψ1, tr1Tail, hActsTail, hBis1⟩ := hBis0.symm.trace tr1'
      have hLenTail : gs1Tail.length = gs1'.length := by
        have h := congrArg List.length hActsTail; simpa using h
      have hBisW := hBis1.symm.trans hBis2
      refine ⟨f₂' :: gs1Tail, gs₂, w₁, w₂, compNames (symmNames ψ1) ψ2,
        .cons st2' tr1Tail, tr2', by simp; omega, hL2', hBisW, hBisW.graphOf_eq, ?_⟩
      simp only [List.map_cons, List.cons_append, List.map_append] at hPerm' ⊢
      rw [hA2', hActsTail]
      have hSwap : (f₁.action :: f₂.action :: gs1'.map Frame.action).Perm
          (f₂.action :: f₁.action :: gs1'.map Frame.action) := List.Perm.swap ..
      rw [hA1'] at hPerm'
      exact hSwap.trans (hPerm'.cons f₂.action)

/-- **Universal `O1` Multi-Step Church-Rosser Confluence for ALL Placements `A : Placement`**:
    for EVERY closed λ-term `t`, EVERY placement `A` (eager `allAPP`, lazy `allLAPP`, or mixed),
    and ANY two `compareRequests` traces from a reachable state `r`, there exist closing traces
    ending in `CompareBisim`-bisimilar states with identical `graphOf`, identical `keyAt` /
    `compareRequests` verdicts, identical `FrontCopyTerminal.fanObservation`, and identical
    action multisets (`List.Perm`). -/
theorem compareRequests_multi_step_confluence {o : Oracle} {t : Term} {A : Placement} (ct : t.Closed)
    {p : Nat} {r u₁ u₂ : RefState} {fs₁ fs₂ : List Frame}
    (pre : Steps (RefStep o) p (refInit A t) r)
    (tr₁ : Trace (RefFire compareRequests) fs₁ r u₁)
    (tr₂ : Trace (RefFire compareRequests) fs₂ r u₂) :
    ∃ gs₁ gs₂ w₁ w₂ ψ,
      Trace (RefFire compareRequests) gs₁ u₁ w₁ ∧
      Trace (RefFire compareRequests) gs₂ u₂ w₂ ∧
      gs₁.length ≤ fs₂.length ∧
      gs₂.length ≤ fs₁.length ∧
      CompareBisim t A w₁ w₂ ψ ∧
      graphOf w₁.net = graphOf w₂.net ∧
      (∀ v, fanObservation.denotes w₁ v ↔ fanObservation.denotes w₂ v) ∧
      ((fs₁ ++ gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action) := by
  suffices hGen : ∀ {r₁ r₂ u₁ u₂ : RefState} {fs₁ fs₂ : List Frame} {φ : Names},
      CompareBisim t A r₁ r₂ φ →
      Trace (RefFire compareRequests) fs₁ r₁ u₁ →
      Trace (RefFire compareRequests) fs₂ r₂ u₂ →
      ∃ gs₁ gs₂ w₁ w₂ ψ,
        Trace (RefFire compareRequests) gs₁ u₁ w₁ ∧
        Trace (RefFire compareRequests) gs₂ u₂ w₂ ∧
        gs₁.length ≤ fs₂.length ∧
        gs₂.length ≤ fs₁.length ∧
        CompareBisim t A w₁ w₂ ψ ∧
        ((fs₁ ++ gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action) by
    obtain ⟨gs₁, gs₂, w₁, w₂, ψ, t1, t2, l1, l2, hBis, hPerm⟩ :=
      hGen (CompareBisim.refl ct pre) tr₁ tr₂
    exact ⟨gs₁, gs₂, w₁, w₂, ψ, t1, t2, l1, l2, hBis, hBis.graphOf_eq,
      fun v => hBis.fanObservation_iff v, hPerm⟩
  intro r₁ r₂ u₁ u₂ fs₁ fs₂ φ bisim tr1 tr2
  induction tr1 generalizing r₂ u₂ fs₂ φ with
  | nil =>
    obtain ⟨gs₁, w₁, ψ, t1, hActs, hBis⟩ := bisim.symm.trace tr2
    have hLen : gs₁.length = fs₂.length := by
      have h := congrArg List.length hActs; simpa using h
    exact ⟨gs₁, [], w₁, u₂, symmNames ψ, t1, .nil, by omega, Nat.le_refl 0, hBis.symm, by simp [hActs]⟩
  | @cons s₁ f₁ s₁' tail₁ _ e₁ trTail₁ ih =>
    obtain ⟨hs₁, hs₂, v₁, v₂, ψ1, trV1, trV2, hL1, hL2, hBis1, _, hPerm1⟩ :=
      compareRequests_strip_diamond bisim e₁ tr2
    have hId1 : CompareBisim t A s₁' s₁' idNames := by
      have wf := FixedReference.wellFormed bisim.wfR e₁
      have hb := base_preserved_step e₁ bisim.baseR
      exact ⟨wf, wf, fun _ _ => Iff.rfl, fun x y h => by simpa [renameEndpoint_id] using h,
        hb, hb, fun _ _ _ => rfl⟩
    obtain ⟨ks₁, ks₂', w₁, w₂', ψ2, trW1, trW2', hLK1, hLK2, hBis2, hPerm2⟩ := ih hId1 trV1
    obtain ⟨ks₂, w₂, ψ3, trW2, hActsW2, hBis3⟩ := hBis1.trace trW2'
    have hLenKs2 : ks₂.length = ks₂'.length := by
      have h := congrArg List.length hActsW2; simpa using h
    refine ⟨ks₁, hs₂ ++ ks₂, w₁, w₂, compNames ψ2 ψ3, trW1, trV2.append trW2, by omega, by simp; omega,
      hBis2.trans hBis3, ?_⟩
    simp only [List.cons_append, List.map_cons, List.map_append] at hPerm1 hPerm2 ⊢
    rw [hActsW2]
    have hA : (f₁.action :: (tail₁.map Frame.action ++ ks₁.map Frame.action)).Perm
        (f₁.action :: (hs₁.map Frame.action ++ ks₂'.map Frame.action)) := hPerm2.cons f₁.action
    have hB : (f₁.action :: (hs₁.map Frame.action ++ ks₂'.map Frame.action)).Perm
        ((fs₂.map Frame.action ++ hs₂.map Frame.action) ++ ks₂'.map Frame.action) := by
      simpa [List.cons_append] using hPerm1.append_right (ks₂'.map Frame.action)
    simpa [List.append_assoc] using hA.trans hB

/-- **Universal `O1` Global Schedule-Independence for ALL Placements `A : Placement`**:
    any two halting `compareRequests` runs from `refInit A t` agree on `graphOf`, `CompareBisim`,
    exact `ActionStats` (steps, `BETA`, `COMM`, `ANN`, `DUP+×APP`, `LAPP×DUP−`, rotations),
    `FanFree`, `DupPosFree`, ordinary `ReadsRoot`, keyed `FrontCopyTerminal.fanObservation`,
    `LampingTerminalPaths.Certificate`, and `LampingNeededCertificate.CoversNeeded`! -/
theorem compareRequests_global_schedule_independence {t : Term} {A : Placement} (ct : t.Closed)
    {fs₁ fs₂ : List Frame} {z₁ z₂ : RefState}
    (tr₁ : Trace (RefFire compareRequests) fs₁ (refInit A t) z₁)
    (tr₂ : Trace (RefFire compareRequests) fs₂ (refInit A t) z₂)
    (stop₁ : NoActivePair nativeSignature z₁.net)
    (stop₂ : NoActivePair nativeSignature z₂.net) :
    graphOf z₁.net = graphOf z₂.net ∧
    (∃ ψ, CompareBisim t A z₁ z₂ ψ) ∧
    (fs₁.map Frame.action).Perm (fs₂.map Frame.action) ∧
    actionStats (fs₁.map Frame.action) = actionStats (fs₂.map Frame.action) ∧
    (FanFree z₁.net ↔ FanFree z₂.net) ∧
    (DupPosFree z₁.net ↔ DupPosFree z₂.net) ∧
    (∀ v, ReadsRoot z₁.net v ↔ ReadsRoot z₂.net v) ∧
    (∀ v, fanObservation.denotes z₁ v ↔ fanObservation.denotes z₂ v) ∧
    (LampingNeededCertificate.CoversNeeded ct z₁.net (keyAt z₁) ↔
      LampingNeededCertificate.CoversNeeded ct z₂.net (keyAt z₂)) := by
  obtain ⟨gs₁, gs₂, w₁, w₂, ψ, t1, t2, _, _, hBis, hGr, hFanObs, hPerm⟩ :=
    compareRequests_multi_step_confluence (o := compareRequests) ct .nil tr₁ tr₂
  have hEmpty1 : gs₁ = [] ∧ w₁ = z₁ := by
    cases t1 with
    | nil => exact ⟨rfl, rfl⟩
    | cons edge _ => cases edge with | fire live _ => exact False.elim (stop₁ _ _ _ _ live)
  have hEmpty2 : gs₂ = [] ∧ w₂ = z₂ := by
    cases t2 with
    | nil => exact ⟨rfl, rfl⟩
    | cons edge _ => cases edge with | fire live _ => exact False.elim (stop₂ _ _ _ _ live)
  rcases hEmpty1 with ⟨rfl, rfl⟩
  rcases hEmpty2 with ⟨rfl, rfl⟩
  simp only [List.append_nil] at hPerm
  have hTerm1 : Terminal (RefStep compareRequests) w₁ := (ref_terminal_iff _ _).mpr stop₁
  have hTerm2 : Terminal (RefStep compareRequests) w₂ := (ref_terminal_iff _ _).mpr stop₂
  have hCov : LampingNeededCertificate.CoversNeeded ct w₁.net (keyAt w₁) ↔
      LampingNeededCertificate.CoversNeeded ct w₂.net (keyAt w₂) := by
    rw [← LampingNeededCertificate.certificate_iff (keyAt w₁) ct tr₁.steps hTerm1,
        ← LampingNeededCertificate.certificate_iff (keyAt w₂) ct tr₂.steps hTerm2,
        LampingTerminalPaths.halt_iff (keyAt w₁) ct tr₁.steps hTerm1,
        LampingTerminalPaths.halt_iff (keyAt w₂) ct tr₂.steps hTerm2]
    constructor
    · rintro ⟨v, k, hk, nf⟩; exact ⟨v, k, (hBis.atFuel_eq k).trans hk, nf⟩
    · rintro ⟨v, k, hk, nf⟩; exact ⟨v, k, (hBis.atFuel_eq k).symm.trans hk, nf⟩
  have hRead : ∀ v, ReadsRoot w₁.net v ↔ ReadsRoot w₂.net v := by
    intro v
    have h1 : ReadsRoot w₁.net v ↔ Readback.graphRoot? (graphOf w₁.net) = some v :=
      Readback.graphRoot_spec (graphOf w₁.net) v
    have h2 : ReadsRoot w₂.net v ↔ Readback.graphRoot? (graphOf w₂.net) = some v :=
      Readback.graphRoot_spec (graphOf w₂.net) v
    rw [h1, h2, hGr]
  exact ⟨hGr, ⟨ψ, hBis⟩, hPerm, actionStats_perm hPerm,
    ⟨fanFree_of_graphOf_eq hGr, fanFree_of_graphOf_eq hGr.symm⟩,
    ⟨dupPosFree_of_graphOf_eq hGr, dupPosFree_of_graphOf_eq hGr.symm⟩,
    hRead, hFanObs, hCov⟩

/-- **Global Uniform Termination & Prefix Completion for ALL Placements `A : Placement`**:
    if ANY `compareRequests` trace from `refInit A t` halts in `N` steps, then EVERY prefix
    has length `≤ N` and extends in `N - pre.length` steps to a terminal state with identical
    `graphOf`, `ActionStats`, and `fanObservation`! -/
theorem compareRequests_uniform_completion {t : Term} {A : Placement} (ct : t.Closed)
    {fs pre : List Frame} {z u : RefState}
    (trHalt : Trace (RefFire compareRequests) fs (refInit A t) z)
    (stop : NoActivePair nativeSignature z.net)
    (trPre : Trace (RefFire compareRequests) pre (refInit A t) u) :
    pre.length ≤ fs.length ∧
    ∃ rest z',
      Trace (RefFire compareRequests) rest u z' ∧
      NoActivePair nativeSignature z'.net ∧
      (pre ++ rest).length = fs.length ∧
      graphOf z'.net = graphOf z.net ∧
      actionStats ((pre ++ rest).map Frame.action) = actionStats (fs.map Frame.action) ∧
      (∀ v, fanObservation.denotes z' v ↔ fanObservation.denotes z v) := by
  obtain ⟨gs₁, gs₂, w₁, w₂, _, t1, t2, _, _, hBis, hGr, hFanObs, hPerm⟩ :=
    compareRequests_multi_step_confluence (o := compareRequests) ct .nil trHalt trPre
  have hEmpty1 : gs₁ = [] ∧ w₁ = z := by
    cases t1 with
    | nil => exact ⟨rfl, rfl⟩
    | cons edge _ => cases edge with | fire live _ => exact False.elim (stop _ _ _ _ live)
  obtain ⟨rfl, rfl⟩ := hEmpty1
  simp only [List.append_nil] at hPerm
  have hLenEq : (pre ++ gs₂).length = fs.length := by
    have h := hPerm.symm.length_eq
    simpa [List.length_map, List.length_append] using h
  have stop2 : NoActivePair nativeSignature w₂.net :=
    noActivePair_of_graphOf_eq hBis.wfR hBis.wfS hGr stop
  exact ⟨by simp [List.length_append] at hLenEq; omega, gs₂, w₂, t2, stop2, hLenEq, hGr.symm,
    actionStats_perm hPerm.symm, fun v => (hFanObs v).symm⟩

/-- **Exact Halt-vs-Diverge Dichotomy for ALL Placements `A : Placement`**:
    under `FrontCopyFanHistory.compareRequests`, either EVERY maximal run from `refInit A t`
    halts with the exact same length, graph quotient, `ActionStats`, and `fanObservation`,
    OR EVERY maximal run diverges (`out = none`)! -/
theorem compareRequests_halts_or_all_diverge {t : Term} {A : Placement} (ct : t.Closed) :
    (∃ N z, (∃ fs, Trace (RefFire compareRequests) fs (refInit A t) z ∧ fs.length = N) ∧
        NoActivePair nativeSignature z.net ∧
        ∀ out, MaximalRun (RefStep compareRequests) (refInit A t) out →
          ∃ z', out = some (N, z') ∧ graphOf z'.net = graphOf z.net ∧
            actionStats (z'.past.map Frame.action) = actionStats (z.past.map Frame.action) ∧
            ∀ v, fanObservation.denotes z' v ↔ fanObservation.denotes z v) ∨
    (InfiniteRun (RefStep compareRequests) (refInit A t) ∧
      ∀ out, MaximalRun (RefStep compareRequests) (refInit A t) out → out = none) := by
  by_cases hHalt : LampingFrozenCompleteness.Halts compareRequests (refInit A t)
  · left
    obtain ⟨N, z, steps, term⟩ := hHalt
    obtain ⟨fs, tr, hLen⟩ := steps.labels
    have stop : NoActivePair nativeSignature z.net := (ref_terminal_iff _ _).mp term
    refine ⟨fs.length, z, ⟨fs, tr, rfl⟩, stop, ?_⟩
    intro out run
    cases run with
    | finite steps' term' =>
      obtain ⟨gs, tr', hLen'⟩ := steps'.labels
      have stop' : NoActivePair nativeSignature _ := (ref_terminal_iff _ _).mp term'
      obtain ⟨hGr, _, hPerm, hStats, _, _, _, hObs, _⟩ :=
        compareRequests_global_schedule_independence ct tr tr' stop stop'
      have hL : gs.length = fs.length := by simpa [actionStats] using (congrArg ActionStats.steps hStats).symm
      refine ⟨_, by rw [← hLen', hL], hGr.symm, ?_, fun v => (hObs v).symm⟩
      rw [history_actionStats tr', history_actionStats tr, hStats]
    | infinite inf =>
      obtain ⟨u, preSteps⟩ := inf.prefixOfLength (fs.length + 1)
      obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
      have hLe := (compareRequests_uniform_completion ct tr stop trPre).1
      omega
  · right
    have noHalt : ∀ {m r}, Steps (RefStep compareRequests) m (refInit A t) r →
        ¬ Terminal (RefStep compareRequests) r :=
      fun pre term => hHalt ⟨_, _, pre, term⟩
    exact Schedule.divergent_maximal noHalt

/-- Explicit `O1` global Church-Rosser confluence & schedule-independence on optimal-sharing `allAPP`. -/
theorem o1_confluence_allAPP {t : Term} (ct : t.Closed)
    {fs₁ fs₂ : List Frame} {z₁ z₂ : RefState}
    (tr₁ : Trace (RefFire compareRequests) fs₁ (refInit allAPP t) z₁)
    (tr₂ : Trace (RefFire compareRequests) fs₂ (refInit allAPP t) z₂)
    (stop₁ : NoActivePair nativeSignature z₁.net)
    (stop₂ : NoActivePair nativeSignature z₂.net) :
    graphOf z₁.net = graphOf z₂.net ∧
    actionStats (fs₁.map Frame.action) = actionStats (fs₂.map Frame.action) ∧
    (∀ v, fanObservation.denotes z₁ v ↔ fanObservation.denotes z₂ v) ∧
    (LampingNeededCertificate.CoversNeeded ct z₁.net (keyAt z₁) ↔
      LampingNeededCertificate.CoversNeeded ct z₂.net (keyAt z₂)) := by
  obtain ⟨hGr, _, _, hStats, _, _, _, hObs, hCov⟩ :=
    compareRequests_global_schedule_independence ct tr₁ tr₂ stop₁ stop₂
  exact ⟨hGr, hStats, hObs, hCov⟩

/-- Explicit `O1` global Church-Rosser confluence & schedule-independence on lazy/needed `allLAPP`. -/
theorem o1_confluence_allLAPP {t : Term} (ct : t.Closed)
    {fs₁ fs₂ : List Frame} {z₁ z₂ : RefState}
    (tr₁ : Trace (RefFire compareRequests) fs₁ (refInit allLAPP t) z₁)
    (tr₂ : Trace (RefFire compareRequests) fs₂ (refInit allLAPP t) z₂)
    (stop₁ : NoActivePair nativeSignature z₁.net)
    (stop₂ : NoActivePair nativeSignature z₂.net) :
    graphOf z₁.net = graphOf z₂.net ∧
    actionStats (fs₁.map Frame.action) = actionStats (fs₂.map Frame.action) ∧
    (∀ v, fanObservation.denotes z₁ v ↔ fanObservation.denotes z₂ v) ∧
    (LampingNeededCertificate.CoversNeeded ct z₁.net (keyAt z₁) ↔
      LampingNeededCertificate.CoversNeeded ct z₂.net (keyAt z₂)) := by
  obtain ⟨hGr, _, _, hStats, _, _, _, hObs, hCov⟩ :=
    compareRequests_global_schedule_independence ct tr₁ tr₂ stop₁ stop₂
  exact ⟨hGr, hStats, hObs, hCov⟩

/-- Explicit `O1` global Church-Rosser confluence & schedule-independence on ANY mixed placement `A`. -/
theorem o1_confluence_mixed (A : Placement) {t : Term} (ct : t.Closed)
    {fs₁ fs₂ : List Frame} {z₁ z₂ : RefState}
    (tr₁ : Trace (RefFire compareRequests) fs₁ (refInit A t) z₁)
    (tr₂ : Trace (RefFire compareRequests) fs₂ (refInit A t) z₂)
    (stop₁ : NoActivePair nativeSignature z₁.net)
    (stop₂ : NoActivePair nativeSignature z₂.net) :
    graphOf z₁.net = graphOf z₂.net ∧
    actionStats (fs₁.map Frame.action) = actionStats (fs₂.map Frame.action) ∧
    (∀ v, fanObservation.denotes z₁ v ↔ fanObservation.denotes z₂ v) ∧
    (LampingNeededCertificate.CoversNeeded ct z₁.net (keyAt z₁) ↔
      LampingNeededCertificate.CoversNeeded ct z₂.net (keyAt z₂)) := by
  obtain ⟨hGr, _, _, hStats, _, _, _, hObs, hCov⟩ :=
    compareRequests_global_schedule_independence ct tr₁ tr₂ stop₁ stop₂
  exact ⟨hGr, hStats, hObs, hCov⟩

/-! ### Section 2A: Deterministic Schedulers & Concrete 3-Schedule `allAPP` Witnesses -/


private theorem fastCompare_eq_compareRequests {t : Term} {A : Placement} {r : RefState}
    (hBase : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t) (i j : Nat) :
    fastCompare (SourceForkRequests.lookup A t) r i j = compareRequests r i j := by
  simp only [fastCompare, compareRequests, keyAt, requestAt, hBase]
  cases FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i <;>
    cases FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j <;> rfl


private theorem pickBy_sound {sel : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move}
    (hSel : ∀ ms m, sel ms = some m → m ∈ ms)
    {o : Oracle} {r s : RefState} (h : pickBy sel o r = some s) : RefStep o r s := by
  obtain ⟨m, hm, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rhs, choice, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have live := (PortOrigin.First.mem_moves r.net m).mp (hSel _ _ hm)
  by_cases hfan : m.a = .dupPos ∧ m.b = .dupNeg
  · obtain ⟨ha, hb⟩ := hfan
    have hcond : (m.a == .dupPos && m.b == .dupNeg) = true := by simp [ha, hb]
    simp only [hcond, ↓reduceIte] at choice ⊢
    exact ⟨_, RefFire.fire live choice⟩
  · have hcond : (m.a == .dupPos && m.b == .dupNeg) = false := by
      cases h1 : m.a <;> cases h2 : m.b <;>
        first | exact False.elim (hfan ⟨h1, h2⟩) | rfl
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at choice ⊢
    have hRhs : nativeRhs (o r m.i m.j) m.a m.b = some rhs := by
      cases ho : o r m.i m.j
      · exact choice
      · exact (oracle_irrelevant_off_fans m.a m.b hfan).symm.trans choice
    have hAct : actionOf m.a m.b false = actionOf m.a m.b (o r m.i m.j) := by
      simp [actionOf, hcond]
    rw [hAct]
    exact ⟨_, RefFire.fire live hRhs⟩

private theorem pickBy_none {sel : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move}
    (hSel : ∀ ms m, sel ms = some m → m ∈ ms)
    (hNone : ∀ ms, sel ms = none → ms = [])
    {o : Oracle} {r : RefState} (h : pickBy sel o r = none) : NoActivePair nativeSignature r.net := by
  intro i j a b active
  have mem := (PortOrigin.First.mem_moves r.net ⟨i, j, a, b⟩).mpr active
  cases hp : sel (PortOrigin.First.moves r.net) with
  | none => rw [hNone _ hp] at mem; cases mem
  | some m =>
    have live := (PortOrigin.First.mem_moves r.net m).mp (hSel _ _ hp)
    obtain ⟨rhs, rule⟩ := Option.isSome_iff_exists.mp
      (nativeRhs_total m.a m.b live.2.2.2.1 live.2.2.2.2.1
        (if m.a == .dupPos && m.b == .dupNeg then o r m.i m.j else false))
    simp only [pickBy, hp, Option.bind_eq_bind, Option.bind_some, rule, Option.pure_def] at h
    cases h

theorem runBy_fastCompare_sound {sel : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move}
    (hSel : ∀ ms m, sel ms = some m → m ∈ ms)
    (hNone : ∀ ms, sel ms = none → ms = [])
    {t : Term} {A : Placement} (ct : t.Closed) {fuel : Nat} {z : RefState}
    (hRun : runBy sel (fastCompare (SourceForkRequests.lookup A t)) fuel (refInit A t) = some z) :
    ∃ fs, Trace (RefFire compareRequests) fs (refInit A t) z ∧
      NoActivePair nativeSignature z.net ∧
      actionStats (fs.map Frame.action) = actionStats (z.past.map Frame.action) := by
  have go : ∀ (k : Nat) (r : RefState),
      (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup A t →
      runBy sel (fastCompare (SourceForkRequests.lookup A t)) k r = some z →
      ∃ fs, Trace (RefFire compareRequests) fs r z ∧ NoActivePair nativeSignature z.net := by
    intro k
    induction k with
    | zero =>
      intro r _ hr
      simp only [runBy] at hr
      split at hr
      next hEmp =>
        cases hr
        refine ⟨[], .nil, fun i j a b act => ?_⟩
        have hm := (PortOrigin.First.mem_moves z.net ⟨i, j, a, b⟩).mpr act
        rw [List.isEmpty_iff.mp hEmp] at hm
        cases hm
      next => cases hr
    | succ k ih =>
      intro r hBase hr
      simp only [runBy] at hr
      cases hp : pickBy sel (fastCompare (SourceForkRequests.lookup A t)) r with
      | none =>
        rw [hp] at hr; cases hr
        exact ⟨[], .nil, pickBy_none hSel hNone hp⟩
      | some s =>
        rw [hp] at hr
        obtain ⟨fr, edgeFast⟩ := pickBy_sound hSel hp
        have edgeCmp : RefFire compareRequests r fr s :=
          OracleTransport.fire edgeFast compareRequests
            (fun i j _ => (fastCompare_eq_compareRequests hBase i j).symm)
        obtain ⟨fs, tr, stop⟩ := ih s (base_preserved_step edgeCmp hBase) hr
        exact ⟨fr :: fs, .cons edgeCmp tr, stop⟩
  obtain ⟨fs, tr, stop⟩ := go fuel (refInit A t) (base_of_steps (o := compareRequests) ct .nil) hRun
  exact ⟨fs, tr, stop, (history_actionStats tr).symm⟩


private theorem selHead_mem : ∀ ms m, selHead ms = some m → m ∈ ms :=
  fun _ _ h => List.mem_of_head? h
private theorem selHead_none : ∀ ms, selHead ms = none → ms = [] :=
  fun _ h => List.head?_eq_none_iff.mp h

private theorem selLast_mem : ∀ ms m, selLast ms = some m → m ∈ ms :=
  fun _ _ h => List.mem_of_getLast? h
private theorem selLast_none : ∀ ms, selLast ms = none → ms = [] :=
  fun _ h => List.getLast?_eq_none_iff.mp h

private theorem selFanFirst_mem : ∀ ms m, selFanFirst ms = some m → m ∈ ms := by
  intro ms m h
  unfold selFanFirst at h
  cases hf : ms.find? (fun m => m.a == .dupPos && m.b == .dupNeg) with
  | some m' => rw [hf] at h; cases h; exact List.mem_of_find?_eq_some hf
  | none => rw [hf] at h; exact List.mem_of_head? h

private theorem selFanFirst_none : ∀ ms, selFanFirst ms = none → ms = [] := by
  intro ms h
  unfold selFanFirst at h
  cases hf : ms.find? (fun m => m.a == .dupPos && m.b == .dupNeg) with
  | some _ => rw [hf] at h; cases h
  | none => rw [hf] at h; exact List.head?_eq_none_iff.mp h


private theorem fastAtFuel_eq_atFuel {t : Term} {A : Placement} (ct : t.Closed)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire compareRequests) fs (refInit A t) z) (k : Nat) :
    fastAtFuel (SourceForkRequests.lookup A t) z k = FrontCopyTerminal.atFuel z k := by
  have hBase := base_of_steps ct tr.steps
  unfold fastAtFuel FrontCopyTerminal.atFuel
  congr 1
  funext id
  simp only [keyAt, requestAt, hBase]

/-! #### Incremental Cached-Descriptor Scheduler (`O(1)` fan lookup per step for fast kernel checks) -/


private theorem isPosTag_iff {a : Tag} : isPosTag a = true ↔ nativeSignature.principal a = .pos := by
  cases a <;> decide

private theorem isNegTag_iff {b : Tag} : isNegTag b = true ↔ nativeSignature.principal b = .neg := by
  cases b <;> decide

private theorem isDupPosTag_iff {a : Tag} : isDupPosTag a = true ↔ a = Tag.dupPos := by
  cases a <;> decide

private theorem isDupNegTag_iff {a : Tag} : isDupNegTag a = true ↔ a = Tag.dupNeg := by
  cases a <;> decide


private theorem beqBranchFast_iff {a b : Branch} : beqBranchFast a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem beqAddrFast_iff {a b : List Branch} : beqAddrFast a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [beqAddrFast]
  | cons x xs ih =>
    cases b with
    | nil => simp [beqAddrFast]
    | cons y ys => simp [beqAddrFast, beqBranchFast_iff, ih]

private theorem beqAddrListFast_iff {a b : List (List Branch)} : beqAddrListFast a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [beqAddrListFast]
  | cons x xs ih =>
    cases b with
    | nil => simp [beqAddrListFast]
    | cons y ys => simp [beqAddrListFast, beqAddrFast_iff, ih]

private theorem beqHistoryFast_iff {h₁ h₂ : GroupedRequestOrigins.History} :
    beqHistoryFast h₁ h₂ = true ↔ h₁ = h₂ := by
  induction h₁ generalizing h₂ with
  | source p =>
    cases h₂ <;> simp [beqHistoryFast, beqAddrFast_iff]
  | copy o₁ s₁ b₁ iho ihb =>
    cases h₂ with
    | source _ => simp [beqHistoryFast]
    | copy o₂ s₂ b₂ => simp [beqHistoryFast, iho, beqAddrListFast_iff, ihb, and_assoc]

private theorem beqKeyFast_eq_beq (k₁ k₂ : GroupedStackOrder.Key) :
    beqKeyFast k₁ k₂ = (k₁ == k₂) := by
  apply Bool.eq_iff_iff.mpr
  rcases k₁ with ⟨h₁, a₁⟩; rcases k₂ with ⟨h₂, a₂⟩
  simp [beqKeyFast, beqHistoryFast_iff, beqAddrFast_iff]


private theorem beqActionStatsFast_iff {a b : ActionStats} : beqActionStatsFast a b = true ↔ a = b := by
  cases a; cases b
  simp [beqActionStatsFast, Bool.and_eq_true, beq_iff_eq, and_assoc]


private theorem list_lookup_filter_pred {α β : Type} [BEq α] [LawfulBEq α]
    (p : α → Bool) (L : List (α × β)) (k : α) :
    (L.filter (fun x => p x.1)).lookup k = if p k then L.lookup k else none := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.filter_cons]
    by_cases hp : p a = true
    · simp only [hp, ↓reduceIte, List.lookup_cons]
      by_cases hka : (k == a) = true
      · have hEq : k = a := beq_iff_eq.mp hka
        subst hEq; simp [hp]
      · simp [hka, ih]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
      by_cases hka : (k == a) = true
      · have hEq : k = a := beq_iff_eq.mp hka
        subst hEq
        rw [ih]; simp [hpf]
      · simp [hka, ih]

private theorem list_lookup_none_of_forall_ne {β : Type} (L : List (Nat × β)) (id : Nat)
    (h : ∀ p ∈ L, p.1 ≠ id) : L.lookup id = none := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hne : id ≠ k := (h (k, v) (List.mem_cons_self ..)).symm
    simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem list_lookup_map_add {β : Type} (nextId : Nat) (f : Nat → β)
    (ns : List (Nat × Tag)) (k : Nat) (tg : Tag) (hm : (k, tg) ∈ ns)
    (hNd : (ns.map Prod.fst).Nodup) :
    (ns.map fun x => (nextId + x.1, f x.1)).lookup (nextId + k) = some (f k) := by
  induction ns with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨k0, t0⟩
    simp only [List.map_cons, List.nodup_cons] at hNd
    simp only [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.mp hm with hEq | hTl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp
    · have hne : k ≠ k0 := fun eq => hNd.1 (eq ▸ List.mem_map.mpr ⟨(k, tg), hTl, rfl⟩)
      have hne' : nextId + k ≠ nextId + k0 := fun e => hne (Nat.add_left_cancel e)
      simp only [beq_eq_false_iff_ne.mpr hne']
      exact ih hTl hNd.2

private theorem list_lookup_filterMap_add {β : Type} (nextId : Nat) (f : Nat → Option β)
    (ns : List (Nat × Tag)) (k : Nat) (tg : Tag) (hm : (k, tg) ∈ ns)
    (hNd : (ns.map Prod.fst).Nodup) :
    (ns.filterMap fun x => (f x.1).map fun v => (nextId + x.1, v)).lookup (nextId + k) = f k := by
  induction ns with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨k0, t0⟩
    simp only [List.map_cons, List.nodup_cons] at hNd
    simp only [List.filterMap_cons]
    rcases List.mem_cons.mp hm with hEq | hTl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      cases hfk : f k with
      | none =>
        simp only [Option.map_none]
        apply list_lookup_none_of_forall_ne
        intro p hp
        obtain ⟨⟨k', t'⟩, hMem', hSome⟩ := List.mem_filterMap.mp hp
        obtain ⟨v, _, hEqP⟩ := Option.map_eq_some_iff.mp hSome
        rw [← hEqP]
        intro hEqId
        have hEqK : k' = k := Nat.add_left_cancel hEqId
        exact hNd.1 (hEqK ▸ List.mem_map.mpr ⟨(k', t'), hMem', rfl⟩)
      | some v => simp
    · have hne : k ≠ k0 := fun eq => hNd.1 (eq ▸ List.mem_map.mpr ⟨(k, tg), hTl, rfl⟩)
      have hne' : nextId + k ≠ nextId + k0 := fun e => hne (Nat.add_left_cancel e)
      cases hfk0 : f k0 with
      | none => simp only [Option.map_none]; exact ih hTl hNd.2
      | some v0 => simp only [Option.map_some, List.lookup_cons, beq_eq_false_iff_ne.mpr hne']; exact ih hTl hNd.2

private theorem list_lookup_filterMap_dupNeg {β : Type} (f : Nat → Option β)
    (L : List (Nat × Tag)) (hNd : (L.map Prod.fst).Nodup) (id : Nat) :
    ((L.filter (fun p => isDupNegTag p.2)).filterMap fun p => (f p.1).map fun v => (p.1, v)).lookup id =
      if (id, Tag.dupNeg) ∈ L then f id else none := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k0, t0⟩
    simp only [List.map_cons, List.nodup_cons] at hNd
    simp only [List.filter_cons, List.mem_cons, Prod.mk.injEq]
    by_cases ht : t0 = Tag.dupNeg
    · subst ht
      have hDN : isDupNegTag Tag.dupNeg = true := rfl
      simp only [hDN, ↓reduceIte, List.filterMap_cons]
      by_cases hk : id = k0
      · subst hk
        have hNotTl : (id, Tag.dupNeg) ∉ tl := fun hm =>
          hNd.1 (List.mem_map.mpr ⟨(id, Tag.dupNeg), hm, rfl⟩)
        simp only [true_and, true_or, ↓reduceIte]
        cases hfi : f id with
        | none =>
          simp only [Option.map_none, ih hNd.2, hNotTl, ↓reduceIte]
        | some v => simp
      · simp only [hk, false_and, false_or]
        cases hfk : f k0 with
        | none => simp only [Option.map_none]; exact ih hNd.2
        | some v => simp only [Option.map_some, List.lookup_cons, beq_eq_false_iff_ne.mpr hk]; exact ih hNd.2
    · have htf : isDupNegTag t0 = false := Bool.eq_false_iff.mpr (fun h => ht (isDupNegTag_iff.mp h))
      have hnePair : ¬ (id = k0 ∧ Tag.dupNeg = t0) := fun h => ht h.2.symm
      simp only [htf, Bool.false_eq_true, ↓reduceIte, hnePair, false_or]
      exact ih hNd.2

private theorem initDescMap_lookup {A : Placement} {t : Term} (ct : t.Closed) (id : Nat) :
    (initDescMap A t).lookup id =
      FrontCopyFanHistory.history (SourceForkRequests.lookup A t) (refInit A t).past id := by
  unfold initDescMap
  have hNd : ((compileRoot A t).nodes.map Prod.fst).Nodup :=
    ReachableNodeIds.of_wellFormed (compileRoot_wellFormed A t ct)
  have h := list_lookup_filterMap_dupNeg
    (fun k => (SourceForkRequests.lookup A t k).map ResidualRequests.Descriptor.initial)
    (compileRoot A t).nodes hNd id
  have hMapEq : ((compileRoot A t).nodes.filter (fun p => isDupNegTag p.2)).filterMap
      (fun p => (SourceForkRequests.lookup A t p.1).map fun q => (p.1, ResidualRequests.Descriptor.initial q)) =
      ((compileRoot A t).nodes.filter (fun p => isDupNegTag p.2)).filterMap
      (fun p => ((SourceForkRequests.lookup A t p.1).map ResidualRequests.Descriptor.initial).map fun v => (p.1, v)) := by
    congr 1; funext p; cases SourceForkRequests.lookup A t p.1 <;> rfl
  rw [hMapEq, h]
  simp only [FrontCopyFanHistory.history, refInit]
  split
  · rfl
  · next hNot =>
    cases hLook : SourceForkRequests.lookup A t id with
    | none => rfl
    | some q =>
      exact False.elim (hNot ((SourceForkRequests.domain A t id).mp (by simp [hLook])))


private theorem hasWire_of_hasPrincipalWire {g : Net Tag} {i j : Nat}
    (h : hasPrincipalWire g.wires i j = true) : g.HasWire (.port i 0) (.port j 0) := by
  obtain ⟨⟨u, v⟩, hm, hcond⟩ := List.any_eq_true.mp h
  cases u with
  | pin _ => cases hcond
  | port n₁ s₁ =>
    cases s₁ with
    | succ _ => cases hcond
    | zero =>
      cases v with
      | pin _ => cases hcond
      | port n₂ s₂ =>
        cases s₂ with
        | succ _ => cases hcond
        | zero =>
          rcases Bool.or_eq_true_iff.mp hcond with h1 | h2
          · obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1
            exact .inl (beq_iff_eq.mp h1a ▸ beq_iff_eq.mp h1b ▸ hm)
          · obtain ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp h2
            exact .inr (beq_iff_eq.mp h2a ▸ beq_iff_eq.mp h2b ▸ hm)


private theorem lookup_eq_some_of_mem_nodup {α : Type} {L : List (Nat × α)} {i : Nat} {a : α}
    (hNd : (L.map Prod.fst).Nodup) (hm : (i, a) ∈ L) : L.lookup i = some a := by
  induction L with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp hm with hEq | hTl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp
    · have hne : i ≠ k := fun eq => hNd.1 (eq ▸ List.mem_map.mpr ⟨(i, a), hTl, rfl⟩)
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
      exact ih hNd.2 hTl

private theorem noActivePair_of_noActivePrincipalWire {g : Net Tag}
    (wf : g.WellFormed nativeSignature [.neg]) (h : noActivePrincipalWire g = true) :
    NoActivePair nativeSignature g := by
  intro i j a b act
  have hNd : (g.nodes.map Prod.fst).Nodup := ReachableNodeIds.of_wellFormed wf
  have hLi := lookup_eq_some_of_mem_nodup hNd act.2.1
  have hLj := lookup_eq_some_of_mem_nodup hNd act.2.2.1
  have hPa : isPosTag a = true := isPosTag_iff.mpr act.2.2.2.1
  have hNb : isNegTag b = true := isNegTag_iff.mpr act.2.2.2.2.1
  rcases act.2.2.2.2.2 with hw | hw
  · have hW := List.all_eq_true.mp h (.port i 0, .port j 0) hw
    simp only [hLi, hLj, hPa, hNb, Bool.and_self, Bool.true_or, Bool.not_true] at hW
    cases hW
  · have hW := List.all_eq_true.mp h (.port j 0, .port i 0) hw
    simp only [hLi, hLj, hPa, hNb, Bool.and_self, Bool.or_true, Bool.not_true] at hW
    cases hW


private theorem bumpStats_eq (as : List Action) (a : Action) :
    bumpStats (actionStats as) a = actionStats (a :: as) := by
  rcases a with ⟨pos, neg, pair⟩
  have h1 : isBetaAct ⟨pos, neg, pair⟩ = (pos == .lam && neg == .app) := by
    cases pos <;> cases neg <;> rfl
  have h2 : isCommAct ⟨pos, neg, pair⟩ = (pair == some false) := by
    cases pair with | none => rfl | some b => cases b <;> rfl
  have h3 : isAnnAct ⟨pos, neg, pair⟩ = (pair == some true) := by
    cases pair with | none => rfl | some b => cases b <;> rfl
  have h4 : isDupAppAct ⟨pos, neg, pair⟩ = (pos == .dupPos && neg == .app) := by
    cases pos <;> cases neg <;> rfl
  have h5 : isLappDupAct ⟨pos, neg, pair⟩ = (pos == .lapp && neg == .dupNeg) := by
    cases pos <;> cases neg <;> rfl
  have h6 : isRotAct ⟨pos, neg, pair⟩ = (pos == .lapp && (neg == .nfrcNeg || neg == .app)) := by
    cases pos <;> cases neg <;> rfl
  have h : ∀ (p : Action → Bool),
      as.countP p + (if p ⟨pos, neg, pair⟩ then 1 else 0) = (⟨pos, neg, pair⟩ :: as).countP p := by
    intro p; cases hp : p ⟨pos, neg, pair⟩ <;> simp [hp]
  simp only [bumpStats, h1, h2, h3, h4, h5, h6, actionStats, List.length_cons, h]


private theorem list_lookup_filterMap_add_pair {β : Type} (nextId : Nat) (f : Nat × Tag → Option β)
    (ns : List (Nat × Tag)) (k : Nat) (tg : Tag) (hm : (k, tg) ∈ ns)
    (hNd : (ns.map Prod.fst).Nodup) :
    (ns.filterMap fun x => (f x).map fun v => (nextId + x.1, v)).lookup (nextId + k) = f (k, tg) := by
  induction ns with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨k0, t0⟩
    simp only [List.map_cons, List.nodup_cons] at hNd
    simp only [List.filterMap_cons]
    rcases List.mem_cons.mp hm with hEq | hTl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      cases hfk : f (k, tg) with
      | none =>
        simp only [Option.map_none]
        apply list_lookup_none_of_forall_ne
        intro p hp
        obtain ⟨⟨k', t'⟩, hMem', hSome⟩ := List.mem_filterMap.mp hp
        obtain ⟨v, _, hEqP⟩ := Option.map_eq_some_iff.mp hSome
        rw [← hEqP]
        intro hEqId
        have hEqK : k' = k := Nat.add_left_cancel hEqId
        exact hNd.1 (hEqK ▸ List.mem_map.mpr ⟨(k', t'), hMem', rfl⟩)
      | some v => simp
    · have hne : k ≠ k0 := fun eq => hNd.1 (eq ▸ List.mem_map.mpr ⟨(k, tg), hTl, rfl⟩)
      have hne' : nextId + k ≠ nextId + k0 := fun e => hne (Nat.add_left_cancel e)
      cases hfk0 : f (k0, t0) with
      | none => simp only [Option.map_none]; exact ih hTl hNd.2
      | some v0 => simp only [Option.map_some, List.lookup_cons, beq_eq_false_iff_ne.mpr hne']; exact ih hTl hNd.2

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {L : List (α × β)} {k : α} {v : β} (h : L.lookup k = some v) : (k, v) ∈ L := by
  induction L with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup_cons] at h
    split at h
    · next hEq =>
      cases h
      exact beq_iff_eq.mp hEq ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private theorem no_new_fan_of_nonfan {a b : Tag} {bit : Bool} {rhs : Net Tag}
    (h : nativeRhs bit a b = some rhs) (ha : isFanTag a = false) (hb : isFanTag b = false) :
    ∀ x ∈ rhs.nodes, isFanTag x.2 = false := by
  have hAll : ∀ a' b' bit',
      (isFanTag a' || isFanTag b') = false →
      (nativeRhs bit' a' b').all (fun p => p.nodes.all fun x => !isFanTag x.2) = true := by
    intro a' b' bit'
    cases a' <;> cases b' <;> cases bit' <;> first | (intro h; exact Bool.noConfusion h) | (intro _; decide)
  have hr := hAll a b bit (by simp [ha, hb])
  rw [h] at hr
  intro x hx
  have hnot : (!isFanTag x.2) = true := List.all_eq_true.mp hr x hx
  cases hf : isFanTag x.2 with
  | false => rfl
  | true => rw [hf] at hnot; cases hnot

private theorem pairing_false_is_fans {a b : Tag} {bit : Bool}
    (h : (actionOf a b bit).pairing = some false) : a = Tag.dupPos ∧ b = Tag.dupNeg := by
  cases a <;> cases b <;> cases bit <;> (try exact ⟨rfl, rfl⟩) <;> cases h

private theorem stepDescMapFan_valid {A : Placement} {t : Term} {r : RefState}
    {env : List (Nat × ResidualRequests.Descriptor)} {i j : Nat} {a b : Tag} {bit : Bool} {rhs : Net Tag}
    (wfr : r.net.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature r.net i j a b)
    (rule : nativeRhs bit a b = some rhs)
    (hDom : ∀ p ∈ env, ∃ tg, (p.1, tg) ∈ r.net.nodes ∧ isFanTag tg = true)
    (hInv : ∀ id tg, (id, tg) ∈ r.net.nodes → isFanTag tg = true →
      env.lookup id = FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past id) :
    let f : Frame := ⟨r.net, i, j, actionOf a b bit⟩
    let u : RefState := ⟨contract nativeSignature r.net i j a b rhs, f :: r.past⟩
    let env' := stepDescMapFan env r.net.nextId i j a b bit rhs
    (∀ p ∈ env', ∃ tg, (p.1, tg) ∈ u.net.nodes ∧ isFanTag tg = true) ∧
    (∀ id tg, (id, tg) ∈ u.net.nodes → isFanTag tg = true →
      env'.lookup id = FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u.past id) := by
  intro f u env'
  cases hFanAB : isFanTag a || isFanTag b with
  | false =>
    obtain ⟨ha, hb⟩ : isFanTag a = false ∧ isFanTag b = false := by
      cases h1 : isFanTag a <;> cases h2 : isFanTag b <;> simp [h1, h2] at hFanAB ⊢
    have hEnvEq : env' = env := by simp [env', stepDescMapFan, hFanAB]
    rw [hEnvEq]
    constructor
    · intro p hp
      obtain ⟨tg, hm, hf⟩ := hDom p hp
      have hni : p.1 ≠ i := by
        intro hEq; subst hEq
        have htg := (FanNativeWires.Regular.of_wellFormed wfr).tag_eq hm live.2.1
        rw [htg, ha] at hf; cases hf
      have hnj : p.1 ≠ j := by
        intro hEq; subst hEq
        have htg := (FanNativeWires.Regular.of_wellFormed wfr).tag_eq hm live.2.2.1
        rw [htg, hb] at hf; cases hf
      exact ⟨tg, contract_retains_node hm hni hnj, hf⟩
    · intro id tg hMem hFanTg
      simp only [u, contract, List.mem_append, List.mem_filter, List.mem_map] at hMem
      rcases hMem with ⟨hOld, hNotIJ⟩ | ⟨⟨k, t'⟩, hK, hEq⟩
      · have hNotIJ' : (id != i && id != j) = true := hNotIJ
        simp only [Bool.and_eq_true, bne_iff_ne] at hNotIJ'
        have hLt : id < r.net.nextId := r.net.lt_nextId_of_mem hOld
        have hAdv : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u.past id =
            FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past id := by
          simp [u, FrontCopyFanHistory.history, FrontCopyFanHistory.advance, f, hLt, hNotIJ'.1, hNotIJ'.2]
        rw [hAdv]
        exact hInv id tg hOld hFanTg
      · cases hEq
        have hNf := no_new_fan_of_nonfan rule ha hb (k, t') hK
        rw [hFanTg] at hNf; cases hNf
  | true =>
    have hEnvEq : env' = stepDescAddedFan env r.net.nextId i j a b bit rhs ++
        env.filter (fun p => p.1 != i && p.1 != j) := by
      simp [env', stepDescMapFan, hFanAB]
    rw [hEnvEq]
    have hRhsNd : (rhs.nodes.map Prod.fst).Nodup := by
      have hAll : ∀ a' b' bit', (nativeRhs bit' a' b').all (fun p => decide (p.nodes.map Prod.fst).Nodup) = true := by
        intro a' b' bit'; cases a' <;> cases b' <;> cases bit' <;> rfl
      have hr := hAll a b bit; rw [rule] at hr; exact of_decide_eq_true hr
    constructor
    · intro p hp
      rcases List.mem_append.mp hp with hAdd | hKept
      · unfold stepDescAddedFan at hAdd
        dsimp only at hAdd
        cases hpair : (actionOf a b bit).pairing with
        | some pb =>
          rw [hpair] at hAdd
          cases pb with
          | true => cases hAdd
          | false =>
            dsimp only at hAdd
            cases hi : env.lookup i with
            | none => rw [hi] at hAdd; cases hAdd
            | some dp =>
              rw [hi] at hAdd
              cases hj : env.lookup j with
              | none => rw [hj] at hAdd; cases hAdd
              | some dn =>
                rw [hj] at hAdd
                obtain ⟨⟨k', t'⟩, hMemR, hS⟩ := List.mem_filterMap.mp hAdd
                split at hS
                next hf' =>
                  obtain ⟨_, _, hEqP⟩ := Option.map_eq_some_iff.mp hS
                  rw [← hEqP]
                  exact ⟨t', List.mem_append_right _ (List.mem_map.mpr ⟨(k', t'), hMemR, rfl⟩), hf'⟩
                next => cases hS
        | none =>
          rw [hpair] at hAdd
          dsimp only at hAdd
          cases hsrc : (if isDupPosTag (actionOf a b bit).positive then (env.lookup i).map ResidualRequests.Descriptor.asFront
                        else if isDupNegTag (actionOf a b bit).negative then (env.lookup j).map ResidualRequests.Descriptor.asFront
                        else none) with
          | none => rw [hsrc] at hAdd; cases hAdd
          | some d =>
            rw [hsrc] at hAdd
            obtain ⟨⟨k', t'⟩, hMemR, hS⟩ := List.mem_filterMap.mp hAdd
            split at hS
            next hf' =>
              cases hS
              exact ⟨t', List.mem_append_right _ (List.mem_map.mpr ⟨(k', t'), hMemR, rfl⟩), hf'⟩
            next => cases hS
      · obtain ⟨hpEnv, hNotIJ⟩ := List.mem_filter.mp hKept
        obtain ⟨tg, hm, hf⟩ := hDom p hpEnv
        simp only [Bool.and_eq_true, bne_iff_ne] at hNotIJ
        exact ⟨tg, contract_retains_node hm hNotIJ.1 hNotIJ.2, hf⟩
    · intro id tg hMem hFanTg
      simp only [u, contract, List.mem_append, List.mem_filter, List.mem_map] at hMem
      rcases hMem with ⟨hOld, hNotIJ⟩ | ⟨⟨k, t'⟩, hK, hEq⟩
      · have hNotIJ' : (id != i && id != j) = true := hNotIJ
        simp only [Bool.and_eq_true, bne_iff_ne] at hNotIJ'
        have hLt : id < r.net.nextId := r.net.lt_nextId_of_mem hOld
        have hAdv : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u.past id =
            FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past id := by
          simp [u, FrontCopyFanHistory.history, FrontCopyFanHistory.advance, f, hLt, hNotIJ'.1, hNotIJ'.2]
        rw [hAdv, ← hInv id tg hOld hFanTg, List.lookup_append]
        have hAddNone : (stepDescAddedFan env r.net.nextId i j a b bit rhs).lookup id = none := by
          apply list_lookup_none_of_forall_ne
          intro p hp
          unfold stepDescAddedFan at hp
          dsimp only at hp
          cases hpair : (actionOf a b bit).pairing with
          | some pb =>
            rw [hpair] at hp
            cases pb with
            | true => cases hp
            | false =>
              dsimp only at hp
              cases hi : env.lookup i with
              | none => rw [hi] at hp; cases hp
              | some dp =>
                rw [hi] at hp
                cases hj : env.lookup j with
                | none => rw [hj] at hp; cases hp
                | some dn =>
                  rw [hj] at hp
                  obtain ⟨⟨k', t'⟩, _, hS⟩ := List.mem_filterMap.mp hp
                  split at hS
                  · obtain ⟨_, _, hEqP⟩ := Option.map_eq_some_iff.mp hS
                    rw [← hEqP]; omega
                  · cases hS
          | none =>
            rw [hpair] at hp
            dsimp only at hp
            cases hsrc : (if isDupPosTag (actionOf a b bit).positive then (env.lookup i).map ResidualRequests.Descriptor.asFront
                          else if isDupNegTag (actionOf a b bit).negative then (env.lookup j).map ResidualRequests.Descriptor.asFront
                          else none) with
            | none => rw [hsrc] at hp; cases hp
            | some d =>
              rw [hsrc] at hp
              obtain ⟨⟨k', t'⟩, _, hS⟩ := List.mem_filterMap.mp hp
              split at hS
              · cases hS; omega
              · cases hS
        rw [hAddNone, Option.none_or]
        have hF := list_lookup_filter_pred (fun k => k != i && k != j) env id
        simpa [hNotIJ'.1, hNotIJ'.2] using hF
      · cases hEq
        have hGe : ¬ (r.net.nextId + k < r.net.nextId) := by omega
        have hSub : r.net.nextId + k - r.net.nextId = k := Nat.add_sub_cancel_left _ _
        have hKeptNone : (env.filter (fun p => p.1 != i && p.1 != j)).lookup (r.net.nextId + k) = none := by
          apply list_lookup_none_of_forall_ne
          intro p hp
          obtain ⟨tgP, hmP, _⟩ := hDom p (List.mem_filter.mp hp).1
          have := r.net.lt_nextId_of_mem hmP
          omega
        rw [List.lookup_append]
        unfold stepDescAddedFan
        dsimp only [u]
        simp only [FrontCopyFanHistory.history, FrontCopyFanHistory.advance, f, hGe, ↓reduceIte, hSub]
        cases hp : (actionOf a b bit).pairing with
        | some pb =>
          cases pb with
          | true => simp [hKeptNone]
          | false =>
            obtain ⟨rfl, rfl⟩ := pairing_false_is_fans hp
            have hI : env.lookup i = FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i :=
              hInv i .dupPos live.2.1 rfl
            have hJ : env.lookup j = FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j :=
              hInv j .dupNeg live.2.2.1 rfl
            rw [← hI, ← hJ]
            cases hli : env.lookup i with
            | none => simp [hKeptNone]
            | some dp =>
              cases hlj : env.lookup j with
              | none => simp [hKeptNone]
              | some dn =>
                dsimp only
                have hFiltEq :
                    (rhs.nodes.filterMap fun (x : Nat × Tag) =>
                      if isFanTag x.2 then (FrontCopyFanHistory.born dp dn x.1).map fun d => (r.net.nextId + x.1, d)
                      else none) =
                    (rhs.nodes.filterMap fun (x : Nat × Tag) =>
                      (if isFanTag x.2 then FrontCopyFanHistory.born dp dn x.1 else none).map fun d => (r.net.nextId + x.1, d)) := by
                  congr 1; funext x; split <;> rfl
                rw [hFiltEq, list_lookup_filterMap_add_pair r.net.nextId
                  (fun x => if isFanTag x.2 then FrontCopyFanHistory.born dp dn x.1 else none)
                  rhs.nodes k t' hK hRhsNd]
                simp only [hFanTg, ↓reduceIte]
                dsimp only [Bind.bind, Option.bind]
                cases hb : FrontCopyFanHistory.born dp dn k <;> simp [hKeptNone]
        | none =>
          dsimp only
          have hPosEq : (actionOf a b bit).positive = a := rfl
          have hNegEq : (actionOf a b bit).negative = b := rfl
          have hSrcMatch :
              (if isDupPosTag (actionOf a b bit).positive then (env.lookup i).map ResidualRequests.Descriptor.asFront
               else if isDupNegTag (actionOf a b bit).negative then (env.lookup j).map ResidualRequests.Descriptor.asFront
               else none) =
              (if (actionOf a b bit).positive = Tag.dupPos then
                 (FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i).map ResidualRequests.Descriptor.asFront
               else if (actionOf a b bit).negative = Tag.dupNeg then
                 (FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j).map ResidualRequests.Descriptor.asFront
               else none) := by
            by_cases ha : a = Tag.dupPos
            · subst ha
              have hI := hInv i .dupPos live.2.1 rfl
              simp [hPosEq, isDupPosTag, hI]
            · have haF : isDupPosTag a = false := Bool.eq_false_iff.mpr (fun h => ha (isDupPosTag_iff.mp h))
              by_cases hb : b = Tag.dupNeg
              · subst hb
                have hJ := hInv j .dupNeg live.2.2.1 rfl
                simp [hPosEq, hNegEq, ha, haF, isDupNegTag, hJ]
              · have hbF : isDupNegTag b = false := Bool.eq_false_iff.mpr (fun h => hb (isDupNegTag_iff.mp h))
                simp [hPosEq, hNegEq, ha, haF, hb, hbF]
          rw [hSrcMatch]
          cases (if (actionOf a b bit).positive = Tag.dupPos then
                   (FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i).map ResidualRequests.Descriptor.asFront
                 else if (actionOf a b bit).negative = Tag.dupNeg then
                   (FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j).map ResidualRequests.Descriptor.asFront
                 else none) with
          | none => simp [hKeptNone]
          | some d =>
            dsimp only
            have hFiltEq :
                (rhs.nodes.filterMap fun (x : Nat × Tag) =>
                  if isFanTag x.2 then some (r.net.nextId + x.1, d) else none) =
                (rhs.nodes.filterMap fun (x : Nat × Tag) =>
                  (if isFanTag x.2 then some d else none).map fun v => (r.net.nextId + x.1, v)) := by
              congr 1; funext x; split <;> rfl
            rw [hFiltEq, list_lookup_filterMap_add_pair r.net.nextId
              (fun x => if isFanTag x.2 then some d else none)
              rhs.nodes k t' hK hRhsNd]
            simp [hFanTg]

private theorem visit_congr_fan {g : Net Tag} {k1 k2 : Nat → Option GroupedStackOrder.Key}
    (hEq : ∀ n tg, (n, tg) ∈ g.nodes → isFanTag tg = true → k1 n = k2 n)
    (c : LineageRootObservation.Cursor GroupedStackOrder.Key) :
    LineageRootObservation.visit g k1 c = LineageRootObservation.visit g k2 c := by
  unfold LineageRootObservation.visit
  cases hv : Readback.view g c.sink with
  | binder _ | abstraction _ | application _ _ => rfl
  | follow src =>
    cases src with
    | pin _ => rfl
    | port n sl =>
      cases sl with
      | succ _ => rfl
      | zero =>
        have hGeom := PassiveReadNormal.geometry g c.sink
        rw [hv] at hGeom
        cases hGeom with
        | @follow _ _ hLab _ =>
          have hLive : (n, Tag.dupNeg) ∈ g.nodes := PassiveReadNormal.label_live hLab
          dsimp only
          rw [hEq n .dupNeg hLive rfl]
  | stuck =>
    cases hm : Readback.mate g c.sink with
    | none => rfl
    | some ep =>
      cases ep with
      | pin _ => rfl
      | port n sl =>
        cases sl with
        | succ _ => rfl
        | zero =>
          dsimp only
          cases hLab : Readback.label g n with
          | none => rfl
          | some tg =>
            cases tg with
            | dupPos =>
              have hLive : (n, Tag.dupPos) ∈ g.nodes := PassiveReadNormal.label_live hLab
              simp only [beq_self_eq_true, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def,
                Option.bind_some, hEq n .dupPos hLive rfl]
            | lam | app | lapp | frc | nfrcNeg | nfrcPos | eraNeg | eraPos | dupNeg => rfl

private theorem read_congr_fan {g : Net Tag} {k1 k2 : Nat → Option GroupedStackOrder.Key}
    (hEq : ∀ n tg, (n, tg) ∈ g.nodes → isFanTag tg = true → k1 n = k2 n) :
    ∀ fuel c, LineageRootObservation.read g k1 fuel c = LineageRootObservation.read g k2 fuel c := by
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
    intro c
    simp only [LineageRootObservation.read, visit_congr_fan hEq c]
    cases LineageRootObservation.visit g k2 c with
    | none => rfl
    | some v =>
      cases v with
      | var _ => rfl
      | lam b => simp only [ih]
      | app f x => simp only [ih]
      | hop u => exact ih u

private theorem nat_beq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : Nat.beq a b = false := Bool.eq_false_iff.mpr (fun ht => h (Nat.eq_of_beq_eq_true ht))
    have h2 : (a == b) = false := beq_false_of_ne h
    rw [h1, h2]

private theorem fLookup_eq {α} (k : Nat) (xs : List (Nat × α)) : fLookup k xs = xs.lookup k := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, v⟩
    simp only [fLookup, List.lookup, ih]
    cases h : Nat.beq x k with
    | true =>
      have hEq : x = k := Nat.eq_of_beq_eq_true h
      subst hEq; simp
    | false =>
      have hNe : k ≠ x := fun he => by subst he; simp at h
      have hk : (k == x) = false := beq_false_of_ne hNe
      simp [hk]

private theorem fLookup_mem {α} {k : Nat} {v : α} {xs : List (Nat × α)} (h : fLookup k xs = some v) :
    (k, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨x, w⟩
    simp only [fLookup] at h
    cases hx : Nat.beq x k with
    | true =>
      rw [hx] at h; simp only [↓reduceIte] at h
      have h1 := Nat.eq_of_beq_eq_true hx
      have h2 := Option.some.inj h
      subst h1; subst h2; exact List.mem_cons_self ..
    | false =>
      rw [hx] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem fNextId_aux (ns : List (Nat × Tag)) (m : Nat) :
    fNextId ns m = max m (Net.nextId ⟨ns, []⟩) := by
  induction ns generalizing m with
  | nil =>
    have h0 : Net.nextId (α := Tag) ⟨[], []⟩ = 0 := rfl
    rw [h0]; simp [fNextId]
  | cons p rest ih =>
    rcases p with ⟨i, a⟩
    have hStep : Net.nextId ⟨(i, a) :: rest, []⟩ = max (i + 1) (Net.nextId ⟨rest, []⟩) := rfl
    rw [hStep]
    simp only [fNextId]
    rw [ih]
    have hBle : (if Nat.ble m (i + 1) then i + 1 else m) = max m (i + 1) := by
      cases h : Nat.ble m (i + 1) with
      | true =>
        have : m ≤ i + 1 := Nat.le_of_ble_eq_true h
        simp [Nat.max_eq_right this]
      | false =>
        have : i + 1 < m := Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h)
        simp [Nat.max_eq_left (Nat.le_of_lt this)]
    rw [hBle, Nat.max_assoc]

private theorem fNextId_eq (g : Net Tag) : fNextId g.nodes 0 = g.nextId := by
  rcases g with ⟨ns, ws⟩
  have h0 : Net.nextId ⟨ns, ws⟩ = Net.nextId ⟨ns, []⟩ := rfl
  rw [h0, fNextId_aux]; exact Nat.zero_max _

private theorem nextId_perm {ns₁ ns₂ : List (Nat × Tag)} {ws₁ ws₂ : List Wire} (h : ns₁.Perm ns₂) :
    (Net.mk ns₁ ws₁).nextId = (Net.mk ns₂ ws₂).nextId := by
  have go : ∀ {l₁ l₂ : List (Nat × Tag)}, l₁.Perm l₂ → (Net.mk l₁ []).nextId = (Net.mk l₂ []).nextId := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | @cons p l₁' l₂' _ ih =>
      rcases p with ⟨i, a⟩
      have h1 : (Net.mk ((i, a) :: l₁') []).nextId = max (i + 1) (Net.mk l₁' []).nextId := rfl
      have h2 : (Net.mk ((i, a) :: l₂') []).nextId = max (i + 1) (Net.mk l₂' []).nextId := rfl
      rw [h1, h2, ih]
    | swap p q l =>
      rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
      have h1 : (Net.mk ((j, b) :: (i, a) :: l) []).nextId = max (j + 1) (max (i + 1) (Net.mk l []).nextId) := rfl
      have h2 : (Net.mk ((i, a) :: (j, b) :: l) []).nextId = max (i + 1) (max (j + 1) (Net.mk l []).nextId) := rfl
      rw [h1, h2, ← Nat.max_assoc, Nat.max_comm (j + 1) (i + 1), Nat.max_assoc]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact go h

private theorem fAuxLen_eq (a : Tag) : fAuxLen a = (nativeSignature.aux a).length := by
  cases a <;> rfl

private theorem isSocketK_eq (k : Nat) (x : Joint) : isSocketK k x = (x == Joint.socket k) := by
  cases x with
  | outer _ => rfl
  | socket n =>
    simp only [isSocketK, BEq.beq, instBEqJoint.beq]
    by_cases h : n = k
    · subst h; simp
    · have hf : Nat.beq n k = false := Bool.eq_false_iff.mpr (fun ht => h (Nat.eq_of_beq_eq_true ht))
      simp [h, hf]

private theorem fSplit_spec (k : Nat) (ws : List Link) :
    (fSplit k ws).1 = ws.filterMap (remote (.socket k)) ∧
    (fSplit k ws).2 = ws.filter (misses (.socket k)) := by
  induction ws with
  | nil => exact ⟨rfl, rfl⟩
  | cons w rest ih =>
    rcases w with ⟨u, v⟩
    simp only [fSplit, List.filterMap_cons, List.filter_cons, remote, misses, isSocketK_eq, ih.1, ih.2]
    cases hu : (u == Joint.socket k) <;> cases hv : (v == Joint.socket k) <;>
      simp only [hu, hv, ↓reduceIte, Bool.false_eq_true, bne, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.and_false, and_self]

private theorem fSuppress_eq (k : Nat) (ws : List Link) : fSuppress k ws = suppress k ws := by
  unfold fSuppress suppress
  dsimp only
  have ⟨h1, h2⟩ := fSplit_spec k ws
  rw [← h1, ← h2]
  rcases fSplit k ws with ⟨xs, ys⟩
  cases xs with
  | nil => rfl
  | cons a r =>
    cases r with
    | nil => rfl
    | cons b t => cases t <;> rfl

private theorem fFoldSuppress_eq (k n : Nat) (ws : List Link) :
    fFoldSuppress k n ws = (List.range' k n).foldl (fun acc j => suppress j acc) ws := by
  induction n generalizing k ws with
  | zero => rfl
  | succ n ih =>
    simp only [fFoldSuppress, List.range'_succ, List.foldl_cons]
    rw [fSuppress_eq, ih]

private theorem fOldEnd_eq (i j width : Nat) (e : Endpoint) : fOldEnd i j width e = oldEnd i j width e := by
  cases e with
  | pin _ => rfl
  | port n k => simp only [fOldEnd, oldEnd, nat_beq_eq_beq]; rfl

private theorem fOldEnd_of_outer {i j width : Nat} {e : Endpoint} (h : isOuterEp i j e = true) :
    oldEnd i j width e = some (.outer e) := by
  cases e with
  | pin _ => rfl
  | port n k =>
    simp only [isOuterEp, Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_beq] at h
    simp [oldEnd, h.1, h.2]

private theorem oldEnd_not_outer {i j width : Nat} {e : Endpoint} (h : isOuterEp i j e = false)
    {u : Joint} (hu : oldEnd i j width e = some u) : ∃ k, u = .socket k := by
  cases e with
  | pin _ => simp [isOuterEp] at h
  | port n k =>
    simp only [isOuterEp, Bool.and_eq_false_iff, Bool.not_eq_false', nat_beq_eq_beq] at h
    rcases h with hi | hj
    · simp only [oldEnd, hi, ↓reduceIte] at hu
      cases hk : (k == 0)
      · rw [hk] at hu; exact ⟨_, (Option.some.inj hu).symm⟩
      · rw [hk] at hu; cases hu
    · simp only [oldEnd] at hu
      cases hi : (n == i)
      · rw [hi, hj] at hu; simp only [Bool.false_eq_true, ↓reduceIte] at hu
        cases hk : (k == 0)
        · rw [hk] at hu; exact ⟨_, (Option.some.inj hu).symm⟩
        · rw [hk] at hu; cases hu
      · rw [hi] at hu; simp only [↓reduceIte] at hu
        cases hk : (k == 0)
        · rw [hk] at hu; exact ⟨_, (Option.some.inj hu).symm⟩
        · rw [hk] at hu; cases hu

private theorem partWires_aux (i j width : Nat) (ws stay : List Wire) (touched : List Link)
    (hT : ∀ w ∈ touched, isOuterLink w = false) :
    let res := partWires i j width ws stay touched
    let frame := ws.filterMap (both (oldEnd i j width))
    ((stay.map fun (u, v) => (Joint.outer u, Joint.outer v)) ++ touched.reverse ++ frame).Perm
      ((res.1.map fun (u, v) => (Joint.outer u, Joint.outer v)) ++ res.2) ∧
    res.2 = touched.reverse ++ frame.filter (fun w => !isOuterLink w) := by
  induction ws generalizing stay touched with
  | nil =>
    simp only [partWires, List.filterMap_nil, List.append_nil, List.filter_nil]
    exact ⟨List.Perm.refl _, trivial⟩
  | cons w rest ih =>
    rcases w with ⟨u, v⟩
    simp only [partWires, List.filterMap_cons]
    by_cases hOut : (isOuterEp i j u && isOuterEp i j v) = true
    · obtain ⟨hu, hv⟩ := Bool.and_eq_true_iff.mp hOut
      have hBoth : both (oldEnd i j width) (u, v) = some (.outer u, .outer v) := by
        simp [both, fOldEnd_of_outer hu, fOldEnd_of_outer hv]
      simp only [hOut, ↓reduceIte, hBoth, List.filter_cons, isOuterLink, Bool.not_true, Bool.false_eq_true]
      have ⟨hP, hE⟩ := ih ((u, v) :: stay) touched hT
      refine ⟨?_, hE⟩
      refine List.Perm.trans ?_ hP
      simp only [List.map_cons, List.cons_append]
      exact List.perm_middle
    · have hOutF : (isOuterEp i j u && isOuterEp i j v) = false := Bool.eq_false_iff.mpr hOut
      simp only [hOutF, Bool.false_eq_true, ↓reduceIte, fOldEnd_eq]
      cases hu : oldEnd i j width u with
      | none =>
        have hBoth : both (oldEnd i j width) (u, v) = none := by simp [both, hu]
        simp only [hBoth]
        exact ih stay touched hT
      | some u' =>
        cases hv : oldEnd i j width v with
        | none =>
          have hBoth : both (oldEnd i j width) (u, v) = none := by simp [both, hu, hv]
          simp only [hBoth]
          exact ih stay touched hT
        | some v' =>
          have hBoth : both (oldEnd i j width) (u, v) = some (u', v') := by simp [both, hu, hv]
          have hNotOut : isOuterLink (u', v') = false := by
            rcases Bool.and_eq_false_iff.mp hOutF with h1 | h2
            · obtain ⟨k, rfl⟩ := oldEnd_not_outer h1 hu; rfl
            · obtain ⟨k, rfl⟩ := oldEnd_not_outer h2 hv; cases u' <;> rfl
          simp only [hBoth, List.filter_cons, hNotOut, Bool.not_false, ↓reduceIte]
          have hT' : ∀ x ∈ (u', v') :: touched, isOuterLink x = false := by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hNotOut; exact hT x hx'
          have ⟨hP, hE⟩ := ih stay ((u', v') :: touched) hT'
          refine ⟨?_, ?_⟩
          · refine List.Perm.trans ?_ hP
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
            exact List.Perm.refl _
          · rw [hE, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem filterMap_remote_filter_nonOuter (k : Nat) (ws : List Link) :
    ws.filterMap (remote (.socket k)) = (ws.filter fun w => !isOuterLink w).filterMap (remote (.socket k)) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rcases w with ⟨u, v⟩
    cases u with
    | outer eu =>
      cases v with
      | outer ev =>
        simp only [List.filterMap_cons, List.filter_cons]
        have hOut : (!isOuterLink (.outer eu, .outer ev)) = false := rfl
        have hNone : remote (.socket k) (.outer eu, .outer ev) = none := rfl
        rw [hOut, hNone]; exact ih
      | socket nv =>
        simp only [List.filterMap_cons, List.filter_cons]
        have hOut : (!isOuterLink (.outer eu, .socket nv)) = true := rfl
        rw [hOut]; simp only [↓reduceIte, List.filterMap_cons, ih]
    | socket nu =>
      simp only [List.filterMap_cons, List.filter_cons]
      have hOut : (!isOuterLink (.socket nu, v)) = true := rfl
      rw [hOut]; simp only [↓reduceIte, List.filterMap_cons, ih]

private theorem filter_misses_nonOuter_comm (k : Nat) (ws : List Link) :
    (ws.filter (misses (.socket k))).filter (fun w => !isOuterLink w) =
    (ws.filter (fun w => !isOuterLink w)).filter (misses (.socket k)) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.filter_cons]
    cases hm : misses (.socket k) w <;> cases ho : (!isOuterLink w) <;>
      simp [hm, ho, ih]

private theorem filter_misses_outer_map (k : Nat) (stay : List Wire) :
    (stay.map fun (u, v) => (Joint.outer u, Joint.outer v)).filter (misses (.socket k)) =
    stay.map fun (u, v) => (Joint.outer u, Joint.outer v) := by
  induction stay with
  | nil => rfl
  | cons w rest ih => rcases w with ⟨u, v⟩; simp [misses, ih]

private theorem suppress_stay_step (k : Nat) (stay : List Wire) {ws₁ ws₂ : List Link}
    (hP : ws₁.Perm ((stay.map fun (u, v) => (Joint.outer u, Joint.outer v)) ++ ws₂))
    (hF : ws₁.filter (fun w => !isOuterLink w) = ws₂.filter (fun w => !isOuterLink w)) :
    (suppress k ws₁).Perm ((stay.map fun (u, v) => (Joint.outer u, Joint.outer v)) ++ suppress k ws₂) ∧
    (suppress k ws₁).filter (fun w => !isOuterLink w) =
      (suppress k ws₂).filter (fun w => !isOuterLink w) := by
  have hRem : ws₁.filterMap (remote (.socket k)) = ws₂.filterMap (remote (.socket k)) := by
    rw [filterMap_remote_filter_nonOuter, hF, ← filterMap_remote_filter_nonOuter]
  have hKeepP : (ws₁.filter (misses (.socket k))).Perm
      ((stay.map fun (u, v) => (Joint.outer u, Joint.outer v)) ++ ws₂.filter (misses (.socket k))) := by
    have h1 := hP.filter (misses (.socket k))
    rw [List.filter_append, filter_misses_outer_map] at h1
    exact h1
  have hKeepF : (ws₁.filter (misses (.socket k))).filter (fun w => !isOuterLink w) =
      (ws₂.filter (misses (.socket k))).filter (fun w => !isOuterLink w) := by
    rw [filter_misses_nonOuter_comm, hF, ← filter_misses_nonOuter_comm]
  unfold suppress
  dsimp only
  rw [hRem]
  cases ws₂.filterMap (remote (.socket k)) with
  | nil => exact ⟨hKeepP, hKeepF⟩
  | cons a rest =>
    cases rest with
    | nil => exact ⟨hKeepP, hKeepF⟩
    | cons b tail =>
      cases tail with
      | nil =>
        refine ⟨List.Perm.trans (List.Perm.cons _ hKeepP) List.perm_middle.symm, ?_⟩
        simp only [List.filter_cons, hKeepF]
      | cons _ _ => exact ⟨hKeepP, hKeepF⟩

private theorem foldl_suppress_stay (holes : List Nat) (stay : List Wire) {ws₁ ws₂ : List Link}
    (hP : ws₁.Perm ((stay.map fun (u, v) => (Joint.outer u, Joint.outer v)) ++ ws₂))
    (hF : ws₁.filter (fun w => !isOuterLink w) = ws₂.filter (fun w => !isOuterLink w)) :
    (holes.foldl (fun acc k => suppress k acc) ws₁).Perm
      ((stay.map fun (u, v) => (Joint.outer u, Joint.outer v)) ++
        holes.foldl (fun acc k => suppress k acc) ws₂) := by
  induction holes generalizing ws₁ ws₂ with
  | nil => exact hP
  | cons k rest ih =>
    simp only [List.foldl_cons]
    have ⟨hP', hF'⟩ := suppress_stay_step k stay hP hF
    exact ih hP' hF'

private theorem fLeaveAppend_perm (ws : List Link) (acc : List Wire) :
    (fLeaveAppend ws acc).Perm (ws.filterMap leave ++ acc) := by
  induction ws generalizing acc with
  | nil => exact List.Perm.refl _
  | cons w rest ih =>
    rcases w with ⟨u, v⟩
    cases u with
    | socket _ => simp only [fLeaveAppend, List.filterMap_cons, leave]; exact ih acc
    | outer eu =>
      cases v with
      | socket _ => simp only [fLeaveAppend, List.filterMap_cons, leave]; exact ih acc
      | outer ev =>
        simp only [fLeaveAppend, List.filterMap_cons, leave, List.cons_append]
        exact (ih ((eu, ev) :: acc)).trans List.perm_middle

private theorem fFilterNodes_perm (i j : Nat) (ns acc : List (Nat × Tag)) :
    (fFilterNodes i j ns acc).Perm ((ns.filter fun n => n.1 != i && n.1 != j) ++ acc) := by
  induction ns generalizing acc with
  | nil => exact List.Perm.refl _
  | cons p rest ih =>
    rcases p with ⟨n, t⟩
    simp only [fFilterNodes, List.filter_cons]
    by_cases h : (Nat.beq n i || Nat.beq n j) = true
    · have hF : (n != i && n != j) = false := by
        rcases Bool.or_eq_true_iff.mp h with h1 | h2
        · have : n = i := Nat.eq_of_beq_eq_true h1; subst this; simp
        · have : n = j := Nat.eq_of_beq_eq_true h2; subst this; simp
      simp only [h, ↓reduceIte, hF, Bool.false_eq_true]
      exact ih acc
    · have hT : (n != i && n != j) = true := by
        have hF := Bool.eq_false_iff.mpr h
        have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hF
        have hn1 : n ≠ i := fun he => by subst he; simp at h1
        have hn2 : n ≠ j := fun he => by subst he; simp at h2
        simp [hn1, hn2]
      simp only [h, ↓reduceIte, hT, List.cons_append]
      exact (ih ((n, t) :: acc)).trans List.perm_middle

private theorem fBornAppend_perm (next : Nat) (ns acc : List (Nat × Tag)) :
    (fBornAppend next ns acc).Perm ((ns.map fun (n, x) => (next + n, x)) ++ acc) := by
  induction ns generalizing acc with
  | nil => exact List.Perm.refl _
  | cons p rest ih =>
    rcases p with ⟨n, x⟩
    simp only [fBornAppend, List.map_cons, List.cons_append]
    exact (ih ((Nat.add next n, x) :: acc)).trans List.perm_middle

private theorem fContractPart_perm_contract (g : Net Tag) (i j : Nat) (a b : Tag) (rhs : Net Tag) :
    let gF := fContractPart g (fNextId g.nodes 0) i j a b rhs
    let gR := contract nativeSignature g i j a b rhs
    gF.nodes.Perm gR.nodes ∧ gF.wires.Perm gR.wires := by
  dsimp only [fContractPart, contract]
  rw [fNextId_eq, fAuxLen_eq, fAuxLen_eq]
  constructor
  · have h1 := fBornAppend_perm g.nextId rhs.nodes (fFilterNodes i j g.nodes [])
    have h2 := fFilterNodes_perm i j g.nodes []
    rw [List.append_nil] at h2
    refine h1.trans ((List.Perm.append_left _ h2).trans List.perm_append_comm)
  · have ⟨hPartP, hPartE⟩ := partWires_aux i j (nativeSignature.aux a).length g.wires [] [] (by simp)
    simp only [List.map_nil, List.reverse_nil, List.nil_append] at hPartP hPartE
    let stay := (partWires i j (nativeSignature.aux a).length g.wires [] []).1
    let touched := (partWires i j (nativeSignature.aux a).length g.wires [] []).2
    let frame := g.wires.filterMap (both (oldEnd i j (nativeSignature.aux a).length))
    let patch := rhs.wires.map fun (u, v) => (newEnd g.nextId u, newEnd g.nextId v)
    have hInitP : (frame ++ patch).Perm ((stay.map fun (u, v) => (Joint.outer u, Joint.outer v)) ++ (touched ++ patch)) := by
      rw [← List.append_assoc]
      exact List.Perm.append_right patch hPartP
    have hInitF : (frame ++ patch).filter (fun w => !isOuterLink w) =
        (touched ++ patch).filter (fun w => !isOuterLink w) := by
      rw [List.filter_append, List.filter_append]
      dsimp only [touched, frame]
      rw [hPartE, List.filter_filter]
      simp only [Bool.and_self]
    have hFold := foldl_suppress_stay (List.range ((nativeSignature.aux a).length + (nativeSignature.aux b).length))
      stay hInitP hInitF
    have hRange : List.range ((nativeSignature.aux a).length + (nativeSignature.aux b).length) =
        List.range' 0 ((nativeSignature.aux a).length + (nativeSignature.aux b).length) := by
      rw [List.range_eq_range']
    change (fLeaveAppend (fFoldSuppress 0 ((nativeSignature.aux a).length + (nativeSignature.aux b).length) (touched ++ patch)) stay).Perm _
    rw [fFoldSuppress_eq, ← hRange]
    have hMapLeave : (stay.map fun (u, v) => (Joint.outer u, Joint.outer v)).filterMap leave = stay := by
      induction stay with
      | nil => rfl
      | cons w rest ih => rcases w with ⟨u, v⟩; simp [leave, ih]
    have hLP := fLeaveAppend_perm ((List.range ((nativeSignature.aux a).length + (nativeSignature.aux b).length)).foldl (fun acc k => suppress k acc) (touched ++ patch)) stay
    have hFP := hFold.filterMap leave
    rw [List.filterMap_append, hMapLeave] at hFP
    exact (hLP.trans List.perm_append_comm).trans hFP.symm

private theorem perm_flatMap {α β : Type} {l₁ l₂ : List α} (f : α → List β) (hp : l₁.Perm l₂) :
    (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction hp with
  | nil => exact List.Perm.refl _
  | cons x _ ih => simp only [List.flatMap_cons]; exact List.Perm.append_left _ ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem lookup_perm_nodup {α β : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List (α × β)}
    (hp : l₁.Perm l₂) (hnd : (l₁.map Prod.fst).Nodup) (k : α) :
    l₁.lookup k = l₂.lookup k := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rcases x with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup, ih hnd.2]
  | swap x y l =>
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    have hca : c ≠ a := hnd.1.1
    simp only [List.lookup]
    by_cases hkc : k = c
    · subst hkc
      have hka : (k == a) = false := beq_false_of_ne hca
      simp [hka]
    · by_cases hka : k = a
      · subst hka
        have hkc' : (k == c) = false := beq_false_of_ne hkc
        simp [hkc']
      · simp [beq_false_of_ne hkc, beq_false_of_ne hka]
  | trans hp₁ hp₂ ih1 ih2 =>
    exact (ih1 hnd).trans (ih2 ((hp₁.map Prod.fst).nodup_iff.mp hnd))

private theorem portList_keys_nodup {α : Type} (s : Signature α) (b : List Polarity) (g : Net α)
    (hnd : (g.nodes.map Prod.fst).Nodup) :
    ((g.portList s b).map Prod.fst).Nodup := by
  unfold Net.portList
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · have hPin : ∀ (xs : List Polarity) (k : Nat),
        ((xs.zipIdx k).map (fun x => Endpoint.pin x.2)).Nodup ∧
        ∀ e ∈ (xs.zipIdx k).map (fun x => Endpoint.pin x.2), ∃ j, k ≤ j ∧ e = Endpoint.pin j := by
      intro xs
      induction xs with
      | nil => intro k; exact ⟨List.nodup_nil, by simp⟩
      | cons _ rest ih =>
        intro k
        obtain ⟨hNd, hMem⟩ := ih (k + 1)
        simp only [List.zipIdx_cons, List.map_cons, List.nodup_cons]
        refine ⟨⟨fun hm => ?_, hNd⟩, ?_⟩
        · obtain ⟨j, hj, heq⟩ := hMem _ hm; cases heq; omega
        · intro e he; rcases List.mem_cons.mp he with rfl | ht
          · exact ⟨k, Nat.le_refl _, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := hMem _ ht; exact ⟨j, by omega, rfl⟩
    simpa [List.map_map] using (hPin b 0).1
  · rcases g with ⟨ns, ws⟩
    simp only at hnd ⊢
    induction ns with
    | nil => simp
    | cons p rest ih =>
      rcases p with ⟨nid, a⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.map_append, List.nodup_append]
      have hPort : ∀ (xs : List Polarity) (k : Nat),
          ((xs.zipIdx k).map (fun x => Endpoint.port nid x.2)).Nodup ∧
          ∀ e ∈ (xs.zipIdx k).map (fun x => Endpoint.port nid x.2), ∃ j, k ≤ j ∧ e = Endpoint.port nid j := by
        intro xs
        induction xs with
        | nil => intro k; exact ⟨List.nodup_nil, by simp⟩
        | cons _ tl ihp =>
          intro k
          obtain ⟨hNd, hMem⟩ := ihp (k + 1)
          simp only [List.zipIdx_cons, List.map_cons, List.nodup_cons]
          refine ⟨⟨fun hm => ?_, hNd⟩, ?_⟩
          · obtain ⟨j, hj, heq⟩ := hMem _ hm; cases heq; omega
          · intro e he; rcases List.mem_cons.mp he with rfl | ht
            · exact ⟨k, Nat.le_refl _, rfl⟩
            · obtain ⟨j, hj, rfl⟩ := hMem _ ht; exact ⟨j, by omega, rfl⟩
      refine ⟨by simpa [List.map_map] using (hPort (s.principal a :: s.aux a) 0).1, ih hnd.2, ?_⟩
      intro x hx y hy hEq
      subst hEq
      simp only [List.mem_map, List.mem_flatMap] at hx hy
      obtain ⟨⟨e1, _⟩, ⟨⟨_, k1⟩, _, h1⟩, rfl⟩ := hx
      obtain ⟨⟨e2, _⟩, ⟨⟨id2, a2⟩, hMem2, ⟨_, k2⟩, _, h2⟩, hEq2⟩ := hy
      simp only at hEq2
      cases h1; cases h2; cases hEq2
      exact hnd.1 (List.mem_map.mpr ⟨(id2, a2), hMem2, rfl⟩)
  · intro x hx y hy hEq
    subst hEq
    simp only [List.mem_map, List.mem_flatMap] at hx hy
    obtain ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, h1⟩, rfl⟩ := hx
    obtain ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, ⟨_, _⟩, _, h2⟩, hEq2⟩ := hy
    cases h1; cases h2; cases hEq2

private theorem wellFormed_of_perm {α : Type} {s : Signature α} {b : List Polarity} {g₁ g₂ : Net α}
    (wf : g₁.WellFormed s b) (hN : g₁.nodes.Perm g₂.nodes) (hW : g₁.wires.Perm g₂.wires) :
    g₂.WellFormed s b := by
  unfold Net.WellFormed Net.wellFormedB at wf ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at wf ⊢
  obtain ⟨⟨⟨hNdN, hNdE⟩, hAll⟩, hPol⟩ := wf
  have hEndsP : (g₁.wires.flatMap fun (u, v) => [u, v]).Perm (g₂.wires.flatMap fun (u, v) => [u, v]) :=
    perm_flatMap _ hW
  have hPortsP : (g₁.portList s b).Perm (g₂.portList s b) :=
    List.Perm.append_left _ (perm_flatMap _ hN)
  refine ⟨⟨⟨(hN.map Prod.fst).nodup_iff.mp hNdN, hEndsP.nodup_iff.mp hNdE⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true] at hAll ⊢
    intro entry hMem
    have h1 := hAll entry (hPortsP.mem_iff.mpr hMem)
    simp only [List.contains_iff_mem] at h1 ⊢
    exact hEndsP.mem_iff.mp h1
  · unfold Net.polarized at hPol ⊢
    rw [List.all_eq_true] at hPol ⊢
    intro w hMem
    rcases w with ⟨u, v⟩
    have h1 := hPol (u, v) (hW.mem_iff.mpr hMem)
    have hLk := lookup_perm_nodup hPortsP (portList_keys_nodup s b g₁ hNdN)
    simp only at h1 ⊢
    rw [← hLk u, ← hLk v]
    exact h1

private theorem fContractPart_step_equiv {gFast gReal rhs : Net Tag} {i j : Nat} {a b : Tag}
    (wfg : gFast.WellFormed nativeSignature [.neg])
    (wfr : gReal.WellFormed nativeSignature [.neg])
    (hNodes : gFast.nodes.Perm gReal.nodes)
    (hWires : ∀ u v, gFast.HasWire u v ↔ gReal.HasWire u v)
    (liveR : ActiveAt nativeSignature gReal i j a b)
    (hTyp : ValidRHS nativeSignature a b rhs) :
    let gF' := fContractPart gFast (fNextId gFast.nodes 0) i j a b rhs
    let gR' := contract nativeSignature gReal i j a b rhs
    gF'.WellFormed nativeSignature [.neg] ∧ gF'.nodes.Perm gR'.nodes ∧
      (∀ u v, gF'.HasWire u v ↔ gR'.HasWire u v) := by
  have liveF : ActiveAt nativeSignature gFast i j a b :=
    ⟨liveR.1, hNodes.mem_iff.mpr liveR.2.1, hNodes.mem_iff.mpr liveR.2.2.1,
     liveR.2.2.2.1, liveR.2.2.2.2.1, (hWires _ _).mpr liveR.2.2.2.2.2⟩
  have wfCF : (contract nativeSignature gFast i j a b rhs).WellFormed nativeSignature [.neg] :=
    contract_wellFormed wfg liveF hTyp
  have ⟨hPN, hPW⟩ := fContractPart_perm_contract gFast i j a b rhs
  have wfF' : (fContractPart gFast (fNextId gFast.nodes 0) i j a b rhs).WellFormed nativeSignature [.neg] :=
    wellFormed_of_perm wfCF hPN.symm hPW.symm
  have hNextEq : gFast.nextId = gReal.nextId := nextId_perm hNodes
  have hNodesC : (contract nativeSignature gFast i j a b rhs).nodes.Perm
      (contract nativeSignature gReal i j a b rhs).nodes := by
    simp only [contract, hNextEq]
    exact (hNodes.filter _).append (List.Perm.refl _)
  have hRenId : ∀ e, renameEndpoint (fun i => i) e = e := fun e => by cases e <;> rfl
  have hWiresC : ∀ u v, (contract nativeSignature gFast i j a b rhs).HasWire u v ↔
      (contract nativeSignature gReal i j a b rhs).HasWire u v := by
    intro u v
    constructor
    · intro h
      have h1 := contract_hasWire_rename (f := idNames) (f' := idNames) wfg wfr liveF liveR hTyp
        (fun x y hxy => by simpa [idNames, hRenId] using (hWires x y).mp hxy)
        (fun _ _ _ => rfl) (fun _ _ _ => by simp [idNames, hNextEq]) u v h
      simpa [idNames, hRenId] using h1
    · intro h
      have h1 := contract_hasWire_rename (f := idNames) (f' := idNames) wfr wfg liveR liveF hTyp
        (fun x y hxy => by simpa [idNames, hRenId] using (hWires x y).mpr hxy)
        (fun _ _ _ => rfl) (fun _ _ _ => by simp [idNames, hNextEq]) u v h
      simpa [idNames, hRenId] using h1
  refine ⟨wfF', hPN.trans hNodesC, fun u v => ?_⟩
  have hWPerm : (fContractPart gFast (fNextId gFast.nodes 0) i j a b rhs).HasWire u v ↔
      (contract nativeSignature gFast i j a b rhs).HasWire u v := by
    simp only [Net.HasWire, hPW.mem_iff]
  exact hWPerm.trans (hWiresC u v)

private theorem eqEpFast_iff (e₁ e₂ : Endpoint) : eqEpFast e₁ e₂ = true ↔ e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> simp [eqEpFast, Nat.beq_eq]

private theorem fMate_hasWire {ws : List Wire} {sink u : Endpoint} (h : fMate ws sink = some u) :
    (sink, u) ∈ ws ∨ (u, sink) ∈ ws := by
  induction ws with
  | nil => cases h
  | cons w rest ih =>
    rcases w with ⟨a, b⟩
    simp only [fMate] at h
    by_cases ha : eqEpFast a sink = true
    · simp only [ha, ↓reduceIte] at h
      have h1 := (eqEpFast_iff a sink).mp ha
      have h2 := Option.some.inj h
      subst h1; subst h2; exact .inl (List.mem_cons_self ..)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hb : eqEpFast b sink = true
      · simp only [hb, ↓reduceIte] at h
        have h1 := (eqEpFast_iff b sink).mp hb
        have h2 := Option.some.inj h
        subst h1; subst h2; exact .inr (List.mem_cons_self ..)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        rcases ih h with hL | hR
        · exact .inl (List.mem_cons_of_mem _ hL)
        · exact .inr (List.mem_cons_of_mem _ hR)

private theorem fIdxOf_eq (n : Nat) (env : List Nat) (acc : Nat) :
    fIdxOf n env acc = (env.finIdxOf? n).map (fun i => acc + i.val) := by
  induction env generalizing acc with
  | nil => rfl
  | cons m ms ih =>
    simp only [fIdxOf, List.finIdxOf?_cons]
    by_cases h : Nat.beq m n = true
    · have heq : m = n := Nat.eq_of_beq_eq_true h
      subst heq; simp
    · have hne : (m == n) = false := beq_false_of_ne (fun he => by subst he; simp at h)
      simp only [h, Bool.false_eq_true, ↓reduceIte, hne, Option.map_map]
      rw [ih]
      have hFn : (fun i : Fin ms.length => acc + 1 + i.val) = ((fun i : Fin (ms.length + 1) => acc + i.val) ∘ Fin.succ) := by
        funext i; simp only [Function.comp, Fin.val_succ]; omega
      rw [hFn]; rfl

private theorem fClassify_eq_view {gFast gReal : Net Tag}
    (wf : gReal.WellFormed nativeSignature [.neg])
    (hN : gFast.nodes.Perm gReal.nodes)
    (hW : ∀ u v, gFast.HasWire u v ↔ gReal.HasWire u v)
    {sink : Endpoint} {n slot : Nat} {tag : Tag}
    (hm : fMate gFast.wires sink = some (.port n slot))
    (hl : fLookup n gFast.nodes = some tag) :
    Readback.view gReal sink = fClassify n slot tag := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have hWireR : gReal.HasWire sink (.port n slot) := (hW sink (.port n slot)).mp (fMate_hasWire hm)
  have hMateR : Readback.mate gReal sink = some (.port n slot) := ReadbackSockets.mate_of_wire reg hWireR
  have hMemR : (n, tag) ∈ gReal.nodes := hN.mem_iff.mp (fLookup_mem hl)
  have hLabR : Readback.label gReal n = some tag := ReadbackSockets.label_of_mem reg hMemR
  simp only [Readback.view, hMateR, hLabR]
  cases tag <;> (cases slot with
    | zero => rfl
    | succ s => cases s with
      | zero => rfl
      | succ s' => cases s' with
        | zero => rfl
        | succ _ => rfl)

private theorem fReadAt_sound {gFast gReal : Net Tag}
    (wf : gReal.WellFormed nativeSignature [.neg])
    (hN : gFast.nodes.Perm gReal.nodes)
    (hW : ∀ u v, gFast.HasWire u v ↔ gReal.HasWire u v)
    (k : Nat) (env : List Nat) (sink : Endpoint) {t : Term}
    (h : fReadAt gFast k env sink = some t) :
    Readback.readAt gReal k env sink = some t := by
  induction k generalizing env sink t with
  | zero => cases h
  | succ k ih =>
    simp only [fReadAt] at h
    cases hm : fMate gFast.wires sink with
    | none => rw [hm] at h; cases h
    | some mateEp =>
      rw [hm] at h
      cases mateEp with
      | pin _ => cases h
      | port n slot =>
        dsimp only at h
        cases hl : fLookup n gFast.nodes with
        | none => rw [hl] at h; cases h
        | some tag =>
          rw [hl] at h
          dsimp only at h
          have hView := fClassify_eq_view wf hN hW hm hl
          simp only [Readback.readAt, hView]
          cases hc : fClassify n slot tag with
          | stuck => rw [hc] at h; cases h
          | binder m =>
            rw [hc] at h; dsimp only at h; rw [fIdxOf_eq] at h
            simpa [Option.map_map] using h
          | abstraction m =>
            rw [hc] at h; dsimp only at h
            obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
            exact Option.map_eq_some_iff.mpr ⟨b, ih _ _ hb, rfl⟩
          | application fn arg =>
            rw [hc] at h; dsimp only at h
            cases hf : fReadAt gFast k env fn with
            | none => rw [hf] at h; cases h
            | some fnT =>
              rw [hf] at h
              obtain ⟨argT, ha, rfl⟩ := Option.map_eq_some_iff.mp h
              simp [ih _ _ hf, ih _ _ ha]
          | follow src =>
            rw [hc] at h; dsimp only at h; exact ih _ _ h

private theorem beqKeyFast_iff (k₁ k₂ : GroupedStackOrder.Key) : beqKeyFast k₁ k₂ = true ↔ k₁ = k₂ := by
  rw [beqKeyFast_eq_beq, beq_iff_eq]

private theorem fLineageRead_sound {gFast gReal : Net Tag}
    {envMap : List (Nat × ResidualRequests.Descriptor)}
    {keys : Nat → Option GroupedStackOrder.Key}
    (wf : gReal.WellFormed nativeSignature [.neg])
    (hN : gFast.nodes.Perm gReal.nodes)
    (hW : ∀ u v, gFast.HasWire u v ↔ gReal.HasWire u v)
    (hKeys : ∀ m d, (m, Tag.dupNeg) ∈ gReal.nodes ∨ (m, Tag.dupPos) ∈ gReal.nodes →
      fLookup m envMap = some d → keys m = some (d.owner, d.base.cut))
    (k : Nat) (env : List Nat) (stk : List (GroupedStackOrder.Key × List Bool))
    (ctx : FanContext.Context GroupedStackOrder.Key) (sink : Endpoint) {t : Term}
    (hCtx : ∀ j, ctx j = lookupKeyFast stk j)
    (h : fLineageRead gFast envMap k env stk sink = some t) :
    LineageRootObservation.read gReal keys k ⟨env, ctx, sink⟩ = some t := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  induction k generalizing env stk ctx sink t with
  | zero => cases h
  | succ k ih =>
    simp only [fLineageRead] at h
    cases hm : fMate gFast.wires sink with
    | none => rw [hm] at h; cases h
    | some mateEp =>
      rw [hm] at h
      cases mateEp with
      | pin _ => cases h
      | port n slot =>
        dsimp only at h
        cases hl : fLookup n gFast.nodes with
        | none => rw [hl] at h; cases h
        | some tag =>
          rw [hl] at h; dsimp only at h
          have hWireR : gReal.HasWire sink (.port n slot) := (hW sink (.port n slot)).mp (fMate_hasWire hm)
          have hMateR : Readback.mate gReal sink = some (.port n slot) := ReadbackSockets.mate_of_wire reg hWireR
          have hMemR : (n, tag) ∈ gReal.nodes := hN.mem_iff.mp (fLookup_mem hl)
          have hLabR : Readback.label gReal n = some tag := ReadbackSockets.label_of_mem reg hMemR
          have hView := fClassify_eq_view wf hN hW hm hl
          simp only [LineageRootObservation.read, LineageRootObservation.visit, hView]
          cases hc : fClassify n slot tag with
          | binder m =>
            rw [hc] at h; dsimp only at h; rw [fIdxOf_eq] at h
            have hMap : Option.map (fun i : Fin env.length => Term.var i.val) (env.finIdxOf? m) = some t := by
              simpa [Option.map_map] using h
            cases hIdx : env.finIdxOf? m with
            | none => rw [hIdx] at hMap; cases hMap
            | some i => dsimp only; rw [hIdx] at hMap ⊢; exact hMap
          | abstraction m =>
            rw [hc] at h; dsimp only at h
            obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
            simp only [Option.map_eq_some_iff]
            exact ⟨b, ih (m :: env) stk ctx (.port m 2) hCtx hb, rfl⟩
          | application fn arg =>
            rw [hc] at h; dsimp only at h
            cases hf : fLineageRead gFast envMap k env stk fn with
            | none => rw [hf] at h; cases h
            | some fnT =>
              rw [hf] at h
              obtain ⟨argT, ha, rfl⟩ := Option.map_eq_some_iff.mp h
              simp [ih env stk ctx fn hCtx hf, ih env stk ctx arg hCtx ha]
          | follow src =>
            rw [hc] at h
            cases src with
            | pin _ => cases h
            | port m s0 =>
              cases s0 with
              | succ _ => cases h
              | zero =>
                have hDupNeg : tag = .dupNeg ∧ m = n := by
                  cases tag <;> simp only [fClassify] at hc
                  · split at hc
                    · cases hc
                    · split at hc <;> cases hc
                  · split at hc <;> cases hc
                  · split at hc <;> cases hc
                  · cases hc
                  · cases hc
                  · cases hc
                  · cases hc
                  · cases hc
                  · split at hc
                    · cases hc; exact ⟨rfl, rfl⟩
                    · cases hc
                  · cases hc
                obtain ⟨rfl, hmn⟩ := hDupNeg
                subst hmn
                dsimp only at h
                cases hd : fLookup m envMap with
                | none => rw [hd] at h; cases h
                | some d =>
                  rw [hd] at h; dsimp only at h
                  have hKeyM : keys m = some (d.owner, d.base.cut) := hKeys m d (.inl hMemR) hd
                  simp [hKeyM, hMateR]
                  refine ih env (((d.owner, d.base.cut), Nat.beq slot 2 :: lookupKeyFast stk (d.owner, d.base.cut)) :: stk)
                    (FanContext.push (d.owner, d.base.cut) (slot == 2) ctx) (.port m 0) ?_ h
                  intro j
                  simp only [FanContext.push, lookupKeyFast, nat_beq_eq_beq]
                  by_cases hjk : (d.owner, d.base.cut) = j
                  · subst hjk
                    have hb : beqKeyFast (d.owner, d.base.cut) (d.owner, d.base.cut) = true := (beqKeyFast_iff _ _).mpr rfl
                    simp [hb, hCtx]
                  · have hne : j ≠ (d.owner, d.base.cut) := Ne.symm hjk
                    have hb : beqKeyFast (d.owner, d.base.cut) j = false :=
                      Bool.eq_false_iff.mpr (fun ht => hjk ((beqKeyFast_iff _ _).mp ht))
                    simp [hne, hb, hCtx]
          | stuck =>
            rw [hc] at h; dsimp only at h
            cases hs0 : Nat.beq slot 0 with
            | false => rw [hs0] at h; cases h
            | true =>
              rw [hs0] at h; simp only [↓reduceIte] at h
              have hSlot0 : slot = 0 := Nat.eq_of_beq_eq_true hs0
              subst hSlot0
              cases tag with
              | dupPos =>
                dsimp only at h
                cases hd : fLookup n envMap with
                | none => rw [hd] at h; cases h
                | some d =>
                  rw [hd] at h; dsimp only at h
                  have hKeyN : keys n = some (d.owner, d.base.cut) := hKeys n d (.inr hMemR) hd
                  cases hStk : lookupKeyFast stk (d.owner, d.base.cut) with
                  | nil => rw [hStk] at h; cases h
                  | cons bit tail =>
                    rw [hStk] at h; dsimp only at h
                    have hCtxN : ctx (d.owner, d.base.cut) = bit :: tail := (hCtx _).trans hStk
                    dsimp only
                    rw [hMateR]; dsimp only
                    rw [hLabR]
                    simp [guard, hKeyN, hCtxN]
                    refine ih env (((d.owner, d.base.cut), tail) :: stk)
                      (fun j => if j = (d.owner, d.base.cut) then tail else ctx j)
                      (.port n (if bit then 2 else 1)) ?_ h
                    intro j
                    simp only [lookupKeyFast]
                    by_cases hjk : j = (d.owner, d.base.cut)
                    · subst hjk
                      have hb : beqKeyFast (d.owner, d.base.cut) (d.owner, d.base.cut) = true := (beqKeyFast_iff _ _).mpr rfl
                      simp [hb]
                    · have hb : beqKeyFast (d.owner, d.base.cut) j = false :=
                        Bool.eq_false_iff.mpr (fun ht => hjk ((beqKeyFast_iff _ _).mp ht).symm)
                      simp [hjk, hb, hCtx]
              | _ => cases h

private theorem readAt_none_of_fHitsStuckPath {gFast gReal : Net Tag}
    (wf : gReal.WellFormed nativeSignature [.neg])
    (hN : gFast.nodes.Perm gReal.nodes)
    (hW : ∀ u v, gFast.HasWire u v ↔ gReal.HasWire u v)
    {sp : List Bool} {k : Nat} {sink : Endpoint}
    (h : fHitsStuckPath gFast sp k sink = true) :
    ∀ {m : Nat} {env : List Nat}, Readback.readAt gReal m env sink = none := by
  induction k generalizing sp sink with
  | zero => cases h
  | succ k ih =>
    intro m env
    cases m with
    | zero => rfl
    | succ m =>
      simp only [fHitsStuckPath] at h
      cases hm : fMate gFast.wires sink with
      | none => rw [hm] at h; cases h
      | some mateEp =>
        rw [hm] at h
        cases mateEp with
        | pin _ => cases h
        | port n slot =>
          dsimp only at h
          cases hl : fLookup n gFast.nodes with
          | none => rw [hl] at h; cases h
          | some tag =>
            rw [hl] at h; dsimp only at h
            have hView := fClassify_eq_view wf hN hW hm hl
            simp only [Readback.readAt, hView]
            cases hc : fClassify n slot tag with
            | stuck => rfl
            | binder _ => rw [hc] at h; cases h
            | abstraction mm =>
              rw [hc] at h; dsimp only at h ⊢
              rw [ih h (m := m) (env := mm :: env)]; rfl
            | application fn arg =>
              rw [hc] at h; dsimp only at h ⊢
              cases sp with
              | nil => rw [ih h (m := m) (env := env)]; rfl
              | cons b rest =>
                cases b with
                | false => rw [ih h (m := m) (env := env)]; rfl
                | true =>
                  cases Readback.readAt gReal m env fn with
                  | none => rfl
                  | some fnT => rw [ih h (m := m) (env := env)]; rfl
            | follow src =>
              rw [hc] at h; dsimp only at h ⊢
              exact ih h (m := m) (env := env)

private theorem replayScript_sound {t : Term} {A : Placement} (ct : t.Closed)
    {script : List (Nat × Nat)} {gZ : Net Tag}
    {envZ : List (Nat × ResidualRequests.Descriptor)} {stZ : ActionStats}
    (hRun : replayScript A t script = some (gZ, envZ, stZ)) :
    ∃ fs z, Trace (RefFire compareRequests) fs (refInit A t) z ∧
      gZ.nodes.Perm z.net.nodes ∧
      (∀ u v, gZ.HasWire u v ↔ z.net.HasWire u v) ∧
      NoActivePair nativeSignature z.net ∧
      actionStats (fs.map Frame.action) = stZ ∧
      (∀ id tg, (id, tg) ∈ z.net.nodes → isFanTag tg = true →
        envZ.lookup id = FrontCopyFanHistory.history (SourceForkRequests.lookup A t) z.past id) := by
  have go : ∀ (sc : List (Nat × Nat)) (g : Net Tag) (r : RefState)
      (env : List (Nat × ResidualRequests.Descriptor)) (acc : List Action),
      g.WellFormed nativeSignature [.neg] →
      r.net.WellFormed nativeSignature [.neg] →
      g.nodes.Perm r.net.nodes →
      (∀ u v, g.HasWire u v ↔ r.net.HasWire u v) →
      (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup A t →
      (∀ p ∈ env, ∃ tg, (p.1, tg) ∈ r.net.nodes ∧ isFanTag tg = true) →
      (∀ id tg, (id, tg) ∈ r.net.nodes → isFanTag tg = true →
        env.lookup id = FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past id) →
      replayScriptAux g env (actionStats acc) sc = some (gZ, envZ, stZ) →
      ∃ fs z, Trace (RefFire compareRequests) fs r z ∧
        gZ.nodes.Perm z.net.nodes ∧
        (∀ u v, gZ.HasWire u v ↔ z.net.HasWire u v) ∧
        NoActivePair nativeSignature z.net ∧
        actionStats (fs.map Frame.action ++ acc) = stZ ∧
        (∀ id tg, (id, tg) ∈ z.net.nodes → isFanTag tg = true →
          envZ.lookup id = FrontCopyFanHistory.history (SourceForkRequests.lookup A t) z.past id) := by
    intro sc
    induction sc with
    | nil =>
      intro g r env acc wfg _ hN hW _ _ hInv hr
      simp only [replayScriptAux] at hr
      split at hr
      next hNoAct =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        have hNoG := noActivePair_of_noActivePrincipalWire wfg hNoAct
        have hNoR : NoActivePair nativeSignature r.net := fun i j a b hAct =>
          hNoG i j a b ⟨hAct.1, hN.mem_iff.mpr hAct.2.1, hN.mem_iff.mpr hAct.2.2.1,
            hAct.2.2.2.1, hAct.2.2.2.2.1, (hW _ _).mpr hAct.2.2.2.2.2⟩
        exact ⟨[], r, .nil, hN, hW, hNoR, rfl, hInv⟩
      next => cases hr
    | cons ij rest ih =>
      rcases ij with ⟨i, j⟩
      intro g r env acc wfg wfr hN hW hBase hDom hInv hr
      simp only [replayScriptAux] at hr
      cases hi : fLookup i g.nodes with
      | none => rw [hi] at hr; cases hr
      | some a =>
        cases hj : fLookup j g.nodes with
        | none => rw [hi, hj] at hr; cases hr
        | some b =>
          rw [hi, hj] at hr
          dsimp only at hr
          split at hr
          next hCond =>
            have hC1 := (Bool.and_eq_true_iff.mp hCond).1
            have hWireB := (Bool.and_eq_true_iff.mp hCond).2
            have hPa := (Bool.and_eq_true_iff.mp hC1).1
            have hPb := (Bool.and_eq_true_iff.mp hC1).2
            have hPosA : nativeSignature.principal a = .pos := isPosTag_iff.mp hPa
            have hNegB : nativeSignature.principal b = .neg := isNegTag_iff.mp hPb
            have hNeIJ : i ≠ j := by
              intro hEq; subst hEq
              rw [hi] at hj; cases Option.some.inj hj
              rw [hPosA] at hNegB; cases hNegB
            have live : ActiveAt nativeSignature r.net i j a b :=
              ⟨hNeIJ, hN.mem_iff.mp (fLookup_mem hi), hN.mem_iff.mp (fLookup_mem hj),
               hPosA, hNegB, (hW _ _).mp (hasWire_of_hasPrincipalWire hWireB)⟩
            let bit : Bool :=
              if isDupPosTag a && isDupNegTag b then
                match fLookup i env, fLookup j env with
                | some p, some n => beqKeyFast (p.owner, p.base.cut) (n.owner, n.base.cut)
                | _, _ => false
              else false
            cases hR : nativeRhs bit a b with
            | none => rw [hR] at hr; cases hr
            | some rhs =>
              rw [hR] at hr
              dsimp only at hr
              have hBitEq : bit = (if a == Tag.dupPos && b == Tag.dupNeg then compareRequests r i j else false) := by
                by_cases hfan : (isDupPosTag a && isDupNegTag b) = true
                · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hfan
                  have ha' : a = Tag.dupPos := isDupPosTag_iff.mp ha
                  have hb' : b = Tag.dupNeg := isDupNegTag_iff.mp hb
                  simp only [bit, ↓reduceIte, ha', hb', beq_self_eq_true, Bool.and_self, fLookup_eq]
                  rw [hInv i .dupPos (ha' ▸ live.2.1) rfl, hInv j .dupNeg (hb' ▸ live.2.2.1) rfl]
                  have hKey : (match FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i,
                      FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j with
                      | some p, some n => beqKeyFast (p.owner, p.base.cut) (n.owner, n.base.cut)
                      | _, _ => false) =
                      fastCompare (SourceForkRequests.lookup A t) r i j := by
                    unfold fastCompare
                    cases FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i with
                    | none => rfl
                    | some p =>
                      cases FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j with
                      | none => rfl
                      | some n => exact beqKeyFast_eq_beq _ _
                  rw [hKey]
                  exact fastCompare_eq_compareRequests hBase i j
                · have hfanF : (a == Tag.dupPos && b == Tag.dupNeg) = false := by
                    cases h1 : a <;> cases h2 : b <;> simp [isDupPosTag, isDupNegTag, h1, h2] at hfan ⊢
                  simp [bit, hfan, hfanF]
              have edgeCmp : RefFire compareRequests r ⟨r.net, i, j, actionOf a b bit⟩
                  ⟨contract nativeSignature r.net i j a b rhs,
                   ⟨r.net, i, j, actionOf a b bit⟩ :: r.past⟩ := by
                by_cases hfan : a = Tag.dupPos ∧ b = Tag.dupNeg
                · have hc : (a == Tag.dupPos && b == Tag.dupNeg) = true := by simp [hfan.1, hfan.2]
                  have hb : bit = compareRequests r i j := by rw [hBitEq, hc]; rfl
                  rw [hb] at hR ⊢
                  exact RefFire.fire live hR
                · have hc : (a == Tag.dupPos && b == Tag.dupNeg) = false := by
                    cases h1 : a <;> cases h2 : b <;> first | exact False.elim (hfan ⟨h1, h2⟩) | rfl
                  have hb : bit = false := by rw [hBitEq, hc]; rfl
                  rw [hb] at hR ⊢
                  have hRhs : nativeRhs (compareRequests r i j) a b = some rhs := by
                    cases ho : compareRequests r i j
                    · exact hR
                    · exact (oracle_irrelevant_off_fans a b hfan).symm.trans hR
                  have hAct : actionOf a b false = actionOf a b (compareRequests r i j) := by
                    simp [actionOf, hc]
                  rw [hAct]
                  exact RefFire.fire live hRhs
              have hNextEq : fNextId g.nodes 0 = r.net.nextId := (fNextId_eq g).trans (nextId_perm hN)
              have ⟨wfg', hN', hW'⟩ :=
                fContractPart_step_equiv wfg wfr hN hW live (nativeRhs_valid a b bit rhs hR)
              have ⟨hDom', hInv'⟩ := stepDescMapFan_valid (A := A) (t := t) wfr live hR hDom hInv
              rw [bumpStats_eq acc (actionOf a b bit)] at hr
              have hr' : replayScriptAux (fContractPart g (fNextId g.nodes 0) i j a b rhs)
                  (stepDescMapFan env r.net.nextId i j a b bit rhs)
                  (actionStats (actionOf a b bit :: acc)) rest = some (gZ, envZ, stZ) := by
                simpa only [hNextEq] using hr
              obtain ⟨fs, z, tr, hNZ, hWZ, stop, hSt, hInvZ⟩ :=
                ih _ _ _ (actionOf a b bit :: acc) wfg' (edgeCmp.wellFormed wfr) hN' hW'
                  (base_preserved_step edgeCmp hBase) hDom' hInv' hr'
              refine ⟨_ :: fs, z, .cons edgeCmp tr, hNZ, hWZ, stop, ?_, hInvZ⟩
              rw [List.map_cons, List.cons_append]
              exact (actionStats_perm List.perm_middle.symm).trans hSt
          next => cases hr
  have hDom0 : ∀ p ∈ initDescMap A t, ∃ tg, (p.1, tg) ∈ (refInit A t).net.nodes ∧ isFanTag tg = true := by
    intro p hp
    obtain ⟨⟨id, tg⟩, hFilt, hMap⟩ := List.mem_filterMap.mp hp
    obtain ⟨hMem, hTg⟩ := List.mem_filter.mp hFilt
    obtain ⟨q, _, hEqP⟩ := Option.map_eq_some_iff.mp hMap
    have hTg' : tg = Tag.dupNeg := isDupNegTag_iff.mp hTg
    rw [← hEqP]
    exact ⟨tg, hMem, by rw [hTg']; rfl⟩
  obtain ⟨fs, z, tr, hNZ, hWZ, stop, hSt, hInvZ⟩ := go script (compileRoot A t) (refInit A t) (initDescMap A t) []
    (compileRoot_wellFormed A t ct) (compileRoot_wellFormed A t ct)
    (List.Perm.refl _) (fun _ _ => Iff.rfl)
    (base_of_steps (o := compareRequests) ct .nil)
    hDom0
    (fun id _ _ _ => initDescMap_lookup ct id) hRun
  rw [List.append_nil] at hSt
  exact ⟨fs, z, tr, hNZ, hWZ, stop, hSt, hInvZ⟩

/-- Helper certifying a concrete `replayScript` run + fast keyed readback + `ActionStats`. -/
private theorem certify_script {t v : Term} {A : Placement} (ct : t.Closed) (nf : t.NormalFormOf v)
    (script : List (Nat × Nat)) (readFuel : Nat) (expected : ActionStats)
    (hCheck : (match replayScript A t script with
      | none => false
      | some (g, env, st) =>
        decide (st = expected) &&
        (fLineageRead g env readFuel [] [] (.pin 0) == some v)) = true) :
    ∃ fs z,
      Trace (RefFire compareRequests) fs (refInit A t) z ∧
      NoActivePair nativeSignature z.net ∧
      actionStats (fs.map Frame.action) = expected ∧
      FrontCopyTerminal.atFuel z readFuel = some v ∧
      fanObservation.denotes z v ∧
      LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) := by
  cases hRun : replayScript A t script with
  | none => simp [hRun] at hCheck
  | some p =>
    rcases p with ⟨gZ, envZ, stZ⟩
    rw [hRun] at hCheck
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCheck
    obtain ⟨hStats, hFastRead⟩ := hCheck
    obtain ⟨fs, z, tr, hNodesZ, hWiresZ, stop, hFsStats, hInvZ⟩ := replayScript_sound ct hRun
    have wfZ : z.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr.steps
    have hBaseZ := base_of_steps ct tr.steps
    have hKeysZ : ∀ m d, (m, Tag.dupNeg) ∈ z.net.nodes ∨ (m, Tag.dupPos) ∈ z.net.nodes →
        fLookup m envZ = some d → keyAt z m = some (d.owner, d.base.cut) := by
      intro m d hMem hLk
      have hInvM : envZ.lookup m = FrontCopyFanHistory.history (SourceForkRequests.lookup A t) z.past m := by
        rcases hMem with h1 | h2
        · exact hInvZ m .dupNeg h1 rfl
        · exact hInvZ m .dupPos h2 rfl
      rw [fLookup_eq] at hLk
      simp only [keyAt, requestAt, hBaseZ, ← hInvM, hLk, Option.map_some]
    have hKeyRead : FrontCopyTerminal.atFuel z readFuel = some v :=
      fLineageRead_sound wfZ hNodesZ hWiresZ hKeysZ readFuel [] [] (fun _ => []) (.pin 0) (fun _ => rfl) hFastRead
    have hObs : fanObservation.denotes z v := by
      change RetainedRoot.atRoot (graphOf z.net) (fun w => ∃ k, FrontCopyTerminal.atFuel z k = some w) v
      unfold RetainedRoot.atRoot
      cases hr : Readback.graphRoot? (graphOf z.net) with
      | none => exact ⟨readFuel, hKeyRead⟩
      | some w =>
        have hOrd : ReadsRoot z.net w := (Readback.graphRoot_spec (graphOf z.net) w).mpr hr
        have hReadOrd : ∃ k, LineageRootObservation.read z.net (keyAt z) k ⟨[], fun _ => [], .pin 0⟩ = some w := by
          obtain ⟨kw, hkw⟩ := hOrd
          have hAg : ∀ m (c : LineageRootObservation.Cursor GroupedStackOrder.Key) (u : Term),
              Readback.readAt z.net m c.env c.sink = some u →
              (∀ n, (n, .dupNeg) ∈ z.net.nodes → keyAt z n ≠ none) →
              LineageRootObservation.read z.net (keyAt z) m c = some u := by
            intro m
            induction m with
            | zero => intro _ _ h; cases h
            | succ m ihm =>
              intro c u hu hNeg
              cases hv : Readback.view z.net c.sink with
              | stuck => simp [Readback.readAt, hv] at hu
              | binder n =>
                simp only [Readback.readAt, hv] at hu
                simp only [LineageRootObservation.read, LineageRootObservation.visit, hv]
                cases hfi : c.env.finIdxOf? n with
                | none => simp [hfi] at hu
                | some idx => simp [hfi] at hu ⊢; exact hu
              | abstraction n =>
                simp only [Readback.readAt, hv] at hu
                obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hu
                simp [LineageRootObservation.read, LineageRootObservation.visit, hv,
                  ihm ⟨n :: c.env, c.branches, .port n 2⟩ b hb hNeg]
              | application fn arg =>
                simp only [Readback.readAt, hv] at hu
                obtain ⟨f1, hf1, harg⟩ := Option.bind_eq_some_iff.mp hu
                obtain ⟨a1, ha1, rfl⟩ := Option.map_eq_some_iff.mp harg
                simp [LineageRootObservation.read, LineageRootObservation.visit, hv,
                  ihm ⟨c.env, c.branches, fn⟩ f1 hf1 hNeg,
                  ihm ⟨c.env, c.branches, arg⟩ a1 ha1 hNeg]
              | follow src =>
                have hGeom := PassiveReadNormal.geometry z.net c.sink
                rw [hv] at hGeom
                cases hGeom with
                | @follow n' sl' hLab hMate =>
                  have hLive : (n', .dupNeg) ∈ z.net.nodes := PassiveReadNormal.label_live hLab
                  have hSome := Option.ne_none_iff_exists'.mp (hNeg n' hLive)
                  obtain ⟨key, hKey⟩ := hSome
                  have hMateZ : Readback.mate z.net c.sink = some (.port n' sl') :=
                    ReadbackSockets.mate_of_wire
                      (FanNativeWires.Regular.of_wellFormed (reference_compiled_wellFormed ct tr.steps)) hMate
                  simp only [Readback.readAt, hv] at hu
                  simp only [LineageRootObservation.read, LineageRootObservation.visit, hv, hKey, hMateZ,
                    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
                  exact ihm ⟨c.env, FanContext.push key (sl' == 2) c.branches, .port n' 0⟩ u hu hNeg
          have hNeg : ∀ n, (n, .dupNeg) ∈ z.net.nodes → keyAt z n ≠ none := by
            intro n hn
            obtain ⟨d, hd, _⟩ := FrontCopyFanHistory.represents ct tr.steps hn (.inr rfl)
            simp [keyAt, hd]
          exact ⟨kw, hAg kw ⟨[], fun _ => [], .pin 0⟩ w hkw hNeg⟩
        obtain ⟨kw, hkw⟩ := hReadOrd
        dsimp only
        exact Option.some.inj
          ((LineageRootObservation.read_mono hkw (Nat.le_max_left kw readFuel)).symm.trans
            (LineageRootObservation.read_mono hKeyRead (Nat.le_max_right kw readFuel)))
    exact ⟨fs, z, tr, stop, hFsStats.trans hStats, hKeyRead, hObs, coversNeeded_of_atFuel ct nf tr stop hKeyRead⟩

/-! ## Section 3: Universal Affine All-Placement Soundness & `allAPP ↔ allLAPP` Agreement -/


private theorem ViewSteps.trans {g : Net Tag} {d₁ d₂ : Nat} {e₁ e₂ e₃ : Endpoint}
    (h1 : ViewSteps g d₁ e₁ e₂) (h2 : ViewSteps g d₂ e₂ e₃) : ViewSteps g (d₁ + d₂) e₁ e₃ := by
  induction h1 with
  | nil _ => simpa using h2
  | cons s _ ih => rw [Nat.succ_add]; exact .cons s (ih h2)

private theorem readAt_viewStep {g : Net Tag} {k : Nat} {env : List Nat} {e₁ e₂ : Endpoint} {t : Term}
    (hr : DemandTransparentRead.readAt g k env e₁ = some t) (hs : ViewStep g e₁ e₂) :
    1 ≤ k ∧ ∃ env₂ t₂, DemandTransparentRead.readAt g (k - 1) env₂ e₂ = some t₂ := by
  cases k with
  | zero => cases hr
  | succ k =>
    refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    cases hs with
    | abs hv =>
      simp only [DemandTransparentRead.readAt, hv] at hr
      obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp hr
      exact ⟨_, b, hb⟩
    | appFn hv =>
      simp only [DemandTransparentRead.readAt, hv] at hr
      obtain ⟨f, hf, _⟩ := Option.bind_eq_some_iff.mp hr
      exact ⟨env, f, hf⟩
    | appArg hv =>
      simp only [DemandTransparentRead.readAt, hv] at hr
      obtain ⟨_, _, harg⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨a, ha, _⟩ := Option.map_eq_some_iff.mp harg
      exact ⟨env, a, ha⟩
    | follow hv =>
      simp only [DemandTransparentRead.readAt, hv] at hr
      exact ⟨env, t, hr⟩

private theorem readAt_viewSteps {g : Net Tag} {k d : Nat} {env : List Nat} {e₁ e₂ : Endpoint} {t : Term}
    (hr : DemandTransparentRead.readAt g k env e₁ = some t) (hs : ViewSteps g d e₁ e₂) :
    d ≤ k ∧ ∃ env₂ t₂, DemandTransparentRead.readAt g (k - d) env₂ e₂ = some t₂ := by
  induction hs generalizing k env t with
  | nil _ => exact ⟨Nat.zero_le _, env, t, by simpa using hr⟩
  | cons st _ ih =>
    obtain ⟨hk1, env', t', hr'⟩ := readAt_viewStep hr st
    obtain ⟨hd, env₂, t₂, hr₂⟩ := ih hr'
    refine ⟨by omega, env₂, t₂, ?_⟩
    simpa [Nat.sub_sub, Nat.add_comm] using hr₂

private theorem no_view_cycle {g : Net Tag} {k d : Nat} {env : List Nat} {e : Endpoint} {t : Term}
    (hr : DemandTransparentRead.readAt g k env e = some t) (hd : 1 ≤ d) : ¬ ViewSteps g d e e := by
  have go : ∀ k, ∀ {env t}, DemandTransparentRead.readAt g k env e = some t → ¬ ViewSteps g d e e := by
    intro k
    refine Nat.strongRecOn (motive := fun k => ∀ {env t}, DemandTransparentRead.readAt g k env e = some t → ¬ ViewSteps g d e e) k ?_
    intro k ih env t hr cyc
    obtain ⟨hle, env₂, t₂, hr₂⟩ := readAt_viewSteps hr cyc
    exact ih (k - d) (by omega) hr₂ cyc
  exact go k hr

private theorem list_lookup_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {L : List (α × β)} {x : α} {y : β}, (L.map Prod.fst).Nodup → (x, y) ∈ L → L.lookup x = some y
  | [], _, _, _, hm => by cases hm
  | (e', p') :: tl, e, p, hnd, hm => by
    obtain ⟨hNotIn, hTlNd⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hm with hEq | hMem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp
    · have hne : e ≠ e' := fun hEq => hNotIn (hEq ▸ List.mem_map.mpr ⟨(e, p), hMem, rfl⟩)
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
      exact list_lookup_of_mem_nodup hTlNd hMem

private theorem portList_nodup {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg]) :
    ((g.portList nativeSignature [.neg]).map Prod.fst).Nodup := by
  have h1 : (g.wires.flatMap fun (u, v) => [u, v]).Nodup := ends_unique wf
  exact (ContractInventory.declared_ends wf).nodup_iff.mp h1

private theorem portList_lookup_mem {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {e : Endpoint} {p : Polarity} (hm : (e, p) ∈ g.portList nativeSignature [.neg]) :
    (g.portList nativeSignature [.neg]).lookup e = some p :=
  list_lookup_of_mem_nodup (portList_nodup wf) hm

private theorem negSink_pin0 {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg]) :
    NegSink g (.pin 0) :=
  portList_lookup_mem wf (List.mem_append_left _ (by simp))

private theorem portList_lookup_port {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {n s : Nat} {a : Tag} {p : Polarity}
    (hm : (n, a) ∈ g.nodes) (hs : a.ports[s]? = some p) :
    (g.portList nativeSignature [.neg]).lookup (.port n s) = some p := by
  apply portList_lookup_mem wf
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨(n, a), hm, List.mem_map.mpr ⟨(p, s), ?_, rfl⟩⟩
  exact List.mem_zipIdx_iff_getElem?.mpr (by simpa [nativeSignature, Tag.ports] using hs)

private theorem wire_opposite_polarity {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {u v : Endpoint} {p : Polarity}
    (hu : (g.portList nativeSignature [.neg]).lookup u = some p) (hw : g.HasWire u v) :
    (g.portList nativeSignature [.neg]).lookup v = some p.flip := by
  simp only [Net.WellFormed, Net.wellFormedB, Bool.and_eq_true] at wf
  have hPol := wf.2
  simp only [Net.polarized, List.all_eq_true] at hPol
  rcases hw with w | w
  · have hW := hPol (u, v) w
    simp only [hu] at hW
    cases hv : (g.portList nativeSignature [.neg]).lookup v with
    | none => simp [hv] at hW
    | some q => simp [hv] at hW; rw [hW]
  · have hW := hPol (v, u) w
    cases hv : (g.portList nativeSignature [.neg]).lookup v with
    | none => simp [hv] at hW
    | some q =>
      simp only [hv, hu, beq_iff_eq] at hW
      cases p <;> cases q <;> first | rfl | cases hW

private theorem negSink_mate_pos {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {e : Endpoint} {n s : Nat} {a : Tag}
    (hNeg : NegSink g e) (hw : g.HasWire e (.port n s)) (hm : (n, a) ∈ g.nodes) :
    a.ports[s]? = some .pos := by
  have hPos := wire_opposite_polarity wf hNeg hw
  have hBound := FanNativeWires.slot_of_wire (FanNativeWires.Regular.of_wellFormed wf) hm hw.symm
  have hLen : s < a.ports.length := by simp [Tag.ports]; exact Nat.lt_succ_of_le hBound
  have hGet : a.ports[s]? = some (a.ports[s]'hLen) := List.getElem?_eq_getElem hLen
  have hLuk := portList_lookup_port wf hm hGet
  rw [hPos] at hLuk
  have hEq := Option.some.inj hLuk
  rw [hGet, ← hEq]; rfl


private theorem demandView_cases {g : Net Tag} {e : Endpoint} {m s : Nat} {a : Tag}
    (hM : Readback.mate g e = some (.port m s)) (hL : Readback.label g m = some a) :
    DemandTransparentRead.view g e = demandViewClassify m a s := by
  cases a <;> (match s with
    | 0 | 1 | 2 | _ + 3 =>
      unfold DemandTransparentRead.view Readback.view
      rw [hM]
      dsimp only
      rw [hL]
      rfl)

private theorem demandView_none_label {g : Net Tag} {e : Endpoint} {m s : Nat}
    (hM : Readback.mate g e = some (.port m s)) (hL : Readback.label g m = none) :
    DemandTransparentRead.view g e = .stuck := by
  match s with
  | 0 | 1 | _ + 2 =>
    unfold DemandTransparentRead.view Readback.view
    rw [hM]
    dsimp only
    rw [hL]
    rfl

private theorem demandView_none_mate {g : Net Tag} {e : Endpoint}
    (hM : Readback.mate g e = none) : DemandTransparentRead.view g e = .stuck := by
  simp only [DemandTransparentRead.view, Readback.view, hM]

private theorem demandView_pin_mate {g : Net Tag} {e : Endpoint} {k : Nat}
    (hM : Readback.mate g e = some (.pin k)) : DemandTransparentRead.view g e = .stuck := by
  simp only [DemandTransparentRead.view, Readback.view, hM]

private theorem negSink_of_viewStep {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    (hff : FanFree g) (hnoFrc : NoFrc g) {e₁ e₂ : Endpoint}
    (hNeg : NegSink g e₁) (hs : ViewStep g e₁ e₂) : NegSink g e₂ := by
  cases hM : Readback.mate g e₁ with
  | none =>
    have hS := demandView_none_mate hM
    cases hs with | abs hv | appFn hv | appArg hv | follow hv => rw [hS] at hv; cases hv
  | some ep =>
    cases ep with
    | pin _ =>
      have hS := demandView_pin_mate hM
      cases hs with | abs hv | appFn hv | appArg hv | follow hv => rw [hS] at hv; cases hv
    | port n slot =>
      have hw : g.HasWire e₁ (.port n slot) := PassiveReadNormal.mate_wire hM
      cases hL : Readback.label g n with
      | none =>
        have hS := demandView_none_label hM hL
        cases hs with | abs hv | appFn hv | appArg hv | follow hv => rw [hS] at hv; cases hv
      | some a =>
        have hm : (n, a) ∈ g.nodes := PassiveReadNormal.label_live hL
        have hPos := negSink_mate_pos wf hNeg hw hm
        have hNoPos : a ≠ .dupPos := (hff n a hm).1
        have hNoNeg : a ≠ .dupNeg := (hff n a hm).2
        have hNoF : a ≠ .frc := fun heq => hnoFrc n (heq ▸ hm)
        have hV := demandView_cases hM hL
        cases a with
        | dupPos => exact False.elim (hNoPos rfl)
        | dupNeg => exact False.elim (hNoNeg rfl)
        | frc => exact False.elim (hNoF rfl)
        | eraPos =>
          match slot with
          | 0 =>
            cases hs with | abs hv | appFn hv | appArg hv | follow hv => rw [hV] at hv; cases hv
          | _ + 1 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos
        | eraNeg =>
          cases slot <;> simp [Tag.ports, Tag.principal, Tag.aux] at hPos
        | lam =>
          match slot with
          | 0 =>
            cases hs with
            | abs hv =>
              rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv
              exact portList_lookup_port wf hm (by rfl : Tag.lam.ports[2]? = some .neg)
            | appFn hv | appArg hv | follow hv => rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv
          | 1 =>
            cases hs with | abs hv | appFn hv | appArg hv | follow hv => rw [hV] at hv; cases hv
          | 2 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos
        | app =>
          match slot with
          | 0 | 1 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos
          | 2 =>
            cases hs with
            | appFn hv =>
              rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv
              exact portList_lookup_port wf hm (by rfl : Tag.app.ports[0]? = some .neg)
            | appArg hv =>
              rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv
              exact portList_lookup_port wf hm (by rfl : Tag.app.ports[1]? = some .neg)
            | abs hv | follow hv => rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv
        | lapp =>
          match slot with
          | 0 =>
            cases hs with
            | appFn hv =>
              rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv
              exact portList_lookup_port wf hm (by rfl : Tag.lapp.ports[2]? = some .neg)
            | appArg hv =>
              rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv
              exact portList_lookup_port wf hm (by rfl : Tag.lapp.ports[1]? = some .neg)
            | abs hv | follow hv => rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv
          | 1 | 2 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos
        | nfrcPos =>
          match slot with
          | 0 =>
            cases hs with
            | follow hv =>
              rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv
              exact portList_lookup_port wf hm (by rfl : Tag.nfrcPos.ports[1]? = some .neg)
            | abs hv | appFn hv | appArg hv => rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv
          | 1 | _ + 2 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos
        | nfrcNeg =>
          match slot with
          | 0 | _ + 2 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos
          | 1 =>
            cases hs with
            | follow hv =>
              rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv
              exact portList_lookup_port wf hm (by rfl : Tag.nfrcNeg.ports[0]? = some .neg)
            | abs hv | appFn hv | appArg hv => rw [hV] at hv; dsimp [demandViewClassify] at hv; cases hv

private theorem view_app_port_away {g : Net Tag} {e fn arg : Endpoint} {i j m s : Nat} {tg : Tag}
    (hM : Readback.mate g e = some (.port m s)) (hL : Readback.label g m = some tg)
    (hv : DemandTransparentRead.view g e = .application fn arg)
    (hmi : m ≠ i) (hmj : m ≠ j) : fn.away i j ∧ arg.away i j := by
  rw [demandView_cases hM hL] at hv
  cases tg <;> (match s with
    | 0 | 1 | 2 | _ + 3 =>
      dsimp [demandViewClassify] at hv; cases hv
      try exact ⟨⟨hmi, hmj⟩, ⟨hmi, hmj⟩⟩)

private theorem view_follow_port_away {g : Net Tag} {e nxt : Endpoint} {i j m s : Nat} {tg : Tag}
    (hM : Readback.mate g e = some (.port m s)) (hL : Readback.label g m = some tg)
    (hv : DemandTransparentRead.view g e = .follow nxt)
    (hmi : m ≠ i) (hmj : m ≠ j) : nxt.away i j := by
  rw [demandView_cases hM hL] at hv
  cases tg <;> (match s with
    | 0 | 1 | 2 | _ + 3 =>
      dsimp [demandViewClassify] at hv; cases hv
      try exact ⟨hmi, hmj⟩)

private theorem view_abs_node_eq {g : Net Tag} {e : Endpoint} {n m s : Nat} {tg : Tag}
    (hM : Readback.mate g e = some (.port m s)) (hL : Readback.label g m = some tg)
    (hv : DemandTransparentRead.view g e = .abstraction n) : n = m := by
  rw [demandView_cases hM hL] at hv
  cases tg <;> (match s with
    | 0 | 1 | 2 | _ + 3 =>
      dsimp [demandViewClassify] at hv; cases hv
      try rfl)

private theorem view_binder_node_eq {g : Net Tag} {e : Endpoint} {n m s : Nat} {tg : Tag}
    (hM : Readback.mate g e = some (.port m s)) (hL : Readback.label g m = some tg)
    (hv : DemandTransparentRead.view g e = .binder n) : n = m := by
  rw [demandView_cases hM hL] at hv
  cases tg <;> (match s with
    | 0 | 1 | 2 | _ + 3 =>
      dsimp [demandViewClassify] at hv; cases hv
      try rfl)

private theorem same_demandView_of_wire_label {g h : Net Tag}
    (wfg : g.WellFormed nativeSignature [.neg]) (wfh : h.WellFormed nativeSignature [.neg])
    {eG eH : Endpoint} {n s : Nat} {a : Tag}
    (hwG : g.HasWire eG (.port n s)) (hmG : (n, a) ∈ g.nodes)
    (hwH : h.HasWire eH (.port n s)) (hmH : (n, a) ∈ h.nodes) :
    DemandTransparentRead.view h eH = DemandTransparentRead.view g eG := by
  have regG := FanNativeWires.Regular.of_wellFormed wfg
  have regH := FanNativeWires.Regular.of_wellFormed wfh
  rw [demandView_cases (ReadbackSockets.mate_of_wire regH hwH) (ReadbackSockets.label_of_mem regH hmH),
      demandView_cases (ReadbackSockets.mate_of_wire regG hwG) (ReadbackSockets.label_of_mem regG hmG)]

/-- Non-administrative erasure rules (`lam×eraNeg`, `lapp×eraNeg`, `eraPos×app`, `eraPos×eraNeg`)
    never touch any node visited by `DemandTransparentRead` on a fan-free net. -/
private theorem erasure_preserves_readAt {g rhs : Net Tag} {i j : Nat} {a b : Tag} {bit : Bool}
    (wfg : g.WellFormed nativeSignature [.neg]) (hff : FanFree g) (hnoFrc : NoFrc g)
    (live : ActiveAt nativeSignature g i j a b) (rule : nativeRhs bit a b = some rhs)
    (hErase : (a = .lam ∧ b = .eraNeg) ∨ (a = .lapp ∧ b = .eraNeg) ∨
      (a = .eraPos ∧ b = .app) ∨ (a = .eraPos ∧ b = .eraNeg)) :
    let h := contract nativeSignature g i j a b rhs
    ∀ k env e t, e.away i j → i ∉ env → j ∉ env → NegSink g e →
      DemandTransparentRead.readAt g k env e = some t →
      DemandTransparentRead.readAt h k env e = some t := by
  have wfh : (contract nativeSignature g i j a b rhs).WellFormed nativeSignature [.neg] :=
    contract_wellFormed wfg live (nativeRhs_valid a b bit rhs rule)
  have regG := FanNativeWires.Regular.of_wellFormed wfg
  intro h k
  induction k with
  | zero => intro _ _ _ _ _ _ _ hr; cases hr
  | succ k ih =>
    intro env e t hAway hiEnv hjEnv hNeg hr
    cases hM : Readback.mate g e with
    | none => rw [DemandTransparentRead.readAt, demandView_none_mate hM] at hr; cases hr
    | some ep =>
      cases ep with
      | pin _ => rw [DemandTransparentRead.readAt, demandView_pin_mate hM] at hr; cases hr
      | port m s =>
        have hw : g.HasWire e (.port m s) := PassiveReadNormal.mate_wire hM
        cases hL : Readback.label g m with
        | none => rw [DemandTransparentRead.readAt, demandView_none_label hM hL] at hr; cases hr
        | some tg =>
          have hm : (m, tg) ∈ g.nodes := PassiveReadNormal.label_live hL
          have hPos := negSink_mate_pos wfg hNeg hw hm
          have hmi : m ≠ i := by
            intro hEq; subst m
            have htg : tg = a := regG.tag_eq hm live.2.1
            subst htg
            cases s with
            | zero =>
              have hEq := unique_mate (ends_unique wfg) hw.symm live.2.2.2.2.2
              subst hEq; exact hAway.2 rfl
            | succ s' =>
              rcases hErase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · match s' with
                | 0 =>
                  have hV := demandView_cases hM hL
                  rw [DemandTransparentRead.readAt, hV] at hr
                  dsimp [demandViewClassify] at hr
                  obtain ⟨idx, hIdx, _⟩ := Option.map_eq_some_iff.mp hr
                  have hMem : i ∈ env := (List.finIdxOf?_eq_some_iff.mp hIdx).1 ▸ List.getElem_mem ..
                  exact hiEnv hMem
                | 1 | _ + 2 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos
              · match s' with | 0 | 1 | _ + 2 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos
              · simp [Tag.ports, Tag.principal, Tag.aux] at hPos
              · simp [Tag.ports, Tag.principal, Tag.aux] at hPos
          have hmj : m ≠ j := by
            intro hEq; subst m
            have htg : tg = b := regG.tag_eq hm live.2.2.1
            subst htg
            cases s with
            | zero =>
              have hEq := unique_mate (ends_unique wfg) hw.symm live.2.2.2.2.2.symm
              subst hEq; exact hAway.1 rfl
            | succ s' =>
              rcases hErase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [Tag.ports, Tag.principal, Tag.aux] at hPos
              · simp [Tag.ports, Tag.principal, Tag.aux] at hPos
              · match s' with
                | 0 | _ + 2 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos
                | 1 =>
                  have hV := demandView_cases hM hL
                  rw [DemandTransparentRead.readAt, hV] at hr
                  dsimp [demandViewClassify] at hr
                  obtain ⟨f1, hf1, _⟩ := Option.bind_eq_some_iff.mp hr
                  have hM0 := ReadbackSockets.mate_of_wire regG live.2.2.2.2.2.symm
                  have hL0 := ReadbackSockets.label_of_mem regG live.2.1
                  have hV0 := demandView_cases hM0 hL0
                  cases k with
                  | zero => cases hf1
                  | succ k' => rw [DemandTransparentRead.readAt, hV0] at hf1; dsimp [demandViewClassify] at hf1; cases hf1
              · simp [Tag.ports, Tag.principal, Tag.aux] at hPos
          have hAwayM : (Endpoint.port m s).away i j := ⟨hmi, hmj⟩
          have hwH : h.HasWire e (.port m s) :=
            hw.elim (fun w => .inl (contract_retains_wire w hAway hAwayM))
              (fun w => .inr (contract_retains_wire w hAwayM hAway))
          have hmH : (m, tg) ∈ h.nodes := contract_retains_node hm hmi hmj
          have hViewEq : DemandTransparentRead.view h e = DemandTransparentRead.view g e :=
            same_demandView_of_wire_label wfg wfh hw hm hwH hmH
          cases hv : DemandTransparentRead.view g e with
          | stuck => simp [DemandTransparentRead.readAt, hv] at hr
          | binder n => simpa [DemandTransparentRead.readAt, hViewEq, hv] using hr
          | abstraction n =>
            have hnm := view_abs_node_eq hM hL hv; subst hnm
            simp only [DemandTransparentRead.readAt, hViewEq, hv] at hr ⊢
            obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hr
            have hNeg' := negSink_of_viewStep wfg hff hnoFrc hNeg (.abs hv)
            have hi' : i ∉ n :: env := fun hmem => (List.mem_cons.mp hmem).elim (fun eq => hmi eq.symm) hiEnv
            have hj' : j ∉ n :: env := fun hmem => (List.mem_cons.mp hmem).elim (fun eq => hmj eq.symm) hjEnv
            rw [ih (n :: env) (.port n 2) body ⟨hmi, hmj⟩ hi' hj' hNeg' hBody]; rfl
          | application fn arg =>
            have hfnAway := view_app_port_away hM hL hv hmi hmj
            simp only [DemandTransparentRead.readAt, hViewEq, hv] at hr ⊢
            obtain ⟨f1, hf1, harg⟩ := Option.bind_eq_some_iff.mp hr
            obtain ⟨a1, ha1, rfl⟩ := Option.map_eq_some_iff.mp harg
            rw [ih env fn f1 hfnAway.1 hiEnv hjEnv (negSink_of_viewStep wfg hff hnoFrc hNeg (.appFn hv)) hf1,
                ih env arg a1 hfnAway.2 hiEnv hjEnv (negSink_of_viewStep wfg hff hnoFrc hNeg (.appArg hv)) ha1]; rfl
          | follow nxt =>
            have hNxtAway := view_follow_port_away hM hL hv hmi hmj
            simp only [DemandTransparentRead.readAt, hViewEq, hv] at hr ⊢
            exact ih env nxt t hNxtAway hiEnv hjEnv (negSink_of_viewStep wfg hff hnoFrc hNeg (.follow hv)) hr

/-! ### Section 3A: `BETA` (`lam × app`) Readback Reduction Theorem on Fan-Free Nets -/

private theorem beta_rhs_eq {bit : Bool} {rhs : Net Tag} (rule : nativeRhs bit .lam .app = some rhs) :
    rhs = ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by
  have hEq : nativeRhs bit .lam .app = some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by
    cases bit <;> rfl
  exact Option.some.inj (rule.symm.trans hEq)

private theorem beta_fused_body {g rhs : Net Tag} {i j : Nat} {bit : Bool}
    (wfg : g.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature g i j .lam .app) (rule : nativeRhs bit .lam .app = some rhs)
    {sOut bTarget : Endpoint}
    (hsAway : sOut.away i j) (hbAway : bTarget.away i j) (hne : sOut ≠ bTarget)
    (h1 : g.HasWire sOut (.port j 2)) (h2 : g.HasWire (.port i 2) bTarget) :
    (contract nativeSignature g i j .lam .app rhs).HasWire sOut bTarget := by
  have hRhs := beta_rhs_eq rule
  have hTyped := nativeRhs_valid .lam .app bit rhs rule
  apply (hasWire_iff wfg live hTyped sOut bTarget).mpr
  refine ⟨hne, ?_⟩
  have hO1 : oldEnd i j (nativeSignature.aux .lam).length sOut = some (.outer sOut) := by
    cases sOut with | pin _ => rfl | port n s => simp [oldEnd, hsAway.1, hsAway.2]
  have hO2 : oldEnd i j (nativeSignature.aux .lam).length (.port j 2) = some (.socket 3) := by
    simp [oldEnd, nativeSignature, Tag.aux, live.1.symm]
  have hO3 : oldEnd i j (nativeSignature.aux .lam).length (.port i 2) = some (.socket 1) := by
    simp [oldEnd]
  have hO4 : oldEnd i j (nativeSignature.aux .lam).length bTarget = some (.outer bTarget) := by
    cases bTarget with | pin _ => rfl | port n s => simp [oldEnd, hbAway.1, hbAway.2]
  have e1 : Walk (staged nativeSignature g i j .lam rhs) (.outer sOut) (.socket 3) :=
    h1.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO1, hO2]⟩)))
      (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO2, hO1]⟩))).symm)
  have e2 : Walk (staged nativeSignature g i j .lam rhs) (.socket 3) (.socket 1) :=
    (Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(.pin 1, .pin 3), by rw [hRhs]; simp, rfl⟩))).symm
  have e3 : Walk (staged nativeSignature g i j .lam rhs) (.socket 1) (.outer bTarget) :=
    h2.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO3, hO4]⟩)))
      (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO4, hO3]⟩))).symm)
  exact e1.trans (e2.trans e3)

private theorem beta_fused_id {g rhs : Net Tag} {i j : Nat} {bit : Bool}
    (wfg : g.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature g i j .lam .app) (rule : nativeRhs bit .lam .app = some rhs)
    {sOut aTarget : Endpoint}
    (hsAway : sOut.away i j) (haAway : aTarget.away i j) (hne : sOut ≠ aTarget)
    (h1 : g.HasWire sOut (.port j 2)) (h2 : g.HasWire (.port i 2) (.port i 1))
    (h3 : g.HasWire (.port j 1) aTarget) :
    (contract nativeSignature g i j .lam .app rhs).HasWire sOut aTarget := by
  have hRhs := beta_rhs_eq rule
  have hTyped := nativeRhs_valid .lam .app bit rhs rule
  apply (hasWire_iff wfg live hTyped sOut aTarget).mpr
  refine ⟨hne, ?_⟩
  have hO1 : oldEnd i j (nativeSignature.aux .lam).length sOut = some (.outer sOut) := by
    cases sOut with | pin _ => rfl | port n s => simp [oldEnd, hsAway.1, hsAway.2]
  have hO2 : oldEnd i j (nativeSignature.aux .lam).length (.port j 2) = some (.socket 3) := by
    simp [oldEnd, nativeSignature, Tag.aux, live.1.symm]
  have hO3 : oldEnd i j (nativeSignature.aux .lam).length (.port i 2) = some (.socket 1) := by simp [oldEnd]
  have hO4 : oldEnd i j (nativeSignature.aux .lam).length (.port i 1) = some (.socket 0) := by simp [oldEnd]
  have hO5 : oldEnd i j (nativeSignature.aux .lam).length (.port j 1) = some (.socket 2) := by
    simp [oldEnd, nativeSignature, Tag.aux, live.1.symm]
  have hO6 : oldEnd i j (nativeSignature.aux .lam).length aTarget = some (.outer aTarget) := by
    cases aTarget with | pin _ => rfl | port n s => simp [oldEnd, haAway.1, haAway.2]
  have e1 : Walk (staged nativeSignature g i j .lam rhs) (.outer sOut) (.socket 3) :=
    h1.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO1, hO2]⟩)))
      (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO2, hO1]⟩))).symm)
  have e2 : Walk (staged nativeSignature g i j .lam rhs) (.socket 3) (.socket 1) :=
    (Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(.pin 1, .pin 3), by rw [hRhs]; simp, rfl⟩))).symm
  have e3 : Walk (staged nativeSignature g i j .lam rhs) (.socket 1) (.socket 0) :=
    h2.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO3, hO4]⟩)))
      (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO4, hO3]⟩))).symm)
  have e4 : Walk (staged nativeSignature g i j .lam rhs) (.socket 0) (.socket 2) :=
    Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(.pin 0, .pin 2), by rw [hRhs]; simp, rfl⟩))
  have e5 : Walk (staged nativeSignature g i j .lam rhs) (.socket 2) (.outer aTarget) :=
    h3.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO5, hO6]⟩)))
      (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO6, hO5]⟩))).symm)
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

private theorem beta_fused_use {g rhs : Net Tag} {i j : Nat} {bit : Bool}
    (wfg : g.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature g i j .lam .app) (rule : nativeRhs bit .lam .app = some rhs)
    {sUse aTarget : Endpoint}
    (hsAway : sUse.away i j) (haAway : aTarget.away i j) (hne : sUse ≠ aTarget)
    (h1 : g.HasWire sUse (.port i 1)) (h2 : g.HasWire (.port j 1) aTarget) :
    (contract nativeSignature g i j .lam .app rhs).HasWire sUse aTarget := by
  have hRhs := beta_rhs_eq rule
  have hTyped := nativeRhs_valid .lam .app bit rhs rule
  apply (hasWire_iff wfg live hTyped sUse aTarget).mpr
  refine ⟨hne, ?_⟩
  have hO1 : oldEnd i j (nativeSignature.aux .lam).length sUse = some (.outer sUse) := by
    cases sUse with | pin _ => rfl | port n s => simp [oldEnd, hsAway.1, hsAway.2]
  have hO2 : oldEnd i j (nativeSignature.aux .lam).length (.port i 1) = some (.socket 0) := by simp [oldEnd]
  have hO3 : oldEnd i j (nativeSignature.aux .lam).length (.port j 1) = some (.socket 2) := by
    simp [oldEnd, nativeSignature, Tag.aux, live.1.symm]
  have hO4 : oldEnd i j (nativeSignature.aux .lam).length aTarget = some (.outer aTarget) := by
    cases aTarget with | pin _ => rfl | port n s => simp [oldEnd, haAway.1, haAway.2]
  have e1 : Walk (staged nativeSignature g i j .lam rhs) (.outer sUse) (.socket 0) :=
    h1.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO1, hO2]⟩)))
      (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO2, hO1]⟩))).symm)
  have e2 : Walk (staged nativeSignature g i j .lam rhs) (.socket 0) (.socket 2) :=
    Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(.pin 0, .pin 2), by rw [hRhs]; simp, rfl⟩))
  have e3 : Walk (staged nativeSignature g i j .lam rhs) (.socket 2) (.outer aTarget) :=
    h2.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO3, hO4]⟩)))
      (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hO4, hO3]⟩))).symm)
  exact e1.trans (e2.trans e3)

private theorem finIdxOf_append_left {α : Type} [BEq α] [LawfulBEq α] (pref suf : List α)
    (x : α) (j : Fin pref.length) (hj : pref.finIdxOf? x = some j) :
    (pref ++ suf).finIdxOf? x = some ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by simp)⟩ := by
  induction pref with
  | nil => exact Fin.elim0 j
  | cons a ps ih =>
    by_cases ha : (a == x) = true
    · simp only [List.finIdxOf?_cons, ha, ↓reduceIte, Option.some.injEq] at hj
      subst hj
      simp [List.cons_append, List.finIdxOf?_cons, ha]
    · simp only [List.finIdxOf?_cons, ha, Bool.false_eq_true, ↓reduceIte] at hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj
      simp [List.cons_append, List.finIdxOf?_cons, ha, ih j' hj']

private theorem finIdxOf_append_right {α : Type} [BEq α] [LawfulBEq α] (pref suf : List α)
    (x : α) (hNot : x ∉ pref) :
    ((pref ++ suf).finIdxOf? x).map Fin.val = (suf.finIdxOf? x).map (fun i => i.val + pref.length) := by
  induction pref with
  | nil => simp
  | cons a ps ih =>
    have hne : a ≠ x := fun h => hNot (h ▸ List.mem_cons_self ..)
    have hNot' : x ∉ ps := fun h => hNot (List.mem_cons_of_mem _ h)
    have h1 : (a == x) = false := beq_eq_false_iff_ne.mpr hne
    simp only [List.cons_append, List.finIdxOf?_cons, h1, Bool.false_eq_true, ↓reduceIte,
      Option.map_map, Function.comp_def, Fin.val_succ, List.length_cons]
    have hIh := ih hNot'
    cases hS : suf.finIdxOf? x with
    | none =>
      rw [hS] at hIh
      cases hP : (ps ++ suf).finIdxOf? x with
      | none => rfl
      | some _ => simp [hP] at hIh
    | some idx =>
      rw [hS] at hIh
      cases hP : (ps ++ suf).finIdxOf? x with
      | none => simp [hP] at hIh
      | some idx' =>
        rw [hP] at hIh
        simp only [Option.map_some, Option.some.injEq] at hIh ⊢
        omega


private theorem readAt_insert_env {g : Net Tag} {k : Nat} (pref mid suf : List Nat)
    {e : Endpoint} {t : Term}
    (hDisj : ∀ n ∈ mid, n ∉ suf)
    (hr : DemandTransparentRead.readAt g k (pref ++ suf) e = some t) :
    DemandTransparentRead.readAt g k (pref ++ mid ++ suf) e =
      some (t.rename (fun m => if m < pref.length then m else m + mid.length)) := by
  induction k generalizing pref e t with
  | zero => cases hr
  | succ k ih =>
    cases hv : DemandTransparentRead.view g e with
    | stuck => simp [DemandTransparentRead.readAt, hv] at hr
    | binder n =>
      simp only [DemandTransparentRead.readAt, hv] at hr ⊢
      obtain ⟨idx, hIdx, rfl⟩ := Option.map_eq_some_iff.mp hr
      by_cases hIn : n ∈ pref
      · have hFindP : ∃ j : Fin pref.length, pref.finIdxOf? n = some j := by
          cases hf : pref.finIdxOf? n with
          | some j => exact ⟨j, rfl⟩
          | none => exact False.elim ((List.finIdxOf?_eq_none_iff.mp hf) hIn)
        obtain ⟨j, hj⟩ := hFindP
        have hPre1 := finIdxOf_append_left pref suf n j hj
        have hPre2 : (pref ++ mid ++ suf).finIdxOf? n = some ⟨j.val, by simp; omega⟩ := by
          have hPre2' := finIdxOf_append_left pref (mid ++ suf) n j hj
          have hEqList : pref ++ mid ++ suf = pref ++ (mid ++ suf) := List.append_assoc ..
          have hMap := congrArg (Option.map Fin.val) hPre2'
          have hMap2 : ((pref ++ mid ++ suf).finIdxOf? n).map Fin.val = some j.val := by
            rw [hEqList]; exact hMap
          cases hF : (pref ++ mid ++ suf).finIdxOf? n with
          | none => rw [hF] at hMap2; cases hMap2
          | some k0 =>
            rw [hF] at hMap2
            have hkVal : k0.val = j.val := Option.some.inj hMap2
            exact congrArg some (Fin.ext hkVal)
        have hVal : idx.val = j.val := congrArg Fin.val (Option.some.inj (hIdx.symm.trans hPre1))
        rw [hPre2]
        simp [Term.rename, hVal, j.isLt]
      · have hNotMid : n ∉ mid := by
          intro hm
          have hMem : n ∈ pref ++ suf := (List.finIdxOf?_eq_some_iff.mp hIdx).1 ▸ List.getElem_mem ..
          rcases List.mem_append.mp hMem with hp | hs
          · exact hIn hp
          · exact hDisj n hm hs
        have hNotBoth : n ∉ pref ++ mid := fun hm => (List.mem_append.mp hm).elim hIn hNotMid
        have h1 := finIdxOf_append_right pref suf n hIn
        have h2 := finIdxOf_append_right (pref ++ mid) suf n hNotBoth
        rw [hIdx] at h1
        cases hSuf : suf.finIdxOf? n with
        | none => simp [hSuf] at h1
        | some sIdx =>
          rw [hSuf] at h1 h2
          simp only [Option.map_some, Option.some.injEq] at h1
          cases hFin : (pref ++ mid ++ suf).finIdxOf? n with
          | none => simp [hFin] at h2
          | some fIdx =>
            rw [hFin] at h2
            simp only [Option.map_some, Option.some.injEq, List.length_append] at h2
            have hGe : ¬ (idx.val < pref.length) := by omega
            simp only [Option.map_some, Term.rename, hGe, ↓reduceIte, Option.some.injEq, Term.var.injEq]
            omega
    | abstraction n =>
      simp only [DemandTransparentRead.readAt, hv] at hr ⊢
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
      have hb' := ih (n :: pref) hb
      simp only [List.cons_append] at hb'
      rw [hb']
      simp only [Option.map_some, Term.rename, Option.some.injEq, Term.lam.injEq]
      congr 1; funext m
      cases m with
      | zero => simp [Term.liftRename]
      | succ m =>
        simp only [Term.liftRename]
        by_cases hlt : m < pref.length <;> simp [hlt, Nat.succ_lt_succ_iff]
        omega
    | application fn arg =>
      simp only [DemandTransparentRead.readAt, hv] at hr ⊢
      obtain ⟨f1, hf1, harg⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨a1, ha1, rfl⟩ := Option.map_eq_some_iff.mp harg
      rw [ih pref hf1, ih pref ha1]; rfl
    | follow nxt =>
      simp only [DemandTransparentRead.readAt, hv] at hr ⊢
      exact ih pref hr


private theorem envAncestors_step {g : Net Tag} {env : List Nat} {e₁ e₂ : Endpoint}
    (hAnc : EnvAncestors g env e₁) (hs : ViewStep g e₁ e₂) : EnvAncestors g env e₂ := by
  intro m hm
  obtain ⟨s, d, hd, hv, steps⟩ := hAnc m hm
  exact ⟨s, d + 1, by omega, hv, steps.trans (.cons hs (.nil _))⟩

private theorem envAncestors_abs {g : Net Tag} {env : List Nat} {e : Endpoint} {n : Nat}
    (hAnc : EnvAncestors g env e) (hv : DemandTransparentRead.view g e = .abstraction n) :
    EnvAncestors g (n :: env) (.port n 2) := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl | htl
  · exact ⟨e, 1, Nat.le_refl 1, hv, .cons (.abs hv) (.nil _)⟩
  · exact envAncestors_step hAnc (.abs hv) m htl

private theorem view_abs_implies_wire {g : Net Tag} {e : Endpoint} {n : Nat}
    (hv : DemandTransparentRead.view g e = .abstraction n) : g.HasWire e (.port n 0) := by
  cases hM : Readback.mate g e with
  | none => rw [demandView_none_mate hM] at hv; cases hv
  | some ep =>
    cases ep with
    | pin _ => rw [demandView_pin_mate hM] at hv; cases hv
    | port m sl =>
      cases hL : Readback.label g m with
      | none => rw [demandView_none_label hM hL] at hv; cases hv
      | some a =>
        rw [demandView_cases hM hL] at hv
        cases a <;> (match sl with
          | 0 | 1 | 2 | _ + 3 =>
            dsimp [demandViewClassify] at hv; cases hv
            try exact PassiveReadNormal.mate_wire hM)

private theorem abs_not_in_env {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {k : Nat} {env : List Nat} {e : Endpoint} {n : Nat} {t : Term}
    (hAnc : EnvAncestors g env e)
    (hv : DemandTransparentRead.view g e = .abstraction n)
    (hr : DemandTransparentRead.readAt g k env e = some t) : n ∉ env := by
  intro hm
  obtain ⟨s, d, hd, hvs, steps⟩ := hAnc n hm
  have hMe : g.HasWire e (.port n 0) := view_abs_implies_wire hv
  have hMs : g.HasWire s (.port n 0) := view_abs_implies_wire hvs
  have hEq : s = e := unique_mate (ends_unique wf) hMs.symm hMe.symm
  subst hEq
  exact no_view_cycle hr hd steps

/-- Reading an untouched subtree (no descendant hits `.port j 2` or `.port i 0` or `.port i 1`)
    produces the exact same term in the β-contractum `h`. -/
private theorem beta_read_untouched {g rhs : Net Tag} {i j : Nat} {bit : Bool}
    (wfg : g.WellFormed nativeSignature [.neg]) (hff : FanFree g) (hnoFrc : NoFrc g)
    (live : ActiveAt nativeSignature g i j .lam .app) (rule : nativeRhs bit .lam .app = some rhs) :
    let h := contract nativeSignature g i j .lam .app rhs
    ∀ k env eG eH target t,
      target.away i j → i ∉ env → j ∉ env → NegSink g eG →
      (∀ d e', ViewSteps g d eG e' → ¬ g.HasWire e' (.port j 2) ∧ ¬ g.HasWire e' (.port i 0)) →
      g.HasWire eG target → h.HasWire eH target →
      DemandTransparentRead.readAt g k env eG = some t →
      DemandTransparentRead.readAt h k env eH = some t := by
  have wfh : (contract nativeSignature g i j .lam .app rhs).WellFormed nativeSignature [.neg] :=
    contract_wellFormed wfg live (nativeRhs_valid .lam .app bit rhs rule)
  have regG := FanNativeWires.Regular.of_wellFormed wfg
  intro h k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hr; cases hr
  | succ k ih =>
    intro env eG eH target t hTargAway hiEnv hjEnv hNeg hNoHit hwG hwH hr
    cases target with
    | pin _ =>
      have hM := ReadbackSockets.mate_of_wire regG hwG
      rw [DemandTransparentRead.readAt, demandView_pin_mate hM] at hr; cases hr
    | port m s =>
      obtain ⟨tg, hm, _⟩ := regG.declared (FanNativeWires.end_of_wire hwG.symm)
      have hmH : (m, tg) ∈ h.nodes := contract_retains_node hm hTargAway.1 hTargAway.2
      have hViewEq : DemandTransparentRead.view h eH = DemandTransparentRead.view g eG :=
        same_demandView_of_wire_label wfg wfh hwG hm hwH hmH
      have hMG := ReadbackSockets.mate_of_wire regG hwG
      have hLG := ReadbackSockets.label_of_mem regG hm
      have hChildSafe : ∀ {eC : Endpoint} (hs : ViewStep g eG eC),
          eC.away i j → i ∉ env → j ∉ env →
          (∀ {env' : List Nat} {t' : Term},
            i ∉ env' → j ∉ env' →
            DemandTransparentRead.readAt g k env' eC = some t' →
            DemandTransparentRead.readAt h k env' eC = some t') := by
        intro eC hs hCAway _ _ env' t' hi' hj' hr'
        have hNegC := negSink_of_viewStep wfg hff hnoFrc hNeg hs
        have hNoHitC : ∀ d e', ViewSteps g d eC e' → ¬ g.HasWire e' (.port j 2) ∧ ¬ g.HasWire e' (.port i 0) :=
          fun d e' st => hNoHit (d + 1) e' (.cons hs st)
        cases hMC : Readback.mate g eC with
        | none =>
          cases k with
          | zero => cases hr'
          | succ _ => rw [DemandTransparentRead.readAt, demandView_none_mate hMC] at hr'; cases hr'
        | some epC =>
          have hwGC : g.HasWire eC epC := PassiveReadNormal.mate_wire hMC
          have hEpAway : epC.away i j := by
            cases epC with
            | pin _ => trivial
            | port m' s' =>
              obtain ⟨tg', hm', _⟩ := regG.declared (FanNativeWires.end_of_wire hwGC.symm)
              have hPos' := negSink_mate_pos wfg hNegC hwGC hm'
              constructor
              · intro hEq; subst m'
                have htg' := regG.tag_eq hm' live.2.1; subst htg'
                match s' with
                | 0 => exact (hNoHitC 0 eC (.nil _)).2 hwGC
                | 1 =>
                  cases k with
                  | zero => cases hr'
                  | succ _ =>
                    have hLC := ReadbackSockets.label_of_mem regG hm'
                    rw [DemandTransparentRead.readAt, demandView_cases hMC hLC] at hr'
                    dsimp [demandViewClassify] at hr'
                    obtain ⟨idx, hIdx, _⟩ := Option.map_eq_some_iff.mp hr'
                    exact hi' ((List.finIdxOf?_eq_some_iff.mp hIdx).1 ▸ List.getElem_mem ..)
                | 2 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos'
              · intro hEq; subst m'
                have htg' := regG.tag_eq hm' live.2.2.1; subst htg'
                match s' with
                | 0 | 1 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos'
                | 2 => exact (hNoHitC 0 eC (.nil _)).1 hwGC
          have hwHC : h.HasWire eC epC :=
            hwGC.elim (fun w => .inl (contract_retains_wire w hCAway hEpAway))
              (fun w => .inr (contract_retains_wire w hEpAway hCAway))
          exact ih env' eC eC epC t' hEpAway hi' hj' hNegC hNoHitC hwGC hwHC hr'
      cases hv : DemandTransparentRead.view g eG with
      | stuck => simp [DemandTransparentRead.readAt, hv] at hr
      | binder n => simpa [DemandTransparentRead.readAt, hViewEq, hv] using hr
      | abstraction n =>
        have hnm := view_abs_node_eq hMG hLG hv; subst hnm
        simp only [DemandTransparentRead.readAt, hViewEq, hv] at hr ⊢
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
        have hi' : i ∉ n :: env := fun hm => (List.mem_cons.mp hm).elim (fun eq => hTargAway.1 eq.symm) hiEnv
        have hj' : j ∉ n :: env := fun hm => (List.mem_cons.mp hm).elim (fun eq => hTargAway.2 eq.symm) hjEnv
        rw [hChildSafe (.abs hv) hTargAway hiEnv hjEnv hi' hj' hb]; rfl
      | application fn arg =>
        have hAway := view_app_port_away hMG hLG hv hTargAway.1 hTargAway.2
        simp only [DemandTransparentRead.readAt, hViewEq, hv] at hr ⊢
        obtain ⟨f1, hf1, harg⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨a1, ha1, rfl⟩ := Option.map_eq_some_iff.mp harg
        rw [hChildSafe (.appFn hv) hAway.1 hiEnv hjEnv hiEnv hjEnv hf1,
            hChildSafe (.appArg hv) hAway.2 hiEnv hjEnv hiEnv hjEnv ha1]; rfl
      | follow nxt =>
        have hAway := view_follow_port_away hMG hLG hv hTargAway.1 hTargAway.2
        simp only [DemandTransparentRead.readAt, hViewEq, hv] at hr ⊢
        exact hChildSafe (.follow hv) hAway hiEnv hjEnv hiEnv hjEnv hr

private theorem liftSubst_iter_var (d : Nat) (a : Term) (idx : Nat) :
    liftSubstN d (fun | 0 => a | m + 1 => .var m) idx =
      if idx < d then .var idx
      else if idx = d then a.rename (· + d)
      else .var (idx - 1) := by
  induction d generalizing idx with
  | zero =>
    cases idx with
    | zero =>
      simp only [liftSubstN, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
      have hId : ∀ u : Term, u.rename (fun x => x) = u := by
        intro u; induction u with
        | var _ => rfl
        | lam b ih =>
          simp only [Term.rename, Term.lam.injEq]
          have hL : Term.liftRename (fun x => x) = fun x => x := by funext x; cases x <;> rfl
          rw [hL]; exact ih
        | app f x ihf ihx => simp [Term.rename, ihf, ihx]
      exact (hId a).symm
    | succ m => simp [liftSubstN]
  | succ d ih =>
    cases idx with
    | zero => simp [liftSubstN, Term.liftSubst]
    | succ idx =>
      simp only [liftSubstN, Term.liftSubst, ih idx]
      by_cases hlt : idx < d
      · simp [hlt, Nat.succ_lt_succ_iff, Term.rename]
      · by_cases heq : idx = d
        · subst heq
          have hComp : ∀ (u : Term) (ρ₁ ρ₂ : Nat → Nat), (u.rename ρ₁).rename ρ₂ = u.rename (ρ₂ ∘ ρ₁) := by
            intro u
            induction u with
            | var _ => intros; rfl
            | lam b ihb =>
              intro ρ₁ ρ₂
              simp only [Term.rename, Term.lam.injEq, ihb]
              congr 1; funext x; cases x <;> rfl
            | app f x ihf ihx => intro ρ₁ ρ₂; simp [Term.rename, ihf, ihx]
          simp only [hlt, Nat.not_lt_of_ge (Nat.le_refl _), ↓reduceIte, hComp]
          rfl
        · have hge : ¬ (idx + 1 < d + 1) := by omega
          have hne1 : idx + 1 ≠ d + 1 := by omega
          simp only [hlt, heq, hge, hne1, ↓reduceIte, Term.rename, Term.var.injEq]
          omega

/-- Reading the body of `λ i` in the β-contractum `h` produces the exact substitution of `a` for `i`. -/
private theorem beta_read_body {g rhs : Net Tag} {i j : Nat} {bit : Bool}
    (wfg : g.WellFormed nativeSignature [.neg]) (hff : FanFree g) (hnoFrc : NoFrc g)
    (live : ActiveAt nativeSignature g i j .lam .app) (rule : nativeRhs bit .lam .app = some rhs)
    {aTarget : Endpoint} {kA : Nat} {suf : List Nat} {a : Term}
    (hArgAway : aTarget.away i j) (hArgWire : g.HasWire (.port j 1) aTarget)
    (hArgRead : ∀ pref eH, (∀ n ∈ pref, n ∉ suf) →
      (contract nativeSignature g i j .lam .app rhs).HasWire eH aTarget →
      DemandTransparentRead.readAt (contract nativeSignature g i j .lam .app rhs) kA (pref ++ suf) eH =
        some (a.rename (· + pref.length))) :
    let h := contract nativeSignature g i j .lam .app rhs
    ∀ kB pref eG eH b,
      i ∉ pref → i ∉ suf → j ∉ pref → j ∉ suf →
      (∀ n ∈ pref, n ∉ suf) →
      EnvAncestors g (pref ++ i :: suf) eG →
      NegSink g eG →
      (∀ d e', ViewSteps g d eG e' → ¬ g.HasWire e' (.port j 2) ∧ ¬ g.HasWire e' (.port i 0)) →
      ((g.HasWire eG (.port i 1) ∧ h.HasWire eH aTarget) ∨
        ∃ target, target.away i j ∧ g.HasWire eG target ∧ h.HasWire eH target) →
      DemandTransparentRead.readAt g kB (pref ++ i :: suf) eG = some b →
      DemandTransparentRead.ReadsAt h (pref ++ suf) eH
        (b.substitute (liftSubstN pref.length (fun | 0 => a | m + 1 => .var m))) := by
  have wfh : (contract nativeSignature g i j .lam .app rhs).WellFormed nativeSignature [.neg] :=
    contract_wellFormed wfg live (nativeRhs_valid .lam .app bit rhs rule)
  have regG := FanNativeWires.Regular.of_wellFormed wfg
  intro h kB
  induction kB with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hr; cases hr
  | succ kB ih =>
    intro pref eG eH b hiP hiS hjP hjS hPS hAnc hNeg hNoHit hLink hr
    rcases hLink with ⟨hwBind, hwHArg⟩ | ⟨target, hTargAway, hwG, hwH⟩
    · have hMG := ReadbackSockets.mate_of_wire regG hwBind
      have hLG := ReadbackSockets.label_of_mem regG live.2.1
      rw [DemandTransparentRead.readAt, demandView_cases hMG hLG] at hr
      dsimp [demandViewClassify] at hr
      obtain ⟨idx, hIdx, rfl⟩ := Option.map_eq_some_iff.mp hr
      have hIdxEq := finIdxOf_append_right pref (i :: suf) i hiP
      rw [hIdx] at hIdxEq
      simp only [List.finIdxOf?_cons, beq_self_eq_true, ↓reduceIte, Option.map_some,
        Nat.zero_add, Option.some.injEq] at hIdxEq
      simp only [Term.substitute, liftSubst_iter_var, hIdxEq, Nat.lt_irrefl, ↓reduceIte]
      exact ⟨kA, hArgRead pref eH hPS hwHArg⟩
    · cases target with
      | pin _ =>
        have hMG := ReadbackSockets.mate_of_wire regG hwG
        rw [DemandTransparentRead.readAt, demandView_pin_mate hMG] at hr; cases hr
      | port m s =>
        obtain ⟨tg, hm, _⟩ := regG.declared (FanNativeWires.end_of_wire hwG.symm)
        have hmH : (m, tg) ∈ h.nodes := contract_retains_node hm hTargAway.1 hTargAway.2
        have hViewEq : DemandTransparentRead.view h eH = DemandTransparentRead.view g eG :=
          same_demandView_of_wire_label wfg wfh hwG hm hwH hmH
        have hMG := ReadbackSockets.mate_of_wire regG hwG
        have hLG := ReadbackSockets.label_of_mem regG hm
        have hChildLink : ∀ {eC : Endpoint} (hs : ViewStep g eG eC),
            eC.away i j →
            (∀ {bC : Term}, DemandTransparentRead.readAt g kB (pref ++ i :: suf) eC = some bC →
              ((g.HasWire eC (.port i 1) ∧ h.HasWire eC aTarget) ∨
                ∃ targC, targC.away i j ∧ g.HasWire eC targC ∧ h.HasWire eC targC)) := by
          intro eC hs hCAway bC hrC
          have hNegC := negSink_of_viewStep wfg hff hnoFrc hNeg hs
          have hNoHitC : ∀ d e', ViewSteps g d eC e' → ¬ g.HasWire e' (.port j 2) ∧ ¬ g.HasWire e' (.port i 0) :=
            fun d e' st => hNoHit (d + 1) e' (.cons hs st)
          cases hMC : Readback.mate g eC with
          | none =>
            cases kB with
            | zero => cases hrC
            | succ _ => rw [DemandTransparentRead.readAt, demandView_none_mate hMC] at hrC; cases hrC
          | some epC =>
            have hwGC : g.HasWire eC epC := PassiveReadNormal.mate_wire hMC
            by_cases hIsBind : epC = .port i 1
            · subst hIsBind
              have hne : eC ≠ aTarget := by
                intro hEq; subst hEq
                have hPosA := wire_opposite_polarity wfg (portList_lookup_port wfg live.2.2.1 (by rfl : Tag.app.ports[1]? = some .neg)) hArgWire
                rw [hNegC] at hPosA; cases hPosA
              exact .inl ⟨hwGC, beta_fused_use wfg live rule hCAway hArgAway hne hwGC hArgWire⟩
            · have hEpAway : epC.away i j := by
                cases epC with
                | pin _ => trivial
                | port m' s' =>
                  obtain ⟨tg', hm', _⟩ := regG.declared (FanNativeWires.end_of_wire hwGC.symm)
                  have hPos' := negSink_mate_pos wfg hNegC hwGC hm'
                  constructor
                  · intro hEq; subst m'
                    have htg' := regG.tag_eq hm' live.2.1; subst htg'
                    match s' with
                    | 0 => exact (hNoHitC 0 eC (.nil _)).2 hwGC
                    | 1 => exact hIsBind rfl
                    | 2 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos'
                  · intro hEq; subst m'
                    have htg' := regG.tag_eq hm' live.2.2.1; subst htg'
                    match s' with
                    | 0 | 1 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos'
                    | 2 => exact (hNoHitC 0 eC (.nil _)).1 hwGC
              exact .inr ⟨epC, hEpAway, hwGC,
                hwGC.elim (fun w => .inl (contract_retains_wire w hCAway hEpAway))
                  (fun w => .inr (contract_retains_wire w hEpAway hCAway))⟩
        cases hv : DemandTransparentRead.view g eG with
        | stuck => simp [DemandTransparentRead.readAt, hv] at hr
        | binder n =>
          simp only [DemandTransparentRead.readAt, hv] at hr
          obtain ⟨idx, hIdx, rfl⟩ := Option.map_eq_some_iff.mp hr
          have hnm := view_binder_node_eq hMG hLG hv; subst hnm
          have hni : n ≠ i := hTargAway.1
          simp only [Term.substitute, liftSubst_iter_var]
          by_cases hInP : n ∈ pref
          · have hFindP : ∃ pIdx : Fin pref.length, pref.finIdxOf? n = some pIdx := by
              cases hf : pref.finIdxOf? n with
              | some pIdx => exact ⟨pIdx, rfl⟩
              | none => exact False.elim ((List.finIdxOf?_eq_none_iff.mp hf) hInP)
            obtain ⟨pIdx, hpIdx⟩ := hFindP
            have hIdx1 := finIdxOf_append_left pref (i :: suf) n pIdx hpIdx
            have hIdx2 := finIdxOf_append_left pref suf n pIdx hpIdx
            have hVal : idx.val = pIdx.val := congrArg Fin.val (Option.some.inj (hIdx.symm.trans hIdx1))
            refine ⟨1, ?_⟩
            simp [DemandTransparentRead.readAt, hViewEq, hv, hIdx2, hVal, pIdx.isLt]
          · have h1 := finIdxOf_append_right pref (i :: suf) n hInP
            have h2 := finIdxOf_append_right pref suf n hInP
            rw [hIdx] at h1
            have hneBool : (i == n) = false := beq_eq_false_iff_ne.mpr hni.symm
            simp only [List.finIdxOf?_cons, hneBool, Bool.false_eq_true, ↓reduceIte, Option.map_map,
              Function.comp_def, Fin.val_succ] at h1
            cases hSuf : suf.finIdxOf? n with
            | none => simp [hSuf] at h1
            | some sIdx =>
              rw [hSuf] at h1 h2
              simp only [Option.map_some, Option.some.injEq] at h1
              cases hFin : (pref ++ suf).finIdxOf? n with
              | none => simp [hFin] at h2
              | some fIdx =>
                rw [hFin] at h2
                simp only [Option.map_some, Option.some.injEq] at h2
                have hNotLt : ¬ (idx.val < pref.length) := by omega
                have hNe : idx.val ≠ pref.length := by omega
                refine ⟨1, ?_⟩
                simp only [DemandTransparentRead.readAt, hViewEq, hv, hFin, Option.map_some,
                  hNotLt, hNe, ↓reduceIte, Option.some.injEq, Term.var.injEq]
                omega
        | abstraction n =>
          have hnm := view_abs_node_eq hMG hLG hv; subst hnm
          simp only [DemandTransparentRead.readAt, hv] at hr
          obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hr
          have hnNotIn : n ∉ pref ++ i :: suf :=
            abs_not_in_env (k := kB + 1) (t := .lam body) wfg hAnc hv
              (by simp [DemandTransparentRead.readAt, hv, hBody])
          have hnNotS : n ∉ suf := fun hm => hnNotIn (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
          have hiP' : i ∉ n :: pref := fun hm => (List.mem_cons.mp hm).elim (fun eq => hTargAway.1 eq.symm) hiP
          have hjP' : j ∉ n :: pref := fun hm => (List.mem_cons.mp hm).elim (fun eq => hTargAway.2 eq.symm) hjP
          have hPS' : ∀ x ∈ n :: pref, x ∉ suf := fun x hx =>
            (List.mem_cons.mp hx).elim (fun eq => eq ▸ hnNotS) (hPS x)
          have hAnc' : EnvAncestors g ((n :: pref) ++ i :: suf) (.port n 2) :=
            envAncestors_abs hAnc hv
          have hNeg' := negSink_of_viewStep wfg hff hnoFrc hNeg (.abs hv)
          have hNoHit' : ∀ d e', ViewSteps g d (.port n 2) e' → ¬ g.HasWire e' (.port j 2) ∧ ¬ g.HasWire e' (.port i 0) :=
            fun d e' st => hNoHit (d + 1) e' (.cons (.abs hv) st)
          have hLink' : ((g.HasWire (.port n 2) (.port i 1) ∧ h.HasWire (.port n 2) aTarget) ∨
              ∃ targC, targC.away i j ∧ g.HasWire (.port n 2) targC ∧ h.HasWire (.port n 2) targC) := by
            cases hMC : Readback.mate g (.port n 2) with
            | none =>
              cases kB with
              | zero => cases hBody
              | succ _ => rw [DemandTransparentRead.readAt, demandView_none_mate hMC] at hBody; cases hBody
            | some epC =>
              have hwGC : g.HasWire (.port n 2) epC := PassiveReadNormal.mate_wire hMC
              by_cases hIsBind : epC = .port i 1
              · subst hIsBind
                have hne : Endpoint.port n 2 ≠ aTarget := by
                  intro hEq; subst hEq
                  have hPosA := wire_opposite_polarity wfg (portList_lookup_port wfg live.2.2.1 (by rfl : Tag.app.ports[1]? = some .neg)) hArgWire
                  rw [hNeg'] at hPosA; cases hPosA
                exact .inl ⟨hwGC, beta_fused_use wfg live rule hTargAway hArgAway hne hwGC hArgWire⟩
              · have hEpAway : epC.away i j := by
                  cases epC with
                  | pin _ => trivial
                  | port m' s' =>
                    obtain ⟨tg', hm', _⟩ := regG.declared (FanNativeWires.end_of_wire hwGC.symm)
                    have hPos' := negSink_mate_pos wfg hNeg' hwGC hm'
                    constructor
                    · intro hEq; subst m'
                      have htg' := regG.tag_eq hm' live.2.1; subst htg'
                      match s' with
                      | 0 => exact (hNoHit' 0 (.port n 2) (.nil _)).2 hwGC
                      | 1 => exact hIsBind rfl
                      | 2 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos'
                    · intro hEq; subst m'
                      have htg' := regG.tag_eq hm' live.2.2.1; subst htg'
                      match s' with
                      | 0 | 1 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos'
                      | 2 => exact (hNoHit' 0 (.port n 2) (.nil _)).1 hwGC
                exact .inr ⟨epC, hEpAway, hwGC,
                  hwGC.elim (fun w => .inl (contract_retains_wire w hTargAway hEpAway))
                    (fun w => .inr (contract_retains_wire w hEpAway hTargAway))⟩
          obtain ⟨kb, hkb⟩ := ih (n :: pref) (.port n 2) (.port n 2) body hiP' hiS hjP' hjS hPS' hAnc' hNeg' hNoHit' hLink' hBody
          refine ⟨kb + 1, ?_⟩
          simp only [DemandTransparentRead.readAt, hViewEq, hv, Term.substitute]
          simpa [List.cons_append] using congrArg (Option.map Term.lam) hkb
        | application fn arg =>
          have hAway := view_app_port_away hMG hLG hv hTargAway.1 hTargAway.2
          simp only [DemandTransparentRead.readAt, hv] at hr
          obtain ⟨f1, hf1, harg⟩ := Option.bind_eq_some_iff.mp hr
          obtain ⟨a1, ha1, rfl⟩ := Option.map_eq_some_iff.mp harg
          obtain ⟨kf, hkf⟩ := ih pref fn fn f1 hiP hiS hjP hjS hPS (envAncestors_step hAnc (.appFn hv))
            (negSink_of_viewStep wfg hff hnoFrc hNeg (.appFn hv))
            (fun d e' st => hNoHit (d + 1) e' (.cons (.appFn hv) st))
            (hChildLink (.appFn hv) hAway.1 hf1) hf1
          obtain ⟨ka, hka⟩ := ih pref arg arg a1 hiP hiS hjP hjS hPS (envAncestors_step hAnc (.appArg hv))
            (negSink_of_viewStep wfg hff hnoFrc hNeg (.appArg hv))
            (fun d e' st => hNoHit (d + 1) e' (.cons (.appArg hv) st))
            (hChildLink (.appArg hv) hAway.2 ha1) ha1
          refine ⟨max kf ka + 1, ?_⟩
          simp only [DemandTransparentRead.readAt, hViewEq, hv, Term.substitute]
          rw [DemandTransparentRead.readAt_mono hkf (Nat.le_max_left kf ka),
              DemandTransparentRead.readAt_mono hka (Nat.le_max_right kf ka)]
          rfl
        | follow nxt =>
          have hAway := view_follow_port_away hMG hLG hv hTargAway.1 hTargAway.2
          simp only [DemandTransparentRead.readAt, hv] at hr
          obtain ⟨kn, hkn⟩ := ih pref nxt nxt b hiP hiS hjP hjS hPS (envAncestors_step hAnc (.follow hv))
            (negSink_of_viewStep wfg hff hnoFrc hNeg (.follow hv))
            (fun d e' st => hNoHit (d + 1) e' (.cons (.follow hv) st))
            (hChildLink (.follow hv) hAway hr) hr
          exact ⟨kn + 1, by simp [DemandTransparentRead.readAt, hViewEq, hv, hkn]⟩

private theorem beta_reduces_readAt {g rhs : Net Tag} {i j : Nat} {bit : Bool}
    (wfg : g.WellFormed nativeSignature [.neg]) (hff : FanFree g) (hnoFrc : NoFrc g)
    (live : ActiveAt nativeSignature g i j .lam .app) (rule : nativeRhs bit .lam .app = some rhs) :
    let h := contract nativeSignature g i j .lam .app rhs
    ∀ k env e t, e.away i j → i ∉ env → j ∉ env → EnvAncestors g env e → NegSink g e →
      DemandTransparentRead.readAt g k env e = some t →
      ∃ t', t.Reduces t' ∧ DemandTransparentRead.ReadsAt h env e t' := by
  have wfh : (contract nativeSignature g i j .lam .app rhs).WellFormed nativeSignature [.neg] :=
    contract_wellFormed wfg live (nativeRhs_valid .lam .app bit rhs rule)
  have regG := FanNativeWires.Regular.of_wellFormed wfg
  intro h k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ hr; cases hr
  | succ k ih =>
    intro env e t hAway hiEnv hjEnv hAnc hNeg hr
    cases hM : Readback.mate g e with
    | none => rw [DemandTransparentRead.readAt, demandView_none_mate hM] at hr; cases hr
    | some ep =>
      cases ep with
      | pin _ => rw [DemandTransparentRead.readAt, demandView_pin_mate hM] at hr; cases hr
      | port m s =>
        have hw : g.HasWire e (.port m s) := PassiveReadNormal.mate_wire hM
        cases hL : Readback.label g m with
        | none => rw [DemandTransparentRead.readAt, demandView_none_label hM hL] at hr; cases hr
        | some tg =>
          have hm : (m, tg) ∈ g.nodes := PassiveReadNormal.label_live hL
          have hPos := negSink_mate_pos wfg hNeg hw hm
          have hmi : m ≠ i := by
            intro hEq; subst m
            have htg := regG.tag_eq hm live.2.1; subst htg
            match s with
            | 0 =>
              have hEq := unique_mate (ends_unique wfg) hw.symm live.2.2.2.2.2
              subst hEq; exact hAway.2 rfl
            | 1 =>
              rw [DemandTransparentRead.readAt, demandView_cases hM hL] at hr
              dsimp [demandViewClassify] at hr
              obtain ⟨idx, hIdx, _⟩ := Option.map_eq_some_iff.mp hr
              exact hiEnv ((List.finIdxOf?_eq_some_iff.mp hIdx).1 ▸ List.getElem_mem ..)
            | 2 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos
          by_cases hmj : m = j
          · subst m
            have htg := regG.tag_eq hm live.2.2.1; subst htg
            have hs2 : s = 2 := by
              match s with
              | 0 | 1 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPos
              | 2 => rfl
            subst hs2
            have hvApp : DemandTransparentRead.view g e = .application (.port j 0) (.port j 1) :=
              demandView_cases hM hL
            simp only [DemandTransparentRead.readAt, hvApp] at hr
            obtain ⟨f1, hf1, harg⟩ := Option.bind_eq_some_iff.mp hr
            obtain ⟨a1, ha1, rfl⟩ := Option.map_eq_some_iff.mp harg
            have hM0 := ReadbackSockets.mate_of_wire regG live.2.2.2.2.2.symm
            have hL0 := ReadbackSockets.label_of_mem regG live.2.1
            have hvLam : DemandTransparentRead.view g (.port j 0) = .abstraction i :=
              demandView_cases hM0 hL0
            cases k with
            | zero => cases hf1
            | succ k' =>
              simp only [DemandTransparentRead.readAt, hvLam] at hf1
              obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hf1
              have hFullRead : DemandTransparentRead.readAt g (k' + 2) env e = some (.app (.lam b1) a1) := by
                rw [DemandTransparentRead.readAt, hvApp]
                dsimp only
                rw [ha1]
                simp only [DemandTransparentRead.readAt, hvLam, hb1, Option.map_some, Option.bind_some]
              have hNoHitFrom : ∀ {e0 : Endpoint} {d0 : Nat}, 1 ≤ d0 → e0 ≠ .port j 0 → ViewSteps g d0 e e0 →
                  ∀ d e', ViewSteps g d e0 e' → ¬ g.HasWire e' (.port j 2) ∧ ¬ g.HasWire e' (.port i 0) := by
                intro e0 d0 hd0 he0Ne hE0 d e' hSt
                constructor
                · intro hwJ2
                  have hEq : e' = e := unique_mate (ends_unique wfg) hwJ2.symm hw.symm
                  subst hEq
                  exact no_view_cycle hFullRead (by omega) (hE0.trans hSt)
                · intro hwI0
                  have hEq : e' = .port j 0 := unique_mate (ends_unique wfg) hwI0.symm live.2.2.2.2.2
                  subst hEq
                  have hStepToJ0 : ∀ {x : Endpoint}, ViewStep g x (.port j 0) → x = e := by
                    intro x hxs
                    cases hMx : Readback.mate g x with
                    | none => have hS := demandView_none_mate hMx; cases hxs <;> simp [hS] at *
                    | some epx =>
                      cases epx with
                      | pin _ => have hS := demandView_pin_mate hMx; cases hxs <;> simp [hS] at *
                      | port mx sx =>
                        cases hLx : Readback.label g mx with
                        | none => have hS := demandView_none_label hMx hLx; cases hxs <;> simp [hS] at *
                        | some tgx =>
                          have hwx := PassiveReadNormal.mate_wire hMx
                          have hmx := PassiveReadNormal.label_live hLx
                          have hNotDupNeg : tgx ≠ .dupNeg := (hff mx tgx hmx).2
                          have hNotFrc : tgx ≠ .frc := fun eq => hnoFrc mx (eq ▸ hmx)
                          have hVx := demandView_cases hMx hLx
                          cases hxs with
                          | appFn hvx =>
                            rw [hVx] at hvx
                            cases tgx with
                            | app =>
                              match sx with
                              | 0 | 1 | _ + 3 => cases hvx
                              | 2 => cases hvx; exact unique_mate (ends_unique wfg) hwx.symm hw.symm
                            | lapp =>
                              match sx with
                              | 0 | 1 | 2 | _ + 3 => cases hvx
                            | lam | frc | nfrcNeg | nfrcPos | eraNeg | eraPos | dupNeg | dupPos =>
                              match sx with | 0 | 1 | 2 | _ + 3 => cases hvx
                          | appArg hvx =>
                            rw [hVx] at hvx
                            cases tgx <;> (match sx with | 0 | 1 | 2 | _ + 3 => cases hvx)
                          | follow hvx =>
                            rw [hVx] at hvx
                            cases tgx with
                            | dupNeg => exact False.elim (hNotDupNeg rfl)
                            | frc => exact False.elim (hNotFrc rfl)
                            | nfrcNeg =>
                              match sx with
                              | 0 | 2 | _ + 3 => cases hvx
                              | 1 => cases hvx; have := regG.tag_eq hmx live.2.2.1; cases this
                            | nfrcPos =>
                              match sx with
                              | 0 | 2 | _ + 3 => cases hvx
                              | 1 => cases hvx; have := regG.tag_eq hmx live.2.2.1; cases this
                            | lam | app | lapp | eraNeg | eraPos | dupPos =>
                              match sx with | 0 | 1 | 2 | _ + 3 => cases hvx
                  cases hSt with
                  | nil => exact he0Ne rfl
                  | cons s1 st' =>
                    have hLast : ∀ {a0 : Endpoint} {m : Nat}, ViewSteps g (m + 1) a0 (.port j 0) →
                        ∃ m', ViewSteps g m' a0 e := by
                      intro a0 m hPath
                      induction m generalizing a0 with
                      | zero =>
                        cases hPath with
                        | cons st0 rest =>
                          cases rest
                          exact ⟨0, hStepToJ0 st0 ▸ .nil _⟩
                      | succ m ihm =>
                        cases hPath with
                        | cons st0 rest =>
                          obtain ⟨m', hm'⟩ := ihm rest
                          exact ⟨m' + 1, .cons st0 hm'⟩
                    obtain ⟨m', hm'⟩ := hLast (.cons s1 st')
                    exact no_view_cycle hFullRead (by omega) (hE0.trans hm')
              have hNoHitArg := hNoHitFrom (e0 := .port j 1) (d0 := 1) (Nat.le_refl 1) (by intro h; cases h)
                (.cons (.appArg hvApp) (.nil _))
              have hNoHitBody := hNoHitFrom (e0 := .port i 2) (d0 := 2) (by decide)
                (fun eq => live.1 (Endpoint.port.inj eq).1)
                (.cons (.appFn hvApp) (.cons (.abs hvLam) (.nil _)))
              have hNegArg : NegSink g (.port j 1) := negSink_of_viewStep wfg hff hnoFrc hNeg (.appArg hvApp)
              have hNegJ0 : NegSink g (.port j 0) := negSink_of_viewStep wfg hff hnoFrc hNeg (.appFn hvApp)
              have hNegBody : NegSink g (.port i 2) := negSink_of_viewStep wfg hff hnoFrc hNegJ0 (.abs hvLam)
              cases hMArg : Readback.mate g (.port j 1) with
              | none => rw [DemandTransparentRead.readAt, demandView_none_mate hMArg] at ha1; cases ha1
              | some aTarget =>
                have hwArg : g.HasWire (.port j 1) aTarget := PassiveReadNormal.mate_wire hMArg
                have hArgAway : aTarget.away i j := by
                  cases aTarget with
                  | pin _ => trivial
                  | port ma sa =>
                    obtain ⟨tga, hma, _⟩ := regG.declared (FanNativeWires.end_of_wire hwArg.symm)
                    have hPosA := negSink_mate_pos wfg hNegArg hwArg hma
                    constructor
                    · intro hEq; subst ma
                      have htga := regG.tag_eq hma live.2.1; subst htga
                      match sa with
                      | 0 => exact (hNoHitArg 0 (.port j 1) (.nil _)).2 hwArg
                      | 1 =>
                        have hLA := ReadbackSockets.label_of_mem regG hma
                        rw [DemandTransparentRead.readAt, demandView_cases hMArg hLA] at ha1
                        dsimp [demandViewClassify] at ha1
                        obtain ⟨idx, hIdx, _⟩ := Option.map_eq_some_iff.mp ha1
                        exact hiEnv ((List.finIdxOf?_eq_some_iff.mp hIdx).1 ▸ List.getElem_mem ..)
                      | 2 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPosA
                    · intro hEq; subst ma
                      have htga := regG.tag_eq hma live.2.2.1; subst htga
                      match sa with
                      | 0 | 1 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPosA
                      | 2 => exact (hNoHitArg 0 (.port j 1) (.nil _)).1 hwArg
                have hArgReadH : ∀ pref eH, (∀ n ∈ pref, n ∉ env) → h.HasWire eH aTarget →
                    DemandTransparentRead.readAt h (k' + 1) (pref ++ env) eH =
                      some (a1.rename (· + pref.length)) := by
                  intro pref eH hPS hwH
                  have hArgBase : DemandTransparentRead.readAt h (k' + 1) env eH = some a1 :=
                    beta_read_untouched wfg hff hnoFrc live rule (k' + 1) env (.port j 1) eH aTarget a1
                      hArgAway hiEnv hjEnv hNegArg hNoHitArg hwArg hwH ha1
                  have hSh := readAt_insert_env [] pref env hPS hArgBase
                  simpa using hSh
                have hLinkBody : (g.HasWire (.port i 2) (.port i 1) ∧ h.HasWire e aTarget) ∨
                    ∃ bTarget, bTarget.away i j ∧ g.HasWire (.port i 2) bTarget ∧ h.HasWire e bTarget := by
                  cases hMBody : Readback.mate g (.port i 2) with
                  | none =>
                    cases k' with
                    | zero => cases hb1
                    | succ _ => rw [DemandTransparentRead.readAt, demandView_none_mate hMBody] at hb1; cases hb1
                  | some bTarget =>
                    have hwBody : g.HasWire (.port i 2) bTarget := PassiveReadNormal.mate_wire hMBody
                    by_cases hIsId : bTarget = .port i 1
                    · subst hIsId
                      have hne : e ≠ aTarget := by
                        intro hEq; subst hEq
                        have hPosA := wire_opposite_polarity wfg hNegArg hwArg
                        rw [hNeg] at hPosA; cases hPosA
                      exact .inl ⟨hwBody, beta_fused_id wfg live rule hAway hArgAway hne hw hwBody hwArg⟩
                    · have hBodyAway : bTarget.away i j := by
                        cases bTarget with
                        | pin _ => trivial
                        | port mb sb =>
                          obtain ⟨tgb, hmb, _⟩ := regG.declared (FanNativeWires.end_of_wire hwBody.symm)
                          have hPosB := negSink_mate_pos wfg hNegBody hwBody hmb
                          constructor
                          · intro hEq; subst mb
                            have htgb := regG.tag_eq hmb live.2.1; subst htgb
                            match sb with
                            | 0 => exact (hNoHitBody 0 (.port i 2) (.nil _)).2 hwBody
                            | 1 => exact hIsId rfl
                            | 2 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPosB
                          · intro hEq; subst mb
                            have htgb := regG.tag_eq hmb live.2.2.1; subst htgb
                            match sb with
                            | 0 | 1 | _ + 3 => simp [Tag.ports, Tag.principal, Tag.aux] at hPosB
                            | 2 => exact (hNoHitBody 0 (.port i 2) (.nil _)).1 hwBody
                      have hne : e ≠ bTarget := by
                        intro hEq; subst hEq
                        have hPosB := wire_opposite_polarity wfg hNegBody hwBody
                        rw [hNeg] at hPosB; cases hPosB
                      exact .inr ⟨bTarget, hBodyAway, hwBody, beta_fused_body wfg live rule hAway hBodyAway hne hw hwBody⟩
                have hAncBody : EnvAncestors g ([] ++ i :: env) (.port i 2) :=
                  envAncestors_abs (envAncestors_step hAnc (.appFn hvApp)) hvLam
                have hRes := beta_read_body wfg hff hnoFrc live rule hArgAway hwArg hArgReadH
                  k' [] (.port i 2) e b1 (by simp) hiEnv (by simp) hjEnv (by simp)
                  hAncBody hNegBody hNoHitBody hLinkBody hb1
                exact ⟨b1.instantiate a1, .step (.contract b1 a1) (.refl _), by simpa [Term.instantiate] using hRes⟩
          · have hAwayM : (Endpoint.port m s).away i j := ⟨hmi, hmj⟩
            have hwH : h.HasWire e (.port m s) :=
              hw.elim (fun w => .inl (contract_retains_wire w hAway hAwayM))
                (fun w => .inr (contract_retains_wire w hAwayM hAway))
            have hmH : (m, tg) ∈ h.nodes := contract_retains_node hm hmi hmj
            have hViewEq : DemandTransparentRead.view h e = DemandTransparentRead.view g e :=
              same_demandView_of_wire_label wfg wfh hw hm hwH hmH
            cases hv : DemandTransparentRead.view g e with
            | stuck => simp [DemandTransparentRead.readAt, hv] at hr
            | binder n =>
              exact ⟨t, .refl _, 1, by simpa [DemandTransparentRead.readAt, hViewEq, hv] using hr⟩
            | abstraction n =>
              have hnm := view_abs_node_eq hM hL hv; subst hnm
              simp only [DemandTransparentRead.readAt, hv] at hr
              obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
              have hi' : i ∉ n :: env := fun hm => (List.mem_cons.mp hm).elim (fun eq => hmi eq.symm) hiEnv
              have hj' : j ∉ n :: env := fun hm => (List.mem_cons.mp hm).elim (fun eq => hmj eq.symm) hjEnv
              obtain ⟨b', hRed, kb, hkb⟩ := ih (n :: env) (.port n 2) b ⟨hmi, hmj⟩ hi' hj'
                (envAncestors_abs hAnc hv) (negSink_of_viewStep wfg hff hnoFrc hNeg (.abs hv)) hb
              exact ⟨.lam b', reduces_lam hRed, kb + 1, by simp [DemandTransparentRead.readAt, hViewEq, hv, hkb]⟩
            | application fn arg =>
              have hAwayC := view_app_port_away hM hL hv hmi hmj
              simp only [DemandTransparentRead.readAt, hv] at hr
              obtain ⟨f1, hf1, harg⟩ := Option.bind_eq_some_iff.mp hr
              obtain ⟨a1, ha1, rfl⟩ := Option.map_eq_some_iff.mp harg
              obtain ⟨f1', hRedF, kf, hkf⟩ := ih env fn f1 hAwayC.1 hiEnv hjEnv
                (envAncestors_step hAnc (.appFn hv)) (negSink_of_viewStep wfg hff hnoFrc hNeg (.appFn hv)) hf1
              obtain ⟨a1', hRedA, ka, hka⟩ := ih env arg a1 hAwayC.2 hiEnv hjEnv
                (envAncestors_step hAnc (.appArg hv)) (negSink_of_viewStep wfg hff hnoFrc hNeg (.appArg hv)) ha1
              refine ⟨.app f1' a1', reduces_trans (reduces_app_fn hRedF) (reduces_app_arg hRedA), max kf ka + 1, ?_⟩
              simp only [DemandTransparentRead.readAt, hViewEq, hv]
              rw [DemandTransparentRead.readAt_mono hkf (Nat.le_max_left kf ka),
                  DemandTransparentRead.readAt_mono hka (Nat.le_max_right kf ka)]
              rfl
            | follow nxt =>
              have hAwayC := view_follow_port_away hM hL hv hmi hmj
              simp only [DemandTransparentRead.readAt, hv] at hr
              obtain ⟨t', hRed, kn, hkn⟩ := ih env nxt t hAwayC hiEnv hjEnv
                (envAncestors_step hAnc (.follow hv)) (negSink_of_viewStep wfg hff hnoFrc hNeg (.follow hv)) hr
              exact ⟨t', hRed, kn + 1, by simp [DemandTransparentRead.readAt, hViewEq, hv, hkn]⟩

/-- Every single native step on a well-formed, fan-free, `FRC`-free net either preserves
    `DemandTransparentRead.ReadsRoot` identically or reduces it by `Term.Reduces`. -/
theorem fanFree_step_reduces_readsRoot {o : Oracle} {r u : RefState} {f : Frame} {s : Term}
    (wfr : r.net.WellFormed nativeSignature [.neg]) (hff : FanFree r.net) (hnoFrc : NoFrc r.net)
    (step : RefFire o r f u) (hRead : DemandTransparentRead.ReadsRoot r.net s) :
    ∃ s', s.Reduces s' ∧ DemandTransparentRead.ReadsRoot u.net s' := by
  cases step with
  | @fire i j a b rhs live rule =>
    have haNotDupPos : a ≠ .dupPos := (hff i a live.2.1).1
    have hbNotDupNeg : b ≠ .dupNeg := (hff j b live.2.2.1).2
    have haNotFrc : a ≠ .frc := fun eq => hnoFrc i (eq ▸ live.2.1)
    have hbNotFrc : b ≠ .frc := fun eq => hnoFrc j (eq ▸ live.2.2.1)
    have hPosA : a.principal = .pos := live.2.2.2.1
    have hNegB : b.principal = .neg := live.2.2.2.2.1
    by_cases hShape : AffineAdminPatch.shapePreserving a b = true
    · have hEq := DemandSkeletonTransport.read_iff (v := s) (.cons (RefFire.fire live rule) .nil) wfr
        (fun fr hmem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem; exact hShape)
      exact ⟨s, .refl s, hEq.mp hRead⟩
    · have hCases : (a = .lam ∧ b = .app) ∨
          ((a = .lam ∧ b = .eraNeg) ∨ (a = .lapp ∧ b = .eraNeg) ∨
           (a = .eraPos ∧ b = .app) ∨ (a = .eraPos ∧ b = .eraNeg)) := by
        cases a <;> cases b <;>
          simp_all [Tag.principal, AffineAdminPatch.shapePreserving, AffineAdminPatch.administrative]
      rcases hCases with ⟨rfl, rfl⟩ | hErase
      · obtain ⟨k, hk⟩ := hRead
        exact beta_reduces_readAt wfr hff hnoFrc live rule k [] (.pin 0) s
          trivial (by simp) (by simp) (fun _ hm => by cases hm) (negSink_pin0 wfr) hk
      · obtain ⟨k, hk⟩ := hRead
        exact ⟨s, .refl s, k, erasure_preserves_readAt wfr hff hnoFrc live rule hErase k [] (.pin 0) s
          trivial (by simp) (by simp) (negSink_pin0 wfr) hk⟩

/-- Along ANY trace from a closed affine compilation under ANY placement `A` and ANY oracle `o`,
    the root demand-transparent readback reduces via `Term.Reduces`. -/
theorem affine_trace_reduces_readsRoot {A : Placement} {o : Oracle} {t : Term}
    (ct : t.Closed) (aff : t.Affine) {fs : List Frame} {r : RefState}
    (tr : Trace (RefFire o) fs (refInit A t) r) :
    ∃ s, t.Reduces s ∧ DemandTransparentRead.ReadsRoot r.net s := by
  have hStart : DemandTransparentRead.ReadsRoot (compileRoot A t) t :=
    (DemandTransparentRead.compile_iff A ct t).mpr rfl
  have go : ∀ {x y : RefState} {gs : List Frame} {s₀ : Term},
      x.net.WellFormed nativeSignature [.neg] → FanFree x.net → NoFrc x.net →
      Trace (RefFire o) gs x y →
      DemandTransparentRead.ReadsRoot x.net s₀ →
      ∃ s₁, s₀.Reduces s₁ ∧ DemandTransparentRead.ReadsRoot y.net s₁ := by
    intro x y gs s₀ wfx hffx hnoFrcx path hR
    induction path generalizing s₀ with
    | nil => exact ⟨s₀, .refl s₀, hR⟩
    | @cons p fr q rest z edge _ ih =>
      obtain ⟨s₁, hRed1, hR1⟩ := fanFree_step_reduces_readsRoot wfx hffx hnoFrcx edge hR
      have hffq : FanFree q.net := (FanFree.fire hffx edge).1
      have hnoFrcq : NoFrc q.net := fun n hm => by
        cases edge with
        | @fire i j a b rhs live rule =>
          have hNoFrcStep : ∀ (a' b' : Tag) (bit' : Bool), a' ≠ .frc → b' ≠ .frc →
              (nativeRhs bit' a' b').all (fun p => p.nodes.all fun x => x.2 != .frc) = true := by
            intro a' b' bit' ha hb; cases a' <;> cases b' <;> cases bit' <;>
              first | rfl | exact (ha rfl).elim | exact (hb rfl).elim
          have hChk := hNoFrcStep a b (o p i j) (fun eq => hnoFrcx i (eq ▸ live.2.1))
            (fun eq => hnoFrcx j (eq ▸ live.2.2.1))
          rw [rule, Option.all_some] at hChk
          rcases List.mem_append.mp hm with hold | hnew
          · exact hnoFrcx n (List.mem_filter.mp hold).1
          · obtain ⟨⟨slot, tg⟩, hmem, hEq⟩ := List.mem_map.mp hnew
            cases hEq
            have hBad := List.all_eq_true.mp hChk (slot, .frc) hmem
            contradiction
      obtain ⟨s₂, hRed2, hR2⟩ := ih (edge.wellFormed wfx) hffq hnoFrcq hR1
      exact ⟨s₂, reduces_trans hRed1 hRed2, hR2⟩
  exact go (compileRoot_wellFormed A t ct) (aff.fanFree A)
    (show NoFrc (refInit A t).net from DemandTransparentTerminal.compile_no_frc A t) tr hStart

/-- **Universal Affine All-Placement Soundness & Completeness**:
    for EVERY closed affine λ-term `t`, EVERY placement `A : Placement` (including `allAPP`,
    `allLAPP`, and every mixed placement), EVERY oracle `o`, and EVERY maximal run:
    1. `refInit A t` halts within `6 * (compileRoot A t).nodes.length` steps;
    2. The terminal state is `FanFree` and reads the unique normal form `v` of `t` under
       `ReadsRoot`, `FrontCopyTerminal.fanObservation`, `AmbientCopySpec.reference`, and
       `LampingNeededCertificate.CoversNeeded`! -/
theorem affine_all_placements_sound_and_complete {t : Term} (ct : t.Closed) (aff : t.Affine)
    (A : Placement) :
    ∃ v, t.NormalFormOf v ∧
      ∀ o out, MaximalRun (RefStep o) (refInit A t) out →
        ∃ n r, out = some (n, r) ∧
          n ≤ 6 * (compileRoot A t).nodes.length ∧
          FanFree r.net ∧
          ReadsRoot r.net v ∧
          fanObservation.denotes r v ∧
          AmbientCopySpec.reference.denotes r v ∧
          LampingNeededCertificate.CoversNeeded ct r.net (keyAt r) := by
  obtain ⟨v, hnf, _⟩ := aff.exists_normalForm
  refine ⟨v, hnf, ?_⟩
  intro o out run
  obtain ⟨r0, hDone⟩ := AffineSchedules.halts ct aff A
  obtain ⟨n, hBound, _, hAllRuns⟩ := AffineSchedules.every_schedule ct aff hDone
  obtain ⟨r, rfl, _, _⟩ := hAllRuns o out run
  cases run with
  | finite steps term =>
    obtain ⟨fs, tr, _⟩ := steps.labels
    have stop : NoActivePair nativeSignature r.net := (ref_terminal_iff o r).mp term
    have hff : FanFree r.net := (FanFree.trace (aff.fanFree A) tr).1
    obtain ⟨w, hRed, hDT⟩ := affine_trace_reduces_readsRoot ct aff tr
    have hOrd : ReadsRoot r.net w := (DemandTransparentTerminal.terminal_iff ct steps term).mp hDT
    have hNorm : w.normal = true := DemandPhase.terminal_normal ct steps term hOrd
    have hEqWV : w = v := (show t.NormalFormOf w from ⟨hRed, hNorm⟩).unique hnf
    subst hEqWV
    have hFanObs : fanObservation.denotes r w :=
      (FanFreeReadback.retained_iff r (dupPosFree_of_fanFree hff) w).mpr hOrd
    have hAmb : AmbientCopySpec.reference.denotes r w :=
      (AmbientCopySpec.of_ordinary hOrd).mpr rfl
    have hCov : LampingNeededCertificate.CoversNeeded ct r.net (keyAt r) :=
      coversNeeded_of_dupPosFree_readsRoot ct hnf tr stop (dupPosFree_of_fanFree hff) hOrd
    exact ⟨n, r, rfl, hBound, hff, hOrd, hFanObs, hAmb, hCov⟩

/-- **Universal Affine Placement-Check Theorem**: closes `AffinePlacements.check t = true`
    unconditionally for EVERY closed affine λ-term `t`! -/
theorem affinePlacements_check_always_true {t : Term} (ct : t.Closed) (aff : t.Affine) :
    AffinePlacements.check t = true := by
  rw [AffinePlacements.check_iff ct aff]
  intro A o out run
  obtain ⟨v, hnf, hAll⟩ := affine_all_placements_sound_and_complete ct aff A
  obtain ⟨n, r, hEq, _, _, _, hObs, _, _⟩ := hAll o out run
  exact ⟨n, r, v, hEq, hObs, hnf⟩

/-- **Universal All-Placement Agreement on Closed Affine Terms**:
    for EVERY closed affine λ-term `t` and ANY two placements `A B : Placement`:
    1. BOTH `refInit A t` and `refInit B t` halt unconditionally on every schedule and every oracle;
    2. BOTH produce the **exact same normal form `v`** under `ReadsRoot`, `fanObservation`,
       `AmbientCopySpec.reference`, `CoversNeeded`, AND physical `FrontCopyMachine.implementation`! -/
theorem all_placements_agree_on_affine {t : Term} (ct : t.Closed) (aff : t.Affine)
    (A B : Placement) :
    ∃ v, t.NormalFormOf v ∧
      (∀ o out, MaximalRun (RefStep o) (refInit A t) out →
        ∃ n r, out = some (n, r) ∧ FanFree r.net ∧ ReadsRoot r.net v ∧ fanObservation.denotes r v) ∧
      (∀ o out, MaximalRun (RefStep o) (refInit B t) out →
        ∃ n r, out = some (n, r) ∧ FanFree r.net ∧ ReadsRoot r.net v ∧ fanObservation.denotes r v) ∧
      (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
        (start FrontCopyMachine.implementation A t ct) out →
        ∃ n h, out = some (n, h) ∧ RetainedRoot.physical h.val v) ∧
      (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
        (start FrontCopyMachine.implementation B t ct) out →
        ∃ n h, out = some (n, h) ∧ RetainedRoot.physical h.val v) := by
  obtain ⟨v, hnf, hA⟩ := affine_all_placements_sound_and_complete ct aff A
  obtain ⟨vB, hnfB, hB⟩ := affine_all_placements_sound_and_complete ct aff B
  have hEq : vB = v := hnfB.unique hnf
  subst vB
  have hCheck := affinePlacements_check_always_true ct aff
  have hPhys := (AffinePlacements.physical_iff ct aff).mp hCheck
  refine ⟨v, hnf, ?_, ?_, ?_, ?_⟩
  · intro o out run
    obtain ⟨n, r, hEq, _, hff, hOrd, hObs, _, _⟩ := hA o out run
    exact ⟨n, r, hEq, hff, hOrd, hObs⟩
  · intro o out run
    obtain ⟨n, r, hEq, _, hff, hOrd, hObs, _, _⟩ := hB o out run
    exact ⟨n, r, hEq, hff, hOrd, hObs⟩
  · intro out run
    obtain ⟨n, h, w, hEq, hRoot, hnfW⟩ := hPhys A out run
    exact ⟨n, h, hEq, hnfW.unique hnf ▸ hRoot⟩
  · intro out run
    obtain ⟨n, h, w, hEq, hRoot, hnfW⟩ := hPhys B out run
    exact ⟨n, h, hEq, hnfW.unique hnf ▸ hRoot⟩

/-- **Exact `allAPP ↔ allLAPP` Agreement on ALL Closed Affine / Linear Terms**:
    on EVERY closed affine term `t`, eager `refInit allAPP t` and lazy `refInit allLAPP t` have
    identical unconditional halting behavior and produce identical normal forms across every native
    oracle/schedule and every physical `FrontCopyMachine.implementation` schedule. -/
theorem allAPP_allLAPP_agree_on_affine {t : Term} (ct : t.Closed) (aff : t.Affine) :
    ∃ v, t.NormalFormOf v ∧
      (∀ o out, MaximalRun (RefStep o) (refInit allAPP t) out →
        ∃ n r, out = some (n, r) ∧ FanFree r.net ∧ ReadsRoot r.net v ∧ fanObservation.denotes r v) ∧
      (∀ o out, MaximalRun (RefStep o) (refInit allLAPP t) out →
        ∃ n r, out = some (n, r) ∧ FanFree r.net ∧ ReadsRoot r.net v ∧ fanObservation.denotes r v) ∧
      (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
        (start FrontCopyMachine.implementation allAPP t ct) out →
        ∃ n h, out = some (n, h) ∧ RetainedRoot.physical h.val v) ∧
      (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
        (start FrontCopyMachine.implementation allLAPP t ct) out →
        ∃ n h, out = some (n, h) ∧ RetainedRoot.physical h.val v) :=
  all_placements_agree_on_affine ct aff allAPP allLAPP

/-! ## Section 4: Duplicating Normalizing Terms — Exact Agreement & Strict Sharing Cost Advantage -/

/-! ### Section 4A: Concrete Church Exponentiation Benchmarks (`C_2 C_2`, `C_2 C_3`, `C_3 C_2`) -/


private theorem readAt_none_of_hitsStuckPath {g : Net Tag} :
    ∀ {k m : Nat} {path : List Bool} {env : List Nat} {e : Endpoint},
      hitsStuckPath g path k e = true → Readback.readAt g m env e = none := by
  intro k
  induction k with
  | zero => intro _ _ _ _ h; cases h
  | succ k ih =>
    intro m path env e h
    cases m with
    | zero => rfl
    | succ m =>
      cases hv : Readback.view g e with
      | stuck => simp only [Readback.readAt, hv]
      | binder _ => simp only [hitsStuckPath, hv] at h; cases h
      | abstraction n =>
        simp only [hitsStuckPath, hv] at h
        simp only [Readback.readAt, hv, ih h]; rfl
      | application fn arg =>
        simp only [hitsStuckPath, hv] at h
        simp only [Readback.readAt, hv]
        cases path with
        | nil => rw [ih h]; rfl
        | cons b rest =>
          cases b with
          | false => rw [ih h]; rfl
          | true =>
            cases Readback.readAt g m env fn with
            | none => rfl
            | some _ => rw [ih h]; rfl
      | follow src =>
        simp only [hitsStuckPath, hv] at h
        simp only [Readback.readAt, hv]
        exact ih h

/-- Fast script-backed placement certification helper bundling `ActionStats`, keyed readback,
    `DupPosFree` vs shared `DUP+` count, and ordinary `ReadsRoot` availability. -/
private theorem certify_script_full {t v : Term} {A : Placement} (ct : t.Closed)
    (nf : t.NormalFormOf v) (script : List (Nat × Nat)) (readFuel : Nat)
    (expected : ActionStats) (expectDupPos : Bool) (stuckPath? : Option (List Bool) := none)
    (hCheck : checkScriptFull A t v script readFuel expected expectDupPos stuckPath? = true) :
    (∃ fs z,
      Trace (RefFire compareRequests) fs (refInit A t) z ∧
      NoActivePair nativeSignature z.net ∧
      actionStats (fs.map Frame.action) = expected ∧
      fanObservation.denotes z v ∧
      LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) ∧
      (if expectDupPos then ¬ DupPosFree z.net ∧ (stuckPath?.isSome → ∀ w, ¬ ReadsRoot z.net w)
       else DupPosFree z.net ∧ ReadsRoot z.net v)) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit A t) out →
      ∃ z', out = some (expected.steps, z') ∧
        actionStats (z'.past.map Frame.action) = expected ∧
        fanObservation.denotes z' v ∧
        LampingNeededCertificate.CoversNeeded ct z'.net (keyAt z')) := by
  unfold checkScriptFull at hCheck
  cases hRun : replayScript A t script with
  | none => simp [hRun] at hCheck
  | some p =>
    rcases p with ⟨gZ, envZ, stZ⟩
    rw [hRun] at hCheck
    simp only [Bool.and_eq_true, beqActionStatsFast_iff, beq_iff_eq] at hCheck
    obtain ⟨⟨hStats, hDupB⟩, hOrdB⟩ := hCheck
    obtain ⟨fsZ, z, trZ, hNodesZ, hWiresZ, stopZ, hFsZ, _⟩ := replayScript_sound ct hRun
    have wfZ : z.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct trZ.steps
    have hStatsZ : actionStats (fsZ.map Frame.action) = expected := hFsZ.trans hStats
    have hCore : fanObservation.denotes z v ∧ LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) ∧
        (if expectDupPos then ¬ DupPosFree z.net ∧ (stuckPath?.isSome → ∀ w, ¬ ReadsRoot z.net w)
         else DupPosFree z.net ∧ ReadsRoot z.net v) := by
      cases expectDupPos with
      | true =>
        simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hOrdB ⊢
        obtain ⟨hFastRead, hStuck⟩ := hOrdB
        have hCertCheck : (match replayScript A t script with
            | none => false
            | some (g, env, st) =>
              decide (st = expected) &&
              (fLineageRead g env readFuel [] [] (.pin 0) == some v)) = true := by
          simp [hRun, hStats, hFastRead]
        obtain ⟨_, _, tr, stop, _, _, hObs, hCov⟩ :=
          certify_script (A := A) ct nf script readFuel expected hCertCheck
        obtain ⟨_, _, _, _, _, _, _, hObsEq, hCovEq⟩ :=
          compareRequests_global_schedule_independence ct tr trZ stop stopZ
        obtain ⟨⟨id, tg⟩, hMem, hEqTg⟩ := List.any_eq_true.mp hDupB
        have hTg : tg = .dupPos := isDupPosTag_iff.mp hEqTg
        subst hTg
        refine ⟨(hObsEq v).mp hObs, hCovEq.mp hCov, fun hdp => hdp id (hNodesZ.mem_iff.mp hMem), fun hSome w hw => ?_⟩
        cases stuckPath? with
        | none => cases hSome
        | some sp =>
          obtain ⟨m, hm⟩ := hw
          have hNone := readAt_none_of_fHitsStuckPath wfZ hNodesZ hWiresZ hStuck (m := m) (env := [])
          rw [hNone] at hm; cases hm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hOrdB ⊢
        have hDP : DupPosFree z.net := fun id hMem => by
          have hMemG := hNodesZ.mem_iff.mpr hMem
          have hAny : (gZ.nodes.any fun x => isDupPosTag x.2) = true :=
            List.any_eq_true.mpr ⟨(id, .dupPos), hMemG, rfl⟩
          rw [hDupB] at hAny; cases hAny
        have hRd : ReadsRoot z.net v := ⟨readFuel, fReadAt_sound wfZ hNodesZ hWiresZ readFuel [] (.pin 0) hOrdB⟩
        exact ⟨(FanFreeReadback.retained_iff z hDP v).mpr hRd,
               coversNeeded_of_dupPosFree_readsRoot ct nf trZ stopZ hDP hRd, hDP, hRd⟩
    obtain ⟨hObsZ, hCovZ, hShareProp⟩ := hCore
    refine ⟨⟨fsZ, z, trZ, stopZ, hStatsZ, hObsZ, hCovZ, hShareProp⟩, ?_⟩
    intro out run
    cases run with
    | finite steps' term' =>
      obtain ⟨gs, tr', hLen'⟩ := steps'.labels
      have stop' : NoActivePair nativeSignature _ := (ref_terminal_iff _ _).mp term'
      obtain ⟨_, _, _, hSt', _, _, _, hObs', hCov'⟩ :=
        compareRequests_global_schedule_independence ct trZ tr' stopZ stop'
      have hStG : actionStats (gs.map Frame.action) = expected := hSt'.symm.trans hStatsZ
      have hLenG : gs.length = expected.steps := by
        simpa [actionStats] using congrArg ActionStats.steps hStG
      refine ⟨_, by rw [← hLen', hLenG], (history_actionStats tr').trans hStG,
        (hObs' v).mp hObsZ, hCov'.mp hCovZ⟩
    | infinite inf =>
      obtain ⟨u, preSteps⟩ := inf.prefixOfLength (fsZ.length + 1)
      obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
      have hLe := (compareRequests_uniform_completion ct trZ stopZ trPre).1
      omega

/-- Any physical `FrontCopyMachine.implementation` trace from `start implementation A t ct`
    projects to a native `RefFire compareRequests` trace with matching commit actions,
    identical erased quotient graph, and preserved refinement relation. -/
private theorem ref_trace_of_physical_frontCopy {A : Placement} {t : Term} (ct : t.Closed)
    {cs : List Charge} {h : Live FrontCopyMachine.implementation}
    (phys : Trace (LiveFire FrontCopyMachine.implementation) cs
      (start FrontCopyMachine.implementation A t ct) h) :
    ∃ fs z,
      Trace (RefFire compareRequests) fs (refInit A t) z ∧
      fs.map (fun f => some f.action) = cs.map Charge.commit ∧
      FrontCopyFanRefinement.refinement.related z h ∧
      graphOf z.net = Graph.mapLabels GroupedRequestMachine.eraseTag h.val := by
  have go : ∀ {cs : List Charge} {g h : Live FrontCopyMachine.implementation} {r : RefState},
      Trace (LiveFire FrontCopyMachine.implementation) cs g h →
      FrontCopyFanRefinement.refinement.related r g →
      ∃ fs z, Trace (RefFire compareRequests) fs r z ∧
        fs.map (fun f => some f.action) = cs.map Charge.commit ∧
        FrontCopyFanRefinement.refinement.related z h := by
    intro cs g h r tr
    induction tr generalizing r with
    | nil => intro rel; exact ⟨[], r, .nil, rfl, rel⟩
    | cons step rest ih =>
      intro rel
      rcases FrontCopyFanRefinement.refinement.forward rel step with hSil | ⟨f, u, hPaid, _, hEdge, hRel'⟩
      · have hVis := FrontCopyMachine.commit_visible step
        rw [hSil.1] at hVis; cases hVis
      · obtain ⟨fs, z, tr', hMap, hRelZ⟩ := ih hRel'
        exact ⟨f :: fs, z, .cons hEdge tr', by simp [hPaid, hMap], hRelZ⟩
  obtain ⟨fs, z, tr, hMap, hRel⟩ := go phys (FrontCopyFanRefinement.refinement.initial A t ct)
  have hGraph : Graph.mapLabels GroupedRequestMachine.eraseTag h.val = graphOf z.net := by
    rw [← hRel.1.2]
    exact congrArg graphOf (GroupedRequestMachine.erase_decorate ..)
  exact ⟨fs, z, tr, hMap, hRel, hGraph.symm⟩

private theorem ref_terminal_of_physical_frontCopy {r : RefState}
    {h : Live FrontCopyMachine.implementation}
    (rel : FrontCopyFanRefinement.refinement.related r h)
    (term : Schedule.Terminal (RunStep FrontCopyMachine.implementation) h) :
    Schedule.Terminal (RefStep compareRequests) r := by
  rintro u ⟨f, edge⟩
  obtain ⟨cs, m, c, h', path, _, _, step, _, _, _⟩ :=
    FrontCopyFanRefinement.refinement.replay rel edge
  cases path with
  | nil => exact term h' ⟨c, step⟩
  | cons first _ => exact term _ ⟨_, first⟩

private theorem church23_of_frontCopyControls (e : FrontCopyControls.Marking) :
    let A := e.placement
    let t := Term.app (church 2) (church 3)
    (∀ out, MaximalRun (RefStep compareRequests) (refInit A t) out →
      ∃ z, out = some (e.steps, z) ∧
        (actionStats (z.past.map Frame.action)).steps = e.steps ∧
        (actionStats (z.past.map Frame.action)).comms = (if e = .frozen then 6 else 2) ∧
        fanObservation.denotes z (church 9) ∧
        (if e = .frozen then ReadsRoot z.net (church 9)
         else ¬ DupPosFree z.net ∧ ∀ w, ¬ ReadsRoot z.net w)) ∧
    (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
      (start FrontCopyMachine.implementation A TwoCommReadbackExample.source TwoCommReadbackExample.closed) out →
      ∃ u, out = some (e.steps, u) ∧ RetainedRoot.physical u.val (church 9)) := by
  intro A t
  have ct : t.Closed := TwoCommReadbackExample.closed
  obtain ⟨h, hVal, hPhys⟩ := GroupedChurchCounterexample.lift_trace
    (B := FrontCopyMachine.implementation) (FrontCopyControls.church_run e)
    (start FrontCopyMachine.implementation A TwoCommReadbackExample.source TwoCommReadbackExample.closed) rfl
  have hTermH : Schedule.Terminal (RunStep FrontCopyMachine.implementation) h := by
    rintro v ⟨c, step⟩
    exact FrontCopyControls.church_terminal e v.val ⟨c, hVal ▸ (step : Fire FrontCopyMachine.machine h.val c v.val)⟩
  obtain ⟨fs, z, tr, hMap, hRel, hGraph⟩ := ref_trace_of_physical_frontCopy ct hPhys
  have hTermZ : Schedule.Terminal (RefStep compareRequests) z :=
    ref_terminal_of_physical_frontCopy hRel hTermH
  have hStopZ : NoActivePair nativeSignature z.net := (ref_terminal_iff _ _).mp hTermZ
  have hLenFs : fs.length = e.steps := by
    have h1 := congrArg List.length hMap
    simp only [List.length_map] at h1
    exact h1.trans (FrontCopyControls.church_costs e).1
  have hCommsFs : (actionStats (fs.map Frame.action)).comms = (if e = .frozen then 6 else 2) := by
    have hCountMap : ∀ (xs : List Frame),
        (xs.map Frame.action).countP (fun a => a.pairing == some false) =
        ((xs.map (fun f => some f.action)).filter (fun o => o.bind Action.pairing == some false)).length := by
      intro xs
      rw [← List.countP_eq_length_filter]
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [List.countP_cons, Option.bind_some, ih]
    have hCountCharges :
        ((FrontCopyControls.churchCharges e).map Charge.commit).filter (fun o => o.bind Action.pairing == some false) =
        ((FrontCopyControls.churchCharges e).filter (fun c => c.commit.bind Action.pairing == some false)).map Charge.commit := by
      induction FrontCopyControls.churchCharges e with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.map_cons, List.filter_cons]
        split <;> simp [ih]
    change (fs.map Frame.action).countP (fun a => a.pairing == some false) = _
    rw [hCountMap fs, hMap, hCountCharges, List.length_map]
    exact (FrontCopyControls.church_costs e).2
  have hObsZ : fanObservation.denotes z (church 9) := by
    apply (FrontCopyFanRefinement.refinement.observe hRel hTermH (church 9)).mp
    rw [hVal]
    exact FrontCopyControls.church_retained e
  have hGraphEq : graphOf z.net = graphOf (GroupedRequestMachine.erase (FrontCopyControls.churchStop e)) := by
    rw [hGraph, hVal]; rfl
  have hReadZ : Readback.graphRoot? (graphOf z.net) = (if e = .frozen then some (church 9) else none) := by
    rw [hGraphEq]
    exact (FrontCopyControls.church_read e).2
  refine ⟨?_, ?_⟩
  · intro out run
    cases run with
    | finite steps' term' =>
      obtain ⟨gs, tr', hLen'⟩ := steps'.labels
      have stop' := (ref_terminal_iff _ _).mp term'
      obtain ⟨_, _, _, hStEq, _, hDPEq, hRdEq, hObsEq, _⟩ :=
        compareRequests_global_schedule_independence ct tr tr' hStopZ stop'
      have hStG : actionStats (gs.map Frame.action) = actionStats (fs.map Frame.action) := hStEq.symm
      have hLenG : gs.length = e.steps := by
        have hs := congrArg ActionStats.steps hStG
        simp only [actionStats, List.length_map] at hs
        exact hs.trans hLenFs
      refine ⟨_, by rw [← hLen', hLenG], ?_, ?_, (hObsEq (church 9)).mp hObsZ, ?_⟩
      · rw [history_actionStats tr', hStG]; simpa [actionStats] using hLenFs
      · rw [history_actionStats tr', hStG]; exact hCommsFs
      · split
        next hFroz =>
          rw [if_pos hFroz] at hReadZ
          exact (hRdEq (church 9)).mp ((Readback.graphRoot_spec (graphOf z.net) (church 9)).mpr hReadZ)
        next hNotFroz =>
          rw [if_neg hNotFroz] at hReadZ
          have hNoReadZ : ∀ w, ¬ ReadsRoot z.net w := fun w hw => by
            have hSome := (Readback.graphRoot_spec (graphOf z.net) w).mp hw
            rw [hReadZ] at hSome; cases hSome
          have hNotDPZ : ¬ DupPosFree z.net := fun hDP =>
            hNoReadZ (church 9) ((FanFreeReadback.retained_iff z hDP (church 9)).mp hObsZ)
          exact ⟨fun hDP => hNotDPZ (hDPEq.mpr hDP), fun w hw => hNoReadZ w ((hRdEq w).mpr hw)⟩
    | infinite inf =>
      obtain ⟨_, preSteps⟩ := inf.prefixOfLength (fs.length + 1)
      obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
      have hLe := (compareRequests_uniform_completion ct tr hStopZ trPre).1
      omega
  · intro out run
    obtain ⟨u, hOut, _, hReads⟩ := FrontCopyControls.church_maximal e run
    exact ⟨u, hOut, (hReads (church 9)).mpr TwoCommReadbackExample.normalizes⟩

/-- **Church `C_2 C_3 → C_9`: Exact 3-Way Placement Comparison (`allAPP` vs `mixedMod3` vs `allLAPP`)**.
    Zero-`decide` proof lifted directly from upstream `FrontCopyControls` + `FrontCopyFanRefinement`!
    - All 3 halt on EVERY `compareRequests` and physical `FrontCopyMachine.implementation` schedule
      and denote `C_9` under `FrontCopyTerminal.fanObservation` / `RetainedRoot.physical`;
    - Strict cost hierarchy: `allAPP` (`36` steps, `2` COMM, shared `¬ DupPosFree`) `<`
      `mixedMod3` (`50` steps, `2` COMM, shared `¬ DupPosFree`) `<`
      `allLAPP` (`89` steps, `6` COMM, ordinary `ReadsRoot C_9`)! -/
theorem church23_allAPP_vs_allLAPP :
    let t := Term.app (church 2) (church 3)
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP t) out →
      ∃ z, out = some (36, z) ∧ (actionStats (z.past.map Frame.action)).steps = 36 ∧
        (actionStats (z.past.map Frame.action)).comms = 2 ∧
        fanObservation.denotes z (church 9) ∧ ¬ DupPosFree z.net ∧ ∀ w, ¬ ReadsRoot z.net w) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit mixedMod3 t) out →
      ∃ z, out = some (50, z) ∧ (actionStats (z.past.map Frame.action)).steps = 50 ∧
        (actionStats (z.past.map Frame.action)).comms = 2 ∧
        fanObservation.denotes z (church 9) ∧ ¬ DupPosFree z.net ∧ ∀ w, ¬ ReadsRoot z.net w) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP t) out →
      ∃ z, out = some (89, z) ∧ (actionStats (z.past.map Frame.action)).steps = 89 ∧
        (actionStats (z.past.map Frame.action)).comms = 6 ∧
        fanObservation.denotes z (church 9) ∧ ReadsRoot z.net (church 9)) ∧
    (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
      (start FrontCopyMachine.implementation mixedMod3 TwoCommReadbackExample.source TwoCommReadbackExample.closed) out →
      ∃ u, out = some (50, u) ∧ RetainedRoot.physical u.val (church 9)) ∧
    (36 < 50 ∧ 50 < 89 ∧ 2 < 6) := by
  have hEager := church23_of_frontCopyControls .eager
  have hMixed := church23_of_frontCopyControls .mixed
  have hFroz := church23_of_frontCopyControls .frozen
  exact ⟨hEager.1, hMixed.1, hFroz.1, hMixed.2, by decide⟩

/-! ### Section 4B: Symbolic Contract-Wire Helpers & Parametric `∀ n` Exponential Sharing Separation (`sharedIdTower n`) -/

private theorem contract_hasNode_old {g rhs : Net Tag} {i j m : Nat} {a b tg : Tag}
    (hm : (m, tg) ∈ g.nodes) (hi : m ≠ i) (hj : m ≠ j) :
    (m, tg) ∈ (contract nativeSignature g i j a b rhs).nodes :=
  contract_retains_node hm hi hj

private theorem contract_hasNode_new {g rhs : Net Tag} {i j k : Nat} {a b tg : Tag}
    (hk : (k, tg) ∈ rhs.nodes) :
    (g.nextId + k, tg) ∈ (contract nativeSignature g i j a b rhs).nodes :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(k, tg), hk, rfl⟩)

private theorem contract_hasWire_old {g rhs : Net Tag} {i j : Nat} {a b : Tag} {x y : Endpoint}
    (hw : g.HasWire x y) (hx : x.away i j) (hy : y.away i j) :
    (contract nativeSignature g i j a b rhs).HasWire x y :=
  hw.elim (fun w => .inl (contract_retains_wire w hx hy)) (fun w => .inr (contract_retains_wire w hy hx))

private theorem contract_hasWire_boundary {g rhs : Net Tag} {i j : Nat} {a b : Tag}
    (wfg : g.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature g i j a b) (typed : ValidRHS nativeSignature a b rhs)
    {ext oldPort : Endpoint} {sock k s : Nat}
    (hExtAway : ext.away i j)
    (hOld : oldEnd i j (nativeSignature.aux a).length oldPort = some (.socket sock))
    (hwG : g.HasWire ext oldPort)
    (hwRhs : rhs.HasWire (.pin sock) (.port k s)) :
    (contract nativeSignature g i j a b rhs).HasWire ext (.port (g.nextId + k) s) := by
  have hExtOld : oldEnd i j (nativeSignature.aux a).length ext = some (.outer ext) := by
    cases ext with | pin _ => rfl | port n sl => simp [oldEnd, hExtAway.1, hExtAway.2]
  have hNe : ext ≠ .port (g.nextId + k) s := by
    cases ext with
    | pin _ => intro h; cases h
    | port n sl =>
      intro hEq
      have hN := (Endpoint.port.inj hEq).1
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfg).declared (FanNativeWires.end_of_wire hwG)
      exact g.fresh_disjoint hm k hN
  apply (hasWire_iff wfg live typed _ _).mpr
  refine ⟨hNe, ?_⟩
  have e1 : Walk (staged nativeSignature g i j a rhs) (.outer ext) (.socket sock) :=
    hwG.elim
      (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hExtOld, hOld]⟩)))
      (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hOld, hExtOld]⟩))).symm)
  have e2 : Walk (staged nativeSignature g i j a rhs) (.socket sock) (.outer (.port (g.nextId + k) s)) :=
    hwRhs.elim
      (fun m => Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨_, m, rfl⟩)))
      (fun m => (Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨_, m, rfl⟩))).symm)
  exact e1.trans e2

private theorem contract_hasWire_pass {g rhs : Net Tag} {i j : Nat} {a b : Tag}
    (wfg : g.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature g i j a b) (typed : ValidRHS nativeSignature a b rhs)
    {ext₁ ext₂ old₁ old₂ : Endpoint} {sock₁ sock₂ : Nat}
    (hAway₁ : ext₁.away i j) (hAway₂ : ext₂.away i j) (hNe : ext₁ ≠ ext₂)
    (hOld₁ : oldEnd i j (nativeSignature.aux a).length old₁ = some (.socket sock₁))
    (hOld₂ : oldEnd i j (nativeSignature.aux a).length old₂ = some (.socket sock₂))
    (hw₁ : g.HasWire ext₁ old₁) (hw₂ : g.HasWire ext₂ old₂)
    (hwRhs : rhs.HasWire (.pin sock₁) (.pin sock₂)) :
    (contract nativeSignature g i j a b rhs).HasWire ext₁ ext₂ := by
  have hE1 : oldEnd i j (nativeSignature.aux a).length ext₁ = some (.outer ext₁) := by
    cases ext₁ with | pin _ => rfl | port n sl => simp [oldEnd, hAway₁.1, hAway₁.2]
  have hE2 : oldEnd i j (nativeSignature.aux a).length ext₂ = some (.outer ext₂) := by
    cases ext₂ with | pin _ => rfl | port n sl => simp [oldEnd, hAway₂.1, hAway₂.2]
  apply (hasWire_iff wfg live typed _ _).mpr
  refine ⟨hNe, ?_⟩
  have e1 : Walk (staged nativeSignature g i j a rhs) (.outer ext₁) (.socket sock₁) :=
    hw₁.elim
      (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hE1, hOld₁]⟩)))
      (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hOld₁, hE1]⟩))).symm)
  have e2 : Walk (staged nativeSignature g i j a rhs) (.socket sock₁) (.socket sock₂) :=
    hwRhs.elim
      (fun m => Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨_, m, rfl⟩)))
      (fun m => (Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨_, m, rfl⟩))).symm)
  have e3 : Walk (staged nativeSignature g i j a rhs) (.socket sock₂) (.outer ext₂) :=
    hw₂.elim
      (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hE2, hOld₂]⟩))).symm)
      (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hOld₂, hE2]⟩)))
  exact e1.trans (e2.trans e3)

private theorem contract_hasWire_self_pass {g rhs : Net Tag} {i j : Nat} {a b : Tag}
    (wfg : g.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature g i j a b) (typed : ValidRHS nativeSignature a b rhs)
    {old₁ old₂ : Endpoint} {sock₁ sock₂ k₁ s₁ k₂ s₂ : Nat}
    (hNe : (k₁, s₁) ≠ (k₂, s₂))
    (hOld₁ : oldEnd i j (nativeSignature.aux a).length old₁ = some (.socket sock₁))
    (hOld₂ : oldEnd i j (nativeSignature.aux a).length old₂ = some (.socket sock₂))
    (hwG : g.HasWire old₁ old₂)
    (hwRhs₁ : rhs.HasWire (.pin sock₁) (.port k₁ s₁))
    (hwRhs₂ : rhs.HasWire (.pin sock₂) (.port k₂ s₂)) :
    (contract nativeSignature g i j a b rhs).HasWire (.port (g.nextId + k₁) s₁) (.port (g.nextId + k₂) s₂) := by
  have hNeEnd : Endpoint.port (g.nextId + k₁) s₁ ≠ Endpoint.port (g.nextId + k₂) s₂ := by
    intro hEq
    obtain ⟨hk, hs⟩ := Endpoint.port.inj hEq
    exact hNe (Prod.ext (Nat.add_left_cancel hk) hs)
  apply (hasWire_iff wfg live typed _ _).mpr
  refine ⟨hNeEnd, ?_⟩
  have e1 : Walk (staged nativeSignature g i j a rhs) (.outer (.port (g.nextId + k₁) s₁)) (.socket sock₁) :=
    hwRhs₁.elim
      (fun m => (Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨_, m, rfl⟩))).symm)
      (fun m => Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨_, m, rfl⟩)))
  have e2 : Walk (staged nativeSignature g i j a rhs) (.socket sock₁) (.socket sock₂) :=
    hwG.elim
      (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hOld₁, hOld₂]⟩)))
      (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [both, hOld₂, hOld₁]⟩))).symm)
  have e3 : Walk (staged nativeSignature g i j a rhs) (.socket sock₂) (.outer (.port (g.nextId + k₂) s₂)) :=
    hwRhs₂.elim
      (fun m => Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨_, m, rfl⟩)))
      (fun m => (Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨_, m, rfl⟩))).symm)
  exact e1.trans (e2.trans e3)

private theorem node_ne_of_tag_ne {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {i j : Nat} {a b : Tag} (hi : (i, a) ∈ g.nodes) (hj : (j, b) ∈ g.nodes) (hne : a ≠ b) : i ≠ j := by
  rintro rfl
  exact hne ((FanNativeWires.Regular.of_wellFormed wf).tag_eq hi hj)

private theorem _root_.S8S10.Endpoint.awayList.away_of_awayList {S : List Nat} {i j : Nat} {e : Endpoint}
    (h : e.awayList S) (hi : i ∈ S) (hj : j ∈ S) : e.away i j := by
  cases e with
  | pin _ => trivial
  | port n _ => exact ⟨fun eq => h (eq ▸ hi), fun eq => h (eq ▸ hj)⟩

private theorem range'_ge {s n x : Nat} (h : x ∈ List.range' s n) : s ≤ x := by
  obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h; omega

private theorem range'_split4 (s n : Nat) :
    List.range' s (4 * (n + 1) + 1) = s :: (s + 1) :: (s + 2) :: (s + 3) :: List.range' (s + 4) (4 * n + 1) := by
  have hEq : 4 * (n + 1) + 1 = (4 * n + 1) + 4 := by omega
  rw [hEq]
  simp only [List.range', Nat.add_assoc]

private theorem emit_idTerm (A : Placement) (path : List Branch) (sink : Endpoint) (s : Compiler.Builder) :
    (Compiler.emit A path sink s idTerm).1 =
      ((s.cell .lam).link sink (.port s.next 0)).link (.port s.next 1) (.port s.next 2) := rfl

private theorem contract_nextId_le {g rhs : Net Tag} {i j : Nat} {a b : Tag}
    (hMem : ∃ n x, (n, x) ∈ (contract nativeSignature g i j a b rhs).nodes ∧ g.nextId ≤ n) :
    g.nextId ≤ (contract nativeSignature g i j a b rhs).nextId := by
  obtain ⟨n, x, hm, hle⟩ := hMem
  exact Nat.le_of_lt (Nat.lt_of_le_of_lt hle (Net.lt_nextId_of_mem hm))


private theorem step_intro {o : Oracle} {r : RefState} {i j : Nat} {a b : Tag} {rhs : Net Tag}
    (live : ActiveAt nativeSignature r.net i j a b) (rule : nativeRhs (o r i j) a b = some rhs) :
    ∃ u, RefFire o r (frameOf o r i j a b) u ∧ u.net = contract nativeSignature r.net i j a b rhs :=
  ⟨_, RefFire.fire live rule, rfl⟩

private theorem trace_append {R : α → β → α → Prop} {xs ys : List β} {a b c : α}
    (h1 : Trace R xs a b) (h2 : Trace R ys b c) : Trace R (xs ++ ys) a c := by
  induction h1 with
  | nil => exact h2
  | cons e _ ih => exact .cons e (ih h2)

/-- `requestAt` advances via `FrontCopyFanHistory.advance` along any step from a closed compilation. -/
private theorem requestAt_step {A : Placement} {t : Term} {o : Oracle} {fs : List Frame}
    {r u : RefState} {f : Frame} (ct : t.Closed)
    (tr : Trace (RefFire o) fs (refInit A t) r) (edge : RefFire o r f u) (id : Nat) :
    requestAt u id = FrontCopyFanHistory.advance (requestAt r) f id := by
  have trU : Trace (RefFire o) (fs ++ [f]) (refInit A t) u := trace_append tr (.cons edge .nil)
  have hBaseR : (fun k => (SourcePlacementRecovery.fork? r k).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
    funext k; rw [SourcePlacementRecovery.fork_of_steps ct tr.steps]; rfl
  have hBaseU : (fun k => (SourcePlacementRecovery.fork? u k).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
    funext k; rw [SourcePlacementRecovery.fork_of_steps ct trU.steps]; rfl
  cases edge with
  | fire live rule =>
    change FrontCopyFanHistory.history _ (_ :: r.past) id = _
    rw [hBaseU]
    simp only [FrontCopyFanHistory.history, requestAt, hBaseR]

private theorem requestAt_old {A : Placement} {t : Term} {o : Oracle} {fs : List Frame}
    {r u : RefState} {f : Frame} (ct : t.Closed)
    (tr : Trace (RefFire o) fs (refInit A t) r) (edge : RefFire o r f u)
    {m : Nat} (hlt : m < r.net.nextId) (hi : m ≠ f.positiveId) (hj : m ≠ f.negativeId) :
    requestAt u m = requestAt r m := by
  rw [requestAt_step ct tr edge m]
  cases edge with
  | fire live rule =>
    simp only [FrontCopyFanHistory.advance, frameOf, if_pos hlt]
    rw [if_neg (by rintro (h | h); exact hi h; exact hj h)]

private theorem requestAt_of_refInit {A : Placement} {t : Term} (ct : t.Closed) (id : Nat) :
    requestAt (refInit A t) id = (SourceForkRequests.lookup A t id).map ResidualRequests.Descriptor.initial := by
  have hBase : (fun k => (SourcePlacementRecovery.fork? (refInit A t) k).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
    funext k; rw [SourcePlacementRecovery.fork_of_steps (o := compareRequests) ct .nil]; rfl
  unfold requestAt
  rw [hBase]
  rfl

private theorem compareRequests_eq_true_of_same {r : RefState} {i j : Nat}
    {d : ResidualRequests.Descriptor}
    (hi : requestAt r i = some d) (hj : requestAt r j = some d) :
    compareRequests r i j = true := by
  simp [compareRequests, keyAt, hi, hj]

private theorem compareRequests_eq_false_of_cut_ne {r : RefState} {i j : Nat}
    {d₁ d₂ : ResidualRequests.Descriptor}
    (hi : requestAt r i = some d₁) (hj : requestAt r j = some d₂)
    (hne : d₁.base.cut ≠ d₂.base.cut) :
    compareRequests r i j = false := by
  simp only [compareRequests, keyAt, hi, hj, Option.map_some, beq_eq_false_iff_ne]
  intro hEq
  exact hne (Prod.mk.inj hEq).2

private theorem compareRequests_eq_false_of_owner_ne {r : RefState} {i j : Nat}
    {d₁ d₂ : ResidualRequests.Descriptor}
    (hi : requestAt r i = some d₁) (hj : requestAt r j = some d₂)
    (hne : d₁.owner ≠ d₂.owner) :
    compareRequests r i j = false := by
  simp only [compareRequests, keyAt, hi, hj, Option.map_some, beq_eq_false_iff_ne]
  intro hEq
  exact hne (Prod.mk.inj hEq).1

private theorem actionStats_add_helper (a b : ActionStats) :
    ({ steps := a.steps + b.steps, betas := a.betas + b.betas, comms := a.comms + b.comms,
       anns := a.anns + b.anns, dupApps := a.dupApps + b.dupApps,
       lappDups := a.lappDups + b.lappDups, rotations := a.rotations + b.rotations } : ActionStats) =
    ⟨a.steps + b.steps, a.betas + b.betas, a.comms + b.comms, a.anns + b.anns,
     a.dupApps + b.dupApps, a.lappDups + b.lappDups, a.rotations + b.rotations⟩ := rfl

private theorem contract_node_iff {g rhs : Net Tag} {i j m : Nat} {a b tg : Tag} :
    (m, tg) ∈ (contract nativeSignature g i j a b rhs).nodes ↔
      ((m, tg) ∈ g.nodes ∧ m ≠ i ∧ m ≠ j) ∨ ∃ k, (k, tg) ∈ rhs.nodes ∧ m = g.nextId + k := by
  simp only [contract, List.mem_append, List.mem_filter, List.mem_map]
  constructor
  · rintro (⟨hm, hOut⟩ | ⟨⟨k, t'⟩, hk, hEq⟩)
    · have hOut' : (m != i && m != j) = true := hOut
      simp only [Bool.and_eq_true, bne_iff_ne] at hOut'
      exact .inl ⟨hm, hOut'.1, hOut'.2⟩
    · cases hEq; exact .inr ⟨k, hk, rfl⟩
  · rintro (⟨hm, h1, h2⟩ | ⟨k, hk, rfl⟩)
    · left; refine ⟨hm, ?_⟩; change (m != i && m != j) = true; simp [h1, h2]
    · exact .inr ⟨(k, tg), hk, rfl⟩

/-- A 2-step finish gadget: `(q, .nfrcNeg)` wired to `(.pin 0)` and a `BareId lamId` reduces in
    2 steps (`lam × nfrcNeg`, `nfrcPos × nfrcNeg`) to a sole `(lamId', .lam)` node reading `idTerm`! -/
private theorem bare_id_nfrc_finish {r : RefState} {q lamId : Nat}
    (wfr : r.net.WellFormed nativeSignature [.neg])
    (hq : (q, Tag.nfrcNeg) ∈ r.net.nodes)
    (hPin : r.net.HasWire (.pin 0) (.port q 1))
    (hId : BareId r.net lamId (.port q 0))
    (hOnly : ∀ m tg, (m, tg) ∈ r.net.nodes → m = q ∨ m = lamId) :
    ∃ fs z lamId',
      Trace (RefFire compareRequests) fs r z ∧
      actionStats (fs.map Frame.action) = ⟨2, 0, 0, 0, 0, 0, 0⟩ ∧
      NoActivePair nativeSignature z.net ∧
      FanFree z.net ∧
      ReadsRoot z.net idTerm ∧
      (∀ m tg, (m, tg) ∈ z.net.nodes ↔ m = lamId' ∧ tg = .lam) := by
  have hNeQL : lamId ≠ q := node_ne_of_tag_ne wfr hId.node hq (by decide)
  have hL1 : ActiveAt nativeSignature r.net lamId q .lam .nfrcNeg :=
    ⟨hNeQL, hId.node, hq, rfl, rfl, hId.root.symm⟩
  have hRhs1 : nativeRhs (compareRequests r lamId q) .lam .nfrcNeg =
      some ⟨[(0, .lam), (1, .nfrcPos), (2, .nfrcNeg)],
            [(.pin 2, .port 0 0), (.pin 0, .port 1 0), (.pin 1, .port 2 0),
             (.port 0 1, .port 1 1), (.port 0 2, .port 2 1)]⟩ := by
    cases compareRequests r lamId q <;> rfl
  let B := r.net.nextId
  let s1 := RefFire.fire (oracle := compareRequests) hL1 hRhs1
  let r1 := fireTarget s1
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := s1.wellFormed wfr
  have hTyp1 := nativeRhs_valid .lam .nfrcNeg _ _ hRhs1
  have hB0 : (B + 0, Tag.lam) ∈ r1.net.nodes := contract_hasNode_new (by simp)
  have hB1 : (B + 1, Tag.nfrcPos) ∈ r1.net.nodes := contract_hasNode_new (by simp)
  have hB2 : (B + 2, Tag.nfrcNeg) ∈ r1.net.nodes := contract_hasNode_new (by simp)
  have hPin1 : r1.net.HasWire (.pin 0) (.port (B + 0) 0) :=
    contract_hasWire_boundary wfr hL1 hTyp1 trivial
      (by simp [oldEnd, nativeSignature, Tag.aux, hNeQL.symm]; rfl) hPin (.inl (by simp))
  have hLoop12 : r1.net.HasWire (.port (B + 1) 0) (.port (B + 2) 0) :=
    contract_hasWire_self_pass wfr hL1 hTyp1 (by decide)
      (by simp [oldEnd]; rfl) (by simp [oldEnd]; rfl) hId.loop (.inl (by simp)) (.inl (by simp))
  have hW01 : r1.net.HasWire (.port (B + 0) 1) (.port (B + 1) 1) :=
    contract_internal_wire nativeSignature r.net lamId q .lam .nfrcNeg (.inl (by simp))
  have hW02 : r1.net.HasWire (.port (B + 0) 2) (.port (B + 2) 1) :=
    contract_internal_wire nativeSignature r.net lamId q .lam .nfrcNeg (.inl (by simp))
  have hOnly1 : ∀ m tg, (m, tg) ∈ r1.net.nodes → (m = B + 0 ∧ tg = .lam) ∨ (m = B + 1 ∧ tg = .nfrcPos) ∨ (m = B + 2 ∧ tg = .nfrcNeg) := by
    intro m tg hm
    rcases contract_node_iff.mp hm with ⟨hMem, hNe1, hNe2⟩ | ⟨k, hk, rfl⟩
    · rcases hOnly m tg hMem with rfl | rfl
      · exact False.elim (hNe2 rfl)
      · exact False.elim (hNe1 rfl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr ⟨rfl, rfl⟩)
  -- Step 2: nfrcPos × nfrcNeg (B+1 with B+2)
  have hL2 : ActiveAt nativeSignature r1.net (B + 1) (B + 2) .nfrcPos .nfrcNeg :=
    ⟨by omega, hB1, hB2, rfl, rfl, hLoop12⟩
  have hRhs2 : nativeRhs (compareRequests r1 (B + 1) (B + 2)) .nfrcPos .nfrcNeg =
      some ⟨[], [(.pin 0, .pin 1)]⟩ := by
    cases compareRequests r1 (B + 1) (B + 2) <;> rfl
  let s2 := RefFire.fire (oracle := compareRequests) hL2 hRhs2
  let r2 := fireTarget s2
  have wf2 : r2.net.WellFormed nativeSignature [.neg] := s2.wellFormed wf1
  have hTyp2 := nativeRhs_valid .nfrcPos .nfrcNeg _ _ hRhs2
  have hB0_2 : (B + 0, Tag.lam) ∈ r2.net.nodes := contract_hasNode_old hB0 (by omega) (by omega)
  have hPin2 : r2.net.HasWire (.pin 0) (.port (B + 0) 0) :=
    contract_hasWire_old hPin1 trivial ⟨by omega, by omega⟩
  have hLoop2 : r2.net.HasWire (.port (B + 0) 1) (.port (B + 0) 2) :=
    contract_hasWire_pass wf1 hL2 hTyp2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by simp)
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux]; rfl)
      hW01 hW02 (.inl (by simp))
  have hOnly2 : ∀ m tg, (m, tg) ∈ r2.net.nodes ↔ m = B + 0 ∧ tg = .lam := by
    intro m tg
    constructor
    · intro hm
      rcases contract_node_iff.mp hm with ⟨hMem, hNe1, hNe2⟩ | ⟨k, hk, _⟩
      · rcases hOnly1 m tg hMem with h0 | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h0
        · exact False.elim (hNe1 rfl)
        · exact False.elim (hNe2 rfl)
      · cases hk
    · rintro ⟨rfl, rfl⟩; exact hB0_2
  have hStop : NoActivePair nativeSignature r2.net := by
    intro i j a b act
    have hi := (hOnly2 i a).mp act.2.1
    have hj := (hOnly2 j b).mp act.2.2.1
    exact act.1 (hi.1.trans hj.1.symm)
  have hFF : FanFree r2.net := by
    intro m tg hm
    have ⟨_, hTg⟩ := (hOnly2 m tg).mp hm
    subst hTg; exact ⟨by decide, by decide⟩
  have hRead : ReadsRoot r2.net idTerm := by
    refine ⟨3, ?_⟩
    have reg2 := FanNativeWires.Regular.of_wellFormed wf2
    have hM0 := ReadbackSockets.mate_of_wire reg2 hPin2
    have hM2 := ReadbackSockets.mate_of_wire reg2 hLoop2.symm
    have hL0 := ReadbackSockets.label_of_mem reg2 hB0_2
    have hV0 : Readback.view r2.net (.pin 0) = .abstraction (B + 0) := by
      unfold Readback.view; rw [hM0]; dsimp only; rw [hL0]; rfl
    have hV2 : Readback.view r2.net (.port (B + 0) 2) = .binder (B + 0) := by
      unfold Readback.view; rw [hM2]; dsimp only; rw [hL0]; rfl
    simp only [Readback.readAt, hV0, hV2, List.finIdxOf?_cons, beq_self_eq_true, ↓reduceIte, Option.map_some, idTerm]
  refine ⟨_, r2, B + 0, .cons s1 (.cons s2 .nil), ?_, hStop, hFF, hRead, hOnly2⟩
  have hA1 : (frameOf compareRequests r lamId q .lam .nfrcNeg).action = actionOf .lam .nfrcNeg false := by
    simp [frameOf, actionOf]
  have hA2 : (frameOf compareRequests r1 (B + 1) (B + 2) .nfrcPos .nfrcNeg).action = actionOf .nfrcPos .nfrcNeg false := by
    simp [frameOf, actionOf]
  simp only [List.map_cons, List.map_nil, hA1, hA2]
  decide

/-- **4-Step Eager `D I → I` Gadget (`allAPP`)**:
    reduces an active `D`-layer applied to a bare `idTerm` in EXACTLY **4 steps**
    (`2` β, `0` COMM, `1` ANN, `0` `DUP+×APP`, `0` `LAPP×DUP−`, `0` rot), producing a fresh
    bare `idTerm` wired directly to `ext`, leaving every exterior node and wire untouched! -/
private theorem allApp_D_id_gadget {A : Placement} {t : Term} {fs0 : List Frame} {r : RefState}
    {a l b d lamId : Nat} {ext : Endpoint} (ct : t.Closed)
    (tr0 : Trace (RefFire compareRequests) fs0 (refInit A t) r)
    (hLayer : AllAppDLayer r.net a l b d ext)
    (hId : BareId r.net lamId (.port a 1))
    (hAwayExt : ext.awayList [a, l, b, d, lamId])
    (hNeLam : lamId ∉ [a, l, b, d]) :
    ∃ fs u lamId',
      Trace (RefFire compareRequests) fs r u ∧
      actionStats (fs.map Frame.action) = ⟨4, 2, 0, 1, 0, 0, 0⟩ ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [a, l, b, d, lamId] → m < lamId') ∧
      BareId u.net lamId' ext ∧
      (∀ m tg, (m, tg) ∈ u.net.nodes ↔
        (m = lamId' ∧ tg = .lam) ∨ ((m, tg) ∈ r.net.nodes ∧ m ∉ [a, l, b, d, lamId])) ∧
      (∀ x y, r.net.HasWire x y → x.awayList [a, l, b, d, lamId] → y.awayList [a, l, b, d, lamId] →
        u.net.HasWire x y) := by
  have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
  have ⟨hAL, hAB, hAD, hLB, hLD, hBD⟩ := hLayer.distinct
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNeLam
  obtain ⟨hLamA, hLamL, hLamB, hLamD⟩ : lamId ≠ a ∧ lamId ≠ l ∧ lamId ≠ b ∧ lamId ≠ d := hNeLam
  have hAwayExtPair : ∀ x y, x ∈ [a, l, b, d, lamId] → y ∈ [a, l, b, d, lamId] → ext.away x y :=
    fun _ _ hx hy => hAwayExt.away_of_awayList hx hy
  have hExtNePort : ∀ m s, m ∈ [a, l, b, d, lamId] → ext ≠ .port m s := by
    intro m s hm hEq; subst hEq; exact hAwayExt hm
  -- Step 1: BETA (l : .lam × a : .app)
  have hAct1 : ActiveAt nativeSignature r.net l a .lam .app :=
    ⟨hAL.symm, hLayer.nodeL, hLayer.nodeA, rfl, rfl, hLayer.wFn.symm⟩
  have hRhs1 : nativeRhs (compareRequests r l a) .lam .app =
      some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by
    cases compareRequests r l a <;> rfl
  obtain ⟨r1, s1, hNet1⟩ := step_intro (o := compareRequests) hAct1 hRhs1
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := s1.wellFormed wfr
  have hTyp1 := nativeRhs_valid .lam .app _ _ hRhs1
  obtain ⟨fs1', tr1⟩ : ∃ fs1', Trace (RefFire compareRequests) fs1' (refInit A t) r1 :=
    ⟨_, trace_append tr0 (.cons s1 .nil)⟩
  have hNodeB1 : (b, Tag.app) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hLayer.nodeB hLB.symm hAB.symm
  have hNodeD1 : (d, Tag.dupNeg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hLayer.nodeD hLD.symm hAD.symm
  have hNodeLam1 : (lamId, Tag.lam) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hId.node hLamL hLamA
  have hWDLam1 : r1.net.HasWire (.port d 0) (.port lamId 0) :=
    hNet1.symm ▸ contract_hasWire_pass wfr hAct1 hTyp1 ⟨hLD.symm, hAD.symm⟩ ⟨hLamL, hLamA⟩
      (by intro h; exact hLamD (Endpoint.port.inj h).1.symm)
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux, hAL]; rfl)
      hLayer.wBind.symm hId.root.symm (.inl (by simp))
  have hWBody1 : r1.net.HasWire (.port b 2) ext :=
    hNet1.symm ▸ contract_hasWire_pass wfr hAct1 hTyp1 ⟨hLB.symm, hAB.symm⟩
      (hAwayExtPair l a (by simp) (by simp))
      (fun h => hExtNePort b 2 (by simp) h.symm)
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux, hAL]; rfl)
      hLayer.wBody.symm hLayer.wOut (.inl (by simp))
  have hWUse1_1 : r1.net.HasWire (.port d 1) (.port b 0) :=
    hNet1.symm ▸ contract_hasWire_old hLayer.wUse1 ⟨hLD.symm, hAD.symm⟩ ⟨hLB.symm, hAB.symm⟩
  have hWUse2_1 : r1.net.HasWire (.port d 2) (.port b 1) :=
    hNet1.symm ▸ contract_hasWire_old hLayer.wUse2 ⟨hLD.symm, hAD.symm⟩ ⟨hLB.symm, hAB.symm⟩
  have hWLoop1 : r1.net.HasWire (.port lamId 1) (.port lamId 2) :=
    hNet1.symm ▸ contract_hasWire_old hId.loop ⟨hLamL, hLamA⟩ ⟨hLamL, hLamA⟩
  obtain ⟨descD, hReqD1, _⟩ := FrontCopyFanHistory.represents ct tr1.steps hNodeD1 (.inr rfl)
  -- Step 2: lam × dupNeg (lamId with d)
  have hAct2 : ActiveAt nativeSignature r1.net lamId d .lam .dupNeg :=
    ⟨hLamD, hNodeLam1, hNodeD1, rfl, rfl, hWDLam1.symm⟩
  have hRhs2 : nativeRhs (compareRequests r1 lamId d) .lam .dupNeg =
      some ⟨[(0, .lam), (1, .lam), (2, .dupPos), (3, .dupNeg)],
            [(.pin 2, .port 0 0), (.pin 3, .port 1 0),
             (.pin 0, .port 2 0), (.pin 1, .port 3 0),
             (.port 0 1, .port 2 1), (.port 0 2, .port 3 1),
             (.port 1 1, .port 2 2), (.port 1 2, .port 3 2)]⟩ := by
    cases compareRequests r1 lamId d <;> rfl
  let B := r1.net.nextId
  have hLtB_b : b < B := r1.net.lt_nextId_of_mem hNodeB1
  obtain ⟨r2, s2, hNet2⟩ := step_intro (o := compareRequests) hAct2 hRhs2
  have wf2 : r2.net.WellFormed nativeSignature [.neg] := s2.wellFormed wf1
  have hTyp2 := nativeRhs_valid .lam .dupNeg _ _ hRhs2
  have hNodeB2 : (b, Tag.app) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hNodeB1 hLamB.symm hBD
  have hB0 : (B + 0, Tag.lam) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hB1 : (B + 1, Tag.lam) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hB2 : (B + 2, Tag.dupPos) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hB3 : (B + 3, Tag.dupNeg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hWBody2 : r2.net.HasWire (.port b 2) ext :=
    hNet2.symm ▸ contract_hasWire_old hWBody1 ⟨hLamB.symm, hBD⟩ (hAwayExtPair lamId d (by simp) (by simp))
  have hWB0 : r2.net.HasWire (.port b 0) (.port (B + 0) 0) :=
    hNet2.symm ▸ contract_hasWire_boundary wf1 hAct2 hTyp2 ⟨hLamB.symm, hBD⟩
      (by simp [oldEnd, nativeSignature, Tag.aux, hLamD.symm]; rfl) hWUse1_1.symm (.inl (by simp))
  have hWB1 : r2.net.HasWire (.port b 1) (.port (B + 1) 0) :=
    hNet2.symm ▸ contract_hasWire_boundary wf1 hAct2 hTyp2 ⟨hLamB.symm, hBD⟩
      (by simp [oldEnd, nativeSignature, Tag.aux, hLamD.symm]; rfl) hWUse2_1.symm (.inl (by simp))
  have hW23 : r2.net.HasWire (.port (B + 2) 0) (.port (B + 3) 0) :=
    hNet2.symm ▸ contract_hasWire_self_pass wf1 hAct2 hTyp2 (by decide)
      (by simp [oldEnd]; rfl) (by simp [oldEnd]; rfl) hWLoop1 (.inl (by simp)) (.inl (by simp))
  have hG01 : r2.net.HasWire (.port (B + 0) 1) (.port (B + 2) 1) :=
    hNet2.symm ▸ contract_internal_wire nativeSignature r1.net lamId d .lam .dupNeg (.inl (by simp))
  have hG02 : r2.net.HasWire (.port (B + 0) 2) (.port (B + 3) 1) :=
    hNet2.symm ▸ contract_internal_wire nativeSignature r1.net lamId d .lam .dupNeg (.inl (by simp))
  have hG11 : r2.net.HasWire (.port (B + 1) 1) (.port (B + 2) 2) :=
    hNet2.symm ▸ contract_internal_wire nativeSignature r1.net lamId d .lam .dupNeg (.inl (by simp))
  have hG12 : r2.net.HasWire (.port (B + 1) 2) (.port (B + 3) 2) :=
    hNet2.symm ▸ contract_internal_wire nativeSignature r1.net lamId d .lam .dupNeg (.inl (by simp))
  have hReqB2 : requestAt r2 (B + 2) = some descD.asFront := by
    rw [requestAt_step ct tr1 s2 (B + 2)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B, show ¬ B + 2 < B by omega, hReqD1]
  have hReqB3 : requestAt r2 (B + 3) = some descD.asFront := by
    rw [requestAt_step ct tr1 s2 (B + 3)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B, show ¬ B + 3 < B by omega, hReqD1]
  -- Step 3: ANN (B+2 : .dupPos × B+3 : .dupNeg)
  have hCmp3 : compareRequests r2 (B + 2) (B + 3) = true :=
    compareRequests_eq_true_of_same hReqB2 hReqB3
  have hAct3 : ActiveAt nativeSignature r2.net (B + 2) (B + 3) .dupPos .dupNeg :=
    ⟨by omega, hB2, hB3, rfl, rfl, hW23⟩
  have hRhs3 : nativeRhs (compareRequests r2 (B + 2) (B + 3)) .dupPos .dupNeg =
      some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by
    rw [hCmp3]; rfl
  obtain ⟨r3, s3, hNet3⟩ := step_intro (o := compareRequests) hAct3 hRhs3
  have wf3 : r3.net.WellFormed nativeSignature [.neg] := s3.wellFormed wf2
  have hTyp3 := nativeRhs_valid .dupPos .dupNeg _ _ hRhs3
  have hNodeB3 : (b, Tag.app) ∈ r3.net.nodes := hNet3.symm ▸ contract_hasNode_old hNodeB2 (by omega) (by omega)
  have hB0_3 : (B + 0, Tag.lam) ∈ r3.net.nodes := hNet3.symm ▸ contract_hasNode_old hB0 (by omega) (by omega)
  have hB1_3 : (B + 1, Tag.lam) ∈ r3.net.nodes := hNet3.symm ▸ contract_hasNode_old hB1 (by omega) (by omega)
  have hExtAwayB23 : ext.away (B + 2) (B + 3) := by
    cases ext with
    | pin _ => trivial
    | port n sl =>
      obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf1).declared (FanNativeWires.end_of_wire hWBody1.symm)
      have hlt := r1.net.lt_nextId_of_mem hm
      exact ⟨by omega, by omega⟩
  have hWBody3 : r3.net.HasWire (.port b 2) ext :=
    hNet3.symm ▸ contract_hasWire_old hWBody2 ⟨by omega, by omega⟩ hExtAwayB23
  have hWB0_3 : r3.net.HasWire (.port b 0) (.port (B + 0) 0) :=
    hNet3.symm ▸ contract_hasWire_old hWB0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hWB1_3 : r3.net.HasWire (.port b 1) (.port (B + 1) 0) :=
    hNet3.symm ▸ contract_hasWire_old hWB1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hLoopB0 : r3.net.HasWire (.port (B + 0) 1) (.port (B + 0) 2) :=
    hNet3.symm ▸ contract_hasWire_pass wf2 hAct3 hTyp3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by simp)
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux]; rfl)
      hG01 hG02 (.inl (by simp))
  have hLoopB1 : r3.net.HasWire (.port (B + 1) 1) (.port (B + 1) 2) :=
    hNet3.symm ▸ contract_hasWire_pass wf2 hAct3 hTyp3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by simp)
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux]; rfl)
      hG11 hG12 (.inl (by simp))
  -- Step 4: BETA (B+0 : .lam × b : .app)
  have hAct4 : ActiveAt nativeSignature r3.net (B + 0) b .lam .app :=
    ⟨by omega, hB0_3, hNodeB3, rfl, rfl, hWB0_3.symm⟩
  have hRhs4 : nativeRhs (compareRequests r3 (B + 0) b) .lam .app =
      some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by
    cases compareRequests r3 (B + 0) b <;> rfl
  obtain ⟨r4, s4, hNet4⟩ := step_intro (o := compareRequests) hAct4 hRhs4
  have hB1_4 : (B + 1, Tag.lam) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_old hB1_3 (by omega) (by omega)
  have hExtAway4 : ext.away (B + 0) b := by
    cases ext with
    | pin _ => trivial
    | port n sl =>
      obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf1).declared (FanNativeWires.end_of_wire hWBody1.symm)
      have hlt := r1.net.lt_nextId_of_mem hm
      exact ⟨by omega, fun eq => hAwayExt (by simp [eq])⟩
  have hExtNeB1 : ext ≠ .port (B + 1) 0 := by
    cases ext with
    | pin _ => intro h; cases h
    | port n sl =>
      obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf1).declared (FanNativeWires.end_of_wire hWBody1.symm)
      have hlt := r1.net.lt_nextId_of_mem hm
      intro h; have := (Endpoint.port.inj h).1; omega
  have hRoot4 : r4.net.HasWire ext (.port (B + 1) 0) :=
    hNet4.symm ▸ beta_fused_id wf3 hAct4 hRhs4 hExtAway4 ⟨by omega, by omega⟩ hExtNeB1
      hWBody3.symm hLoopB0.symm hWB1_3
  have hLoop4 : r4.net.HasWire (.port (B + 1) 1) (.port (B + 1) 2) :=
    hNet4.symm ▸ contract_hasWire_old hLoopB1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hFreshSurv : ∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [a, l, b, d, lamId] → m < B + 1 := by
    intro m tg hm hNot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    have hm1 : (m, tg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hm hNot.2.1 hNot.1
    have hlt := r1.net.lt_nextId_of_mem hm1
    omega
  have hNodes4 : ∀ m tg, (m, tg) ∈ r4.net.nodes ↔
      (m = B + 1 ∧ tg = .lam) ∨ ((m, tg) ∈ r.net.nodes ∧ m ∉ [a, l, b, d, lamId]) := by
    intro m tg
    rw [hNet4, contract_node_iff, hNet3, contract_node_iff, hNet2, contract_node_iff]
    simp only [List.not_mem_nil, false_and, exists_false, or_false, List.mem_cons, Prod.mk.injEq, not_or]
    constructor
    · rintro ⟨⟨⟨hm1, hmlam, hmd⟩ | ⟨k, hk, rfl⟩, hne2, hne3⟩, hne0, hneb⟩
      · rw [hNet1, contract_node_iff] at hm1
        simp only [List.not_mem_nil, false_and, exists_false, or_false] at hm1
        exact .inr ⟨hm1.1, hm1.2.2, hm1.2.1, hneb, hmd, hmlam⟩
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact False.elim (hne0 rfl)
        · exact .inl ⟨rfl, rfl⟩
        · exact False.elim (hne2 rfl)
        · exact False.elim (hne3 rfl)
    · rintro (⟨rfl, rfl⟩ | ⟨hm, hma, hml, hmb, hmd, hmlam⟩)
      · exact ⟨⟨.inr ⟨1, .inr (.inl ⟨rfl, rfl⟩), rfl⟩, by omega, by omega⟩, by omega, by omega⟩
      · have hm1 : (m, tg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hm hml hma
        have hltm : m < B := r1.net.lt_nextId_of_mem hm1
        exact ⟨⟨.inl ⟨hm1, hmlam, hmd⟩, by omega, by omega⟩, by omega, hmb⟩
  have hWires4 : ∀ x y, r.net.HasWire x y → x.awayList [a, l, b, d, lamId] → y.awayList [a, l, b, d, lamId] →
      r4.net.HasWire x y := by
    intro x y hxy hx hy
    have hxy1 : r1.net.HasWire x y :=
      hNet1.symm ▸ contract_hasWire_old hxy (hx.away_of_awayList (by simp) (by simp)) (hy.away_of_awayList (by simp) (by simp))
    have hxy2 : r2.net.HasWire x y :=
      hNet2.symm ▸ contract_hasWire_old hxy1 (hx.away_of_awayList (by simp) (by simp)) (hy.away_of_awayList (by simp) (by simp))
    have hxB23 : x.away (B + 2) (B + 3) := by
      cases x with
      | pin _ => trivial
      | port n sl =>
        obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf1).declared (FanNativeWires.end_of_wire hxy1)
        have hlt := r1.net.lt_nextId_of_mem hm
        exact ⟨by omega, by omega⟩
    have hyB23 : y.away (B + 2) (B + 3) := by
      cases y with
      | pin _ => trivial
      | port n sl =>
        obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf1).declared (FanNativeWires.end_of_wire hxy1.symm)
        have hlt := r1.net.lt_nextId_of_mem hm
        exact ⟨by omega, by omega⟩
    have hxy3 : r3.net.HasWire x y := hNet3.symm ▸ contract_hasWire_old hxy2 hxB23 hyB23
    have hxB0b : x.away (B + 0) b := by
      cases x with
      | pin _ => trivial
      | port n sl =>
        obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf1).declared (FanNativeWires.end_of_wire hxy1)
        have hlt := r1.net.lt_nextId_of_mem hm
        exact ⟨by omega, fun eq => hx (by simp [eq])⟩
    have hyB0b : y.away (B + 0) b := by
      cases y with
      | pin _ => trivial
      | port n sl =>
        obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf1).declared (FanNativeWires.end_of_wire hxy1.symm)
        have hlt := r1.net.lt_nextId_of_mem hm
        exact ⟨by omega, fun eq => hy (by simp [eq])⟩
    exact hNet4.symm ▸ contract_hasWire_old hxy3 hxB0b hyB0b
  refine ⟨_, r4, B + 1, .cons s1 (.cons s2 (.cons s3 (.cons s4 .nil))), ?_, hFreshSurv,
    ⟨hB1_4, hRoot4, hLoop4⟩, hNodes4, hWires4⟩
  have hA1 : (frameOf compareRequests r l a .lam .app).action = actionOf .lam .app false := by simp [frameOf, actionOf]
  have hA2 : (frameOf compareRequests r1 lamId d .lam .dupNeg).action = actionOf .lam .dupNeg false := by simp [frameOf, actionOf]
  have hA3 : (frameOf compareRequests r2 (B + 2) (B + 3) .dupPos .dupNeg).action = actionOf .dupPos .dupNeg true := by
    simp [frameOf, actionOf, hCmp3]
  have hA4 : (frameOf compareRequests r3 (B + 0) b .lam .app).action = actionOf .lam .app false := by simp [frameOf, actionOf]
  simp only [List.map_cons, List.map_nil, hA1, hA2, hA3, hA4]
  decide

private theorem AllAppTower.mem_lt_nextId {g : Net Tag} {k : Nat} {ext : Endpoint} {S : List Nat}
    (h : AllAppTower g k ext S) : ∀ m ∈ S, ∃ tg, (m, tg) ∈ g.nodes := by
  induction h with
  | base hId =>
    intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact ⟨.lam, hId.node⟩
  | step hL _ _ _ _ _ _ ih =>
    intro m hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | rfl | rfl | hS
    · exact ⟨.app, hL.nodeA⟩
    · exact ⟨.lam, hL.nodeL⟩
    · exact ⟨.app, hL.nodeB⟩
    · exact ⟨.dupNeg, hL.nodeD⟩
    · exact ih m hS

/-- Bottom-up evaluation of an eager `AllAppTower` of height `k` in EXACTLY `4k` steps (`2k` β, `k` ANN, `0` COMM). -/
private theorem eval_allApp_tower {A : Placement} {t : Term} (ct : t.Closed) :
    ∀ k {fs0 : List Frame} {r : RefState} {ext : Endpoint} {S : List Nat},
      Trace (RefFire compareRequests) fs0 (refInit A t) r →
      AllAppTower r.net k ext S →
      ext.awayList S →
      ∃ fs u lamId,
        Trace (RefFire compareRequests) fs r u ∧
        actionStats (fs.map Frame.action) = ⟨4 * k, 2 * k, 0, k, 0, 0, 0⟩ ∧
        (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ S → m ≠ lamId) ∧
        BareId u.net lamId ext ∧
        (∀ m tg, (m, tg) ∈ u.net.nodes ↔ (m = lamId ∧ tg = .lam) ∨ ((m, tg) ∈ r.net.nodes ∧ m ∉ S)) ∧
        (∀ x y, r.net.HasWire x y → x.awayList S → y.awayList S → u.net.HasWire x y)
  | 0, _, r, ext, S, tr0, hT, _ => by
    cases hT with
    | @base _ lamId hId =>
      refine ⟨[], r, lamId, .nil, rfl, ?_, hId, ?_, fun _ _ h _ _ => h⟩
      · intro m _ _ hNot eq; subst eq; exact hNot (by simp)
      · intro m tg
        simp only [List.mem_singleton]
        constructor
        · intro hm
          by_cases hEq : m = lamId
          · subst hEq
            have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
            exact .inl ⟨rfl, (FanNativeWires.Regular.of_wellFormed wfr).tag_eq hm hId.node⟩
          · exact .inr ⟨hm, hEq⟩
        · rintro (⟨rfl, rfl⟩ | ⟨hm, _⟩); exact hId.node; exact hm
  | k + 1, fs0, r, ext, S_all, tr0, hT, hExtAway => by
    cases hT with
    | @step _ _ a l b d S hL haS hlS hbS hdS hExtAll hSub =>
      have hSubAway : (Endpoint.port a 1).awayList S := haS
      obtain ⟨fs1, r1, lam1, tr1, st1, hNe1, hId1, hNodes1, hWires1⟩ :=
        eval_allApp_tower ct k tr0 hSub hSubAway
      have tr01 : Trace (RefFire compareRequests) (fs0 ++ fs1) (refInit A t) r1 := trace_append tr0 tr1
      have hLayer1 : AllAppDLayer r1.net a l b d ext := by
        have hNotS : ∀ x, x ∈ [a, l, b, d] → x ∉ S := by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hExtS : ext.awayList S := by
          cases ext with
          | pin _ => trivial
          | port n _ => intro h; exact hExtAll (by simp [h])
        exact ⟨hL.distinct,
          (hNodes1 a .app).mpr (.inr ⟨hL.nodeA, haS⟩),
          (hNodes1 l .lam).mpr (.inr ⟨hL.nodeL, hlS⟩),
          (hNodes1 b .app).mpr (.inr ⟨hL.nodeB, hbS⟩),
          (hNodes1 d .dupNeg).mpr (.inr ⟨hL.nodeD, hdS⟩),
          hWires1 _ _ hL.wOut hExtS haS,
          hWires1 _ _ hL.wFn haS hlS,
          hWires1 _ _ hL.wBody hlS hbS,
          hWires1 _ _ hL.wBind hlS hdS,
          hWires1 _ _ hL.wUse1 hdS hbS,
          hWires1 _ _ hL.wUse2 hdS hbS⟩
      have hLam1Not4 : lam1 ∉ [a, l, b, d] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(hNe1 a .app hL.nodeA haS).symm, (hNe1 l .lam hL.nodeL hlS).symm,
               (hNe1 b .app hL.nodeB hbS).symm, (hNe1 d .dupNeg hL.nodeD hdS).symm⟩
      have hExtAway5 : ext.awayList [a, l, b, d, lam1] := by
        cases ext with
        | pin _ => trivial
        | port n sl =>
          simp only [Endpoint.awayList, List.mem_cons, List.not_mem_nil, or_false, not_or]
          have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
          obtain ⟨tgN, hmN, _⟩ := (FanNativeWires.Regular.of_wellFormed wfr).declared (FanNativeWires.end_of_wire hL.wOut)
          have hNotIn : n ∉ a :: l :: b :: d :: S := hExtAll
          simp only [List.mem_cons, not_or] at hNotIn
          exact ⟨hNotIn.1, hNotIn.2.1, hNotIn.2.2.1, hNotIn.2.2.2.1, hNe1 n tgN hmN hNotIn.2.2.2.2⟩
      obtain ⟨fs2, r2, lam2, tr2, st2, hLt2, hId2, hNodes2, hWires2⟩ :=
        allApp_D_id_gadget ct tr01 hLayer1 hId1 hExtAway5 hLam1Not4
      refine ⟨fs1 ++ fs2, r2, lam2, trace_append tr1 tr2, ?_, ?_, hId2, ?_, ?_⟩
      · rw [List.map_append, actionStats_append, st1, st2]; dsimp; congr 1 <;> omega
      · intro m tg hm hNotAll
        simp only [List.mem_cons, not_or] at hNotAll
        have hm1 : (m, tg) ∈ r1.net.nodes := (hNodes1 m tg).mpr (.inr ⟨hm, hNotAll.2.2.2.2⟩)
        have hNot5 : m ∉ [a, l, b, d, lam1] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hNotAll.1, hNotAll.2.1, hNotAll.2.2.1, hNotAll.2.2.2.1, hNe1 m tg hm hNotAll.2.2.2.2⟩
        exact Nat.ne_of_lt (hLt2 m tg hm1 hNot5)
      · intro m tg
        rw [hNodes2, hNodes1]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        constructor
        · rintro (hEq | ⟨(⟨rfl, rfl⟩ | ⟨hm, hmS⟩), hma, hml, hmb, hmd, hmlam⟩)
          · exact .inl hEq
          · exact False.elim (hmlam rfl)
          · exact .inr ⟨hm, hma, hml, hmb, hmd, hmS⟩
        · rintro (hEq | ⟨hm, hma, hml, hmb, hmd, hmS⟩)
          · exact .inl hEq
          · exact .inr ⟨.inr ⟨hm, hmS⟩, hma, hml, hmb, hmd, hNe1 m tg hm hmS⟩
      · intro x y hxy hx hy
        have hAwayS (e : Endpoint) (he : e.awayList (a :: l :: b :: d :: S)) : e.awayList S := by
          cases e with | pin _ => trivial | port n _ => intro h; exact he (by simp [h])
        have hxy1 : r1.net.HasWire x y := hWires1 x y hxy (hAwayS x hx) (hAwayS y hy)
        have hAway5 (e : Endpoint) (hw : r.net.HasWire e y ∨ r.net.HasWire y e)
            (he : e.awayList (a :: l :: b :: d :: S)) : e.awayList [a, l, b, d, lam1] := by
          cases e with
          | pin _ => trivial
          | port n sl =>
            have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
            have hW : r.net.HasWire (.port n sl) y := hw.elim id (fun h => h.symm)
            obtain ⟨tgN, hmN, _⟩ := (FanNativeWires.Regular.of_wellFormed wfr).declared (FanNativeWires.end_of_wire hW)
            simp only [Endpoint.awayList, List.mem_cons, List.not_mem_nil, or_false, not_or] at he ⊢
            exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, hNe1 n tgN hmN he.2.2.2.2⟩
        have hy5 : y.awayList [a, l, b, d, lam1] := by
          cases y with
          | pin _ => trivial
          | port n sl =>
            have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
            obtain ⟨tgN, hmN, _⟩ := (FanNativeWires.Regular.of_wellFormed wfr).declared (FanNativeWires.end_of_wire hxy.symm)
            simp only [Endpoint.awayList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy ⊢
            exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hNe1 n tgN hmN hy.2.2.2.2⟩
        exact hWires2 x y hxy1 (hAway5 x (.inl hxy) hx) hy5

private theorem emit_allApp_sharedIdTower (n : Nat) (path : List Branch) (sink : Endpoint)
    (s : Compiler.Builder) (hSink : ∀ m sl, s.next ≤ m → sink ≠ .port m sl) :
    let out := (Compiler.emit allAPP path sink s (sharedIdTower n)).1
    let g : Net Tag := ⟨out.nodes.reverse, out.wires.reverse⟩
    out.next = s.next + (4 * n + 1) ∧
    (∀ m tg, (m, tg) ∈ out.nodes → m ∈ List.range' s.next (4 * n + 1) ∨ (m, tg) ∈ s.nodes) ∧
    AllAppTower g n sink (List.range' s.next (4 * n + 1)) := by
  induction n generalizing path sink s with
  | zero =>
    have hEq := emit_idTerm allAPP path sink s
    dsimp only [sharedIdTower]
    rw [hEq]
    refine ⟨by simp [Compiler.Builder.cell, Compiler.Builder.link], ?_, ?_⟩
    · intro m tg hm
      simp only [Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hOld
      · exact .inl (by simp [List.range'])
      · exact .inr hOld
    · change AllAppTower _ 0 sink [s.next]
      exact .base ⟨by simp [Compiler.Builder.cell, Compiler.Builder.link],
        .inl (by simp [Compiler.Builder.cell, Compiler.Builder.link]),
        .inl (by simp [Compiler.Builder.cell, Compiler.Builder.link])⟩
  | succ n ih =>
    let a := s.next
    let s1 := (s.cell .app).link sink (.port a 2)
    let l := s.next + 1
    let s2 := (s1.cell .lam).link (.port a 0) (.port l 0)
    let b := s.next + 2
    let s3 := (s2.cell .app).link (.port l 2) (.port b 2)
    let d := s.next + 3
    let afterFn := (((s3.cell .dupNeg).link (.port l 1) (.port d 0)).link (.port d 1) (.port b 0)).link (.port d 2) (.port b 1)
    have hAfterFn : (Compiler.emit allAPP (path ++ [.fn]) (.port a 0) s1 dupTerm).1 = afterFn := by
      simp [dupTerm, allAPP, Compiler.emit, Compiler.bindTree, Compiler.bindTreeAux,
        Compiler.binderSinks, Compiler.outerUses, Compiler.Builder.cell, Compiler.Builder.link,
        afterFn, s3, s2, s1, a, l, b, d]
    have hNextAfter : afterFn.next = s.next + 4 := by
      simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link]
    have hSinkSub : ∀ m sl, afterFn.next ≤ m → Endpoint.port a 1 ≠ .port m sl := by
      intro m sl hm hEq
      rw [hNextAfter] at hm
      have := (Endpoint.port.inj hEq).1; omega
    obtain ⟨hNextSub, hNodesSub, hTowerSub⟩ := ih (path ++ [.arg]) (.port a 1) afterFn hSinkSub
    have hOutEq : (Compiler.emit allAPP path sink s (sharedIdTower (n + 1))).1 =
        (Compiler.emit allAPP (path ++ [.arg]) (.port a 1) afterFn (sharedIdTower n)).1 := by
      simp only [sharedIdTower, Compiler.emit, allAPP, ↓reduceIte, a]
      rw [hAfterFn]
    have hRangeSplit : List.range' s.next (4 * (n + 1) + 1) =
        a :: l :: b :: d :: List.range' afterFn.next (4 * n + 1) := by
      rw [hNextAfter]; exact range'_split4 s.next n
    have hExt : Compiler.CompiledForks.Extends afterFn (Compiler.emit allAPP (path ++ [.arg]) (.port a 1) afterFn (sharedIdTower n)).1 :=
      Compiler.CompiledForks.emit_extends ..
    refine ⟨by rw [hOutEq, hNextSub, hNextAfter]; omega, ?_, ?_⟩
    · intro m tg hm
      rw [hOutEq] at hm
      rw [hRangeSplit]
      rcases hNodesSub m tg hm with hSub | hAfter
      · exact .inl (by simp [hSub])
      · simp only [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link,
          List.mem_cons, Prod.mk.injEq] at hAfter
        rcases hAfter with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hOld
        · exact .inl (by simp [d])
        · exact .inl (by simp [b])
        · exact .inl (by simp [l])
        · exact .inl (by simp [a])
        · exact .inr hOld
    · rw [hOutEq, hRangeSplit]
      have hMemN : ∀ p, p ∈ afterFn.nodes → p ∈ (Compiler.emit allAPP (path ++ [.arg]) (.port a 1) afterFn (sharedIdTower n)).1.nodes.reverse :=
        fun p hp => List.mem_reverse.mpr (hExt.nodes hp)
      have hMemW : ∀ w, w ∈ afterFn.wires → w ∈ (Compiler.emit allAPP (path ++ [.arg]) (.port a 1) afterFn (sharedIdTower n)).1.wires.reverse :=
        fun w hw => List.mem_reverse.mpr (hExt.wires hw)
      have hLayer : AllAppDLayer ⟨(Compiler.emit allAPP (path ++ [.arg]) (.port a 1) afterFn (sharedIdTower n)).1.nodes.reverse,
          (Compiler.emit allAPP (path ++ [.arg]) (.port a 1) afterFn (sharedIdTower n)).1.wires.reverse⟩ a l b d sink :=
        ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
         hMemN _ (by simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link, a]),
         hMemN _ (by simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link, l]),
         hMemN _ (by simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link, b]),
         hMemN _ (by simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link, d]),
         .inl (hMemW _ (by simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link, a])),
         .inl (hMemW _ (by simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link, a, l])),
         .inl (hMemW _ (by simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link, l, b])),
         .inl (hMemW _ (by simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link, l, d])),
         .inl (hMemW _ (by simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link, d, b])),
         .inl (hMemW _ (by simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link, d, b]))⟩
      have hNotInR : ∀ x, x < afterFn.next → x ∉ List.range' afterFn.next (4 * n + 1) := by
        intro x hx hMem; have := range'_ge hMem; omega
      have hSinkAway : sink.awayList (a :: l :: b :: d :: List.range' afterFn.next (4 * n + 1)) := by
        cases sink with
        | pin _ => trivial
        | port m sl =>
          intro hMem
          rw [← hRangeSplit] at hMem
          exact hSink m sl (range'_ge hMem) rfl
      exact .step hLayer (hNotInR a (by omega)) (hNotInR l (by omega))
        (hNotInR b (by omega)) (hNotInR d (by omega)) hSinkAway hTowerSub

/-- **Parametric `∀ n` Linear Complexity of `sharedIdTower n` under Optimal-Sharing `allAPP`**:
    for EVERY `n : Nat` and EVERY `compareRequests` schedule, `refInit allAPP (sharedIdTower n)`
    halts in EXACTLY **`4n + 2` steps** (`2n` β, `0` COMM, `n` ANN, `0` `DUP+×APP`, `0` `LAPP×DUP−`, `0` rot)
    at a `FanFree` terminal net reading `idTerm`! -/
theorem sharedIdTower_allAPP_exact (n : Nat) :
    let t := sharedIdTower n
    let exp : ActionStats := ⟨4 * n + 2, 2 * n, 0, n, 0, 0, 0⟩
    ∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP t) out →
      ∃ z, out = some (4 * n + 2, z) ∧
        actionStats (z.past.map Frame.action) = exp ∧
        FanFree z.net ∧
        ReadsRoot z.net idTerm ∧
        fanObservation.denotes z idTerm ∧
        LampingNeededCertificate.CoversNeeded (sharedIdTower_closed n) z.net (keyAt z) := by
  intro t exp
  have ct : t.Closed := sharedIdTower_closed n
  have hnf : t.NormalFormOf idTerm := sharedIdTower_normalFormOf n
  obtain ⟨_, hNodes, hTower⟩ := emit_allApp_sharedIdTower n [] (.port 0 0)
    ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩ (fun m sl hm hEq => by have h0 := (Endpoint.port.inj hEq).1; change 1 ≤ m at hm; omega)
  have hExt : Compiler.CompiledForks.Extends ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩ (rootFragment allAPP t).1 :=
    Compiler.CompiledForks.emit_extends ..
  have hNode0 : (0, Tag.nfrcNeg) ∈ (refInit allAPP t).net.nodes :=
    List.mem_reverse.mpr (hExt.nodes (by simp))
  have hPin0 : (refInit allAPP t).net.HasWire (.pin 0) (.port 0 1) :=
    .inl (List.mem_reverse.mpr (hExt.wires (by simp)))
  have hZeroNot : (0 : Nat) ∉ List.range' 1 (4 * n + 1) := by
    intro h; have := range'_ge h; omega
  obtain ⟨fs1, r1, lam1, tr1, st1, _, hId1, hNodes1, hWires1⟩ :=
    eval_allApp_tower ct n (Trace.nil : Trace (RefFire compareRequests) [] (refInit allAPP t) (refInit allAPP t))
      hTower hZeroNot
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr1.steps
  have hNode0_1 : (0, Tag.nfrcNeg) ∈ r1.net.nodes := (hNodes1 0 .nfrcNeg).mpr (.inr ⟨hNode0, hZeroNot⟩)
  have hPin0_1 : r1.net.HasWire (.pin 0) (.port 0 1) := hWires1 _ _ hPin0 trivial hZeroNot
  have hOnly1 : ∀ m tg, (m, tg) ∈ r1.net.nodes → m = 0 ∨ m = lam1 := by
    intro m tg hm
    rcases (hNodes1 m tg).mp hm with ⟨rfl, _⟩ | ⟨hm0, hNotR⟩
    · exact .inr rfl
    · rcases hNodes m tg (List.mem_reverse.mp hm0) with hIn | hOld
      · exact False.elim (hNotR hIn)
      · simp only [List.mem_singleton, Prod.mk.injEq] at hOld
        exact .inl hOld.1
  obtain ⟨fs2, z, _, tr2, st2, hStop, hFF, hRead, _⟩ :=
    bare_id_nfrc_finish wf1 hNode0_1 hPin0_1 hId1 hOnly1
  have trAll : Trace (RefFire compareRequests) (fs1 ++ fs2) (refInit allAPP t) z := trace_append tr1 tr2
  have hStatsAll : actionStats ((fs1 ++ fs2).map Frame.action) = exp := by
    rw [List.map_append, actionStats_append, st1, st2]; rfl
  have hObs : fanObservation.denotes z idTerm :=
    (FanFreeReadback.retained_iff z (dupPosFree_of_fanFree hFF) idTerm).mpr hRead
  have hCov : LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) :=
    coversNeeded_of_dupPosFree_readsRoot ct hnf trAll hStop (dupPosFree_of_fanFree hFF) hRead
  intro out run
  cases run with
  | finite steps term =>
    obtain ⟨gs, tr', hLen'⟩ := steps.labels
    have stop' := (ref_terminal_iff _ _).mp term
    obtain ⟨_, _, _, hStEq, hFFEq, _, hRdEq, hObsEq, hCovEq⟩ :=
      compareRequests_global_schedule_independence ct trAll tr' hStop stop'
    have hStG : actionStats (gs.map Frame.action) = exp := hStEq.symm.trans hStatsAll
    have hLenG : gs.length = 4 * n + 2 := by simpa [actionStats, exp] using congrArg ActionStats.steps hStG
    exact ⟨_, by rw [← hLen', hLenG], (history_actionStats tr').trans hStG,
      hFFEq.mp hFF, (hRdEq idTerm).mp hRead, (hObsEq idTerm).mp hObs, hCovEq.mp hCov⟩
  | infinite inf =>
    obtain ⟨_, preSteps⟩ := inf.prefixOfLength ((fs1 ++ fs2).length + 1)
    obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
    have hLe := (compareRequests_uniform_completion ct trAll hStop trPre).1
    omega

/-! #### `allLAPP` Exponential Tower Mechanics (`sharedIdTower n = 12·2^n - 6n - 10` steps) -/

private theorem away_fresh_of_wire {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {e y : Endpoint} (hw : g.HasWire e y) (k₁ k₂ : Nat) :
    e.away (g.nextId + k₁) (g.nextId + k₂) := by
  cases e with
  | pin _ => trivial
  | port n _ =>
    obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf).declared (FanNativeWires.end_of_wire hw)
    have hlt := g.lt_nextId_of_mem hm
    exact ⟨by omega, by omega⟩

private theorem away_combine {e : Endpoint} {i j i' j' : Nat}
    (h1 : e.away i i') (h2 : e.away j j') : e.away i j := by
  cases e with | pin _ => trivial | port _ _ => exact ⟨h1.1, h2.1⟩

private theorem away_combine_lr {e : Endpoint} {i j i' j' : Nat}
    (h1 : e.away i i') (h2 : e.away j' j) : e.away i j := by
  cases e with | pin _ => trivial | port _ _ => exact ⟨h1.1, h2.2⟩

private theorem away_of_mem_awayList {e : Endpoint} {L : List Nat} {i : Nat}
    (h : e.awayList L) (hi : i ∈ L) : e.away i i :=
  h.away_of_awayList hi hi

private theorem nodup_9_of_chain {B1 B2 B3 B4 : Nat}
    (h1 : B1 + 3 < B2) (h2 : B2 + 3 < B3) (h3 : B3 + 3 < B4) :
    [B1 + 0, B2 + 0, B3 + 0, B4 + 0, B1 + 1, B2 + 1, B3 + 1, B4 + 1, B1 + 2].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  repeat' first | constructor | omega

private theorem lt_9_of_chain {m B1 B2 B3 B4 : Nat}
    (h0 : m < B1) (h1 : B1 + 3 < B2) (h2 : B2 + 3 < B3) (h3 : B3 + 3 < B4) :
    ∀ x ∈ [B1 + 0, B2 + 0, B3 + 0, B4 + 0, B1 + 1, B2 + 1, B3 + 1, B4 + 1, B1 + 2], m < x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem ne_of_lt_add {x y k : Nat} (h : x < y) : x ≠ y + k :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right y k))

private theorem add_ne_of_lt {x y k : Nat} (h : x < y) : y + k ≠ x := (ne_of_lt_add h).symm

private theorem add_lt_of_add3 {x y k : Nat} (h : x + 3 < y) (hk : k ≤ 3) : x + k < y := by omega

private theorem add_ne_add_iff {b i j : Nat} (h : i ≠ j) : b + i ≠ b + j :=
  fun e => h (Nat.add_left_cancel e)

private theorem not_add_lt {b k : Nat} : ¬ (b + k < b) := by omega

private theorem port_ne_of_id_ne {x y s₁ s₂ : Nat} (h : x ≠ y) :
    Endpoint.port x s₁ ≠ Endpoint.port y s₂ := fun e => h (Endpoint.port.inj e).1

private theorem ne_fresh_of_wire {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {e y : Endpoint} (hw : g.HasWire e y) (k s : Nat) :
    e ≠ .port (g.nextId + k) s := by
  cases e with
  | pin _ => intro h; cases h
  | port n _ =>
    obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf).declared (FanNativeWires.end_of_wire hw)
    have hlt := g.lt_nextId_of_mem hm
    intro h; have := (Endpoint.port.inj h).1; omega

private theorem two_pow_ge_succ (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega


private theorem FrozenTower.root_mem {r : RefState} {k rootId minCut : Nat} {ext : Endpoint} {S : List Nat}
    (h : FrozenTower r k ext rootId S minCut) :
    rootId ∈ S ∧ r.net.HasWire ext (.port rootId 0) := by
  cases h with
  | base hId => exact ⟨by simp, hId.root⟩
  | step _ hL _ _ _ _ _ _ _ => exact ⟨by simp, hL.wOut⟩

private theorem FrozenTower.mem_nodes {r : RefState} {k rootId minCut : Nat} {ext : Endpoint} {S : List Nat}
    (h : FrozenTower r k ext rootId S minCut) :
    ∀ m ∈ S, ∃ tg, (m, tg) ∈ r.net.nodes := by
  induction h with
  | base hId =>
    intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact ⟨.lam, hId.node⟩
  | step _ hL _ _ _ _ _ _ _ ih =>
    intro m hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | rfl | rfl | hS
    · exact ⟨.lapp, hL.nodeA⟩
    · exact ⟨.lam, hL.nodeL⟩
    · exact ⟨.lapp, hL.nodeB⟩
    · exact ⟨.dupNeg, hL.nodeF⟩
    · exact ih m hS

private theorem FrozenTower.transport {r u : RefState} {k rootId minCut : Nat} {ext ext' : Endpoint} {S : List Nat}
    (h : FrozenTower r k ext rootId S minCut)
    (hRoot : u.net.HasWire ext' (.port rootId 0))
    (hNodes : ∀ m tg, m ∈ S → (m, tg) ∈ r.net.nodes → (m, tg) ∈ u.net.nodes)
    (hWires : ∀ m₁ s₁ m₂ s₂, m₁ ∈ S → m₂ ∈ S → r.net.HasWire (.port m₁ s₁) (.port m₂ s₂) →
      u.net.HasWire (.port m₁ s₁) (.port m₂ s₂))
    (hReq : ∀ m, m ∈ S → requestAt u m = requestAt r m) :
    FrozenTower u k ext' rootId S minCut := by
  induction h generalizing ext' with
  | @base _ lamId _ hId =>
    exact .base ⟨hNodes lamId .lam (by simp) hId.node, hRoot,
      hWires lamId 1 lamId 2 (by simp) (by simp) hId.loop⟩
  | @step _ _ a l b f subRoot _ S df hL haS hlS hbS hdS hReqF hCut hT ih =>
    have hSubRootMem : subRoot ∈ S := hT.root_mem.1
    have hSubRootW : u.net.HasWire (.port a 1) (.port subRoot 0) :=
      hWires a 1 subRoot 0 (by simp) (by simp [hSubRootMem]) hT.root_mem.2
    have hL' : FrozenDLayer u.net a l b f ext' :=
      ⟨hL.distinct,
       hNodes a .lapp (by simp) hL.nodeA,
       hNodes l .lam (by simp) hL.nodeL,
       hNodes b .lapp (by simp) hL.nodeB,
       hNodes f .dupNeg (by simp) hL.nodeF,
       hRoot,
       hWires a 2 l 0 (by simp) (by simp) hL.wFn,
       hWires l 2 b 0 (by simp) (by simp) hL.wBody,
       hWires l 1 f 0 (by simp) (by simp) hL.wBind,
       hWires f 1 b 2 (by simp) (by simp) hL.wUse1,
       hWires f 2 b 1 (by simp) (by simp) hL.wUse2⟩
    exact .step df hL' haS hlS hbS hdS ((hReq f (by simp)).trans hReqF) hCut
      (ih hSubRootW
        (fun m tg hm => hNodes m tg (by simp [hm]))
        (fun m₁ s₁ m₂ s₂ h1 h2 => hWires m₁ s₁ m₂ s₂ (by simp [h1]) (by simp [h2]))
        (fun m hm => hReq m (by simp [hm])))

/-- **2-Step Base Copy Gadget**: copying a bare `idTerm` through `(d, .dupNeg)` in 2 steps (`lam×dupNeg`, `ANN`). -/
private theorem copy_bare_id_gadget {A : Placement} {t : Term} {fs0 : List Frame} {r : RefState}
    {d lamId : Nat} {out₁ out₂ : Endpoint} {descD : ResidualRequests.Descriptor} (ct : t.Closed)
    (tr0 : Trace (RefFire compareRequests) fs0 (refInit A t) r)
    (hNodeD : (d, Tag.dupNeg) ∈ r.net.nodes)
    (hReqD : requestAt r d = some descD)
    (hId : BareId r.net lamId (.port d 0))
    (hW1 : r.net.HasWire (.port d 1) out₁)
    (hW2 : r.net.HasWire (.port d 2) out₂)
    (hAway1 : out₁.awayList [d, lamId]) (hAway2 : out₂.awayList [d, lamId]) :
    ∃ fs u lam₁ lam₂,
      Trace (RefFire compareRequests) fs r u ∧
      actionStats (fs.map Frame.action) = ⟨2, 0, 0, 1, 0, 0, 0⟩ ∧
      lam₁ ≠ lam₂ ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [d, lamId] → m < lam₁ ∧ m < lam₂) ∧
      BareId u.net lam₁ out₁ ∧
      BareId u.net lam₂ out₂ ∧
      (∀ m tg, (m, tg) ∈ u.net.nodes ↔
        (m = lam₁ ∧ tg = .lam) ∨ (m = lam₂ ∧ tg = .lam) ∨ ((m, tg) ∈ r.net.nodes ∧ m ∉ [d, lamId])) ∧
      (∀ x y, r.net.HasWire x y → x.awayList [d, lamId] → y.awayList [d, lamId] → u.net.HasWire x y) ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [d, lamId] → requestAt u m = requestAt r m) := by
  have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
  have hNe : lamId ≠ d := node_ne_of_tag_ne wfr hId.node hNodeD (by decide)
  -- Step 1: lam × dupNeg (lamId with d)
  have hAct1 : ActiveAt nativeSignature r.net lamId d .lam .dupNeg :=
    ⟨hNe, hId.node, hNodeD, rfl, rfl, hId.root.symm⟩
  have hRhs1 : nativeRhs (compareRequests r lamId d) .lam .dupNeg =
      some ⟨[(0, .lam), (1, .lam), (2, .dupPos), (3, .dupNeg)],
            [(.pin 2, .port 0 0), (.pin 3, .port 1 0),
             (.pin 0, .port 2 0), (.pin 1, .port 3 0),
             (.port 0 1, .port 2 1), (.port 0 2, .port 3 1),
             (.port 1 1, .port 2 2), (.port 1 2, .port 3 2)]⟩ := by
    cases compareRequests r lamId d <;> rfl
  let B := r.net.nextId
  let s1 := RefFire.fire (oracle := compareRequests) hAct1 hRhs1
  let r1 := fireTarget s1
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := s1.wellFormed wfr
  have hTyp1 := nativeRhs_valid .lam .dupNeg _ _ hRhs1
  have tr1 : Trace (RefFire compareRequests) (fs0 ++ [_]) (refInit A t) r1 := trace_append tr0 (.cons s1 .nil)
  have hB0 : (B + 0, Tag.lam) ∈ r1.net.nodes := contract_hasNode_new (by simp)
  have hB1 : (B + 1, Tag.lam) ∈ r1.net.nodes := contract_hasNode_new (by simp)
  have hB2 : (B + 2, Tag.dupPos) ∈ r1.net.nodes := contract_hasNode_new (by simp)
  have hB3 : (B + 3, Tag.dupNeg) ∈ r1.net.nodes := contract_hasNode_new (by simp)
  have hOut1_1 : r1.net.HasWire out₁ (.port (B + 0) 0) :=
    contract_hasWire_boundary wfr hAct1 hTyp1 (hAway1.away_of_awayList (by simp) (by simp))
      (by simp [oldEnd, nativeSignature, Tag.aux, hNe.symm]; rfl) hW1.symm (.inl (by simp))
  have hOut2_1 : r1.net.HasWire out₂ (.port (B + 1) 0) :=
    contract_hasWire_boundary wfr hAct1 hTyp1 (hAway2.away_of_awayList (by simp) (by simp))
      (by simp [oldEnd, nativeSignature, Tag.aux, hNe.symm]; rfl) hW2.symm (.inl (by simp))
  have hW23 : r1.net.HasWire (.port (B + 2) 0) (.port (B + 3) 0) :=
    contract_hasWire_self_pass wfr hAct1 hTyp1 (by decide)
      (by simp [oldEnd]; rfl) (by simp [oldEnd]; rfl) hId.loop (.inl (by simp)) (.inl (by simp))
  have hG01 : r1.net.HasWire (.port (B + 0) 1) (.port (B + 2) 1) :=
    contract_internal_wire nativeSignature r.net lamId d .lam .dupNeg (.inl (by simp))
  have hG02 : r1.net.HasWire (.port (B + 0) 2) (.port (B + 3) 1) :=
    contract_internal_wire nativeSignature r.net lamId d .lam .dupNeg (.inl (by simp))
  have hG11 : r1.net.HasWire (.port (B + 1) 1) (.port (B + 2) 2) :=
    contract_internal_wire nativeSignature r.net lamId d .lam .dupNeg (.inl (by simp))
  have hG12 : r1.net.HasWire (.port (B + 1) 2) (.port (B + 3) 2) :=
    contract_internal_wire nativeSignature r.net lamId d .lam .dupNeg (.inl (by simp))
  have hReqB2 : requestAt r1 (B + 2) = some descD.asFront := by
    rw [requestAt_step ct tr0 s1 (B + 2)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B, show ¬ B + 2 < B by omega, hReqD]
  have hReqB3 : requestAt r1 (B + 3) = some descD.asFront := by
    rw [requestAt_step ct tr0 s1 (B + 3)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B, show ¬ B + 3 < B by omega, hReqD]
  -- Step 2: ANN (B+2 with B+3)
  have hCmp2 : compareRequests r1 (B + 2) (B + 3) = true := compareRequests_eq_true_of_same hReqB2 hReqB3
  have hAct2 : ActiveAt nativeSignature r1.net (B + 2) (B + 3) .dupPos .dupNeg :=
    ⟨by omega, hB2, hB3, rfl, rfl, hW23⟩
  have hRhs2 : nativeRhs (compareRequests r1 (B + 2) (B + 3)) .dupPos .dupNeg =
      some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by
    rw [hCmp2]; rfl
  let s2 := RefFire.fire (oracle := compareRequests) hAct2 hRhs2
  let r2 := fireTarget s2
  have hTyp2 := nativeRhs_valid .dupPos .dupNeg _ _ hRhs2
  have hB0_2 : (B + 0, Tag.lam) ∈ r2.net.nodes := contract_hasNode_old hB0 (by omega) (by omega)
  have hB1_2 : (B + 1, Tag.lam) ∈ r2.net.nodes := contract_hasNode_old hB1 (by omega) (by omega)
  have hOut1_2 : r2.net.HasWire out₁ (.port (B + 0) 0) :=
    contract_hasWire_old hOut1_1 (away_fresh_of_wire wfr hW1.symm 2 3) ⟨by omega, by omega⟩
  have hOut2_2 : r2.net.HasWire out₂ (.port (B + 1) 0) :=
    contract_hasWire_old hOut2_1 (away_fresh_of_wire wfr hW2.symm 2 3) ⟨by omega, by omega⟩
  have hLoop0 : r2.net.HasWire (.port (B + 0) 1) (.port (B + 0) 2) :=
    contract_hasWire_pass wf1 hAct2 hTyp2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by simp)
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux]; rfl)
      hG01 hG02 (.inl (by simp))
  have hLoop1 : r2.net.HasWire (.port (B + 1) 1) (.port (B + 1) 2) :=
    contract_hasWire_pass wf1 hAct2 hTyp2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by simp)
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux]; rfl)
      hG11 hG12 (.inl (by simp))
  refine ⟨_, r2, B + 0, B + 1, .cons s1 (.cons s2 .nil), ?_, by omega, ?_,
    ⟨hB0_2, hOut1_2, hLoop0⟩, ⟨hB1_2, hOut2_2, hLoop1⟩, ?_, ?_, ?_⟩
  · have hA1 : (frameOf compareRequests r lamId d .lam .dupNeg).action = actionOf .lam .dupNeg false := by simp [frameOf, actionOf]
    have hA2 : (frameOf compareRequests r1 (B + 2) (B + 3) .dupPos .dupNeg).action = actionOf .dupPos .dupNeg true := by
      simp [frameOf, actionOf, hCmp2]
    simp only [List.map_cons, List.map_nil, hA1, hA2]; decide
  · intro m tg hm _; have hlt := r.net.lt_nextId_of_mem hm; exact ⟨by omega, by omega⟩
  · intro m tg
    rw [contract_node_iff, contract_node_iff]
    simp only [List.not_mem_nil, false_and, exists_false, or_false, List.mem_cons, Prod.mk.injEq, not_or]
    constructor
    · rintro ⟨⟨hm, hml, hmd⟩ | ⟨k, hk, rfl⟩, hne2, hne3⟩
      · exact .inr (.inr ⟨hm, hmd, hml⟩)
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact False.elim (hne2 rfl)
        · exact False.elim (hne3 rfl)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hm, hmd, hml⟩)
      · exact ⟨.inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩, by omega, by omega⟩
      · exact ⟨.inr ⟨1, .inr (.inl ⟨rfl, rfl⟩), rfl⟩, by omega, by omega⟩
      · have hlt := r.net.lt_nextId_of_mem hm
        exact ⟨.inl ⟨hm, hml, hmd⟩, by omega, by omega⟩
  · intro x y hxy hx hy
    have hxy1 : r1.net.HasWire x y :=
      contract_hasWire_old hxy (hx.away_of_awayList (by simp) (by simp)) (hy.away_of_awayList (by simp) (by simp))
    exact contract_hasWire_old hxy1 (away_fresh_of_wire wfr hxy 2 3) (away_fresh_of_wire wfr hxy.symm 2 3)
  · intro m tg hm hNot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    have hlt : m < B := r.net.lt_nextId_of_mem hm
    have hm1 : (m, tg) ∈ r1.net.nodes := contract_hasNode_old hm hNot.2 hNot.1
    have hlt1 := r1.net.lt_nextId_of_mem hm1
    rw [requestAt_old ct tr1 s2 hlt1 (ne_of_lt_add hlt) (ne_of_lt_add hlt),
        requestAt_old ct tr0 s1 hlt hNot.2 hNot.1]

/-- **First 3 Steps of Frozen `D`-Layer Copy (`lapp×dupNeg`, `lam×dupNeg`, `lapp×dupNeg`)**:
    splits the `lapp`, `lam`, and `lapp` nodes of a frozen `D`-layer, leaving `(df, f, du₁, du₂)`
    ready for the 3-step `COMM + 2 ANN` resolution in `copy_frozen_layer_half2`. -/
private theorem copy_frozen_layer_half1 {A : Placement} {t : Term} {fs0 : List Frame} {r : RefState}
    {d a l b f : Nat} {out₁ out₂ subEnd : Endpoint} {descD descF : ResidualRequests.Descriptor} (ct : t.Closed)
    (tr0 : Trace (RefFire compareRequests) fs0 (refInit A t) r)
    (hNodeD : (d, Tag.dupNeg) ∈ r.net.nodes)
    (hReqD : requestAt r d = some descD)
    (hLayer : FrozenDLayer r.net a l b f (.port d 0))
    (hReqF : requestAt r f = some descF)
    (hDNot : d ∉ [a, l, b, f])
    (hW1 : r.net.HasWire (.port d 1) out₁)
    (hW2 : r.net.HasWire (.port d 2) out₂)
    (hWSub : r.net.HasWire (.port a 1) subEnd)
    (hAway1 : out₁.awayList [d, a, l, b, f])
    (hAway2 : out₂.awayList [d, a, l, b, f])
    (hAwaySub : subEnd.awayList [d, a, l, b, f]) :
    ∃ fs u B1 B2 B3,
      Trace (RefFire compareRequests) fs r u ∧
      actionStats (fs.map Frame.action) = ⟨3, 0, 0, 0, 0, 2, 0⟩ ∧
      B1 + 3 < B2 ∧ B2 + 3 < B3 ∧
      f < B1 ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m < B1) ∧
      (f, Tag.dupNeg) ∈ u.net.nodes ∧
      (B1 + 0, Tag.lapp) ∈ u.net.nodes ∧ (B1 + 1, Tag.lapp) ∈ u.net.nodes ∧ (B1 + 2, Tag.dupNeg) ∈ u.net.nodes ∧
      (B2 + 0, Tag.lam) ∈ u.net.nodes ∧ (B2 + 1, Tag.lam) ∈ u.net.nodes ∧ (B2 + 2, Tag.dupPos) ∈ u.net.nodes ∧
      (B3 + 0, Tag.lapp) ∈ u.net.nodes ∧ (B3 + 1, Tag.lapp) ∈ u.net.nodes ∧
      (B3 + 2, Tag.dupNeg) ∈ u.net.nodes ∧ (B3 + 3, Tag.dupNeg) ∈ u.net.nodes ∧
      requestAt u f = some descF ∧
      requestAt u (B1 + 2) = some descD.asFront ∧
      requestAt u (B2 + 2) = some descD.asFront ∧
      requestAt u (B3 + 2) = some descD.asFront ∧
      requestAt u (B3 + 3) = some descD.asFront ∧
      u.net.HasWire out₁ (.port (B1 + 0) 0) ∧ u.net.HasWire out₂ (.port (B1 + 1) 0) ∧
      u.net.HasWire subEnd (.port (B1 + 2) 0) ∧
      u.net.HasWire (.port (B1 + 0) 1) (.port (B1 + 2) 1) ∧ u.net.HasWire (.port (B1 + 1) 1) (.port (B1 + 2) 2) ∧
      u.net.HasWire (.port (B1 + 0) 2) (.port (B2 + 0) 0) ∧ u.net.HasWire (.port (B1 + 1) 2) (.port (B2 + 1) 0) ∧
      u.net.HasWire (.port (B2 + 0) 2) (.port (B3 + 0) 0) ∧ u.net.HasWire (.port (B2 + 1) 2) (.port (B3 + 1) 0) ∧
      u.net.HasWire (.port f 0) (.port (B2 + 2) 0) ∧
      u.net.HasWire (.port (B2 + 0) 1) (.port (B2 + 2) 1) ∧ u.net.HasWire (.port (B2 + 1) 1) (.port (B2 + 2) 2) ∧
      u.net.HasWire (.port f 1) (.port (B3 + 3) 0) ∧ u.net.HasWire (.port f 2) (.port (B3 + 2) 0) ∧
      u.net.HasWire (.port (B3 + 0) 1) (.port (B3 + 2) 1) ∧ u.net.HasWire (.port (B3 + 0) 2) (.port (B3 + 3) 1) ∧
      u.net.HasWire (.port (B3 + 1) 1) (.port (B3 + 2) 2) ∧ u.net.HasWire (.port (B3 + 1) 2) (.port (B3 + 3) 2) ∧
      (∀ m tg, (m, tg) ∈ u.net.nodes →
        m ∈ [B1 + 0, B1 + 1, B1 + 2, B2 + 0, B2 + 1, B2 + 2, B3 + 0, B3 + 1, B3 + 2, B3 + 3] ∨
        ((m, tg) ∈ r.net.nodes ∧ m ∉ [d, a, l, b])) ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [d, a, l, b] → (m, tg) ∈ u.net.nodes) ∧
      (∀ x y, r.net.HasWire x y → x.awayList [d, a, l, b] → y.awayList [d, a, l, b] → u.net.HasWire x y) ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [d, a, l, b] → requestAt u m = requestAt r m) := by
  have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
  have ⟨hAL, hAB, hAF, hLB, hLF, hBF⟩ := hLayer.distinct
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hDNot
  obtain ⟨hDA, hDL, hDB, hDF⟩ : d ≠ a ∧ d ≠ l ∧ d ≠ b ∧ d ≠ f := hDNot
  -- Step 1: lapp × dupNeg (a with d)
  have hAct1 : ActiveAt nativeSignature r.net a d .lapp .dupNeg :=
    ⟨hDA.symm, hLayer.nodeA, hNodeD, rfl, rfl, hLayer.wOut.symm⟩
  have hRhs1 : nativeRhs (compareRequests r a d) .lapp .dupNeg =
      some ⟨[(0, .lapp), (1, .lapp), (2, .dupNeg), (3, .dupNeg)],
            [(.pin 2, .port 0 0), (.pin 3, .port 1 0),
             (.pin 0, .port 2 0), (.pin 1, .port 3 0),
             (.port 0 1, .port 2 1), (.port 0 2, .port 3 1),
             (.port 1 1, .port 2 2), (.port 1 2, .port 3 2)]⟩ := by
    cases compareRequests r a d <;> rfl
  let B1 := r.net.nextId
  have hLtB1_l : l < B1 := r.net.lt_nextId_of_mem hLayer.nodeL
  have hLtB1_b : b < B1 := r.net.lt_nextId_of_mem hLayer.nodeB
  have hLtB1_f : f < B1 := r.net.lt_nextId_of_mem hLayer.nodeF
  obtain ⟨r1, s1, hNet1⟩ := step_intro (o := compareRequests) hAct1 hRhs1
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := s1.wellFormed wfr
  have hTyp1 := nativeRhs_valid .lapp .dupNeg _ _ hRhs1
  obtain ⟨fs1', tr1⟩ : ∃ fs1', Trace (RefFire compareRequests) fs1' (refInit A t) r1 :=
    ⟨_, trace_append tr0 (.cons s1 .nil)⟩
  have hL_1 : (l, Tag.lam) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hLayer.nodeL hAL.symm hDL.symm
  have hB_1 : (b, Tag.lapp) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hLayer.nodeB hAB.symm hDB.symm
  have hF_1 : (f, Tag.dupNeg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hLayer.nodeF hAF.symm hDF.symm
  have hReqF_1 : requestAt r1 f = some descF :=
    (requestAt_old ct tr0 s1 hLtB1_f hAF.symm hDF.symm).trans hReqF
  have hA1_1 : (B1 + 0, Tag.lapp) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_new (by simp)
  have hA2_1 : (B1 + 1, Tag.lapp) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_new (by simp)
  have hDSub_1 : (B1 + 2, Tag.dupNeg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_new (by simp)
  have hDLam_1 : (B1 + 3, Tag.dupNeg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_new (by simp)
  have hReqDSub_1 : requestAt r1 (B1 + 2) = some descD.asFront := by
    rw [requestAt_step ct tr0 s1 (B1 + 2)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B1, not_add_lt, hReqD]
  have hReqDLam_1 : requestAt r1 (B1 + 3) = some descD.asFront := by
    rw [requestAt_step ct tr0 s1 (B1 + 3)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B1, not_add_lt, hReqD]
  have hOut1_1 : r1.net.HasWire out₁ (.port (B1 + 0) 0) :=
    hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 (hAway1.away_of_awayList (by simp) (by simp))
      (by simp [oldEnd, nativeSignature, Tag.aux, hDA]; rfl) hW1.symm (.inl (by simp))
  have hOut2_1 : r1.net.HasWire out₂ (.port (B1 + 1) 0) :=
    hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 (hAway2.away_of_awayList (by simp) (by simp))
      (by simp [oldEnd, nativeSignature, Tag.aux, hDA]; rfl) hW2.symm (.inl (by simp))
  have hSub_1 : r1.net.HasWire subEnd (.port (B1 + 2) 0) :=
    hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 (hAwaySub.away_of_awayList (by simp) (by simp))
      (by simp [oldEnd]; rfl) hWSub.symm (.inl (by simp))
  have hLam_1 : r1.net.HasWire (.port l 0) (.port (B1 + 3) 0) :=
    hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 ⟨hAL.symm, hDL.symm⟩
      (by simp [oldEnd]; rfl) hLayer.wFn.symm (.inl (by simp))
  have hSubA1_1 : r1.net.HasWire (.port (B1 + 0) 1) (.port (B1 + 2) 1) :=
    hNet1.symm ▸ contract_internal_wire nativeSignature r.net a d .lapp .dupNeg (.inl (by simp))
  have hLamA1_1 : r1.net.HasWire (.port (B1 + 0) 2) (.port (B1 + 3) 1) :=
    hNet1.symm ▸ contract_internal_wire nativeSignature r.net a d .lapp .dupNeg (.inl (by simp))
  have hSubA2_1 : r1.net.HasWire (.port (B1 + 1) 1) (.port (B1 + 2) 2) :=
    hNet1.symm ▸ contract_internal_wire nativeSignature r.net a d .lapp .dupNeg (.inl (by simp))
  have hLamA2_1 : r1.net.HasWire (.port (B1 + 1) 2) (.port (B1 + 3) 2) :=
    hNet1.symm ▸ contract_internal_wire nativeSignature r.net a d .lapp .dupNeg (.inl (by simp))
  have hWBody_1 : r1.net.HasWire (.port l 2) (.port b 0) :=
    hNet1.symm ▸ contract_hasWire_old hLayer.wBody ⟨hAL.symm, hDL.symm⟩ ⟨hAB.symm, hDB.symm⟩
  have hWBind_1 : r1.net.HasWire (.port l 1) (.port f 0) :=
    hNet1.symm ▸ contract_hasWire_old hLayer.wBind ⟨hAL.symm, hDL.symm⟩ ⟨hAF.symm, hDF.symm⟩
  have hWUse1_1 : r1.net.HasWire (.port f 1) (.port b 2) :=
    hNet1.symm ▸ contract_hasWire_old hLayer.wUse1 ⟨hAF.symm, hDF.symm⟩ ⟨hAB.symm, hDB.symm⟩
  have hWUse2_1 : r1.net.HasWire (.port f 2) (.port b 1) :=
    hNet1.symm ▸ contract_hasWire_old hLayer.wUse2 ⟨hAF.symm, hDF.symm⟩ ⟨hAB.symm, hDB.symm⟩
  -- Step 2: lam × dupNeg (l with B1+3)
  have hAct2 : ActiveAt nativeSignature r1.net l (B1 + 3) .lam .dupNeg :=
    ⟨ne_of_lt_add hLtB1_l, hL_1, hDLam_1, rfl, rfl, hLam_1⟩
  have hRhs2 : nativeRhs (compareRequests r1 l (B1 + 3)) .lam .dupNeg =
      some ⟨[(0, .lam), (1, .lam), (2, .dupPos), (3, .dupNeg)],
            [(.pin 2, .port 0 0), (.pin 3, .port 1 0),
             (.pin 0, .port 2 0), (.pin 1, .port 3 0),
             (.port 0 1, .port 2 1), (.port 0 2, .port 3 1),
             (.port 1 1, .port 2 2), (.port 1 2, .port 3 2)]⟩ := by
    cases compareRequests r1 l (B1 + 3) <;> rfl
  let B2 := r1.net.nextId
  have hB1LtB2 : B1 + 3 < B2 := r1.net.lt_nextId_of_mem hDLam_1
  have hL12 : ∀ k ≤ 3, B1 + k < B2 := fun _ hk => add_lt_of_add3 hB1LtB2 hk
  have hLtB2_f : f < B2 := Nat.lt_trans hLtB1_f (Nat.lt_of_le_of_lt (Nat.le_add_right B1 3) hB1LtB2)
  have hLtB2_b : b < B2 := Nat.lt_trans hLtB1_b (Nat.lt_of_le_of_lt (Nat.le_add_right B1 3) hB1LtB2)
  obtain ⟨r2, s2, hNet2⟩ := step_intro (o := compareRequests) hAct2 hRhs2
  have wf2 : r2.net.WellFormed nativeSignature [.neg] := s2.wellFormed wf1
  have hTyp2 := nativeRhs_valid .lam .dupNeg _ _ hRhs2
  obtain ⟨fs2', tr2⟩ : ∃ fs2', Trace (RefFire compareRequests) fs2' (refInit A t) r2 :=
    ⟨_, trace_append tr1 (.cons s2 .nil)⟩
  have hB_2 : (b, Tag.lapp) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hB_1 hLB.symm (ne_of_lt_add hLtB1_b)
  have hF_2 : (f, Tag.dupNeg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hF_1 hLF.symm (ne_of_lt_add hLtB1_f)
  have hA1_2 : (B1 + 0, Tag.lapp) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hA1_1 (add_ne_of_lt hLtB1_l) (add_ne_add_iff (by decide))
  have hA2_2 : (B1 + 1, Tag.lapp) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hA2_1 (add_ne_of_lt hLtB1_l) (add_ne_add_iff (by decide))
  have hDSub_2 : (B1 + 2, Tag.dupNeg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hDSub_1 (add_ne_of_lt hLtB1_l) (add_ne_add_iff (by decide))
  have hL1_2 : (B2 + 0, Tag.lam) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hL2_2 : (B2 + 1, Tag.lam) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hDF_2 : (B2 + 2, Tag.dupPos) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hDB_2 : (B2 + 3, Tag.dupNeg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hReqF_2 : requestAt r2 f = some descF :=
    (requestAt_old ct tr1 s2 hLtB2_f hLF.symm (ne_of_lt_add hLtB1_f)).trans hReqF_1
  have hReqDSub_2 : requestAt r2 (B1 + 2) = some descD.asFront :=
    (requestAt_old ct tr1 s2 (hL12 2 (by decide)) (add_ne_of_lt hLtB1_l) (add_ne_add_iff (by decide))).trans hReqDSub_1
  have hReqDF_2 : requestAt r2 (B2 + 2) = some descD.asFront := by
    rw [requestAt_step ct tr1 s2 (B2 + 2)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B2, not_add_lt, hReqDLam_1, ResidualRequests.Descriptor.asFront]
  have hReqDB_2 : requestAt r2 (B2 + 3) = some descD.asFront := by
    rw [requestAt_step ct tr1 s2 (B2 + 3)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B2, not_add_lt, hReqDLam_1, ResidualRequests.Descriptor.asFront]
  have hOut1_2 : r2.net.HasWire out₁ (.port (B1 + 0) 0) :=
    hNet2.symm ▸ contract_hasWire_old hOut1_1
      (away_combine (away_of_mem_awayList hAway1 (by simp)) (away_fresh_of_wire wfr hW1.symm 3 3))
      ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩
  have hOut2_2 : r2.net.HasWire out₂ (.port (B1 + 1) 0) :=
    hNet2.symm ▸ contract_hasWire_old hOut2_1
      (away_combine (away_of_mem_awayList hAway2 (by simp)) (away_fresh_of_wire wfr hW2.symm 3 3))
      ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩
  have hSub_2 : r2.net.HasWire subEnd (.port (B1 + 2) 0) :=
    hNet2.symm ▸ contract_hasWire_old hSub_1
      (away_combine (away_of_mem_awayList hAwaySub (by simp)) (away_fresh_of_wire wfr hWSub.symm 3 3))
      ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩
  have hSubA1_2 : r2.net.HasWire (.port (B1 + 0) 1) (.port (B1 + 2) 1) :=
    hNet2.symm ▸ contract_hasWire_old hSubA1_1 ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩ ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩
  have hSubA2_2 : r2.net.HasWire (.port (B1 + 1) 1) (.port (B1 + 2) 2) :=
    hNet2.symm ▸ contract_hasWire_old hSubA2_1 ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩ ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩
  have hWUse1_2 : r2.net.HasWire (.port f 1) (.port b 2) :=
    hNet2.symm ▸ contract_hasWire_old hWUse1_1 ⟨hLF.symm, ne_of_lt_add hLtB1_f⟩ ⟨hLB.symm, ne_of_lt_add hLtB1_b⟩
  have hWUse2_2 : r2.net.HasWire (.port f 2) (.port b 1) :=
    hNet2.symm ▸ contract_hasWire_old hWUse2_1 ⟨hLF.symm, ne_of_lt_add hLtB1_f⟩ ⟨hLB.symm, ne_of_lt_add hLtB1_b⟩
  have hFn1_2 : r2.net.HasWire (.port (B1 + 0) 2) (.port (B2 + 0) 0) :=
    hNet2.symm ▸ contract_hasWire_boundary wf1 hAct2 hTyp2 ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩
      (by simp [oldEnd, nativeSignature, Tag.aux, add_ne_of_lt hLtB1_l]; rfl) hLamA1_1 (.inl (by simp))
  have hFn2_2 : r2.net.HasWire (.port (B1 + 1) 2) (.port (B2 + 1) 0) :=
    hNet2.symm ▸ contract_hasWire_boundary wf1 hAct2 hTyp2 ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩
      (by simp [oldEnd, nativeSignature, Tag.aux, add_ne_of_lt hLtB1_l]; rfl) hLamA2_1 (.inl (by simp))
  have hWF_2 : r2.net.HasWire (.port f 0) (.port (B2 + 2) 0) :=
    hNet2.symm ▸ contract_hasWire_boundary wf1 hAct2 hTyp2 ⟨hLF.symm, ne_of_lt_add hLtB1_f⟩
      (by simp [oldEnd]; rfl) hWBind_1.symm (.inl (by simp))
  have hWB_2 : r2.net.HasWire (.port b 0) (.port (B2 + 3) 0) :=
    hNet2.symm ▸ contract_hasWire_boundary wf1 hAct2 hTyp2 ⟨hLB.symm, ne_of_lt_add hLtB1_b⟩
      (by simp [oldEnd]; rfl) hWBody_1.symm (.inl (by simp))
  have hL1DF_2 : r2.net.HasWire (.port (B2 + 0) 1) (.port (B2 + 2) 1) :=
    hNet2.symm ▸ contract_internal_wire nativeSignature r1.net l (B1 + 3) .lam .dupNeg (.inl (by simp))
  have hL1DB_2 : r2.net.HasWire (.port (B2 + 0) 2) (.port (B2 + 3) 1) :=
    hNet2.symm ▸ contract_internal_wire nativeSignature r1.net l (B1 + 3) .lam .dupNeg (.inl (by simp))
  have hL2DF_2 : r2.net.HasWire (.port (B2 + 1) 1) (.port (B2 + 2) 2) :=
    hNet2.symm ▸ contract_internal_wire nativeSignature r1.net l (B1 + 3) .lam .dupNeg (.inl (by simp))
  have hL2DB_2 : r2.net.HasWire (.port (B2 + 1) 2) (.port (B2 + 3) 2) :=
    hNet2.symm ▸ contract_internal_wire nativeSignature r1.net l (B1 + 3) .lam .dupNeg (.inl (by simp))
  -- Step 3: lapp × dupNeg (b with B2+3)
  have hAct3 : ActiveAt nativeSignature r2.net b (B2 + 3) .lapp .dupNeg :=
    ⟨ne_of_lt_add hLtB2_b, hB_2, hDB_2, rfl, rfl, hWB_2⟩
  have hRhs3 : nativeRhs (compareRequests r2 b (B2 + 3)) .lapp .dupNeg =
      some ⟨[(0, .lapp), (1, .lapp), (2, .dupNeg), (3, .dupNeg)],
            [(.pin 2, .port 0 0), (.pin 3, .port 1 0),
             (.pin 0, .port 2 0), (.pin 1, .port 3 0),
             (.port 0 1, .port 2 1), (.port 0 2, .port 3 1),
             (.port 1 1, .port 2 2), (.port 1 2, .port 3 2)]⟩ := by
    cases compareRequests r2 b (B2 + 3) <;> rfl
  let B3 := r2.net.nextId
  have hB2LtB3 : B2 + 3 < B3 := r2.net.lt_nextId_of_mem hDB_2
  have hL23 : ∀ k ≤ 3, B2 + k < B3 := fun _ hk => add_lt_of_add3 hB2LtB3 hk
  have hB1LtB3 : B1 + 3 < B3 := Nat.lt_trans hB1LtB2 (Nat.lt_of_le_of_lt (Nat.le_add_right B2 3) hB2LtB3)
  have hL13 : ∀ k ≤ 3, B1 + k < B3 := fun _ hk => add_lt_of_add3 hB1LtB3 hk
  have hLtB3_f : f < B3 := Nat.lt_trans hLtB2_f (Nat.lt_of_le_of_lt (Nat.le_add_right B2 3) hB2LtB3)
  obtain ⟨r3, s3, hNet3⟩ := step_intro (o := compareRequests) hAct3 hRhs3
  have hTyp3 := nativeRhs_valid .lapp .dupNeg _ _ hRhs3
  refine ⟨_, r3, B1, B2, B3, .cons s1 (.cons s2 (.cons s3 .nil)), ?_, hB1LtB2, hB2LtB3, hLtB1_f,
    fun m tg hm => r.net.lt_nextId_of_mem hm,
    hNet3.symm ▸ contract_hasNode_old hF_2 hBF.symm (ne_of_lt_add hLtB2_f),
    hNet3.symm ▸ contract_hasNode_old hA1_2 (add_ne_of_lt hLtB1_b) (ne_of_lt_add (hL12 0 (by decide))),
    hNet3.symm ▸ contract_hasNode_old hA2_2 (add_ne_of_lt hLtB1_b) (ne_of_lt_add (hL12 1 (by decide))),
    hNet3.symm ▸ contract_hasNode_old hDSub_2 (add_ne_of_lt hLtB1_b) (ne_of_lt_add (hL12 2 (by decide))),
    hNet3.symm ▸ contract_hasNode_old hL1_2 (add_ne_of_lt hLtB2_b) (add_ne_add_iff (by decide)),
    hNet3.symm ▸ contract_hasNode_old hL2_2 (add_ne_of_lt hLtB2_b) (add_ne_add_iff (by decide)),
    hNet3.symm ▸ contract_hasNode_old hDF_2 (add_ne_of_lt hLtB2_b) (add_ne_add_iff (by decide)),
    hNet3.symm ▸ contract_hasNode_new (by simp),
    hNet3.symm ▸ contract_hasNode_new (by simp),
    hNet3.symm ▸ contract_hasNode_new (by simp),
    hNet3.symm ▸ contract_hasNode_new (by simp),
    (requestAt_old ct tr2 s3 hLtB3_f hBF.symm (ne_of_lt_add hLtB2_f)).trans hReqF_2,
    (requestAt_old ct tr2 s3 (hL13 2 (by decide)) (add_ne_of_lt hLtB1_b) (ne_of_lt_add (hL12 2 (by decide)))).trans hReqDSub_2,
    (requestAt_old ct tr2 s3 (hL23 2 (by decide)) (add_ne_of_lt hLtB2_b) (add_ne_add_iff (by decide))).trans hReqDF_2,
    ?_, ?_,
    hNet3.symm ▸ contract_hasWire_old hOut1_2 (away_combine (away_of_mem_awayList hAway1 (by simp)) (away_fresh_of_wire wf1 hOut1_1 3 3)) ⟨add_ne_of_lt hLtB1_b, ne_of_lt_add (hL12 0 (by decide))⟩,
    hNet3.symm ▸ contract_hasWire_old hOut2_2 (away_combine (away_of_mem_awayList hAway2 (by simp)) (away_fresh_of_wire wf1 hOut2_1 3 3)) ⟨add_ne_of_lt hLtB1_b, ne_of_lt_add (hL12 1 (by decide))⟩,
    hNet3.symm ▸ contract_hasWire_old hSub_2 (away_combine (away_of_mem_awayList hAwaySub (by simp)) (away_fresh_of_wire wf1 hSub_1 3 3)) ⟨add_ne_of_lt hLtB1_b, ne_of_lt_add (hL12 2 (by decide))⟩,
    hNet3.symm ▸ contract_hasWire_old hSubA1_2 ⟨add_ne_of_lt hLtB1_b, ne_of_lt_add (hL12 0 (by decide))⟩ ⟨add_ne_of_lt hLtB1_b, ne_of_lt_add (hL12 2 (by decide))⟩,
    hNet3.symm ▸ contract_hasWire_old hSubA2_2 ⟨add_ne_of_lt hLtB1_b, ne_of_lt_add (hL12 1 (by decide))⟩ ⟨add_ne_of_lt hLtB1_b, ne_of_lt_add (hL12 2 (by decide))⟩,
    hNet3.symm ▸ contract_hasWire_old hFn1_2 ⟨add_ne_of_lt hLtB1_b, ne_of_lt_add (hL12 0 (by decide))⟩ ⟨add_ne_of_lt hLtB2_b, add_ne_add_iff (by decide)⟩,
    hNet3.symm ▸ contract_hasWire_old hFn2_2 ⟨add_ne_of_lt hLtB1_b, ne_of_lt_add (hL12 1 (by decide))⟩ ⟨add_ne_of_lt hLtB2_b, add_ne_add_iff (by decide)⟩,
    hNet3.symm ▸ contract_hasWire_boundary wf2 hAct3 hTyp3 ⟨add_ne_of_lt hLtB2_b, add_ne_add_iff (by decide)⟩ (by simp [oldEnd, nativeSignature, Tag.aux, add_ne_of_lt hLtB2_b]; rfl) hL1DB_2 (.inl (by simp)),
    hNet3.symm ▸ contract_hasWire_boundary wf2 hAct3 hTyp3 ⟨add_ne_of_lt hLtB2_b, add_ne_add_iff (by decide)⟩ (by simp [oldEnd, nativeSignature, Tag.aux, add_ne_of_lt hLtB2_b]; rfl) hL2DB_2 (.inl (by simp)),
    hNet3.symm ▸ contract_hasWire_old hWF_2 ⟨hBF.symm, ne_of_lt_add hLtB2_f⟩ ⟨add_ne_of_lt hLtB2_b, add_ne_add_iff (by decide)⟩,
    hNet3.symm ▸ contract_hasWire_old hL1DF_2 ⟨add_ne_of_lt hLtB2_b, add_ne_add_iff (by decide)⟩ ⟨add_ne_of_lt hLtB2_b, add_ne_add_iff (by decide)⟩,
    hNet3.symm ▸ contract_hasWire_old hL2DF_2 ⟨add_ne_of_lt hLtB2_b, add_ne_add_iff (by decide)⟩ ⟨add_ne_of_lt hLtB2_b, add_ne_add_iff (by decide)⟩,
    hNet3.symm ▸ contract_hasWire_boundary wf2 hAct3 hTyp3 ⟨hBF.symm, ne_of_lt_add hLtB2_f⟩ (by simp [oldEnd]; rfl) hWUse1_2 (.inl (by simp)),
    hNet3.symm ▸ contract_hasWire_boundary wf2 hAct3 hTyp3 ⟨hBF.symm, ne_of_lt_add hLtB2_f⟩ (by simp [oldEnd]; rfl) hWUse2_2 (.inl (by simp)),
    hNet3.symm ▸ contract_internal_wire nativeSignature r2.net b (B2 + 3) .lapp .dupNeg (.inl (by simp)),
    hNet3.symm ▸ contract_internal_wire nativeSignature r2.net b (B2 + 3) .lapp .dupNeg (.inl (by simp)),
    hNet3.symm ▸ contract_internal_wire nativeSignature r2.net b (B2 + 3) .lapp .dupNeg (.inl (by simp)),
    hNet3.symm ▸ contract_internal_wire nativeSignature r2.net b (B2 + 3) .lapp .dupNeg (.inl (by simp)),
    ?_, ?_, ?_, ?_⟩
  · have hA1 : (frameOf compareRequests r a d .lapp .dupNeg).action = actionOf .lapp .dupNeg false := by simp [frameOf, actionOf]
    have hA2 : (frameOf compareRequests r1 l (B1 + 3) .lam .dupNeg).action = actionOf .lam .dupNeg false := by simp [frameOf, actionOf]
    have hA3 : (frameOf compareRequests r2 b (B2 + 3) .lapp .dupNeg).action = actionOf .lapp .dupNeg false := by simp [frameOf, actionOf]
    simp only [List.map_cons, List.map_nil, hA1, hA2, hA3]; decide
  · rw [requestAt_step ct tr2 s3 (B3 + 2)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B3, not_add_lt, hReqDB_2, ResidualRequests.Descriptor.asFront]
  · rw [requestAt_step ct tr2 s3 (B3 + 3)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B3, not_add_lt, hReqDB_2, ResidualRequests.Descriptor.asFront]
  · intro m tg hm
    rw [hNet3, contract_node_iff] at hm
    rcases hm with ⟨hm2, hmb, hne23⟩ | ⟨k3, hk3, rfl⟩
    · rw [hNet2, contract_node_iff] at hm2
      rcases hm2 with ⟨hm1, hml, hne13⟩ | ⟨k2, hk2, rfl⟩
      · rw [hNet1, contract_node_iff] at hm1
        rcases hm1 with ⟨hm0, hma, hmd⟩ | ⟨k1, hk1, rfl⟩
        · exact .inr ⟨hm0, by simp [hmd, hma, hml, hmb]⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk1
          rcases hk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl (by simp [B1])
          · exact .inl (by simp [B1])
          · exact .inl (by simp [B1])
          · exact False.elim (hne13 rfl)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk2
        rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl (by simp [B2])
        · exact .inl (by simp [B2])
        · exact .inl (by simp [B2])
        · exact False.elim (hne23 rfl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk3
      rcases hk3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (by simp [B3])
      · exact .inl (by simp [B3])
      · exact .inl (by simp [B3])
      · exact .inl (by simp [B3])
  · intro m tg hm hNot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    have hlt1 : m < B1 := r.net.lt_nextId_of_mem hm
    have hlt2 : m < B2 := Nat.lt_trans hlt1 (Nat.lt_of_le_of_lt (Nat.le_add_right B1 3) hB1LtB2)
    have hm1 : (m, tg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hm hNot.2.1 hNot.1
    have hm2 : (m, tg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hm1 hNot.2.2.1 (ne_of_lt_add hlt1)
    exact hNet3.symm ▸ contract_hasNode_old hm2 hNot.2.2.2 (ne_of_lt_add hlt2)
  · intro x y hxy hx hy
    have hxy1 : r1.net.HasWire x y :=
      hNet1.symm ▸ contract_hasWire_old hxy (hx.away_of_awayList (by simp) (by simp)) (hy.away_of_awayList (by simp) (by simp))
    have hxy2 : r2.net.HasWire x y :=
      hNet2.symm ▸ contract_hasWire_old hxy1
        (away_combine (away_of_mem_awayList hx (by simp)) (away_fresh_of_wire wfr hxy 3 3))
        (away_combine (away_of_mem_awayList hy (by simp)) (away_fresh_of_wire wfr hxy.symm 3 3))
    exact hNet3.symm ▸ contract_hasWire_old hxy2
      (away_combine (away_of_mem_awayList hx (by simp)) (away_fresh_of_wire wf1 hxy1 3 3))
      (away_combine (away_of_mem_awayList hy (by simp)) (away_fresh_of_wire wf1 hxy1.symm 3 3))
  · intro m tg hm hNot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    have hlt0 : m < B1 := r.net.lt_nextId_of_mem hm
    have hltB2 : m < B2 := Nat.lt_trans hlt0 (Nat.lt_of_le_of_lt (Nat.le_add_right B1 3) hB1LtB2)
    have hm1 : (m, tg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hm hNot.2.1 hNot.1
    have hlt1 := r1.net.lt_nextId_of_mem hm1
    have hm2 : (m, tg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hm1 hNot.2.2.1 (ne_of_lt_add hlt0)
    have hlt2 := r2.net.lt_nextId_of_mem hm2
    rw [requestAt_old ct tr2 s3 hlt2 hNot.2.2.2 (ne_of_lt_add hltB2),
        requestAt_old ct tr1 s2 hlt1 hNot.2.2.1 (ne_of_lt_add hlt0),
        requestAt_old ct tr0 s1 hlt0 hNot.2.1 hNot.1]

/-- **Second 3 Steps of Frozen `D`-Layer Copy (`COMM`, `ANN`, `ANN`)**:
    resolves a `(df : .dupPos, f : .dupNeg, du₁ : .dupNeg, du₂ : .dupNeg)` diamond with distinct
    `cut`s in 3 steps, producing two fresh `(f₁, f₂ : .dupNeg)` forks carrying the copied requests! -/
private theorem copy_frozen_layer_half2 {A : Placement} {t : Term} {fs0 : List Frame} {r : RefState}
    {df f du₁ du₂ : Nat} {eL1 eL2 eU11 eU12 eU21 eU22 : Endpoint}
    {descD descF : ResidualRequests.Descriptor} (ct : t.Closed)
    (tr0 : Trace (RefFire compareRequests) fs0 (refInit A t) r)
    (hDist : df ≠ f ∧ df ≠ du₁ ∧ df ≠ du₂ ∧ f ≠ du₁ ∧ f ≠ du₂ ∧ du₁ ≠ du₂)
    (hDF : (df, Tag.dupPos) ∈ r.net.nodes) (hF : (f, Tag.dupNeg) ∈ r.net.nodes)
    (hDU1 : (du₁, Tag.dupNeg) ∈ r.net.nodes) (hDU2 : (du₂, Tag.dupNeg) ∈ r.net.nodes)
    (hReqDF : requestAt r df = some descD) (hReqF : requestAt r f = some descF)
    (hReqDU1 : requestAt r du₁ = some descD) (hReqDU2 : requestAt r du₂ = some descD)
    (hCutNe : descD.base.cut ≠ descF.base.cut)
    (hWF : r.net.HasWire (.port f 0) (.port df 0))
    (hWL1 : r.net.HasWire eL1 (.port df 1)) (hWL2 : r.net.HasWire eL2 (.port df 2))
    (hWDU1 : r.net.HasWire (.port f 1) (.port du₁ 0)) (hWDU2 : r.net.HasWire (.port f 2) (.port du₂ 0))
    (hWU11 : r.net.HasWire eU11 (.port du₁ 1)) (hWU12 : r.net.HasWire eU12 (.port du₁ 2))
    (hWU21 : r.net.HasWire eU21 (.port du₂ 1)) (hWU22 : r.net.HasWire eU22 (.port du₂ 2))
    (hAwL1 : eL1.awayList [df, f, du₁, du₂]) (hAwL2 : eL2.awayList [df, f, du₁, du₂])
    (hAwU11 : eU11.awayList [df, f, du₁, du₂]) (hAwU12 : eU12.awayList [df, f, du₁, du₂])
    (hAwU21 : eU21.awayList [df, f, du₁, du₂]) (hAwU22 : eU22.awayList [df, f, du₁, du₂]) :
    ∃ fs u B4,
      Trace (RefFire compareRequests) fs r u ∧
      actionStats (fs.map Frame.action) = ⟨3, 0, 1, 2, 0, 0, 0⟩ ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m < B4) ∧
      (B4 + 0, Tag.dupNeg) ∈ u.net.nodes ∧ (B4 + 1, Tag.dupNeg) ∈ u.net.nodes ∧
      requestAt u (B4 + 0) = some (FrontCopyFanHistory.copied descD descF false) ∧
      requestAt u (B4 + 1) = some (FrontCopyFanHistory.copied descD descF true) ∧
      u.net.HasWire eL1 (.port (B4 + 0) 0) ∧ u.net.HasWire eL2 (.port (B4 + 1) 0) ∧
      u.net.HasWire (.port (B4 + 0) 1) eU11 ∧ u.net.HasWire (.port (B4 + 1) 1) eU12 ∧
      u.net.HasWire (.port (B4 + 0) 2) eU21 ∧ u.net.HasWire (.port (B4 + 1) 2) eU22 ∧
      (∀ m tg, (m, tg) ∈ u.net.nodes → m = B4 + 0 ∨ m = B4 + 1 ∨ ((m, tg) ∈ r.net.nodes ∧ m ∉ [df, f, du₁, du₂])) ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [df, f, du₁, du₂] → (m, tg) ∈ u.net.nodes) ∧
      (∀ x y, r.net.HasWire x y → x.awayList [df, f, du₁, du₂] → y.awayList [df, f, du₁, du₂] → u.net.HasWire x y) ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [df, f, du₁, du₂] → requestAt u m = requestAt r m) := by
  have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
  obtain ⟨hDFF, hDFU1, hDFU2, hFU1, hFU2, hU12⟩ := hDist
  -- Step 1: COMM (df : .dupPos × f : .dupNeg)
  have hCmp1 : compareRequests r df f = false := compareRequests_eq_false_of_cut_ne hReqDF hReqF hCutNe
  have hAct1 : ActiveAt nativeSignature r.net df f .dupPos .dupNeg := ⟨hDFF, hDF, hF, rfl, rfl, hWF.symm⟩
  have hRhs1 : nativeRhs (compareRequests r df f) .dupPos .dupNeg =
      some ⟨[(0, .dupNeg), (1, .dupNeg), (2, .dupPos), (3, .dupPos)],
            [(.pin 0, .port 0 0), (.pin 1, .port 1 0),
             (.pin 2, .port 2 0), (.pin 3, .port 3 0),
             (.port 0 1, .port 2 1), (.port 0 2, .port 3 1),
             (.port 1 1, .port 2 2), (.port 1 2, .port 3 2)]⟩ := by rw [hCmp1]; rfl
  let B4 := r.net.nextId
  have hLtU1 : du₁ < B4 := r.net.lt_nextId_of_mem hDU1
  have hLtU2 : du₂ < B4 := r.net.lt_nextId_of_mem hDU2
  obtain ⟨r1, s1, hNet1⟩ := step_intro (o := compareRequests) hAct1 hRhs1
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := s1.wellFormed wfr
  have hTyp1 := nativeRhs_valid .dupPos .dupNeg _ _ hRhs1
  obtain ⟨fs1', tr1⟩ : ∃ fs1', Trace (RefFire compareRequests) fs1' (refInit A t) r1 :=
    ⟨_, trace_append tr0 (.cons s1 .nil)⟩
  have hDU1_1 : (du₁, Tag.dupNeg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hDU1 hDFU1.symm hFU1.symm
  have hDU2_1 : (du₂, Tag.dupNeg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hDU2 hDFU2.symm hFU2.symm
  have hF1_1 : (B4 + 0, Tag.dupNeg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_new (by simp)
  have hF2_1 : (B4 + 1, Tag.dupNeg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_new (by simp)
  have hP1_1 : (B4 + 2, Tag.dupPos) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_new (by simp)
  have hP2_1 : (B4 + 3, Tag.dupPos) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_new (by simp)
  have hReqDU1_1 : requestAt r1 du₁ = some descD := (requestAt_old ct tr0 s1 hLtU1 hDFU1.symm hFU1.symm).trans hReqDU1
  have hReqDU2_1 : requestAt r1 du₂ = some descD := (requestAt_old ct tr0 s1 hLtU2 hDFU2.symm hFU2.symm).trans hReqDU2
  have hReqF1_1 : requestAt r1 (B4 + 0) = some (FrontCopyFanHistory.copied descD descF false) := by
    rw [requestAt_step ct tr0 s1 (B4 + 0)]
    simp [FrontCopyFanHistory.advance, FrontCopyFanHistory.born, frameOf, actionOf, hCmp1, B4, hReqDF, hReqF]
  have hReqF2_1 : requestAt r1 (B4 + 1) = some (FrontCopyFanHistory.copied descD descF true) := by
    rw [requestAt_step ct tr0 s1 (B4 + 1)]
    simp [FrontCopyFanHistory.advance, FrontCopyFanHistory.born, frameOf, actionOf, hCmp1, B4, not_add_lt, hReqDF, hReqF]
  have hReqP1_1 : requestAt r1 (B4 + 2) = some descD.asFront := by
    rw [requestAt_step ct tr0 s1 (B4 + 2)]
    simp [FrontCopyFanHistory.advance, FrontCopyFanHistory.born, frameOf, actionOf, hCmp1, B4, not_add_lt, hReqDF, hReqF]
  have hReqP2_1 : requestAt r1 (B4 + 3) = some descD.asFront := by
    rw [requestAt_step ct tr0 s1 (B4 + 3)]
    simp [FrontCopyFanHistory.advance, FrontCopyFanHistory.born, frameOf, actionOf, hCmp1, B4, not_add_lt, hReqDF, hReqF]
  have hBind1_1 : r1.net.HasWire eL1 (.port (B4 + 0) 0) :=
    hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 (hAwL1.away_of_awayList (by simp) (by simp)) (by simp [oldEnd]; rfl) hWL1 (.inl (by simp))
  have hBind2_1 : r1.net.HasWire eL2 (.port (B4 + 1) 0) :=
    hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 (hAwL2.away_of_awayList (by simp) (by simp)) (by simp [oldEnd]; rfl) hWL2 (.inl (by simp))
  have hP1DU1_1 : r1.net.HasWire (.port du₁ 0) (.port (B4 + 2) 0) :=
    hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 ⟨hDFU1.symm, hFU1.symm⟩ (by simp [oldEnd, nativeSignature, Tag.aux, hDFF.symm]; rfl) hWDU1.symm (.inl (by simp))
  have hP2DU2_1 : r1.net.HasWire (.port du₂ 0) (.port (B4 + 3) 0) :=
    hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 ⟨hDFU2.symm, hFU2.symm⟩ (by simp [oldEnd, nativeSignature, Tag.aux, hDFF.symm]; rfl) hWDU2.symm (.inl (by simp))
  have hU11_1 : r1.net.HasWire eU11 (.port du₁ 1) :=
    hNet1.symm ▸ contract_hasWire_old hWU11 (hAwU11.away_of_awayList (by simp) (by simp)) ⟨hDFU1.symm, hFU1.symm⟩
  have hU12_1 : r1.net.HasWire eU12 (.port du₁ 2) :=
    hNet1.symm ▸ contract_hasWire_old hWU12 (hAwU12.away_of_awayList (by simp) (by simp)) ⟨hDFU1.symm, hFU1.symm⟩
  have hU21_1 : r1.net.HasWire eU21 (.port du₂ 1) :=
    hNet1.symm ▸ contract_hasWire_old hWU21 (hAwU21.away_of_awayList (by simp) (by simp)) ⟨hDFU2.symm, hFU2.symm⟩
  have hU22_1 : r1.net.HasWire eU22 (.port du₂ 2) :=
    hNet1.symm ▸ contract_hasWire_old hWU22 (hAwU22.away_of_awayList (by simp) (by simp)) ⟨hDFU2.symm, hFU2.symm⟩
  have hF1P1_1 : r1.net.HasWire (.port (B4 + 0) 1) (.port (B4 + 2) 1) :=
    hNet1.symm ▸ contract_internal_wire nativeSignature r.net df f .dupPos .dupNeg (.inl (by simp))
  have hF1P2_1 : r1.net.HasWire (.port (B4 + 0) 2) (.port (B4 + 3) 1) :=
    hNet1.symm ▸ contract_internal_wire nativeSignature r.net df f .dupPos .dupNeg (.inl (by simp))
  have hF2P1_1 : r1.net.HasWire (.port (B4 + 1) 1) (.port (B4 + 2) 2) :=
    hNet1.symm ▸ contract_internal_wire nativeSignature r.net df f .dupPos .dupNeg (.inl (by simp))
  have hF2P2_1 : r1.net.HasWire (.port (B4 + 1) 2) (.port (B4 + 3) 2) :=
    hNet1.symm ▸ contract_internal_wire nativeSignature r.net df f .dupPos .dupNeg (.inl (by simp))
  -- Step 2: ANN (B4+2 × du₁)
  have hSameKey : compareRequests r1 (B4 + 2) du₁ = true := by
    unfold compareRequests keyAt
    rw [hReqP1_1, hReqDU1_1]
    simp [ResidualRequests.Descriptor.asFront]
  have hAct2 : ActiveAt nativeSignature r1.net (B4 + 2) du₁ .dupPos .dupNeg :=
    ⟨add_ne_of_lt hLtU1, hP1_1, hDU1_1, rfl, rfl, hP1DU1_1.symm⟩
  have hRhs2 : nativeRhs (compareRequests r1 (B4 + 2) du₁) .dupPos .dupNeg =
      some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by rw [hSameKey]; rfl
  obtain ⟨r2, s2, hNet2⟩ := step_intro (o := compareRequests) hAct2 hRhs2
  have wf2 : r2.net.WellFormed nativeSignature [.neg] := s2.wellFormed wf1
  have hTyp2 := nativeRhs_valid .dupPos .dupNeg _ _ hRhs2
  obtain ⟨fs2', tr2⟩ : ∃ fs2', Trace (RefFire compareRequests) fs2' (refInit A t) r2 :=
    ⟨_, trace_append tr1 (.cons s2 .nil)⟩
  have hLt1 : ∀ m, m ≤ B4 + 3 → m < r1.net.nextId := fun m hm => Nat.lt_of_le_of_lt hm (r1.net.lt_nextId_of_mem hP2_1)
  have hDU2_2 : (du₂, Tag.dupNeg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hDU2_1 (ne_of_lt_add hLtU2) hU12.symm
  have hF1_2 : (B4 + 0, Tag.dupNeg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hF1_1 (add_ne_add_iff (by decide)) (add_ne_of_lt hLtU1)
  have hF2_2 : (B4 + 1, Tag.dupNeg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hF2_1 (add_ne_add_iff (by decide)) (add_ne_of_lt hLtU1)
  have hP2_2 : (B4 + 3, Tag.dupPos) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hP2_1 (add_ne_add_iff (by decide)) (add_ne_of_lt hLtU1)
  have hReqDU2_2 : requestAt r2 du₂ = some descD :=
    (requestAt_old ct tr1 s2 (hLt1 _ (Nat.le_trans (Nat.le_of_lt hLtU2) (Nat.le_add_right B4 3))) (ne_of_lt_add hLtU2) hU12.symm).trans hReqDU2_1
  have hReqF1_2 : requestAt r2 (B4 + 0) = some (FrontCopyFanHistory.copied descD descF false) :=
    (requestAt_old ct tr1 s2 (hLt1 _ (Nat.add_le_add_left (by decide) B4)) (add_ne_add_iff (by decide)) (add_ne_of_lt hLtU1)).trans hReqF1_1
  have hReqF2_2 : requestAt r2 (B4 + 1) = some (FrontCopyFanHistory.copied descD descF true) :=
    (requestAt_old ct tr1 s2 (hLt1 _ (Nat.add_le_add_left (by decide) B4)) (add_ne_add_iff (by decide)) (add_ne_of_lt hLtU1)).trans hReqF2_1
  have hReqP2_2 : requestAt r2 (B4 + 3) = some descD.asFront :=
    (requestAt_old ct tr1 s2 (hLt1 _ (Nat.le_refl _)) (add_ne_add_iff (by decide)) (add_ne_of_lt hLtU1)).trans hReqP2_1
  have hBind1_2 : r2.net.HasWire eL1 (.port (B4 + 0) 0) :=
    hNet2.symm ▸ contract_hasWire_old hBind1_1 (away_combine (away_fresh_of_wire wfr hWL1 2 2) (away_of_mem_awayList hAwL1 (by simp))) ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU1⟩
  have hBind2_2 : r2.net.HasWire eL2 (.port (B4 + 1) 0) :=
    hNet2.symm ▸ contract_hasWire_old hBind2_1 (away_combine (away_fresh_of_wire wfr hWL2 2 2) (away_of_mem_awayList hAwL2 (by simp))) ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU1⟩
  have hP2DU2_2 : r2.net.HasWire (.port du₂ 0) (.port (B4 + 3) 0) :=
    hNet2.symm ▸ contract_hasWire_old hP2DU2_1 ⟨ne_of_lt_add hLtU2, hU12.symm⟩ ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU1⟩
  have hU21_2 : r2.net.HasWire eU21 (.port du₂ 1) :=
    hNet2.symm ▸ contract_hasWire_old hU21_1 (away_combine (away_fresh_of_wire wfr hWU21 2 2) (away_of_mem_awayList hAwU21 (by simp))) ⟨ne_of_lt_add hLtU2, hU12.symm⟩
  have hU22_2 : r2.net.HasWire eU22 (.port du₂ 2) :=
    hNet2.symm ▸ contract_hasWire_old hU22_1 (away_combine (away_fresh_of_wire wfr hWU22 2 2) (away_of_mem_awayList hAwU22 (by simp))) ⟨ne_of_lt_add hLtU2, hU12.symm⟩
  have hF1P2_2 : r2.net.HasWire (.port (B4 + 0) 2) (.port (B4 + 3) 1) :=
    hNet2.symm ▸ contract_hasWire_old hF1P2_1 ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU1⟩ ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU1⟩
  have hF2P2_2 : r2.net.HasWire (.port (B4 + 1) 2) (.port (B4 + 3) 2) :=
    hNet2.symm ▸ contract_hasWire_old hF2P2_1 ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU1⟩ ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU1⟩
  have hU11NeF1 : Endpoint.port (B4 + 0) 1 ≠ eU11 := (ne_fresh_of_wire wfr hWU11 0 1).symm
  have hU12NeF2 : Endpoint.port (B4 + 1) 1 ≠ eU12 := (ne_fresh_of_wire wfr hWU12 1 1).symm
  have hUse11_2 : r2.net.HasWire (.port (B4 + 0) 1) eU11 :=
    hNet2.symm ▸ contract_hasWire_pass wf1 hAct2 hTyp2
      ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU1⟩
      (away_combine (away_fresh_of_wire wfr hWU11 2 2) (away_of_mem_awayList hAwU11 (by simp))) hU11NeF1
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux, ne_of_lt_add hLtU1]; rfl)
      hF1P1_1 hU11_1 (.inl (by simp))
  have hUse12_2 : r2.net.HasWire (.port (B4 + 1) 1) eU12 :=
    hNet2.symm ▸ contract_hasWire_pass wf1 hAct2 hTyp2
      ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU1⟩
      (away_combine (away_fresh_of_wire wfr hWU12 2 2) (away_of_mem_awayList hAwU12 (by simp))) hU12NeF2
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux, ne_of_lt_add hLtU1]; rfl)
      hF2P1_1 hU12_1 (.inl (by simp))
  -- Step 3: ANN (B4+3 × du₂)
  have hSameKey3 : compareRequests r2 (B4 + 3) du₂ = true := by
    unfold compareRequests keyAt
    rw [hReqP2_2, hReqDU2_2]
    simp [ResidualRequests.Descriptor.asFront]
  have hAct3 : ActiveAt nativeSignature r2.net (B4 + 3) du₂ .dupPos .dupNeg :=
    ⟨add_ne_of_lt hLtU2, hP2_2, hDU2_2, rfl, rfl, hP2DU2_2.symm⟩
  have hRhs3 : nativeRhs (compareRequests r2 (B4 + 3) du₂) .dupPos .dupNeg =
      some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by rw [hSameKey3]; rfl
  obtain ⟨r3, s3, hNet3⟩ := step_intro (o := compareRequests) hAct3 hRhs3
  have hTyp3 := nativeRhs_valid .dupPos .dupNeg _ _ hRhs3
  have hLt2 : ∀ m, m ≤ B4 + 3 → m < r2.net.nextId := fun m hm => Nat.lt_of_le_of_lt hm (r2.net.lt_nextId_of_mem hP2_2)
  refine ⟨_, r3, B4, .cons s1 (.cons s2 (.cons s3 .nil)), ?_,
    fun m tg hm => r.net.lt_nextId_of_mem hm,
    hNet3.symm ▸ contract_hasNode_old hF1_2 (add_ne_add_iff (by decide)) (add_ne_of_lt hLtU2),
    hNet3.symm ▸ contract_hasNode_old hF2_2 (add_ne_add_iff (by decide)) (add_ne_of_lt hLtU2),
    (requestAt_old ct tr2 s3 (hLt2 _ (Nat.add_le_add_left (by decide) B4)) (add_ne_add_iff (by decide)) (add_ne_of_lt hLtU2)).trans hReqF1_2,
    (requestAt_old ct tr2 s3 (hLt2 _ (Nat.add_le_add_left (by decide) B4)) (add_ne_add_iff (by decide)) (add_ne_of_lt hLtU2)).trans hReqF2_2,
    hNet3.symm ▸ contract_hasWire_old hBind1_2 (away_combine (away_fresh_of_wire wfr hWL1 3 3) (away_of_mem_awayList hAwL1 (by simp))) ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU2⟩,
    hNet3.symm ▸ contract_hasWire_old hBind2_2 (away_combine (away_fresh_of_wire wfr hWL2 3 3) (away_of_mem_awayList hAwL2 (by simp))) ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU2⟩,
    hNet3.symm ▸ contract_hasWire_old hUse11_2 ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU2⟩ (away_combine (away_fresh_of_wire wfr hWU11 3 3) (away_of_mem_awayList hAwU11 (by simp))),
    hNet3.symm ▸ contract_hasWire_old hUse12_2 ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU2⟩ (away_combine (away_fresh_of_wire wfr hWU12 3 3) (away_of_mem_awayList hAwU12 (by simp))),
    hNet3.symm ▸ contract_hasWire_pass wf2 hAct3 hTyp3 ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU2⟩
      (away_combine (away_fresh_of_wire wfr hWU21 3 3) (away_of_mem_awayList hAwU21 (by simp))) (ne_fresh_of_wire wfr hWU21 0 2).symm
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux, ne_of_lt_add hLtU2]; rfl)
      hF1P2_2 hU21_2 (.inl (by simp)),
    hNet3.symm ▸ contract_hasWire_pass wf2 hAct3 hTyp3 ⟨add_ne_add_iff (by decide), add_ne_of_lt hLtU2⟩
      (away_combine (away_fresh_of_wire wfr hWU22 3 3) (away_of_mem_awayList hAwU22 (by simp))) (ne_fresh_of_wire wfr hWU22 1 2).symm
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux, ne_of_lt_add hLtU2]; rfl)
      hF2P2_2 hU22_2 (.inl (by simp)),
    ?_, ?_, ?_, ?_⟩
  · have hA1 : (frameOf compareRequests r df f .dupPos .dupNeg).action = actionOf .dupPos .dupNeg false := by simp [frameOf, actionOf, hCmp1]
    have hA2 : (frameOf compareRequests r1 (B4 + 2) du₁ .dupPos .dupNeg).action = actionOf .dupPos .dupNeg true := by simp [frameOf, actionOf, hSameKey]
    have hA3 : (frameOf compareRequests r2 (B4 + 3) du₂ .dupPos .dupNeg).action = actionOf .dupPos .dupNeg true := by simp [frameOf, actionOf, hSameKey3]
    simp only [List.map_cons, List.map_nil, hA1, hA2, hA3]; decide
  · intro m tg hm
    rw [hNet3, contract_node_iff] at hm
    simp only [List.not_mem_nil, false_and, exists_false, or_false] at hm
    obtain ⟨hm2, hne43, hneU2⟩ := hm
    rw [hNet2, contract_node_iff] at hm2
    simp only [List.not_mem_nil, false_and, exists_false, or_false] at hm2
    obtain ⟨hm1, hne42, hneU1⟩ := hm2
    rw [hNet1, contract_node_iff] at hm1
    rcases hm1 with ⟨hm0, hneDF, hneF⟩ | ⟨k1, hk1, rfl⟩
    · exact .inr (.inr ⟨hm0, by simp [hneDF, hneF, hneU1, hneU2]⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk1
      rcases hk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact False.elim (hne42 rfl)
      · exact False.elim (hne43 rfl)
  · intro m tg hm hNot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    have hlt0 : m < B4 := r.net.lt_nextId_of_mem hm
    have hm1 : (m, tg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hm hNot.1 hNot.2.1
    have hm2 : (m, tg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hm1 (ne_of_lt_add hlt0) hNot.2.2.1
    exact hNet3.symm ▸ contract_hasNode_old hm2 (ne_of_lt_add hlt0) hNot.2.2.2
  · intro x y hxy hx hy
    have hxy1 : r1.net.HasWire x y :=
      hNet1.symm ▸ contract_hasWire_old hxy (hx.away_of_awayList (by simp) (by simp)) (hy.away_of_awayList (by simp) (by simp))
    have hxy2 : r2.net.HasWire x y :=
      hNet2.symm ▸ contract_hasWire_old hxy1
        (away_combine (away_fresh_of_wire wfr hxy 2 2) (away_of_mem_awayList hx (by simp)))
        (away_combine (away_fresh_of_wire wfr hxy.symm 2 2) (away_of_mem_awayList hy (by simp)))
    exact hNet3.symm ▸ contract_hasWire_old hxy2
      (away_combine (away_fresh_of_wire wfr hxy 3 3) (away_of_mem_awayList hx (by simp)))
      (away_combine (away_fresh_of_wire wfr hxy.symm 3 3) (away_of_mem_awayList hy (by simp)))
  · intro m tg hm hNot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    have hlt0 : m < B4 := r.net.lt_nextId_of_mem hm
    have hm1 : (m, tg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hm hNot.1 hNot.2.1
    have hlt1 := r1.net.lt_nextId_of_mem hm1
    have hm2 : (m, tg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hm1 (ne_of_lt_add hlt0) hNot.2.2.1
    have hlt2 := r2.net.lt_nextId_of_mem hm2
    rw [requestAt_old ct tr2 s3 hlt2 (ne_of_lt_add hlt0) hNot.2.2.2,
        requestAt_old ct tr1 s2 hlt1 (ne_of_lt_add hlt0) hNot.2.2.1,
        requestAt_old ct tr0 s1 hlt0 hNot.1 hNot.2.1]

/-- **6-Step Frozen `D`-Layer Copy Gadget (`allLAPP`)**:
    copies one frozen `D`-layer `(a, l, b, f)` through an outer `dupNeg` `d` with strictly shorter
    `cut.length` (`descD.base.cut.length < descF.base.cut.length`) in **6 steps**
    (`0` β, `1` COMM, `2` ANN, `0` `DUP+×APP`, `2` `LAPP×DUP−`, `0` rot), producing TWO disjoint
    frozen `D`-layers plus one fresh `dSub (.dupNeg)` wired to the sub-tower attachment `subEnd`! -/
private theorem copy_frozen_layer_gadget {A : Placement} {t : Term} {fs0 : List Frame} {r : RefState}
    {d a l b f : Nat} {out₁ out₂ subEnd : Endpoint} {descD descF : ResidualRequests.Descriptor} (ct : t.Closed)
    (tr0 : Trace (RefFire compareRequests) fs0 (refInit A t) r)
    (hNodeD : (d, Tag.dupNeg) ∈ r.net.nodes)
    (hReqD : requestAt r d = some descD)
    (hLayer : FrozenDLayer r.net a l b f (.port d 0))
    (hReqF : requestAt r f = some descF)
    (hCutLt : descD.base.cut.length < descF.base.cut.length)
    (hDNot : d ∉ [a, l, b, f])
    (hW1 : r.net.HasWire (.port d 1) out₁)
    (hW2 : r.net.HasWire (.port d 2) out₂)
    (hWSub : r.net.HasWire (.port a 1) subEnd)
    (hAway1 : out₁.awayList [d, a, l, b, f])
    (hAway2 : out₂.awayList [d, a, l, b, f])
    (hAwaySub : subEnd.awayList [d, a, l, b, f]) :
    ∃ fs u a₁ l₁ b₁ f₁ a₂ l₂ b₂ f₂ dSub,
      Trace (RefFire compareRequests) fs r u ∧
      actionStats (fs.map Frame.action) = ⟨6, 0, 1, 2, 0, 2, 0⟩ ∧
      let Snew := [a₁, l₁, b₁, f₁, a₂, l₂, b₂, f₂, dSub]
      Snew.Nodup ∧
      (∀ x ∈ Snew, ∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [d, a, l, b, f] → m < x) ∧
      FrozenDLayer u.net a₁ l₁ b₁ f₁ out₁ ∧
      FrozenDLayer u.net a₂ l₂ b₂ f₂ out₂ ∧
      requestAt u f₁ = some (FrontCopyFanHistory.copied descD.asFront descF false) ∧
      requestAt u f₂ = some (FrontCopyFanHistory.copied descD.asFront descF true) ∧
      (dSub, Tag.dupNeg) ∈ u.net.nodes ∧
      requestAt u dSub = some descD.asFront ∧
      u.net.HasWire (.port dSub 0) subEnd ∧
      u.net.HasWire (.port dSub 1) (.port a₁ 1) ∧
      u.net.HasWire (.port dSub 2) (.port a₂ 1) ∧
      (∀ m tg, (m, tg) ∈ u.net.nodes → m ∈ Snew ∨ ((m, tg) ∈ r.net.nodes ∧ m ∉ [d, a, l, b, f])) ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [d, a, l, b, f] → (m, tg) ∈ u.net.nodes) ∧
      (∀ x y, r.net.HasWire x y → x.awayList [d, a, l, b, f] → y.awayList [d, a, l, b, f] → u.net.HasWire x y) ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [d, a, l, b, f] → requestAt u m = requestAt r m) := by
  obtain ⟨fs1, r1, B1, B2, B3, tr1, st1, hB1LtB2, hB2LtB3, hLtF, hLtR,
    hF1, hA1_1, hA2_1, hDSub_1, hL1_1, hL2_1, hDF_1, hB1_1, hB2_1, hDU2_1, hDU1_1,
    hReqF1, hReqDSub1, hReqDF1, hReqDU2_1, hReqDU1_1,
    hOut1_1, hOut2_1, hSub_1, hSubA1_1, hSubA2_1, hFn1_1, hFn2_1, hBody1_1, hBody2_1,
    hWF_1, hL1DF_1, hL2DF_1, hF1DU1_1, hF2DU2_1, hB1DU2_1, hB1DU1_1, hB2DU2_1, hB2DU1_1,
    hNodes1Out, hNodes1In, hWires1, hReq1⟩ :=
    copy_frozen_layer_half1 ct tr0 hNodeD hReqD hLayer hReqF hDNot hW1 hW2 hWSub hAway1 hAway2 hAwaySub
  have tr01 : Trace (RefFire compareRequests) (fs0 ++ fs1) (refInit A t) r1 := trace_append tr0 tr1
  have hL12 : ∀ k ≤ 3, B1 + k < B2 := fun _ hk => add_lt_of_add3 hB1LtB2 hk
  have hL23 : ∀ k ≤ 3, B2 + k < B3 := fun _ hk => add_lt_of_add3 hB2LtB3 hk
  have hB1LtB3 : B1 + 3 < B3 := Nat.lt_trans hB1LtB2 (Nat.lt_of_le_of_lt (Nat.le_add_right B2 3) hB2LtB3)
  have hL13 : ∀ k ≤ 3, B1 + k < B3 := fun _ hk => add_lt_of_add3 hB1LtB3 hk
  have hLtB2_f : f < B2 := Nat.lt_trans hLtF (Nat.lt_of_le_of_lt (Nat.le_add_right B1 3) hB1LtB2)
  have hLtB3_f : f < B3 := Nat.lt_trans hLtB2_f (Nat.lt_of_le_of_lt (Nat.le_add_right B2 3) hB2LtB3)
  have hCutNe : descD.asFront.base.cut ≠ descF.base.cut := by
    intro hEq; have hLenEq := congrArg List.length hEq; simp [ResidualRequests.Descriptor.asFront] at hLenEq
    exact Nat.ne_of_lt hCutLt hLenEq
  have hNot4_A1 : B1 + 0 ∉ [B2 + 2, f, B3 + 3, B3 + 2] := by
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> omega
  have hNot4_A2 : B1 + 1 ∉ [B2 + 2, f, B3 + 3, B3 + 2] := by
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> omega
  have hNot4_DS : B1 + 2 ∉ [B2 + 2, f, B3 + 3, B3 + 2] := by
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> omega
  have hNot4_L1 : B2 + 0 ∉ [B2 + 2, f, B3 + 3, B3 + 2] := by
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> omega
  have hNot4_L2 : B2 + 1 ∉ [B2 + 2, f, B3 + 3, B3 + 2] := by
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> omega
  have hNot4_B1 : B3 + 0 ∉ [B2 + 2, f, B3 + 3, B3 + 2] := by
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> omega
  have hNot4_B2 : B3 + 1 ∉ [B2 + 2, f, B3 + 3, B3 + 2] := by
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> omega
  obtain ⟨fs2, r2, B4, tr2, st2, hLtR1, hF1_2, hF2_2, hReqF1_2, hReqF2_2,
    hBind1_2, hBind2_2, hUse11_2, hUse12_2, hUse21_2, hUse22_2,
    hNodes2Out, hNodes2In, hWires2, hReq2⟩ :=
    copy_frozen_layer_half2 ct tr01
      ⟨add_ne_of_lt hLtB2_f, ne_of_lt_add (hL23 2 (by decide)), ne_of_lt_add (hL23 2 (by decide)),
       ne_of_lt_add hLtB3_f, ne_of_lt_add hLtB3_f, add_ne_add_iff (by decide)⟩
      hDF_1 hF1 hDU1_1 hDU2_1 hReqDF1 hReqF1 hReqDU1_1 hReqDU2_1 hCutNe
      hWF_1 hL1DF_1 hL2DF_1 hF1DU1_1 hF2DU2_1 hB1DU1_1 hB2DU1_1 hB1DU2_1 hB2DU2_1
      hNot4_L1 hNot4_L2 hNot4_B1 hNot4_B2 hNot4_B1 hNot4_B2
  have hB3LtB4 : B3 + 3 < B4 := hLtR1 (B3 + 3) .dupNeg hDU1_1
  have hL34 : ∀ k ≤ 3, B3 + k < B4 := fun _ hk => add_lt_of_add3 hB3LtB4 hk
  have hB2LtB4 : B2 + 3 < B4 := Nat.lt_trans hB2LtB3 (Nat.lt_of_le_of_lt (Nat.le_add_right B3 3) hB3LtB4)
  have hL24 : ∀ k ≤ 3, B2 + k < B4 := fun _ hk => add_lt_of_add3 hB2LtB4 hk
  have hB1LtB4 : B1 + 3 < B4 := Nat.lt_trans hB1LtB3 (Nat.lt_of_le_of_lt (Nat.le_add_right B3 3) hB3LtB4)
  have hL14 : ∀ k ≤ 3, B1 + k < B4 := fun _ hk => add_lt_of_add3 hB1LtB4 hk
  have hAwOld4 (e : Endpoint) (he : e.awayList [d, a, l, b, f]) (hw : ∃ y, r.net.HasWire e y) :
      e.awayList [B2 + 2, f, B3 + 3, B3 + 2] := by
    cases e with
    | pin _ => trivial
    | port n _ =>
      have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
      obtain ⟨y, hwy⟩ := hw
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfr).declared (FanNativeWires.end_of_wire hwy)
      have hlt1 : n < B1 := hLtR n tg hm
      have hlt2 : n < B2 := Nat.lt_trans hlt1 (Nat.lt_of_le_of_lt (Nat.le_add_right B1 3) hB1LtB2)
      have hlt3 : n < B3 := Nat.lt_trans hlt2 (Nat.lt_of_le_of_lt (Nat.le_add_right B2 3) hB2LtB3)
      simp only [Endpoint.awayList, List.mem_cons, List.not_mem_nil, or_false, not_or] at he ⊢
      exact ⟨ne_of_lt_add hlt2, he.2.2.2.2, ne_of_lt_add hlt3, ne_of_lt_add hlt3⟩
  refine ⟨fs1 ++ fs2, r2, B1 + 0, B2 + 0, B3 + 0, B4 + 0, B1 + 1, B2 + 1, B3 + 1, B4 + 1, B1 + 2,
    trace_append tr1 tr2,
    by rw [List.map_append, actionStats_append, st1, st2]; decide,
    nodup_9_of_chain hB1LtB2 hB2LtB3 hB3LtB4,
    fun x hx m tg hm _ => lt_9_of_chain (hLtR m tg hm) hB1LtB2 hB2LtB3 hB3LtB4 x hx,
    ⟨⟨ne_of_lt_add (hL12 0 (by decide)), ne_of_lt_add (hL13 0 (by decide)), ne_of_lt_add (hL14 0 (by decide)),
      ne_of_lt_add (hL23 0 (by decide)), ne_of_lt_add (hL24 0 (by decide)), ne_of_lt_add (hL34 0 (by decide))⟩,
     hNodes2In _ _ hA1_1 hNot4_A1, hNodes2In _ _ hL1_1 hNot4_L1, hNodes2In _ _ hB1_1 hNot4_B1, hF1_2,
     hWires2 _ _ hOut1_1 (hAwOld4 out₁ hAway1 ⟨.port d 1, hW1.symm⟩) hNot4_A1,
     hWires2 _ _ hFn1_1 hNot4_A1 hNot4_L1, hWires2 _ _ hBody1_1 hNot4_L1 hNot4_B1,
     hBind1_2, hUse11_2, hUse21_2⟩,
    ⟨⟨ne_of_lt_add (hL12 1 (by decide)), ne_of_lt_add (hL13 1 (by decide)), ne_of_lt_add (hL14 1 (by decide)),
      ne_of_lt_add (hL23 1 (by decide)), ne_of_lt_add (hL24 1 (by decide)), ne_of_lt_add (hL34 1 (by decide))⟩,
     hNodes2In _ _ hA2_1 hNot4_A2, hNodes2In _ _ hL2_1 hNot4_L2, hNodes2In _ _ hB2_1 hNot4_B2, hF2_2,
     hWires2 _ _ hOut2_1 (hAwOld4 out₂ hAway2 ⟨.port d 2, hW2.symm⟩) hNot4_A2,
     hWires2 _ _ hFn2_1 hNot4_A2 hNot4_L2, hWires2 _ _ hBody2_1 hNot4_L2 hNot4_B2,
     hBind2_2, hUse12_2, hUse22_2⟩,
    hReqF1_2, hReqF2_2, hNodes2In _ _ hDSub_1 hNot4_DS,
    (hReq2 _ _ hDSub_1 hNot4_DS).trans hReqDSub1,
    (hWires2 _ _ hSub_1 (hAwOld4 subEnd hAwaySub ⟨.port a 1, hWSub.symm⟩) hNot4_DS).symm,
    (hWires2 _ _ hSubA1_1 hNot4_A1 hNot4_DS).symm,
    (hWires2 _ _ hSubA2_1 hNot4_A2 hNot4_DS).symm,
    ?_, ?_, ?_, ?_⟩
  · intro m tg hm
    rcases hNodes2Out m tg hm with rfl | rfl | ⟨hm1, hNot4⟩
    · exact .inl (by simp)
    · exact .inl (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot4
      rcases hNodes1Out m tg hm1 with hIn10 | ⟨hm0, hNotDAB⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn10
        rcases hIn10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .inl (by simp)
        · exact .inl (by simp)
        · exact .inl (by simp)
        · exact .inl (by simp)
        · exact .inl (by simp)
        · exact False.elim (hNot4.1 rfl)
        · exact .inl (by simp)
        · exact .inl (by simp)
        · exact False.elim (hNot4.2.2.2 rfl)
        · exact False.elim (hNot4.2.2.1 rfl)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNotDAB
        exact .inr ⟨hm0, by simp [hNotDAB.1, hNotDAB.2.1, hNotDAB.2.2.1, hNotDAB.2.2.2, hNot4.2.1]⟩
  · intro m tg hm hNot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    have hlt1 : m < B1 := hLtR m tg hm
    have hlt2 : m < B2 := Nat.lt_trans hlt1 (Nat.lt_of_le_of_lt (Nat.le_add_right B1 3) hB1LtB2)
    have hlt3 : m < B3 := Nat.lt_trans hlt2 (Nat.lt_of_le_of_lt (Nat.le_add_right B2 3) hB2LtB3)
    have hm1 := hNodes1In m tg hm (by simp [hNot.1, hNot.2.1, hNot.2.2.1, hNot.2.2.2.1])
    exact hNodes2In m tg hm1 (by simp [ne_of_lt_add hlt2, hNot.2.2.2.2, ne_of_lt_add hlt3])
  · intro x y hxy hx hy
    have hAw4 (e : Endpoint) (he : e.awayList [d, a, l, b, f]) : e.awayList [d, a, l, b] := by
      cases e with | pin _ => trivial | port n _ => simp only [Endpoint.awayList, List.mem_cons, List.not_mem_nil, or_false, not_or] at he ⊢; exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1⟩
    exact hWires2 x y (hWires1 x y hxy (hAw4 x hx) (hAw4 y hy)) (hAwOld4 x hx ⟨y, hxy⟩) (hAwOld4 y hy ⟨x, hxy.symm⟩)
  · intro m tg hm hNot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    have hlt1 : m < B1 := hLtR m tg hm
    have hlt2 : m < B2 := Nat.lt_trans hlt1 (Nat.lt_of_le_of_lt (Nat.le_add_right B1 3) hB1LtB2)
    have hlt3 : m < B3 := Nat.lt_trans hlt2 (Nat.lt_of_le_of_lt (Nat.le_add_right B2 3) hB2LtB3)
    have hNotDAB : m ∉ [d, a, l, b] := by simp [hNot.1, hNot.2.1, hNot.2.2.1, hNot.2.2.2.1]
    have hm1 := hNodes1In m tg hm hNotDAB
    exact (hReq2 m tg hm1 (by simp [ne_of_lt_add hlt2, hNot.2.2.2.2, ne_of_lt_add hlt3])).trans (hReq1 m tg hm hNotDAB)

/-- **Inductive `allLAPP` Tower Copy Lemma**:
    copying a `FrozenTower` of height `k` through `d (.dupNeg)` with `descD.base.cut.length < minCut`
    takes EXACTLY `copyTowerStats k = (6k + 2, 0, k, 2k + 1, 0, 2k, 0)` steps and produces TWO
    disjoint `FrozenTower` copies! -/
private theorem copy_tower_allLapp {A : Placement} {t : Term} (ct : t.Closed) :
    ∀ k {fs0 : List Frame} {r : RefState} {d rootId minCut : Nat} {S : List Nat}
      {out₁ out₂ : Endpoint} {descD : ResidualRequests.Descriptor},
      Trace (RefFire compareRequests) fs0 (refInit A t) r →
      (d, Tag.dupNeg) ∈ r.net.nodes →
      requestAt r d = some descD →
      descD.base.cut.length < minCut →
      d ∉ S →
      r.net.HasWire (.port d 1) out₁ →
      r.net.HasWire (.port d 2) out₂ →
      out₁.awayList (d :: S) →
      out₂.awayList (d :: S) →
      FrozenTower r k (.port d 0) rootId S minCut →
      ∃ fs u root₁ root₂ S₁ S₂,
        Trace (RefFire compareRequests) fs r u ∧
        actionStats (fs.map Frame.action) = copyTowerStats k ∧
        (∀ x ∈ S₁, x ∉ S₂) ∧
        (∀ x ∈ S₁ ++ S₂, ∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ d :: S → m < x) ∧
        FrozenTower u k out₁ root₁ S₁ minCut ∧
        FrozenTower u k out₂ root₂ S₂ minCut ∧
        (∀ m tg, (m, tg) ∈ u.net.nodes → m ∈ S₁ ++ S₂ ∨ ((m, tg) ∈ r.net.nodes ∧ m ∉ d :: S)) ∧
        (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ d :: S → (m, tg) ∈ u.net.nodes) ∧
        (∀ x y, r.net.HasWire x y → x.awayList (d :: S) → y.awayList (d :: S) → u.net.HasWire x y) ∧
        (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ d :: S → requestAt u m = requestAt r m)
  | 0, _, r, d, lamId, minCut, S, out₁, out₂, descD, tr0, hNodeD, hReqD, _, _, hW1, hW2, hAw1, hAw2, hT => by
    cases hT with
    | base hId =>
      obtain ⟨fs, u, l1, l2, tr, st, hNe, hLt, hId1, hId2, hNodes, hWires, hReq⟩ :=
        copy_bare_id_gadget ct tr0 hNodeD hReqD hId hW1 hW2 hAw1 hAw2
      refine ⟨fs, u, l1, l2, [l1], [l2], tr, st, ?_, ?_, .base hId1, .base hId2, ?_, ?_, hWires, hReq⟩
      · simp [hNe]
      · intro x hx m tg hm hNot
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hLt m tg hm hNot).1
        · exact (hLt m tg hm hNot).2
      · intro m tg hm
        rcases (hNodes m tg).mp hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | hOld
        · exact .inl (by simp)
        · exact .inl (by simp)
        · exact .inr hOld
      · intro m tg hm hNot; exact (hNodes m tg).mpr (.inr (.inr ⟨hm, hNot⟩))
  | k + 1, fs0, r, d, a, minCut, S_all, out₁, out₂, descD, tr0, hNodeD, hReqD, hCutLt, hDNotAll,
      hW1, hW2, hAw1, hAw2, hT => by
    cases hT with
    | @step _ _ _ l b f subRoot _ S df hL haS hlS hbS hfS hReqF hCutF hSubT =>
      simp only [List.mem_cons, not_or] at hDNotAll
      have hDNot4 : d ∉ [a, l, b, f] := by simp [hDNotAll.1, hDNotAll.2.1, hDNotAll.2.2.1, hDNotAll.2.2.2.1]
      have hSubRootMem : subRoot ∈ S := hSubT.root_mem.1
      have hSubEndAway : (Endpoint.port subRoot 0).awayList [d, a, l, b, f] := by
        simp only [Endpoint.awayList, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun eq => hDNotAll.2.2.2.2 (eq ▸ hSubRootMem), fun eq => haS (eq ▸ hSubRootMem),
               fun eq => hlS (eq ▸ hSubRootMem), fun eq => hbS (eq ▸ hSubRootMem), fun eq => hfS (eq ▸ hSubRootMem)⟩
      have hAw5 (e : Endpoint) (h : e.awayList (d :: a :: l :: b :: f :: S)) : e.awayList [d, a, l, b, f] := by
        cases e with
        | pin _ => trivial
        | port n _ =>
          simp only [Endpoint.awayList, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      obtain ⟨fs1, r1, a₁, l₁, b₁, f₁, a₂, l₂, b₂, f₂, dSub, tr1, st1, hNodup1, hLt1,
              hL1, hL2, hReqF1, hReqF2, hNodeDSub, hReqDSub, hWDSub0, hWDSub1, hWDSub2,
              hNodes1Out, hNodes1In, hWires1, hReq1⟩ :=
        copy_frozen_layer_gadget ct tr0 hNodeD hReqD hL hReqF (by omega) hDNot4 hW1 hW2
          hSubT.root_mem.2 (hAw5 out₁ hAw1) (hAw5 out₂ hAw2) hSubEndAway
      have tr01 : Trace (RefFire compareRequests) (fs0 ++ fs1) (refInit A t) r1 := trace_append tr0 tr1
      have hNotIn5 : ∀ m ∈ S, m ∉ [d, a, l, b, f] := by
        intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun eq => hDNotAll.2.2.2.2 (eq ▸ hm), fun eq => haS (eq ▸ hm),
               fun eq => hlS (eq ▸ hm), fun eq => hbS (eq ▸ hm), fun eq => hfS (eq ▸ hm)⟩
      have hSubT1 : FrozenTower r1 k (.port dSub 0) subRoot S (df.base.cut.length + 1) :=
        hSubT.transport hWDSub0
          (fun m tg hm hM => hNodes1In m tg hM (hNotIn5 m hm))
          (fun m₁ s₁ m₂ s₂ h1 h2 hw => hWires1 _ _ hw (hNotIn5 m₁ h1) (hNotIn5 m₂ h2))
          (fun m hm => by
            obtain ⟨tg, htg⟩ := hSubT.mem_nodes m hm
            exact hReq1 m tg htg (hNotIn5 m hm))
      have hFreshNotS : ∀ x ∈ [a₁, l₁, b₁, f₁, a₂, l₂, b₂, f₂, dSub], x ∉ S := by
        intro x hx hxS
        obtain ⟨tg, htg⟩ := hSubT.mem_nodes x hxS
        exact Nat.lt_irrefl x (hLt1 x hx x tg htg (hNotIn5 x hxS))
      have hDSubNotS : dSub ∉ S := hFreshNotS dSub (by simp)
      have hAwA1 : (Endpoint.port a₁ 1).awayList (dSub :: S) := by
        simp only [Endpoint.awayList, List.mem_cons, not_or]
        refine ⟨?_, hFreshNotS a₁ (by simp)⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup1
        exact hNodup1.1.2.2.2.2.2.2.2
      have hAwA2 : (Endpoint.port a₂ 1).awayList (dSub :: S) := by
        simp only [Endpoint.awayList, List.mem_cons, not_or]
        refine ⟨?_, hFreshNotS a₂ (by simp)⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup1
        exact hNodup1.2.2.2.2.1.2.2.2
      obtain ⟨fs2, r2, root₁, root₂, S₁, S₂, tr2, st2, hDisj12, hLt2, hT1, hT2,
              hNodes2Out, hNodes2In, hWires2, hReq2⟩ :=
        copy_tower_allLapp ct k tr01 hNodeDSub hReqDSub (by simp [ResidualRequests.Descriptor.asFront]; omega)
          hDSubNotS hWDSub1 hWDSub2 hAwA1 hAwA2 hSubT1
      have hHead8NotDS : ∀ x ∈ [a₁, l₁, b₁, f₁, a₂, l₂, b₂, f₂], x ∉ dSub :: S := by
        intro x hx
        simp only [List.mem_cons, not_or]
        refine ⟨?_, hFreshNotS x (List.mem_append_left [dSub] hx)⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hNodup1.1.2.2.2.2.2.2.2
        · exact hNodup1.2.1.2.2.2.2.2.2
        · exact hNodup1.2.2.1.2.2.2.2.2
        · exact hNodup1.2.2.2.1.2.2.2.2
        · exact hNodup1.2.2.2.2.1.2.2.2
        · exact hNodup1.2.2.2.2.2.1.2.2
        · exact hNodup1.2.2.2.2.2.2.1.2
        · exact hNodup1.2.2.2.2.2.2.2.1
      have hHead8Node : ∀ x ∈ [a₁, l₁, b₁, f₁, a₂, l₂, b₂, f₂], ∃ tg, (x, tg) ∈ r1.net.nodes := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨_, hL1.nodeA⟩
        · exact ⟨_, hL1.nodeL⟩
        · exact ⟨_, hL1.nodeB⟩
        · exact ⟨_, hL1.nodeF⟩
        · exact ⟨_, hL2.nodeA⟩
        · exact ⟨_, hL2.nodeL⟩
        · exact ⟨_, hL2.nodeB⟩
        · exact ⟨_, hL2.nodeF⟩
      have hHead8NotS12 : ∀ x ∈ [a₁, l₁, b₁, f₁, a₂, l₂, b₂, f₂], x ∉ S₁ ∧ x ∉ S₂ := by
        intro x hx
        obtain ⟨tg, htg⟩ := hHead8Node x hx
        have hNot := hHead8NotDS x hx
        exact ⟨fun h1 => Nat.lt_irrefl x (hLt2 x (List.mem_append_left _ h1) x tg htg hNot),
               fun h2 => Nat.lt_irrefl x (hLt2 x (List.mem_append_right _ h2) x tg htg hNot)⟩
      have hOutAwDS (e : Endpoint) (he : e.awayList (d :: a :: l :: b :: f :: S))
          (hw : r.net.HasWire (.port d 1) e ∨ r.net.HasWire (.port d 2) e) : e.awayList (dSub :: S) := by
        cases e with
        | pin _ => trivial
        | port n sl =>
          simp only [Endpoint.awayList, List.mem_cons, not_or] at he ⊢
          have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
          have hw' : r.net.HasWire (.port n sl) (.port d 1) ∨ r.net.HasWire (.port n sl) (.port d 2) :=
            hw.elim (fun h => .inl h.symm) (fun h => .inr h.symm)
          obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfr).declared
            (hw'.elim FanNativeWires.end_of_wire FanNativeWires.end_of_wire)
          have hNot5 : n ∉ [d, a, l, b, f] := by simp [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1]
          exact ⟨Nat.ne_of_lt (hLt1 dSub (by simp) n tg hm hNot5), he.2.2.2.2.2⟩
      have hL1_2 : FrozenDLayer r2.net a₁ l₁ b₁ f₁ out₁ :=
        ⟨hL1.distinct,
         hNodes2In a₁ .lapp hL1.nodeA (hHead8NotDS a₁ (by simp)),
         hNodes2In l₁ .lam hL1.nodeL (hHead8NotDS l₁ (by simp)),
         hNodes2In b₁ .lapp hL1.nodeB (hHead8NotDS b₁ (by simp)),
         hNodes2In f₁ .dupNeg hL1.nodeF (hHead8NotDS f₁ (by simp)),
         hWires2 _ _ hL1.wOut (hOutAwDS out₁ hAw1 (.inl hW1)) (hHead8NotDS a₁ (by simp)),
         hWires2 _ _ hL1.wFn (hHead8NotDS a₁ (by simp)) (hHead8NotDS l₁ (by simp)),
         hWires2 _ _ hL1.wBody (hHead8NotDS l₁ (by simp)) (hHead8NotDS b₁ (by simp)),
         hWires2 _ _ hL1.wBind (hHead8NotDS l₁ (by simp)) (hHead8NotDS f₁ (by simp)),
         hWires2 _ _ hL1.wUse1 (hHead8NotDS f₁ (by simp)) (hHead8NotDS b₁ (by simp)),
         hWires2 _ _ hL1.wUse2 (hHead8NotDS f₁ (by simp)) (hHead8NotDS b₁ (by simp))⟩
      have hL2_2 : FrozenDLayer r2.net a₂ l₂ b₂ f₂ out₂ :=
        ⟨hL2.distinct,
         hNodes2In a₂ .lapp hL2.nodeA (hHead8NotDS a₂ (by simp)),
         hNodes2In l₂ .lam hL2.nodeL (hHead8NotDS l₂ (by simp)),
         hNodes2In b₂ .lapp hL2.nodeB (hHead8NotDS b₂ (by simp)),
         hNodes2In f₂ .dupNeg hL2.nodeF (hHead8NotDS f₂ (by simp)),
         hWires2 _ _ hL2.wOut (hOutAwDS out₂ hAw2 (.inr hW2)) (hHead8NotDS a₂ (by simp)),
         hWires2 _ _ hL2.wFn (hHead8NotDS a₂ (by simp)) (hHead8NotDS l₂ (by simp)),
         hWires2 _ _ hL2.wBody (hHead8NotDS l₂ (by simp)) (hHead8NotDS b₂ (by simp)),
         hWires2 _ _ hL2.wBind (hHead8NotDS l₂ (by simp)) (hHead8NotDS f₂ (by simp)),
         hWires2 _ _ hL2.wUse1 (hHead8NotDS f₂ (by simp)) (hHead8NotDS b₂ (by simp)),
         hWires2 _ _ hL2.wUse2 (hHead8NotDS f₂ (by simp)) (hHead8NotDS b₂ (by simp))⟩
      have hReqF1_2 : requestAt r2 f₁ = some (FrontCopyFanHistory.copied descD.asFront df false) :=
        (hReq2 f₁ .dupNeg hL1.nodeF (hHead8NotDS f₁ (by simp))).trans hReqF1
      have hReqF2_2 : requestAt r2 f₂ = some (FrontCopyFanHistory.copied descD.asFront df true) :=
        (hReq2 f₂ .dupNeg hL2.nodeF (hHead8NotDS f₂ (by simp))).trans hReqF2
      refine ⟨fs1 ++ fs2, r2, a₁, a₂, a₁ :: l₁ :: b₁ :: f₁ :: S₁, a₂ :: l₂ :: b₂ :: f₂ :: S₂,
        trace_append tr1 tr2, ?_, ?_, ?_,
        .step _ hL1_2 (hHead8NotS12 a₁ (by simp)).1 (hHead8NotS12 l₁ (by simp)).1
          (hHead8NotS12 b₁ (by simp)).1 (hHead8NotS12 f₁ (by simp)).1
          hReqF1_2 hCutF hT1,
        .step _ hL2_2 (hHead8NotS12 a₂ (by simp)).2 (hHead8NotS12 l₂ (by simp)).2
          (hHead8NotS12 b₂ (by simp)).2 (hHead8NotS12 f₂ (by simp)).2
          hReqF2_2 hCutF hT2,
        ?_, ?_, ?_, ?_⟩
      · rw [List.map_append, actionStats_append, st1, st2]
        simp only [copyTowerStats]; congr 1 <;> omega
      · intro x hx1 hx2
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup1
        simp only [List.mem_cons] at hx1 hx2
        rcases hx1 with rfl | rfl | rfl | rfl | hxS1
        · rcases hx2 with h | h | h | h | hS2
          · exact hNodup1.1.2.2.2.1 h
          · exact hNodup1.1.2.2.2.2.1 h
          · exact hNodup1.1.2.2.2.2.2.1 h
          · exact hNodup1.1.2.2.2.2.2.2.1 h
          · exact (hHead8NotS12 x (by simp)).2 hS2
        · rcases hx2 with h | h | h | h | hS2
          · exact hNodup1.2.1.2.2.1 h
          · exact hNodup1.2.1.2.2.2.1 h
          · exact hNodup1.2.1.2.2.2.2.1 h
          · exact hNodup1.2.1.2.2.2.2.2.1 h
          · exact (hHead8NotS12 x (by simp)).2 hS2
        · rcases hx2 with h | h | h | h | hS2
          · exact hNodup1.2.2.1.2.1 h
          · exact hNodup1.2.2.1.2.2.1 h
          · exact hNodup1.2.2.1.2.2.2.1 h
          · exact hNodup1.2.2.1.2.2.2.2.1 h
          · exact (hHead8NotS12 x (by simp)).2 hS2
        · rcases hx2 with h | h | h | h | hS2
          · exact hNodup1.2.2.2.1.1 h
          · exact hNodup1.2.2.2.1.2.1 h
          · exact hNodup1.2.2.2.1.2.2.1 h
          · exact hNodup1.2.2.2.1.2.2.2.1 h
          · exact (hHead8NotS12 x (by simp)).2 hS2
        · rcases hx2 with rfl | rfl | rfl | rfl | hxS2
          · exact (hHead8NotS12 x (by simp)).1 hxS1
          · exact (hHead8NotS12 x (by simp)).1 hxS1
          · exact (hHead8NotS12 x (by simp)).1 hxS1
          · exact (hHead8NotS12 x (by simp)).1 hxS1
          · exact hDisj12 x hxS1 hxS2
      · intro x hx m tg hm hNotAll
        simp only [List.mem_cons, not_or] at hNotAll
        have hNot5 : m ∉ [d, a, l, b, f] := by simp [hNotAll.1, hNotAll.2.1, hNotAll.2.2.1, hNotAll.2.2.2.1, hNotAll.2.2.2.2.1]
        have hm1 : (m, tg) ∈ r1.net.nodes := hNodes1In m tg hm hNot5
        have hNotDS : m ∉ dSub :: S := by
          simp only [List.mem_cons, not_or]
          exact ⟨Nat.ne_of_lt (hLt1 dSub (by simp) m tg hm hNot5), hNotAll.2.2.2.2.2⟩
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | rfl | rfl | rfl | hS1) | (rfl | rfl | rfl | rfl | hS2)
        · exact hLt1 x (by simp) m tg hm hNot5
        · exact hLt1 x (by simp) m tg hm hNot5
        · exact hLt1 x (by simp) m tg hm hNot5
        · exact hLt1 x (by simp) m tg hm hNot5
        · exact hLt2 x (List.mem_append_left _ hS1) m tg hm1 hNotDS
        · exact hLt1 x (by simp) m tg hm hNot5
        · exact hLt1 x (by simp) m tg hm hNot5
        · exact hLt1 x (by simp) m tg hm hNot5
        · exact hLt1 x (by simp) m tg hm hNot5
        · exact hLt2 x (List.mem_append_right _ hS2) m tg hm1 hNotDS
      · intro m tg hm
        rcases hNodes2Out m tg hm with hS12 | ⟨hm1, hmNotDS⟩
        · simp only [List.mem_append] at hS12
          rcases hS12 with h1 | h2
          · exact .inl (by simp [h1])
          · exact .inl (by simp [h2])
        · rcases hNodes1Out m tg hm1 with hNew9 | ⟨hm0, hmNot5⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hNew9
            simp only [List.mem_cons, not_or] at hmNotDS
            rcases hNew9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact .inl (by simp)
            · exact .inl (by simp)
            · exact .inl (by simp)
            · exact .inl (by simp)
            · exact .inl (by simp)
            · exact .inl (by simp)
            · exact .inl (by simp)
            · exact .inl (by simp)
            · exact False.elim (hmNotDS.1 rfl)
          · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmNot5
            simp only [List.mem_cons, not_or] at hmNotDS
            exact .inr ⟨hm0, by simp [hmNot5.1, hmNot5.2.1, hmNot5.2.2.1, hmNot5.2.2.2.1, hmNot5.2.2.2.2, hmNotDS.2]⟩
      · intro m tg hm hNotAll
        simp only [List.mem_cons, not_or] at hNotAll
        have hNot5 : m ∉ [d, a, l, b, f] := by simp [hNotAll.1, hNotAll.2.1, hNotAll.2.2.1, hNotAll.2.2.2.1, hNotAll.2.2.2.2.1]
        have hm1 := hNodes1In m tg hm hNot5
        have hNotDS : m ∉ dSub :: S := by
          simp only [List.mem_cons, not_or]
          exact ⟨Nat.ne_of_lt (hLt1 dSub (by simp) m tg hm hNot5), hNotAll.2.2.2.2.2⟩
        exact hNodes2In m tg hm1 hNotDS
      · intro x y hxy hx hy
        have hxy1 := hWires1 x y hxy (hAw5 x hx) (hAw5 y hy)
        have hAwDS (e : Endpoint) (he : e.awayList (d :: a :: l :: b :: f :: S))
            (hw : r.net.HasWire e y ∨ r.net.HasWire y e) : e.awayList (dSub :: S) := by
          cases e with
          | pin _ => trivial
          | port n sl =>
            have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
            obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfr).declared
              (FanNativeWires.end_of_wire (hw.elim id (fun h => h.symm)))
            simp only [Endpoint.awayList, List.mem_cons, not_or] at he ⊢
            have hNot5 : n ∉ [d, a, l, b, f] := by simp [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1]
            exact ⟨Nat.ne_of_lt (hLt1 dSub (by simp) n tg hm hNot5), he.2.2.2.2.2⟩
        have hyDS : y.awayList (dSub :: S) := by
          cases y with
          | pin _ => trivial
          | port n sl =>
            have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
            obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfr).declared (FanNativeWires.end_of_wire hxy.symm)
            simp only [Endpoint.awayList, List.mem_cons, not_or] at hy ⊢
            have hNot5 : n ∉ [d, a, l, b, f] := by simp [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1]
            exact ⟨Nat.ne_of_lt (hLt1 dSub (by simp) n tg hm hNot5), hy.2.2.2.2.2⟩
        exact hWires2 x y hxy1 (hAwDS x hx (.inl hxy)) hyDS
      · intro m tg hm hNotAll
        simp only [List.mem_cons, not_or] at hNotAll
        have hNot5 : m ∉ [d, a, l, b, f] := by simp [hNotAll.1, hNotAll.2.1, hNotAll.2.2.1, hNotAll.2.2.2.1, hNotAll.2.2.2.2.1]
        have hm1 := hNodes1In m tg hm hNot5
        have hNotDS : m ∉ dSub :: S := by
          simp only [List.mem_cons, not_or]
          exact ⟨Nat.ne_of_lt (hLt1 dSub (by simp) m tg hm hNot5), hNotAll.2.2.2.2.2⟩
        exact (hReq2 m tg hm1 hNotDS).trans (hReq1 m tg hm hNot5)


/-- **3-Step Opening Gadget (`lapp × c`, `lam × app`, `lapp × c`)** for a frozen `D`-layer meeting a
    consumer (`c = .app` or `c = .nfrcNeg`). -/
private theorem open_frozen_layer_gadget {A : Placement} {t : Term} {fs0 : List Frame} {r : RefState}
    {q a l b f : Nat} {isApp : Bool} {ext₁ ext₂ subEnd : Endpoint} (ct : t.Closed)
    (tr0 : Trace (RefFire compareRequests) fs0 (refInit A t) r)
    (hCons : HasConsumer r.net q isApp ext₁ ext₂)
    (hLayer : FrozenDLayer r.net a l b f (.port q 0))
    (hQNot : q ∉ [a, l, b, f])
    (hWSub : r.net.HasWire (.port a 1) subEnd)
    (hAw1 : ext₁.awayList [q, a, l, b, f])
    (hAw2 : isApp = true → ext₂.awayList [q, a, l, b, f])
    (hAwSub : subEnd.awayList [q, a, l, b, f]) :
    ∃ fs u appMid qOut,
      Trace (RefFire compareRequests) fs r u ∧
      actionStats (fs.map Frame.action) = ⟨3, 1, 0, 0, 0, 0, 2⟩ ∧
      appMid ≠ qOut ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [q, a, l, b] → m < appMid ∧ m < qOut) ∧
      (appMid, Tag.app) ∈ u.net.nodes ∧
      HasConsumer u.net qOut isApp ext₁ ext₂ ∧
      u.net.HasWire (.port qOut 0) (.port appMid 2) ∧
      (f, Tag.dupNeg) ∈ u.net.nodes ∧
      requestAt u f = requestAt r f ∧
      u.net.HasWire (.port f 0) subEnd ∧
      u.net.HasWire (.port f 1) (.port appMid 0) ∧
      u.net.HasWire (.port f 2) (.port appMid 1) ∧
      (∀ m tg, (m, tg) ∈ u.net.nodes → m = appMid ∨ m = qOut ∨ ((m, tg) ∈ r.net.nodes ∧ m ∉ [q, a, l, b])) ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [q, a, l, b] → (m, tg) ∈ u.net.nodes) ∧
      (∀ x y, r.net.HasWire x y → x.awayList [q, a, l, b] → y.awayList [q, a, l, b] → u.net.HasWire x y) ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [q, a, l, b] → requestAt u m = requestAt r m) := by
  have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
  have ⟨hAL, hAB, hAF, hLB, hLF, hBF⟩ := hLayer.distinct
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hQNot
  obtain ⟨hQA, hQL, hQB, hQF⟩ : q ≠ a ∧ q ≠ l ∧ q ≠ b ∧ q ≠ f := hQNot
  let cTag : Tag := if isApp then .app else .nfrcNeg
  have hNodeQ : (q, cTag) ∈ r.net.nodes := by cases isApp <;> simp [HasConsumer, cTag] at hCons ⊢ <;> exact hCons.1
  have hQ1 : r.net.HasWire (.port q 1) ext₁ := by
    cases isApp <;> simp only [HasConsumer, Bool.false_eq_true, ↓reduceIte] at hCons
    · exact hCons.2
    · exact hCons.2.1
  have hCPrin : cTag.principal = .neg := by cases isApp <;> rfl
  -- Step 1: lapp × cTag (a with q)
  have hAct1 : ActiveAt nativeSignature r.net a q .lapp cTag :=
    ⟨hQA.symm, hLayer.nodeA, hNodeQ, rfl, hCPrin, hLayer.wOut.symm⟩
  let rhsRot : Net Tag :=
    if isApp then
      ⟨[(0, .app), (1, .app)],
       [(.pin 0, .port 0 1), (.pin 1, .port 0 0), (.port 1 0, .port 0 2),
        (.pin 2, .port 1 1), (.pin 3, .port 1 2)]⟩
    else
      ⟨[(0, .app), (1, .nfrcNeg)],
       [(.pin 0, .port 0 1), (.pin 1, .port 0 0), (.port 1 0, .port 0 2),
        (.pin 2, .port 1 1)]⟩
  have hRhs1 : nativeRhs (compareRequests r a q) .lapp cTag = some rhsRot := by
    cases isApp <;> cases compareRequests r a q <;> rfl
  let B1 := r.net.nextId
  have hLtB1_l : l < B1 := r.net.lt_nextId_of_mem hLayer.nodeL
  have hLtB1_b : b < B1 := r.net.lt_nextId_of_mem hLayer.nodeB
  have hLtB1_f : f < B1 := r.net.lt_nextId_of_mem hLayer.nodeF
  obtain ⟨r1, s1, hNet1⟩ := step_intro (o := compareRequests) hAct1 hRhs1
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := s1.wellFormed wfr
  have hTyp1 := nativeRhs_valid .lapp cTag _ _ hRhs1
  obtain ⟨fs1', tr1⟩ : ∃ fs1', Trace (RefFire compareRequests) fs1' (refInit A t) r1 :=
    ⟨_, trace_append tr0 (.cons s1 .nil)⟩
  have hL_1 : (l, Tag.lam) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hLayer.nodeL hAL.symm hQL.symm
  have hB_1 : (b, Tag.lapp) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hLayer.nodeB hAB.symm hQB.symm
  have hF_1 : (f, Tag.dupNeg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hLayer.nodeF hAF.symm hQF.symm
  have hApp1_1 : (B1 + 0, Tag.app) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_new (by cases isApp <;> simp [rhsRot])
  have hQ1_1 : (B1 + 1, cTag) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_new (by cases isApp <;> simp [rhsRot, cTag])
  have hSub_1 : r1.net.HasWire subEnd (.port (B1 + 0) 1) :=
    hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 (hAwSub.away_of_awayList (by simp) (by simp))
      (by simp [oldEnd]; rfl) hWSub.symm (.inl (by cases isApp <;> simp [rhsRot]))
  have hFn_1 : r1.net.HasWire (.port l 0) (.port (B1 + 0) 0) :=
    hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 ⟨hAL.symm, hQL.symm⟩
      (by simp [oldEnd]; rfl) hLayer.wFn.symm (.inl (by cases isApp <;> simp [rhsRot]))
  have hOut1_1 : r1.net.HasWire (.port (B1 + 1) 0) (.port (B1 + 0) 2) :=
    hNet1.symm ▸ contract_internal_wire nativeSignature r.net a q .lapp cTag (.inl (by cases isApp <;> simp [rhsRot]))
  have hExt1_1 : r1.net.HasWire ext₁ (.port (B1 + 1) 1) :=
    hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 (hAw1.away_of_awayList (by simp) (by simp))
      (by simp [oldEnd, nativeSignature, Tag.aux, hQA]; rfl) hQ1.symm (.inl (by cases isApp <;> simp [rhsRot]))
  have hExt2_1 : isApp = true → r1.net.HasWire ext₂ (.port (B1 + 1) 2) := by
    intro hIA; subst hIA
    have hQ2 : r.net.HasWire (.port q 2) ext₂ := by simp [HasConsumer] at hCons; exact hCons.2.2
    exact hNet1.symm ▸ contract_hasWire_boundary wfr hAct1 hTyp1 ((hAw2 rfl).away_of_awayList (by simp) (by simp))
      (by simp [oldEnd, nativeSignature, Tag.aux, hQA]; rfl) hQ2.symm (.inl (by simp [rhsRot]))
  have hWBody_1 : r1.net.HasWire (.port l 2) (.port b 0) :=
    hNet1.symm ▸ contract_hasWire_old hLayer.wBody ⟨hAL.symm, hQL.symm⟩ ⟨hAB.symm, hQB.symm⟩
  have hWBind_1 : r1.net.HasWire (.port l 1) (.port f 0) :=
    hNet1.symm ▸ contract_hasWire_old hLayer.wBind ⟨hAL.symm, hQL.symm⟩ ⟨hAF.symm, hQF.symm⟩
  have hWUse1_1 : r1.net.HasWire (.port f 1) (.port b 2) :=
    hNet1.symm ▸ contract_hasWire_old hLayer.wUse1 ⟨hAF.symm, hQF.symm⟩ ⟨hAB.symm, hQB.symm⟩
  have hWUse2_1 : r1.net.HasWire (.port f 2) (.port b 1) :=
    hNet1.symm ▸ contract_hasWire_old hLayer.wUse2 ⟨hAF.symm, hQF.symm⟩ ⟨hAB.symm, hQB.symm⟩
  -- Step 2: BETA (l : .lam × B1+0 : .app)
  have hAct2 : ActiveAt nativeSignature r1.net l (B1 + 0) .lam .app :=
    ⟨by omega, hL_1, hApp1_1, rfl, rfl, hFn_1⟩
  have hRhs2 : nativeRhs (compareRequests r1 l (B1 + 0)) .lam .app =
      some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by
    cases compareRequests r1 l (B1 + 0) <;> rfl
  obtain ⟨r2, s2, hNet2⟩ := step_intro (o := compareRequests) hAct2 hRhs2
  have wf2 : r2.net.WellFormed nativeSignature [.neg] := s2.wellFormed wf1
  have hTyp2 := nativeRhs_valid .lam .app _ _ hRhs2
  obtain ⟨fs2', tr2⟩ : ∃ fs2', Trace (RefFire compareRequests) fs2' (refInit A t) r2 :=
    ⟨_, trace_append tr1 (.cons s2 .nil)⟩
  have hB_2 : (b, Tag.lapp) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hB_1 hLB.symm (by omega)
  have hF_2 : (f, Tag.dupNeg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hF_1 hLF.symm (by omega)
  have hQ1_2 : (B1 + 1, cTag) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hQ1_1 (by omega) (by omega)
  have hFSub_2 : r2.net.HasWire (.port f 0) subEnd :=
    hNet2.symm ▸ contract_hasWire_pass wf1 hAct2 hTyp2 ⟨hLF.symm, ne_of_lt_add hLtB1_f⟩
      (away_combine (away_of_mem_awayList hAwSub (by simp)) (away_fresh_of_wire wfr hWSub.symm 0 0))
      (by intro h; rw [← h] at hAwSub; exact hAwSub (by simp))
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux, Nat.ne_of_gt hLtB1_l]; rfl)
      hWBind_1.symm hSub_1 (.inl (by simp))
  have hBQ_2 : r2.net.HasWire (.port b 0) (.port (B1 + 1) 0) :=
    hNet2.symm ▸ contract_hasWire_pass wf1 hAct2 hTyp2 ⟨hLB.symm, ne_of_lt_add hLtB1_b⟩
      ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩
      (port_ne_of_id_ne (ne_of_lt_add hLtB1_b))
      (by simp [oldEnd]; rfl) (by simp [oldEnd, nativeSignature, Tag.aux, Nat.ne_of_gt hLtB1_l]; rfl)
      hWBody_1.symm hOut1_1 (.inl (by simp))
  have hExt1_2 : r2.net.HasWire ext₁ (.port (B1 + 1) 1) :=
    hNet2.symm ▸ contract_hasWire_old hExt1_1
      (away_combine (away_of_mem_awayList hAw1 (by simp)) (away_fresh_of_wire wfr hQ1.symm 0 0))
      ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩
  have hExt2_2 : isApp = true → r2.net.HasWire ext₂ (.port (B1 + 1) 2) := by
    intro hIA; subst hIA
    have hQ2 : r.net.HasWire (.port q 2) ext₂ := by simp [HasConsumer] at hCons; exact hCons.2.2
    exact hNet2.symm ▸ contract_hasWire_old (hExt2_1 rfl)
      (away_combine (away_of_mem_awayList (hAw2 rfl) (by simp)) (away_fresh_of_wire wfr hQ2.symm 0 0))
      ⟨add_ne_of_lt hLtB1_l, add_ne_add_iff (by decide)⟩
  have hWUse1_2 : r2.net.HasWire (.port f 1) (.port b 2) :=
    hNet2.symm ▸ contract_hasWire_old hWUse1_1 ⟨hLF.symm, ne_of_lt_add hLtB1_f⟩ ⟨hLB.symm, ne_of_lt_add hLtB1_b⟩
  have hWUse2_2 : r2.net.HasWire (.port f 2) (.port b 1) :=
    hNet2.symm ▸ contract_hasWire_old hWUse2_1 ⟨hLF.symm, ne_of_lt_add hLtB1_f⟩ ⟨hLB.symm, ne_of_lt_add hLtB1_b⟩
  -- Step 3: lapp × cTag (b with B1+1)
  have hAct3 : ActiveAt nativeSignature r2.net b (B1 + 1) .lapp cTag :=
    ⟨ne_of_lt_add hLtB1_b, hB_2, hQ1_2, rfl, hCPrin, hBQ_2⟩
  have hRhs3 : nativeRhs (compareRequests r2 b (B1 + 1)) .lapp cTag = some rhsRot := by
    cases isApp <;> cases compareRequests r2 b (B1 + 1) <;> rfl
  let B3 := r2.net.nextId
  have hB1LtB3 : B1 + 1 < B3 := r2.net.lt_nextId_of_mem hQ1_2
  obtain ⟨r3, s3, hNet3⟩ := step_intro (o := compareRequests) hAct3 hRhs3
  have hTyp3 := nativeRhs_valid .lapp cTag _ _ hRhs3
  have hAppMid_3 : (B3 + 0, Tag.app) ∈ r3.net.nodes := hNet3.symm ▸ contract_hasNode_new (by cases isApp <;> simp [rhsRot])
  have hQOut_3 : (B3 + 1, cTag) ∈ r3.net.nodes := hNet3.symm ▸ contract_hasNode_new (by cases isApp <;> simp [rhsRot, cTag])
  have hF_3 : (f, Tag.dupNeg) ∈ r3.net.nodes := hNet3.symm ▸ contract_hasNode_old hF_2 hBF.symm (ne_of_lt_add hLtB1_f)
  have hOutMid_3 : r3.net.HasWire (.port (B3 + 1) 0) (.port (B3 + 0) 2) :=
    hNet3.symm ▸ contract_internal_wire nativeSignature r2.net b (B1 + 1) .lapp cTag (.inl (by cases isApp <;> simp [rhsRot]))
  have hExt1_3 : r3.net.HasWire ext₁ (.port (B3 + 1) 1) :=
    hNet3.symm ▸ contract_hasWire_boundary wf2 hAct3 hTyp3
      (away_combine (away_of_mem_awayList hAw1 (by simp)) (away_fresh_of_wire wfr hQ1.symm 1 1))
      (by simp [oldEnd, nativeSignature, Tag.aux, add_ne_of_lt hLtB1_b]; rfl) hExt1_2 (.inl (by cases isApp <;> simp [rhsRot]))
  have hCons_3 : HasConsumer r3.net (B3 + 1) isApp ext₁ ext₂ := by
    cases isApp with
    | false => exact ⟨hQOut_3, hExt1_3.symm⟩
    | true =>
      have hQ2 : r.net.HasWire (.port q 2) ext₂ := by simp [HasConsumer] at hCons; exact hCons.2.2
      have hExt2_3 : r3.net.HasWire ext₂ (.port (B3 + 1) 2) :=
        hNet3.symm ▸ contract_hasWire_boundary wf2 hAct3 hTyp3
          (away_combine (away_of_mem_awayList (hAw2 rfl) (by simp)) (away_fresh_of_wire wfr hQ2.symm 1 1))
          (by simp [oldEnd, nativeSignature, Tag.aux, add_ne_of_lt hLtB1_b]; rfl) (hExt2_2 rfl) (.inl (by simp [rhsRot]))
      exact ⟨hQOut_3, hExt1_3.symm, hExt2_3.symm⟩
  have hFSub_3 : r3.net.HasWire (.port f 0) subEnd :=
    hNet3.symm ▸ contract_hasWire_old hFSub_2 ⟨hBF.symm, ne_of_lt_add hLtB1_f⟩
      (away_combine (away_of_mem_awayList hAwSub (by simp)) (away_fresh_of_wire wfr hWSub.symm 1 1))
  have hF1Mid_3 : r3.net.HasWire (.port f 1) (.port (B3 + 0) 0) :=
    hNet3.symm ▸ contract_hasWire_boundary wf2 hAct3 hTyp3 ⟨hBF.symm, ne_of_lt_add hLtB1_f⟩
      (by simp [oldEnd]; rfl) hWUse1_2 (.inl (by cases isApp <;> simp [rhsRot]))
  have hF2Mid_3 : r3.net.HasWire (.port f 2) (.port (B3 + 0) 1) :=
    hNet3.symm ▸ contract_hasWire_boundary wf2 hAct3 hTyp3 ⟨hBF.symm, ne_of_lt_add hLtB1_f⟩
      (by simp [oldEnd]; rfl) hWUse2_2 (.inl (by cases isApp <;> simp [rhsRot]))
  have hReqSurv : ∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ [q, a, l, b] → requestAt r3 m = requestAt r m := by
    intro m tg hm hNot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    have hlt0 : m < B1 := r.net.lt_nextId_of_mem hm
    have hm1 : (m, tg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hm hNot.2.1 hNot.1
    have hlt1 := r1.net.lt_nextId_of_mem hm1
    have hm2 : (m, tg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hm1 hNot.2.2.1 (ne_of_lt_add hlt0)
    have hlt2 := r2.net.lt_nextId_of_mem hm2
    rw [requestAt_old ct tr2 s3 hlt2 hNot.2.2.2 (ne_of_lt_add hlt0),
        requestAt_old ct tr1 s2 hlt1 hNot.2.2.1 (ne_of_lt_add hlt0),
        requestAt_old ct tr0 s1 hlt0 hNot.2.1 hNot.1]
  refine ⟨_, r3, B3 + 0, B3 + 1, .cons s1 (.cons s2 (.cons s3 .nil)), ?_, add_ne_add_iff (by decide), ?_,
    hAppMid_3, hCons_3, hOutMid_3, hF_3, hReqSurv f .dupNeg hLayer.nodeF (by simp [hQF.symm, hAF.symm, hLF.symm, hBF.symm]),
    hFSub_3, hF1Mid_3, hF2Mid_3, ?_, ?_, ?_, hReqSurv⟩
  · cases isApp with
    | false =>
      have hA1 : (frameOf compareRequests r a q .lapp .nfrcNeg).action = actionOf .lapp .nfrcNeg false := by simp [frameOf, actionOf]
      have hA2 : (frameOf compareRequests r1 l (B1 + 0) .lam .app).action = actionOf .lam .app false := by simp [frameOf, actionOf]
      have hA3 : (frameOf compareRequests r2 b (B1 + 1) .lapp .nfrcNeg).action = actionOf .lapp .nfrcNeg false := by simp [frameOf, actionOf]
      simp only [List.map_cons, List.map_nil, cTag, Bool.false_eq_true, ↓reduceIte, hA1, hA2, hA3]; decide
    | true =>
      have hA1 : (frameOf compareRequests r a q .lapp .app).action = actionOf .lapp .app false := by simp [frameOf, actionOf]
      have hA2 : (frameOf compareRequests r1 l (B1 + 0) .lam .app).action = actionOf .lam .app false := by simp [frameOf, actionOf]
      have hA3 : (frameOf compareRequests r2 b (B1 + 1) .lapp .app).action = actionOf .lapp .app false := by simp [frameOf, actionOf]
      simp only [List.map_cons, List.map_nil, cTag, ↓reduceIte, hA1, hA2, hA3]; decide
  · intro m tg hm _
    have hlt : m < B1 := r.net.lt_nextId_of_mem hm
    have hlt3 : m < B3 := Nat.lt_trans hlt (Nat.lt_of_le_of_lt (Nat.le_add_right B1 1) hB1LtB3)
    exact ⟨hlt3, Nat.lt_of_lt_of_le hlt3 (Nat.le_add_right B3 1)⟩
  · intro m tg hm
    rw [hNet3, contract_node_iff] at hm
    rcases hm with ⟨hm2, hmb, hne11⟩ | ⟨k3, hk3, rfl⟩
    · rw [hNet2, contract_node_iff] at hm2
      simp only [List.not_mem_nil, false_and, exists_false, or_false] at hm2
      obtain ⟨hm1, hml, hne10⟩ := hm2
      rw [hNet1, contract_node_iff] at hm1
      rcases hm1 with ⟨hm0, hma, hmq⟩ | ⟨k1, hk1, rfl⟩
      · exact .inr (.inr ⟨hm0, by simp [hmq, hma, hml, hmb]⟩)
      · cases isApp with
        | false =>
          simp only [rhsRot, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk1
          rcases hk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact False.elim (hne10 rfl)
          · exact False.elim (hne11 rfl)
        | true =>
          simp only [rhsRot, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk1
          rcases hk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact False.elim (hne10 rfl)
          · exact False.elim (hne11 rfl)
    · cases isApp with
      | false =>
        simp only [rhsRot, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk3
        rcases hk3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
      | true =>
        simp only [rhsRot, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk3
        rcases hk3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
  · intro m tg hm hNot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    have hlt : m < B1 := r.net.lt_nextId_of_mem hm
    have hm1 : (m, tg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hm hNot.2.1 hNot.1
    have hm2 : (m, tg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hm1 hNot.2.2.1 (ne_of_lt_add hlt)
    exact hNet3.symm ▸ contract_hasNode_old hm2 hNot.2.2.2 (ne_of_lt_add hlt)
  · intro x y hxy hx hy
    have hxy1 : r1.net.HasWire x y :=
      hNet1.symm ▸ contract_hasWire_old hxy (hx.away_of_awayList (by simp) (by simp)) (hy.away_of_awayList (by simp) (by simp))
    have hxy2 : r2.net.HasWire x y :=
      hNet2.symm ▸ contract_hasWire_old hxy1
        (away_combine (away_of_mem_awayList hx (by simp)) (away_fresh_of_wire wfr hxy 0 0))
        (away_combine (away_of_mem_awayList hy (by simp)) (away_fresh_of_wire wfr hxy.symm 0 0))
    exact hNet3.symm ▸ contract_hasWire_old hxy2
      (away_combine (away_of_mem_awayList hx (by simp)) (away_fresh_of_wire wfr hxy 1 1))
      (away_combine (away_of_mem_awayList hy (by simp)) (away_fresh_of_wire wfr hxy.symm 1 1))

/-- **Inductive `allLAPP` Exponential Tower Reduction Lemma**:
    reducing a `FrozenTower` of height `k` against a consumer `q` (`.nfrcNeg` or `.app`) takes
    EXACTLY `reduceTowerStats k = (12·2^k - 6k - 12, 2^(k+1) - 2, 2^k - k - 1, 3·2^k - 2k - 3, 0, 2^(k+1) - 2k - 2, 2^(k+1) - 2)`
    steps, leaving a fresh consumer `q'` wired directly to a bare `idTerm` `lamId`! -/
private theorem reduce_consumer_tower {A : Placement} {t : Term} (ct : t.Closed) :
    ∀ k {fs0 : List Frame} {r : RefState} {q rootId minCut : Nat} {isApp : Bool} {S : List Nat}
      {ext₁ ext₂ : Endpoint},
      Trace (RefFire compareRequests) fs0 (refInit A t) r →
      HasConsumer r.net q isApp ext₁ ext₂ →
      q ∉ S →
      ext₁.awayList (q :: S) →
      (isApp = true → ext₂.awayList (q :: S)) →
      FrozenTower r k (.port q 0) rootId S minCut →
      ∃ fs u q' lamId,
        Trace (RefFire compareRequests) fs r u ∧
        actionStats (fs.map Frame.action) = reduceTowerStats k ∧
        q' ≠ lamId ∧
        (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ q :: S → m ≠ q' ∧ m ≠ lamId) ∧
        HasConsumer u.net q' isApp ext₁ ext₂ ∧
        BareId u.net lamId (.port q' 0) ∧
        (∀ m tg, (m, tg) ∈ u.net.nodes → m = q' ∨ m = lamId ∨ ((m, tg) ∈ r.net.nodes ∧ m ∉ q :: S)) ∧
        (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ q :: S → (m, tg) ∈ u.net.nodes) ∧
        (∀ x y, r.net.HasWire x y → x.awayList (q :: S) → y.awayList (q :: S) → u.net.HasWire x y) ∧
        (∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ q :: S → requestAt u m = requestAt r m)
  | 0, _, r, q, lamId, minCut, isApp, S, ext₁, ext₂, _, hCons, hQNot, _, _, hT => by
    cases hT with
    | base hId =>
      have hNe : q ≠ lamId := fun eq => hQNot (by simp [eq])
      refine ⟨[], r, q, lamId, .nil, rfl, hNe, ?_, hCons, hId, ?_,
        fun _ _ h _ => h, fun _ _ h _ _ => h, fun _ _ _ _ => rfl⟩
      · intro m _ _ hNot
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
        exact ⟨hNot.1, hNot.2⟩
      · intro m tg hm
        by_cases hq : m = q
        · exact .inl hq
        · by_cases hl : m = lamId
          · exact .inr (.inl hl)
          · exact .inr (.inr ⟨hm, by simp [hq, hl]⟩)
  | k + 1, fs0, r, q, a, minCut, isApp, S_all, ext₁, ext₂, tr0, hCons, hQNotAll, hAw1, hAw2, hT => by
    cases hT with
    | @step _ _ _ l b f subRoot _ S df hL haS hlS hbS hfS hReqF hCutF hSubT =>
      simp only [List.mem_cons, not_or] at hQNotAll
      have hQNot4 : q ∉ [a, l, b, f] := by simp [hQNotAll.1, hQNotAll.2.1, hQNotAll.2.2.1, hQNotAll.2.2.2.1]
      have hSubRootMem : subRoot ∈ S := hSubT.root_mem.1
      have hSubAw5 : (Endpoint.port subRoot 0).awayList [q, a, l, b, f] := by
        simp only [Endpoint.awayList, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun eq => hQNotAll.2.2.2.2 (eq ▸ hSubRootMem), fun eq => haS (eq ▸ hSubRootMem),
               fun eq => hlS (eq ▸ hSubRootMem), fun eq => hbS (eq ▸ hSubRootMem), fun eq => hfS (eq ▸ hSubRootMem)⟩
      have hAw5 (e : Endpoint) (h : e.awayList (q :: a :: l :: b :: f :: S)) : e.awayList [q, a, l, b, f] := by
        cases e with
        | pin _ => trivial
        | port n _ =>
          simp only [Endpoint.awayList, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      -- Stage 1: 3-step open (lapp × c, lam × app, lapp × c)
      obtain ⟨fs1, r1, appMid, qOut, tr1, st1, hMidNeQOut, hLt1, hAppMid1, hCons1, hQOutMid1,
              hF1, hReqF1, hFSub1, hF1Mid1, hF2Mid1, hNodes1Out, hNodes1In, hWires1, hReq1⟩ :=
        open_frozen_layer_gadget ct tr0 hCons hL hQNot4 hSubT.root_mem.2
          (hAw5 ext₁ hAw1) (fun h => hAw5 ext₂ (hAw2 h)) hSubAw5
      have tr01 : Trace (RefFire compareRequests) (fs0 ++ fs1) (refInit A t) r1 := trace_append tr0 tr1
      have hNotIn4 : ∀ m ∈ S, m ∉ [q, a, l, b] := by
        intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun eq => hQNotAll.2.2.2.2 (eq ▸ hm), fun eq => haS (eq ▸ hm),
               fun eq => hlS (eq ▸ hm), fun eq => hbS (eq ▸ hm)⟩
      have hSubT1 : FrozenTower r1 k (.port f 0) subRoot S (df.base.cut.length + 1) :=
        hSubT.transport hFSub1
          (fun m tg hm hM => hNodes1In m tg hM (hNotIn4 m hm))
          (fun m₁ s₁ m₂ s₂ h1 h2 hw => hWires1 _ _ hw (hNotIn4 m₁ h1) (hNotIn4 m₂ h2))
          (fun m hm => by
            obtain ⟨tg, htg⟩ := hSubT.mem_nodes m hm
            exact hReq1 m tg htg (hNotIn4 m hm))
      have hMidNotFS : appMid ∉ f :: S := by
        simp only [List.mem_cons, not_or]
        refine ⟨Nat.ne_of_gt (hLt1 f .dupNeg hL.nodeF (by simp [Ne.symm hQNotAll.2.2.2.1, hL.distinct.2.2.1.symm, hL.distinct.2.2.2.2.1.symm, hL.distinct.2.2.2.2.2.symm])).1, ?_⟩
        intro hS; obtain ⟨tg, htg⟩ := hSubT.mem_nodes appMid hS
        exact Nat.lt_irrefl appMid (hLt1 appMid tg htg (hNotIn4 appMid hS)).1
      -- Stage 2: copy_tower_allLapp k (f with S)
      obtain ⟨fs2, r2, root₁, root₂, S₁, S₂, tr2, st2, hDisj12, hLt2, hT1_2, hT2_2,
              hNodes2Out, hNodes2In, hWires2, hReq2⟩ :=
        copy_tower_allLapp ct k tr01 hF1 (hReqF1.trans hReqF) (Nat.lt_succ_self _) hfS
          hF1Mid1 hF2Mid1 hMidNotFS hMidNotFS hSubT1
      have tr02 : Trace (RefFire compareRequests) ((fs0 ++ fs1) ++ fs2) (refInit A t) r2 := trace_append tr01 tr2
      have hQOutNotFS : qOut ∉ f :: S := by
        simp only [List.mem_cons, not_or]
        refine ⟨Nat.ne_of_gt (hLt1 f .dupNeg hL.nodeF (by simp [Ne.symm hQNotAll.2.2.2.1, hL.distinct.2.2.1.symm, hL.distinct.2.2.2.2.1.symm, hL.distinct.2.2.2.2.2.symm])).2, ?_⟩
        intro hS; obtain ⟨tg, htg⟩ := hSubT.mem_nodes qOut hS
        exact Nat.lt_irrefl qOut (hLt1 qOut tg htg (hNotIn4 qOut hS)).2
      have hNodeQOut1 : ∃ tg, (qOut, tg) ∈ r1.net.nodes := by
        cases isApp <;> simp [HasConsumer] at hCons1 <;> exact ⟨_, hCons1.1⟩
      have hAppMid2 : (appMid, Tag.app) ∈ r2.net.nodes := hNodes2In appMid .app hAppMid1 hMidNotFS
      have hQOutMid2 : r2.net.HasWire (.port qOut 0) (.port appMid 2) :=
        hWires2 _ _ hQOutMid1 hQOutNotFS hMidNotFS
      have hCons2 : HasConsumer r2.net qOut isApp ext₁ ext₂ := by
        have hExtAwFS (e : Endpoint) (he : e.awayList (q :: a :: l :: b :: f :: S)) : e.awayList (f :: S) := by
          cases e with
          | pin _ => trivial
          | port n _ =>
            simp only [Endpoint.awayList, List.mem_cons, not_or] at he ⊢
            exact ⟨he.2.2.2.2.1, he.2.2.2.2.2⟩
        cases isApp with
        | false =>
          exact ⟨hNodes2In qOut .nfrcNeg hCons1.1 hQOutNotFS,
                 hWires2 _ _ hCons1.2 hQOutNotFS (hExtAwFS ext₁ hAw1)⟩
        | true =>
          exact ⟨hNodes2In qOut .app hCons1.1 hQOutNotFS,
                 hWires2 _ _ hCons1.2.1 hQOutNotFS (hExtAwFS ext₁ hAw1),
                 hWires2 _ _ hCons1.2.2 hQOutNotFS (hExtAwFS ext₂ (hAw2 rfl))⟩
      have hConsMid2 : HasConsumer r2.net appMid true (.port root₂ 0) (.port qOut 0) :=
        ⟨hAppMid2, hT2_2.root_mem.2, hQOutMid2.symm⟩
      have hMidNotS1 : appMid ∉ S₁ := fun h1 =>
        Nat.lt_irrefl appMid (hLt2 appMid (List.mem_append_left _ h1) appMid .app hAppMid1 hMidNotFS)
      have hQOutNotS1 : qOut ∉ S₁ := by
        intro h1; obtain ⟨tg, htg⟩ := hNodeQOut1
        exact Nat.lt_irrefl qOut (hLt2 qOut (List.mem_append_left _ h1) qOut tg htg hQOutNotFS)
      have hRoot2NotMidS1 : (Endpoint.port root₂ 0).awayList (appMid :: S₁) := by
        simp only [Endpoint.awayList, List.mem_cons, not_or]
        refine ⟨fun eq => ?_, fun h1 => hDisj12 root₂ h1 hT2_2.root_mem.1⟩
        subst eq
        exact Nat.lt_irrefl root₂ (hLt2 root₂ (List.mem_append_right _ hT2_2.root_mem.1) root₂ .app hAppMid1 hMidNotFS)
      have hQOutAwMidS1 : (Endpoint.port qOut 0).awayList (appMid :: S₁) := by
        simp [Endpoint.awayList, hMidNeQOut.symm, hQOutNotS1]
      -- Stage 3: IH on appMid + S₁ (isApp = true)
      obtain ⟨fs3, r3, mid', lam1, tr3, st3, hMid'NeLam1, hNe3, hConsMid3, hId1_3,
              hNodes3Out, hNodes3In, hWires3, hReq3⟩ :=
        reduce_consumer_tower ct k tr02 hConsMid2 hMidNotS1 hRoot2NotMidS1 (fun _ => hQOutAwMidS1) hT1_2
      have tr03 : Trace (RefFire compareRequests) (((fs0 ++ fs1) ++ fs2) ++ fs3) (refInit A t) r3 := trace_append tr02 tr3
      have wf3 : r3.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr03.steps
      -- Stage 4: 1 BETA step (lam1 : .lam × mid' : .app) fusing (.port qOut 0) to (.port root₂ 0)!
      have hAct4 : ActiveAt nativeSignature r3.net lam1 mid' .lam .app :=
        ⟨hMid'NeLam1.symm, hId1_3.node, hConsMid3.1, rfl, rfl, hId1_3.root.symm⟩
      have hRhs4 : nativeRhs (compareRequests r3 lam1 mid') .lam .app =
          some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by
        cases compareRequests r3 lam1 mid' <;> rfl
      let s4 := RefFire.fire (oracle := compareRequests) hAct4 hRhs4
      let r4 := fireTarget s4
      have tr04 : Trace (RefFire compareRequests) ((((fs0 ++ fs1) ++ fs2) ++ fs3) ++ [_]) (refInit A t) r4 :=
        trace_append tr03 (.cons s4 .nil)
      have hQOutNotMidS1 : qOut ∉ appMid :: S₁ := by simp [hMidNeQOut.symm, hQOutNotS1]
      have hS2NotMidS1 : ∀ m ∈ S₂, m ∉ appMid :: S₁ := by
        intro m hm
        simp only [List.mem_cons, not_or]
        refine ⟨fun eq => ?_, fun h1 => hDisj12 m h1 hm⟩
        subst eq
        exact Nat.lt_irrefl m (hLt2 m (List.mem_append_right _ hm) m .app hAppMid1 hMidNotFS)
      have hQOutNe3 : qOut ≠ mid' ∧ qOut ≠ lam1 := by
        obtain ⟨tg, htg⟩ := hNodeQOut1
        exact hNe3 qOut tg (hNodes2In qOut tg htg hQOutNotFS) hQOutNotMidS1
      have hRoot2Ne3 : root₂ ≠ mid' ∧ root₂ ≠ lam1 := by
        obtain ⟨tg, htg⟩ := hT2_2.mem_nodes root₂ hT2_2.root_mem.1
        exact hNe3 root₂ tg htg (hS2NotMidS1 root₂ hT2_2.root_mem.1)
      have hQOutNeRoot2 : qOut ≠ root₂ := by
        intro eq; subst eq; obtain ⟨tg, htg⟩ := hNodeQOut1
        exact Nat.lt_irrefl qOut (hLt2 qOut (List.mem_append_right _ hT2_2.root_mem.1) qOut tg htg hQOutNotFS)
      have hQOutRoot2_4 : r4.net.HasWire (.port qOut 0) (.port root₂ 0) :=
        beta_fused_id wf3 hAct4 hRhs4 ⟨hQOutNe3.2, hQOutNe3.1⟩ ⟨hRoot2Ne3.2, hRoot2Ne3.1⟩
          (by intro h; exact hQOutNeRoot2 (Endpoint.port.inj h).1)
          hConsMid3.2.2.symm hId1_3.loop.symm hConsMid3.2.1
      have hCons4 : HasConsumer r4.net qOut isApp ext₁ ext₂ := by
        have hExtAw3 (e : Endpoint) (he : e.awayList (q :: a :: l :: b :: f :: S))
            (hwR : ∃ y, r.net.HasWire e y) :
            e.awayList (appMid :: S₁) ∧ e.away lam1 mid' := by
          cases e with
          | pin _ => exact ⟨trivial, trivial⟩
          | port n sl =>
            have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
            obtain ⟨y, hwy⟩ := hwR
            obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfr).declared (FanNativeWires.end_of_wire hwy)
            simp only [Endpoint.awayList, List.mem_cons, not_or] at he
            have hNot4 : n ∉ [q, a, l, b] := by simp [he.1, he.2.1, he.2.2.1, he.2.2.2.1]
            have hm1 := hNodes1In n tg hm hNot4
            have hNotFS : n ∉ f :: S := by simp [he.2.2.2.2.1, he.2.2.2.2.2]
            have hm2 := hNodes2In n tg hm1 hNotFS
            have hNotMidS1 : n ∉ appMid :: S₁ := by
              simp only [List.mem_cons, not_or]
              exact ⟨Nat.ne_of_lt (hLt1 n tg hm hNot4).1, fun h1 =>
                Nat.lt_irrefl n (hLt2 n (List.mem_append_left _ h1) n tg hm1 hNotFS)⟩
            have hNe := hNe3 n tg hm2 hNotMidS1
            exact ⟨hNotMidS1, ⟨hNe.2, hNe.1⟩⟩
        cases isApp with
        | false =>
          have h1 := hExtAw3 ext₁ hAw1 ⟨.port q 1, hCons.2.symm⟩
          exact ⟨contract_hasNode_old (hNodes3In qOut .nfrcNeg hCons2.1 hQOutNotMidS1) hQOutNe3.2 hQOutNe3.1,
                 contract_hasWire_old (hWires3 _ _ hCons2.2 hQOutNotMidS1 h1.1) ⟨hQOutNe3.2, hQOutNe3.1⟩ h1.2⟩
        | true =>
          have h1 := hExtAw3 ext₁ hAw1 ⟨.port q 1, hCons.2.1.symm⟩
          have h2 := hExtAw3 ext₂ (hAw2 rfl) ⟨.port q 2, hCons.2.2.symm⟩
          exact ⟨contract_hasNode_old (hNodes3In qOut .app hCons2.1 hQOutNotMidS1) hQOutNe3.2 hQOutNe3.1,
                 contract_hasWire_old (hWires3 _ _ hCons2.2.1 hQOutNotMidS1 h1.1) ⟨hQOutNe3.2, hQOutNe3.1⟩ h1.2,
                 contract_hasWire_old (hWires3 _ _ hCons2.2.2 hQOutNotMidS1 h2.1) ⟨hQOutNe3.2, hQOutNe3.1⟩ h2.2⟩
      have hT2_4 : FrozenTower r4 k (.port qOut 0) root₂ S₂ (df.base.cut.length + 1) :=
        hT2_2.transport hQOutRoot2_4
          (fun m tg hm hM2 => by
            have hNot := hS2NotMidS1 m hm
            have hNe := hNe3 m tg hM2 hNot
            exact contract_hasNode_old (hNodes3In m tg hM2 hNot) hNe.2 hNe.1)
          (fun m₁ s₁ m₂ s₂ h1 h2 hw => by
            have hN1 := hS2NotMidS1 m₁ h1
            have hN2 := hS2NotMidS1 m₂ h2
            obtain ⟨tg1, htg1⟩ := hT2_2.mem_nodes m₁ h1
            obtain ⟨tg2, htg2⟩ := hT2_2.mem_nodes m₂ h2
            have hNe1 := hNe3 m₁ tg1 htg1 hN1
            have hNe2 := hNe3 m₂ tg2 htg2 hN2
            exact contract_hasWire_old (hWires3 _ _ hw hN1 hN2) ⟨hNe1.2, hNe1.1⟩ ⟨hNe2.2, hNe2.1⟩)
          (fun m hm => by
            obtain ⟨tg, htg⟩ := hT2_2.mem_nodes m hm
            have hNot := hS2NotMidS1 m hm
            have hNe := hNe3 m tg htg hNot
            have hm3 := hNodes3In m tg htg hNot
            have hlt3 := r3.net.lt_nextId_of_mem hm3
            exact (requestAt_old ct tr03 s4 hlt3 hNe.2 hNe.1).trans (hReq3 m tg htg hNot))
      have hQOutNotS2 : qOut ∉ S₂ := by
        intro h2; obtain ⟨tg, htg⟩ := hNodeQOut1
        exact Nat.lt_irrefl qOut (hLt2 qOut (List.mem_append_right _ h2) qOut tg htg hQOutNotFS)
      have hAwQOutS2 (e : Endpoint) (he : e.awayList (q :: a :: l :: b :: f :: S))
          (hw : ∃ y, r.net.HasWire e y) : e.awayList (qOut :: S₂) := by
        cases e with
        | pin _ => trivial
        | port n sl =>
          have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
          obtain ⟨y, hwy⟩ := hw
          obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfr).declared (FanNativeWires.end_of_wire hwy)
          simp only [Endpoint.awayList, List.mem_cons, not_or] at he ⊢
          have hNot4 : n ∉ [q, a, l, b] := by simp [he.1, he.2.1, he.2.2.1, he.2.2.2.1]
          have hm1 := hNodes1In n tg hm hNot4
          have hNotFS : n ∉ f :: S := by simp [he.2.2.2.2.1, he.2.2.2.2.2]
          exact ⟨Nat.ne_of_lt (hLt1 n tg hm hNot4).2, fun h2 =>
            Nat.lt_irrefl n (hLt2 n (List.mem_append_right _ h2) n tg hm1 hNotFS)⟩
      have hAw1_4 : ext₁.awayList (qOut :: S₂) := hAwQOutS2 ext₁ hAw1 ⟨.port q 1, by cases isApp <;> simp [HasConsumer] at hCons <;> first | exact hCons.2.symm | exact hCons.2.1.symm⟩
      have hAw2_4 : isApp = true → ext₂.awayList (qOut :: S₂) := fun hIA =>
        hAwQOutS2 ext₂ (hAw2 hIA) ⟨.port q 2, by subst hIA; simp [HasConsumer] at hCons; exact hCons.2.2.symm⟩
      -- Stage 5: IH on qOut + S₂ (original `isApp`)
      obtain ⟨fs5, r5, q', lam', tr5, st5, hQ'NeLam', hNe5, hCons5, hId5,
              hNodes5Out, hNodes5In, hWires5, hReq5⟩ :=
        reduce_consumer_tower ct k tr04 hCons4 hQOutNotS2 hAw1_4 hAw2_4 hT2_4
      -- Assemble all 5 stages!
      have hSurvOld : ∀ m tg, (m, tg) ∈ r.net.nodes → m ∉ q :: a :: l :: b :: f :: S →
          (m, tg) ∈ r1.net.nodes ∧ m ∉ f :: S ∧ (m, tg) ∈ r2.net.nodes ∧ m ∉ appMid :: S₁ ∧
          (m, tg) ∈ r3.net.nodes ∧ m ≠ mid' ∧ m ≠ lam1 ∧ (m, tg) ∈ r4.net.nodes ∧ m ∉ qOut :: S₂ := by
        intro m tg hm hNotAll
        simp only [List.mem_cons, not_or] at hNotAll
        have hNot4 : m ∉ [q, a, l, b] := by simp [hNotAll.1, hNotAll.2.1, hNotAll.2.2.1, hNotAll.2.2.2.1]
        have hm1 := hNodes1In m tg hm hNot4
        have hNotFS : m ∉ f :: S := by simp [hNotAll.2.2.2.2.1, hNotAll.2.2.2.2.2]
        have hm2 := hNodes2In m tg hm1 hNotFS
        have hNotMidS1 : m ∉ appMid :: S₁ := by
          simp only [List.mem_cons, not_or]
          exact ⟨Nat.ne_of_lt (hLt1 m tg hm hNot4).1, fun h1 =>
            Nat.lt_irrefl m (hLt2 m (List.mem_append_left _ h1) m tg hm1 hNotFS)⟩
        have hm3 := hNodes3In m tg hm2 hNotMidS1
        have hNe3m := hNe3 m tg hm2 hNotMidS1
        have hm4 : (m, tg) ∈ r4.net.nodes := contract_hasNode_old hm3 hNe3m.2 hNe3m.1
        have hNotQOutS2 : m ∉ qOut :: S₂ := by
          simp only [List.mem_cons, not_or]
          exact ⟨Nat.ne_of_lt (hLt1 m tg hm hNot4).2, fun h2 =>
            Nat.lt_irrefl m (hLt2 m (List.mem_append_right _ h2) m tg hm1 hNotFS)⟩
        exact ⟨hm1, hNotFS, hm2, hNotMidS1, hm3, hNe3m.1, hNe3m.2, hm4, hNotQOutS2⟩
      refine ⟨fs1 ++ fs2 ++ fs3 ++ [frameOf compareRequests r3 lam1 mid' .lam .app] ++ fs5, r5, q', lam',
        trace_append (trace_append (trace_append (trace_append tr1 tr2) tr3) (.cons s4 .nil)) tr5,
        ?_, hQ'NeLam', ?_, hCons5, hId5, ?_, ?_, ?_, ?_⟩
      · have hA4 : (frameOf compareRequests r3 lam1 mid' .lam .app).action = actionOf .lam .app false := by simp [frameOf, actionOf]
        simp only [List.map_append, List.map_cons, List.map_nil, hA4, actionStats_append, st1, st2, st3, st5]
        have hPow : k + 1 ≤ 2 ^ k := two_pow_ge_succ k
        have hAct4 : actionStats [actionOf .lam .app false] = ⟨1, 1, 0, 0, 0, 0, 0⟩ := by decide
        rw [hAct4]
        simp only [copyTowerStats, reduceTowerStats, Nat.pow_succ]
        congr 1 <;> omega
      · intro m tg hm hNotAll
        obtain ⟨_, _, _, _, _, _, _, hm4, hNotQOutS2⟩ := hSurvOld m tg hm hNotAll
        exact hNe5 m tg hm4 hNotQOutS2
      · intro m tg hm
        rcases hNodes5Out m tg hm with rfl | rfl | ⟨hm4, hNotQOutS2⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · rw [contract_node_iff] at hm4
          simp only [List.not_mem_nil, false_and, exists_false, or_false] at hm4
          obtain ⟨hm3, hNeLam1, hNeMid'⟩ := hm4
          rcases hNodes3Out m tg hm3 with rfl | rfl | ⟨hm2, hNotMidS1⟩
          · exact False.elim (hNeMid' rfl)
          · exact False.elim (hNeLam1 rfl)
          · rcases hNodes2Out m tg hm2 with hS12 | ⟨hm1, hNotFS⟩
            · simp only [List.mem_append] at hS12
              simp only [List.mem_cons, not_or] at hNotMidS1 hNotQOutS2
              rcases hS12 with h1 | h2
              · exact False.elim (hNotMidS1.2 h1)
              · exact False.elim (hNotQOutS2.2 h2)
            · rcases hNodes1Out m tg hm1 with rfl | rfl | ⟨hm0, hNot4⟩
              · exact False.elim (hNotMidS1 (List.mem_cons_self ..))
              · exact False.elim (hNotQOutS2 (List.mem_cons_self ..))
              · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot4 hNotFS
                exact .inr (.inr ⟨hm0, by simp [hNot4.1, hNot4.2.1, hNot4.2.2.1, hNot4.2.2.2, hNotFS.1, hNotFS.2]⟩)
      · intro m tg hm hNotAll
        obtain ⟨_, _, _, _, _, _, _, hm4, hNotQOutS2⟩ := hSurvOld m tg hm hNotAll
        exact hNodes5In m tg hm4 hNotQOutS2
      · intro x y hxy hx hy
        have hPipe (e : Endpoint) (he : e.awayList (q :: a :: l :: b :: f :: S))
            (hw : ∃ z, r.net.HasWire e z) :
            e.awayList [q, a, l, b] ∧ e.awayList (f :: S) ∧ e.awayList (appMid :: S₁) ∧
            e.away lam1 mid' ∧ e.awayList (qOut :: S₂) := by
          cases e with
          | pin _ => exact ⟨trivial, trivial, trivial, trivial, trivial⟩
          | port n sl =>
            have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
            obtain ⟨z, hwz⟩ := hw
            obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfr).declared (FanNativeWires.end_of_wire hwz)
            obtain ⟨_, hNotFS, _, hNotMidS1, _, hNeM, hNeL, _, hNotQOutS2⟩ := hSurvOld n tg hm he
            simp only [Endpoint.awayList, List.mem_cons, not_or] at he
            exact ⟨by simp [Endpoint.awayList, he.1, he.2.1, he.2.2.1, he.2.2.2.1],
                   hNotFS, hNotMidS1, ⟨hNeL, hNeM⟩, hNotQOutS2⟩
        obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := hPipe x hx ⟨y, hxy⟩
        obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := hPipe y hy ⟨x, hxy.symm⟩
        exact hWires5 x y (contract_hasWire_old (hWires3 x y (hWires2 x y (hWires1 x y hxy hx1 hy1) hx2 hy2) hx3 hy3) hx4 hy4) hx5 hy5
      · intro m tg hm hNotAll
        obtain ⟨hm1, hNotFS, hm2, hNotMidS1, hm3, hNeM, hNeL, hm4, hNotQOutS2⟩ := hSurvOld m tg hm hNotAll
        simp only [List.mem_cons, not_or] at hNotAll
        have hNot4 : m ∉ [q, a, l, b] := by simp [hNotAll.1, hNotAll.2.1, hNotAll.2.2.1, hNotAll.2.2.2.1]
        have hlt3 := r3.net.lt_nextId_of_mem hm3
        rw [hReq5 m tg hm4 hNotQOutS2,
            requestAt_old ct tr03 s4 hlt3 hNeL hNeM,
            hReq3 m tg hm2 hNotMidS1,
            hReq2 m tg hm1 hNotFS,
            hReq1 m tg hm hNot4]

private theorem fromOrigin_under_arg (o : Compiler.CompiledForks.Origin) (q : SourceForkRequests.Request)
    (hq : SourceForkRequests.fromOrigin o = some q) :
    ∃ q', SourceForkRequests.fromOrigin { o with owner := .arg :: o.owner } = some q' ∧
      q'.cut.length = q.cut.length + 1 := by
  unfold SourceForkRequests.fromOrigin at hq ⊢
  cases hr : o.right.uses with
  | nil => simp [hr] at hq
  | cons hd tl =>
    simp only [hr, List.head?_cons, Option.map_some, Option.some.injEq] at hq ⊢
    subst q
    exact ⟨_, rfl, by simp⟩

private theorem emit_allLapp_sharedIdTower (n : Nat) (path : List Branch) (sink : Endpoint)
    (s : Compiler.Builder) (hBound : ∀ m tg, (m, tg) ∈ s.nodes → m < s.next)
    (r0 : RefState)
    (hNet : r0.net = ⟨(Compiler.emit allLAPP path sink s (sharedIdTower n)).1.nodes.reverse,
                      (Compiler.emit allLAPP path sink s (sharedIdTower n)).1.wires.reverse⟩)
    (depth : Nat)
    (hReq : ∀ id o q, id ∈ List.range' s.next (4 * n + 1) →
      Compiler.CompiledForks.lookup allLAPP id path sink s (sharedIdTower n) = some o →
      SourceForkRequests.fromOrigin o = some q →
      ∃ d, requestAt r0 id = some d ∧ d.base.cut.length = depth + q.cut.length) :
    let out := (Compiler.emit allLAPP path sink s (sharedIdTower n)).1
    out.next = s.next + (4 * n + 1) ∧
    (∀ m tg, (m, tg) ∈ out.nodes → m ∈ List.range' s.next (4 * n + 1) ∨ (m, tg) ∈ s.nodes) ∧
    FrozenTower r0 n sink s.next (List.range' s.next (4 * n + 1)) (depth + 3) := by
  induction n generalizing path sink s depth with
  | zero =>
    have hEq := emit_idTerm allLAPP path sink s
    dsimp only [sharedIdTower] at hNet ⊢
    rw [hEq] at hNet ⊢
    refine ⟨by simp [Compiler.Builder.cell, Compiler.Builder.link], ?_, ?_⟩
    · intro m tg hm
      simp only [Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hOld
      · exact .inl (by simp [List.range'])
      · exact .inr hOld
    · change FrozenTower r0 0 sink s.next [s.next] (depth + 3)
      exact .base ⟨by rw [hNet]; simp [Compiler.Builder.cell, Compiler.Builder.link],
        by rw [hNet]; exact .inl (by simp [Compiler.Builder.cell, Compiler.Builder.link]),
        by rw [hNet]; exact .inl (by simp [Compiler.Builder.cell, Compiler.Builder.link])⟩
  | succ n ih =>
    let a := s.next
    let s1 := (s.cell .lapp).link sink (.port a 0)
    let l := s.next + 1
    let s2 := (s1.cell .lam).link (.port a 2) (.port l 0)
    let b := s.next + 2
    let s3 := (s2.cell .lapp).link (.port l 2) (.port b 0)
    let f := s.next + 3
    let afterFn := (((s3.cell .dupNeg).link (.port l 1) (.port f 0)).link (.port f 1) (.port b 2)).link (.port f 2) (.port b 1)
    have hAfterFn : (Compiler.emit allLAPP (path ++ [.fn]) (.port a 2) s1 dupTerm).1 = afterFn := by
      simp [dupTerm, allLAPP, Compiler.emit, Compiler.bindTree, Compiler.bindTreeAux,
        Compiler.binderSinks, Compiler.outerUses, Compiler.Builder.cell, Compiler.Builder.link,
        afterFn, s3, s2, s1, a, l, b, f]
    have hNextAfter : afterFn.next = s.next + 4 := by
      simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link]
    have hBoundAfter : ∀ m tg, (m, tg) ∈ afterFn.nodes → m < afterFn.next := by
      intro m tg hm
      rw [hNextAfter]
      simp only [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link,
        List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hOld
      · omega
      · omega
      · omega
      · omega
      · have := hBound m tg hOld; omega
    have hOutEq : (Compiler.emit allLAPP path sink s (sharedIdTower (n + 1))).1 =
        (Compiler.emit allLAPP (path ++ [.arg]) (.port a 1) afterFn (sharedIdTower n)).1 := by
      simp only [sharedIdTower, Compiler.emit, allLAPP, Bool.false_eq_true, ↓reduceIte, a]
      rw [hAfterFn]
    have hRangeSplit : List.range' s.next (4 * (n + 1) + 1) =
        a :: l :: b :: f :: List.range' afterFn.next (4 * n + 1) := by
      rw [hNextAfter]; exact range'_split4 s.next n
    have hNetSub : r0.net = ⟨(Compiler.emit allLAPP (path ++ [.arg]) (.port a 1) afterFn (sharedIdTower n)).1.nodes.reverse,
                             (Compiler.emit allLAPP (path ++ [.arg]) (.port a 1) afterFn (sharedIdTower n)).1.wires.reverse⟩ := by
      rwa [← hOutEq]
    have hReqSub : ∀ id o q, id ∈ List.range' afterFn.next (4 * n + 1) →
        Compiler.CompiledForks.lookup allLAPP id (path ++ [.arg]) (.port a 1) afterFn (sharedIdTower n) = some o →
        SourceForkRequests.fromOrigin o = some q →
        ∃ d, requestAt r0 id = some d ∧ d.base.cut.length = (depth + 1) + q.cut.length := by
      intro id o q hMem hLook hFrom
      have hGe : afterFn.next ≤ id := range'_ge hMem
      have hNotInAfter : (id, Tag.dupNeg) ∉ afterFn.nodes := fun hm =>
        Nat.not_lt.mpr hGe (hBoundAfter id .dupNeg hm)
      have hLookTop : Compiler.CompiledForks.lookup allLAPP id path sink s (sharedIdTower (n + 1)) =
          some { o with owner := .arg :: o.owner } := by
        unfold sharedIdTower
        unfold Compiler.CompiledForks.lookup
        simp only [allLAPP, Bool.false_eq_true, ↓reduceIte]
        change (if (id, .dupNeg) ∈ (Compiler.emit allLAPP (path ++ [.fn]) (.port a 2) s1 dupTerm).1.nodes then _
                else (Compiler.CompiledForks.lookup allLAPP id (path ++ [.arg]) (.port a 1)
                  (Compiler.emit allLAPP (path ++ [.fn]) (.port a 2) s1 dupTerm).1 (sharedIdTower n)).map
                  (fun d => { d with owner := .arg :: d.owner })) = _
        rw [hAfterFn, if_neg hNotInAfter, hLook]
        rfl
      obtain ⟨q', hFrom', hLen'⟩ := fromOrigin_under_arg o q hFrom
      have hInFull : id ∈ List.range' s.next (4 * (n + 1) + 1) := by
        rw [hRangeSplit]; simp [hMem]
      obtain ⟨d, hd, hCut⟩ := hReq id _ q' hInFull hLookTop hFrom'
      exact ⟨d, hd, by omega⟩
    obtain ⟨hNextSub, hNodesSub, hTowerSub⟩ := ih (path ++ [.arg]) (.port a 1) afterFn hBoundAfter hNetSub (depth + 1) hReqSub
    have hExt : Compiler.CompiledForks.Extends afterFn (Compiler.emit allLAPP (path ++ [.arg]) (.port a 1) afterFn (sharedIdTower n)).1 :=
      Compiler.CompiledForks.emit_extends ..
    -- Top fork `f = s.next + 3` has `cut.length = depth + 3`!
    have hLookF : ∃ oF qF,
        Compiler.CompiledForks.lookup allLAPP f path sink s (sharedIdTower (n + 1)) = some oF ∧
        SourceForkRequests.fromOrigin oF = some qF ∧ qF.cut.length = 3 := by
      have hFInAfter : (f, Tag.dupNeg) ∈ afterFn.nodes := by
        simp [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link, f]
      have hBodyF : (Compiler.emit allLAPP ((path ++ [.fn]) ++ [.body]) (.port l 2) s2 (.app (.var 0) (.var 0))).1 = s3 := by
        simp [allLAPP, Compiler.emit, Compiler.Builder.cell, Compiler.Builder.link, s3, s2, s1, l, b]
      have hOutF : (Compiler.emit allLAPP (path ++ [.fn]) (.port a 2) s1 (.lam (.app (.var 0) (.var 0)))).1 = afterFn := hAfterFn
      have hAllocF : (f, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated s3 afterFn := by
        have hEqNodes : afterFn.nodes = (f, .dupNeg) :: s3.nodes := rfl
        simp [Compiler.BinderUsePartition.allocated, hEqNodes]
      have hSitesF : Compiler.useLocations allLAPP ((path ++ [.fn]) ++ [.body]) (.port l 2) s2 0 (.app (.var 0) (.var 0)) =
          [([Branch.fn], .port b 2), ([Branch.arg], .port b 1)] := rfl
      have hBindF : afterFn = Compiler.bindTree s3 (.port l 1)
          (([([Branch.fn], Endpoint.port b 2), ([Branch.arg], Endpoint.port b 1)] : List (List Branch × Endpoint)).map Prod.snd) := by
        simp [afterFn, s3, s2, s1, Compiler.bindTree, Compiler.bindTreeAux,
          Compiler.Builder.cell, Compiler.Builder.link, f, b]
      obtain ⟨lT, rT, hFindF, hSplitF⟩ := Compiler.BinderUsePartition.fork_at Prod.snd s3 (.port l 1)
        ([([Branch.fn], Endpoint.port b 2), ([Branch.arg], Endpoint.port b 1)] : List (List Branch × Endpoint)) f
        (by rw [← hBindF]; exact hAllocF)
      have hRTUses : rT.uses = [([Branch.arg], Endpoint.port b 1)] := by
        obtain ⟨pre, post, hInt⟩ := hSplitF.interval
        have hLPos := hSplitF.nonemptyLeft
        have hRPos := hSplitF.nonemptyRight
        have hLen := congrArg List.length hInt
        simp only [List.length_append, List.length_cons, List.length_nil] at hLen
        have hPreNil : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hPostNil : post = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hLLen : lT.uses.length = 1 := by omega
        have hRLen : rT.uses.length = 1 := by omega
        subst hPreNil hPostNil
        cases hl : lT.uses with
        | nil => rw [hl] at hLLen; cases hLLen
        | cons u1 tl1 =>
          cases tl1 with
          | cons _ _ => rw [hl] at hLLen; cases hLLen
          | nil =>
            cases hr : rT.uses with
            | nil => rw [hr] at hRLen; cases hRLen
            | cons u2 tl2 =>
              cases tl2 with
              | cons _ _ => rw [hr] at hRLen; cases hRLen
              | nil =>
                rw [hl, hr] at hInt
                simp only [List.nil_append, List.append_nil, List.cons_append, List.cons.injEq] at hInt
                exact congrArg (fun x => [x]) hInt.2.1.symm
      have hLookDup : Compiler.CompiledForks.lookup allLAPP f (path ++ [.fn]) (.port a 2) s1 dupTerm =
          some ⟨[], .app (.var 0) (.var 0), [([.fn], .port b 2), ([.arg], .port b 1)], lT, rT⟩ := by
        unfold dupTerm
        simp only [Compiler.CompiledForks.lookup]
        have hs1n : s1.next = l := by simp [s1, Compiler.Builder.cell, Compiler.Builder.link, l]
        have hStart : (s1.cell .lam).link (.port a 2) (.port l 0) = s2 := rfl
        simp only [hs1n, hStart, hBodyF, hOutF, if_pos hAllocF, hSitesF, hFindF]
        rfl
      have hLookTopF : Compiler.CompiledForks.lookup allLAPP f path sink s (sharedIdTower (n + 1)) =
          some ⟨[.fn], .app (.var 0) (.var 0), [([.fn], .port b 2), ([.arg], .port b 1)], lT, rT⟩ := by
        unfold sharedIdTower Compiler.CompiledForks.lookup
        simp only [allLAPP, Bool.false_eq_true, ↓reduceIte]
        have hEq1 : (s.cell .lapp).link sink (.port s.next 0) = s1 := rfl
        have hEq2 : Endpoint.port s.next 2 = .port a 2 := rfl
        rw [hEq1, hEq2, hAfterFn, if_pos hFInAfter, hLookDup]
        rfl
      refine ⟨_, ⟨[.fn], [.fn, .body, .arg],
        SourceForkRequests.absolute
          ⟨[.fn], .app (.var 0) (.var 0), [([.fn], .port b 2), ([.arg], .port b 1)], lT, rT⟩ lT.uses,
        [[.fn, .body, .arg]]⟩, hLookTopF, ?_, rfl⟩
      simp [SourceForkRequests.fromOrigin, SourceForkRequests.absolute, hRTUses]
    obtain ⟨oF, qF, hLookF', hFromF', hLenF'⟩ := hLookF
    have hFInRange : f ∈ List.range' s.next (4 * (n + 1) + 1) := by rw [hRangeSplit]; simp
    obtain ⟨dF, hReqDF, hCutDF⟩ := hReq f oF qF hFInRange hLookF' hFromF'
    refine ⟨by rw [hOutEq, hNextSub, hNextAfter]; omega, ?_, ?_⟩
    · intro m tg hm
      rw [hOutEq] at hm
      rw [hRangeSplit]
      rcases hNodesSub m tg hm with hSub | hAfter
      · exact .inl (by simp [hSub])
      · simp only [afterFn, s3, s2, s1, Compiler.Builder.cell, Compiler.Builder.link,
          List.mem_cons, Prod.mk.injEq] at hAfter
        rcases hAfter with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hOld
        · exact .inl (by simp [f])
        · exact .inl (by simp [b])
        · exact .inl (by simp [l])
        · exact .inl (by simp [a])
        · exact .inr hOld
    · rw [hRangeSplit]
      have hMemN : ∀ p, p ∈ afterFn.nodes → p ∈ r0.net.nodes := fun p hp => by
        rw [hNetSub]; exact List.mem_reverse.mpr (hExt.nodes hp)
      have hMemW : ∀ w, w ∈ afterFn.wires → w ∈ r0.net.wires := fun w hw => by
        rw [hNetSub]; exact List.mem_reverse.mpr (hExt.wires hw)
      have hNodesAF : afterFn.nodes = (f, .dupNeg) :: (b, .lapp) :: (l, .lam) :: (a, .lapp) :: s.nodes := rfl
      have hWiresAF : afterFn.wires =
          (.port f 2, .port b 1) :: (.port f 1, .port b 2) :: (.port l 1, .port f 0) ::
          (.port l 2, .port b 0) :: (.port a 2, .port l 0) :: (sink, .port a 0) :: s.wires := rfl
      have hLayer : FrozenDLayer r0.net a l b f sink :=
        ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
         hMemN _ (by rw [hNodesAF]; simp),
         hMemN _ (by rw [hNodesAF]; simp),
         hMemN _ (by rw [hNodesAF]; simp),
         hMemN _ (by rw [hNodesAF]; simp),
         .inl (hMemW _ (by rw [hWiresAF]; simp)),
         .inl (hMemW _ (by rw [hWiresAF]; simp)),
         .inl (hMemW _ (by rw [hWiresAF]; simp)),
         .inl (hMemW _ (by rw [hWiresAF]; simp)),
         .inl (hMemW _ (by rw [hWiresAF]; simp)),
         .inl (hMemW _ (by rw [hWiresAF]; simp))⟩
      have hNotInR : ∀ x, x < afterFn.next → x ∉ List.range' afterFn.next (4 * n + 1) := by
        intro x hx hMem; have := range'_ge hMem; omega
      have hCutEq : dF.base.cut.length = depth + 3 := by omega
      exact .step dF hLayer (hNotInR a (by omega)) (hNotInR l (by omega))
        (hNotInR b (by omega)) (hNotInR f (by omega))
        hReqDF (by omega) (by rw [hCutEq]; exact hTowerSub)

/-- **Parametric `∀ n` Exponential Complexity of `sharedIdTower n` under Lazy `allLAPP`**:
    for EVERY `n : Nat` and EVERY `compareRequests` schedule, `refInit allLAPP (sharedIdTower n)`
    halts in EXACTLY **`12·2^n - 6n - 10` steps** (`2^(n+1) - 2` β, `2^n - n - 1` COMM,
    `3·2^n - 2n - 3` ANN, `0` `DUP+×APP`, `2^(n+1) - 2n - 2` `LAPP×DUP−`, `2^(n+1) - 2` rot)
    at a `FanFree` terminal net reading `idTerm`! -/
theorem sharedIdTower_allLAPP_exact (n : Nat) :
    let t := sharedIdTower n
    let exp : ActionStats :=
      ⟨12 * 2 ^ n - 6 * n - 10, 2 ^ (n + 1) - 2, 2 ^ n - n - 1,
       3 * 2 ^ n - 2 * n - 3, 0, 2 ^ (n + 1) - 2 * n - 2, 2 ^ (n + 1) - 2⟩
    ∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP t) out →
      ∃ z, out = some (12 * 2 ^ n - 6 * n - 10, z) ∧
        actionStats (z.past.map Frame.action) = exp ∧
        FanFree z.net ∧
        ReadsRoot z.net idTerm ∧
        fanObservation.denotes z idTerm ∧
        LampingNeededCertificate.CoversNeeded (sharedIdTower_closed n) z.net (keyAt z) := by
  intro t exp
  have ct : t.Closed := sharedIdTower_closed n
  have hnf : t.NormalFormOf idTerm := sharedIdTower_normalFormOf n
  have hInitReq : ∀ id o q, id ∈ List.range' 1 (4 * n + 1) →
      Compiler.CompiledForks.lookup allLAPP id [] (.port 0 0) ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩ t = some o →
      SourceForkRequests.fromOrigin o = some q →
      ∃ d, requestAt (refInit allLAPP t) id = some d ∧ d.base.cut.length = 0 + q.cut.length := by
    intro id o q _ hL hQ
    rw [requestAt_of_refInit ct id, SourceForkRequests.lookup]
    refine ⟨ResidualRequests.Descriptor.initial q, ?_, by simp [ResidualRequests.Descriptor.initial]⟩
    unfold Compiler.CompiledForks.rootLookup
    rw [hL, Option.bind_some, hQ]
    rfl
  obtain ⟨_, hNodes, hTower⟩ := emit_allLapp_sharedIdTower n [] (.port 0 0)
    ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩
    (fun m tg hm => by simp only [List.mem_singleton, Prod.mk.injEq] at hm; change m < 1; omega)
    (refInit allLAPP t) rfl 0 hInitReq
  have hExt : Compiler.CompiledForks.Extends ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩ (rootFragment allLAPP t).1 :=
    Compiler.CompiledForks.emit_extends ..
  have hNode0 : (0, Tag.nfrcNeg) ∈ (refInit allLAPP t).net.nodes :=
    List.mem_reverse.mpr (hExt.nodes (by simp))
  have hPin0 : (refInit allLAPP t).net.HasWire (.pin 0) (.port 0 1) :=
    .inl (List.mem_reverse.mpr (hExt.wires (by simp)))
  have hZeroNot : (0 : Nat) ∉ List.range' 1 (4 * n + 1) := by
    intro h; have := range'_ge h; omega
  have hCons0 : HasConsumer (refInit allLAPP t).net 0 false (.pin 0) (.pin 0) :=
    ⟨hNode0, hPin0.symm⟩
  obtain ⟨fs1, r1, q1, lam1, tr1, st1, _, _, hCons1, hId1, hNodes1Out, _, _, _⟩ :=
    reduce_consumer_tower ct n
      (Trace.nil : Trace (RefFire compareRequests) [] (refInit allLAPP t) (refInit allLAPP t))
      hCons0 hZeroNot trivial (fun h => by cases h) hTower
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr1.steps
  have hOnly1 : ∀ m tg, (m, tg) ∈ r1.net.nodes → m = q1 ∨ m = lam1 := by
    intro m tg hm
    rcases hNodes1Out m tg hm with rfl | rfl | ⟨hm0, hNotAll⟩
    · exact .inl rfl
    · exact .inr rfl
    · simp only [List.mem_cons, not_or] at hNotAll
      rcases hNodes m tg (List.mem_reverse.mp hm0) with hIn | hOld
      · exact False.elim (hNotAll.2 hIn)
      · simp only [List.mem_singleton, Prod.mk.injEq] at hOld
        exact False.elim (hNotAll.1 hOld.1)
  obtain ⟨fs2, z, _, tr2, st2, hStop, hFF, hRead, _⟩ :=
    bare_id_nfrc_finish wf1 hCons1.1 hCons1.2.symm hId1 hOnly1
  have trAll : Trace (RefFire compareRequests) (fs1 ++ fs2) (refInit allLAPP t) z := trace_append tr1 tr2
  have hStatsAll : actionStats ((fs1 ++ fs2).map Frame.action) = exp := by
    rw [List.map_append, actionStats_append, st1, st2]
    have hPow := two_pow_ge_succ n
    simp only [reduceTowerStats, exp]
    congr 1 <;> omega
  have hObs : fanObservation.denotes z idTerm :=
    (FanFreeReadback.retained_iff z (dupPosFree_of_fanFree hFF) idTerm).mpr hRead
  have hCov : LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) :=
    coversNeeded_of_dupPosFree_readsRoot ct hnf trAll hStop (dupPosFree_of_fanFree hFF) hRead
  intro out run
  cases run with
  | finite steps term =>
    obtain ⟨gs, tr', hLen'⟩ := steps.labels
    have stop' := (ref_terminal_iff _ _).mp term
    obtain ⟨_, _, _, hStEq, hFFEq, _, hRdEq, hObsEq, hCovEq⟩ :=
      compareRequests_global_schedule_independence ct trAll tr' hStop stop'
    have hStG : actionStats (gs.map Frame.action) = exp := hStEq.symm.trans hStatsAll
    have hLenG : gs.length = 12 * 2 ^ n - 6 * n - 10 := by
      simpa [actionStats, exp] using congrArg ActionStats.steps hStG
    exact ⟨_, by rw [← hLen', hLenG], (history_actionStats tr').trans hStG,
      hFFEq.mp hFF, (hRdEq idTerm).mp hRead, (hObsEq idTerm).mp hObs, hCovEq.mp hCov⟩
  | infinite inf =>
    obtain ⟨_, preSteps⟩ := inf.prefixOfLength ((fs1 ++ fs2).length + 1)
    obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
    have hLe := (compareRequests_uniform_completion ct trAll hStop trPre).1
    omega

/-- **HEADLINE THEOREM (Exponential `allAPP` vs `allLAPP` Sharing Cost Separation, `∀ n : Nat`)**:
    on the parametric self-doubling tower `sharedIdTower n = D^n I → I`:
    1. **Exact Semantic Agreement (`∀ n`)**: BOTH `refInit allAPP (sharedIdTower n)` and
       `refInit allLAPP (sharedIdTower n)` halt unconditionally on EVERY `compareRequests` schedule
       and read the EXACT same normal form `I` (`ReadsRoot`, `fanObservation`, `CoversNeeded`);
    2. **Linear vs Exponential Complexity**:
       - Optimal-sharing `allAPP`: **`4n + 2` steps**, `2n` β, **`0` COMM**, `n` ANN, **`0` `LAPP×DUP−`**;
       - Lazy `allLAPP`: **`12·2^n - 6n - 10` steps**, `2^(n+1) - 2` β, `2^n - n - 1` COMM,
         `3·2^n - 2n - 3` ANN, `2^(n+1) - 2n - 2` `LAPP×DUP−`;
    3. **Strict Exponential Dominance**: for every `n ≥ 1`, `allAPP` takes strictly fewer steps
       (`4n + 2 < 12·2^n - 6n - 10`), and for every `n ≥ 2`, `allAPP` strictly dominates `allLAPP`
       simultaneously on **steps, β-reductions, COMM fans, ANN fans, and `LAPP×DUP−` duplications**
       (with `allLAPP` growing exponentially `Ω(2^n)` while `allAPP` stays linear `4n + 2`)! -/
theorem sharedIdTower_allAPP_vs_allLAPP_exponential_gap (n : Nat) :
    let t := sharedIdTower n
    let stApp : ActionStats := ⟨4 * n + 2, 2 * n, 0, n, 0, 0, 0⟩
    let stLapp : ActionStats :=
      ⟨12 * 2 ^ n - 6 * n - 10, 2 ^ (n + 1) - 2, 2 ^ n - n - 1,
       3 * 2 ^ n - 2 * n - 3, 0, 2 ^ (n + 1) - 2 * n - 2, 2 ^ (n + 1) - 2⟩
    t.NormalFormOf idTerm ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP t) out →
      ∃ z, out = some (4 * n + 2, z) ∧ actionStats (z.past.map Frame.action) = stApp ∧
        FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP t) out →
      ∃ z, out = some (12 * 2 ^ n - 6 * n - 10, z) ∧ actionStats (z.past.map Frame.action) = stLapp ∧
        FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm) ∧
    (1 ≤ n → stApp.steps < stLapp.steps) ∧
    (2 ≤ n →
      stApp.steps < stLapp.steps ∧ stApp.betas < stLapp.betas ∧
      stApp.comms < stLapp.comms ∧ stApp.anns < stLapp.anns ∧
      stApp.lappDups < stLapp.lappDups) := by
  intro t stApp stLapp
  refine ⟨sharedIdTower_normalFormOf n, ?_, ?_, ?_, ?_⟩
  · intro out run
    obtain ⟨z, hOut, hSt, hFF, hRd, hObs, _⟩ := sharedIdTower_allAPP_exact n out run
    exact ⟨z, hOut, hSt, hFF, hRd, hObs⟩
  · intro out run
    obtain ⟨z, hOut, hSt, hFF, hRd, hObs, _⟩ := sharedIdTower_allLAPP_exact n out run
    exact ⟨z, hOut, hSt, hFF, hRd, hObs⟩
  · intro h1
    have hGe : ∀ k, 1 ≤ k → 10 * k + 12 < 12 * 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => decide
        | succ m =>
          have := ih (by omega)
          rw [Nat.pow_succ]; omega
    have hG := hGe n h1
    simp only [stApp, stLapp]; omega
  · intro h2
    have hGe : ∀ k, 2 ≤ k → 2 * k + 2 < 2 ^ (k + 1) ∧ k + 1 < 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => omega
        | succ m =>
          cases m with
          | zero => decide
          | succ p =>
            have ⟨hA, hB⟩ := ih (by omega)
            have hP1 : 2 ^ (p + 2) = 2 * 2 ^ (p + 1) := by rw [Nat.pow_succ]; omega
            have hP2 : 2 ^ (p + 3) = 2 * 2 ^ (p + 2) := by rw [Nat.pow_succ]; omega
            omega
    have ⟨hA, hB⟩ := hGe n h2
    have hPow := two_pow_ge_succ n
    simp only [stApp, stLapp]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [Nat.pow_succ] at hA ⊢) <;> omega

/-! ### Section 4C: Prefix-Shifted Bisimulation (`PrefixBisim`), Opaque Subterm Replay, & Parametric Sharing Chains (`commIdChain`, `selfDoubleChain`) -/

private theorem mapAddr_inj (p : Source.Addr) : Function.Injective (fun a => p ++ a) :=
  fun _ _ h => List.append_cancel_left h

private theorem mapAddrList_inj (p : Source.Addr) : Function.Injective (List.map (fun a => p ++ a)) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons x xs ih =>
    cases l₂ with
    | nil => cases h
    | cons y ys =>
      obtain ⟨hxy, hxs⟩ := List.cons.inj h
      rw [mapAddr_inj p hxy, ih hxs]

private theorem mapHistory_inj (p : Source.Addr) : Function.Injective (mapHistory p) := by
  intro h₁ h₂
  induction h₁ generalizing h₂ with
  | source a =>
    cases h₂ with
    | source b => intro h; exact congrArg GroupedRequestOrigins.History.source (mapAddr_inj p (GroupedRequestOrigins.History.source.inj h))
    | copy _ _ _ => intro h; cases h
  | copy o₁ s₁ b₁ iho ihb =>
    cases h₂ with
    | source _ => intro h; cases h
    | copy o₂ s₂ b₂ =>
      intro h
      obtain ⟨ho, hs, hb⟩ := GroupedRequestOrigins.History.copy.inj h
      rw [iho ho, mapAddrList_inj p hs, ihb hb]

private theorem mapKey_inj (p : Source.Addr) : Function.Injective (mapKey p) := by
  rintro ⟨h₁, a₁⟩ ⟨h₂, a₂⟩ h
  obtain ⟨hh, ha⟩ := Prod.mk.inj h
  exact Prod.ext (mapHistory_inj p hh) (mapAddr_inj p ha)

private theorem mapHistory_intervalBase (p : Source.Addr) (par : GroupedRequestOrigins.History)
    (sites : List Source.Addr) (obj : GroupedRequestOrigins.History) :
    GroupedRequestOrigins.History.intervalBase (mapHistory p par) (sites.map (p ++ ·)) (mapHistory p obj) =
      mapHistory p (GroupedRequestOrigins.History.intervalBase par sites obj) := by
  cases obj with
  | source a => rfl
  | copy o s b =>
    simp only [mapHistory, GroupedRequestOrigins.History.intervalBase]
    have hCond : (mapHistory p o == mapHistory p par && s.map (p ++ ·) == sites.map (p ++ ·)) =
        (o == par && s == sites) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq, (mapHistory_inj p).eq_iff, (mapAddrList_inj p).eq_iff]
    rw [hCond]
    split <;> rfl

private theorem mapDescriptor_group (p : Source.Addr) (d : ResidualRequests.Descriptor) (side : Bool) :
    (mapDescriptor p d).group side = (d.group side).map (p ++ ·) := by
  cases side <;> rfl

private theorem mapDescriptor_objectBase (p : Source.Addr) (outer inner : ResidualRequests.Descriptor) :
    (mapDescriptor p outer).objectBase (mapDescriptor p inner) =
      mapHistory p (outer.objectBase inner) := by
  unfold ResidualRequests.Descriptor.objectBase
  have hApp : (mapDescriptor p outer).base.left ++ (mapDescriptor p outer).base.right =
      (outer.base.left ++ outer.base.right).map (p ++ ·) := by
    simp [mapDescriptor, mapRequest, List.map_append]
  rw [hApp]
  exact mapHistory_intervalBase p outer.owner (outer.base.left ++ outer.base.right) inner.owner

private theorem mapDescriptor_copied (p : Source.Addr) (outer inner : ResidualRequests.Descriptor) (side : Bool) :
    FrontCopyFanHistory.copied (mapDescriptor p outer) (mapDescriptor p inner) side =
      mapDescriptor p (FrontCopyFanHistory.copied outer inner side) := by
  simp only [FrontCopyFanHistory.copied, mapDescriptor_group, mapDescriptor_objectBase]
  rfl

private theorem mapDescriptor_born (p : Source.Addr) (outer inner : ResidualRequests.Descriptor) (k : Nat) :
    FrontCopyFanHistory.born (mapDescriptor p outer) (mapDescriptor p inner) k =
      (FrontCopyFanHistory.born outer inner k).map (mapDescriptor p) := by
  match k with
  | 0 => simp [FrontCopyFanHistory.born, mapDescriptor_copied]
  | 1 => simp [FrontCopyFanHistory.born, mapDescriptor_copied]
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

private theorem mapDescriptor_asFront (p : Source.Addr) (d : ResidualRequests.Descriptor) :
    (mapDescriptor p d).asFront = mapDescriptor p d.asFront := rfl

private theorem mapDescriptor_initial (p : Source.Addr) (q : SourceForkRequests.Request) :
    ResidualRequests.Descriptor.initial (mapRequest p q) =
      mapDescriptor p (ResidualRequests.Descriptor.initial q) := rfl

theorem PrefixBisim.graphOf_eq {p : Source.Addr} {t₁ t₂ : Term} {A₁ A₂ : Placement}
    {r s : RefState} {f : Names} (h : PrefixBisim p t₁ t₂ A₁ A₂ r s f) :
    graphOf r.net = graphOf s.net :=
  IdentityOperandReduction.graph_of_forward f h.wfR h.wfS h.nodes h.wires

theorem PrefixBisim.keyAt_eq {p : Source.Addr} {t₁ t₂ : Term} {A₁ A₂ : Placement}
    {r s : RefState} {f : Names} (h : PrefixBisim p t₁ t₂ A₁ A₂ r s f)
    {m : Nat} {tg : Tag} (hm : (m, tg) ∈ r.net.nodes) (hf : tg = .dupPos ∨ tg = .dupNeg) :
    keyAt s (f.name m) = (keyAt r m).map (mapKey p) := by
  simp only [keyAt, h.reqs m tg hm hf]
  cases requestAt r m <;> rfl

theorem PrefixBisim.compareRequests_eq {p : Source.Addr} {t₁ t₂ : Term} {A₁ A₂ : Placement}
    {r s : RefState} {f : Names} (h : PrefixBisim p t₁ t₂ A₁ A₂ r s f)
    {m₁ m₂ : Nat} {tg₁ tg₂ : Tag}
    (h1 : (m₁, tg₁) ∈ r.net.nodes) (h2 : (m₂, tg₂) ∈ r.net.nodes)
    (hf1 : tg₁ = .dupPos ∨ tg₁ = .dupNeg) (hf2 : tg₂ = .dupPos ∨ tg₂ = .dupNeg) :
    compareRequests s (f.name m₁) (f.name m₂) = compareRequests r m₁ m₂ := by
  simp only [compareRequests, h.keyAt_eq h1 hf1, h.keyAt_eq h2 hf2]
  cases keyAt r m₁ with
  | none => rfl
  | some k₁ =>
    cases keyAt r m₂ with
    | none => rfl
    | some k₂ =>
      simp only [Option.map_some]
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, (mapKey_inj p).eq_iff])

private theorem PrefixBisim.mate_eq {p : Source.Addr} {t₁ t₂ : Term} {A₁ A₂ : Placement}
    {r s : RefState} {f : Names} (h : PrefixBisim p t₁ t₂ A₁ A₂ r s f) (e : Endpoint) :
    Readback.mate s.net (renameEndpoint f.name e) = (Readback.mate r.net e).map (renameEndpoint f.name) := by
  have regR := FanNativeWires.Regular.of_wellFormed h.wfR
  have regS := FanNativeWires.Regular.of_wellFormed h.wfS
  have hBack := wires_iff_of_bisim h.wfR h.wfS h.nodes h.wires
  cases hm : Readback.mate r.net e with
  | some y =>
    exact ReadbackSockets.mate_of_wire regS (h.wires e y (PassiveReadNormal.mate_wire hm))
  | none =>
    cases hs : Readback.mate s.net (renameEndpoint f.name e) with
    | none => rfl
    | some z =>
      have hwR := hBack (renameEndpoint f.name e) z (PassiveReadNormal.mate_wire hs)
      rw [renameEndpoint_undo] at hwR
      have hR := ReadbackSockets.mate_of_wire regR hwR
      rw [hm] at hR; cases hR

private theorem PrefixBisim.label_eq {p : Source.Addr} {t₁ t₂ : Term} {A₁ A₂ : Placement}
    {r s : RefState} {f : Names} (h : PrefixBisim p t₁ t₂ A₁ A₂ r s f) (m : Nat) :
    Readback.label s.net (f.name m) = Readback.label r.net m := by
  have regR := FanNativeWires.Regular.of_wellFormed h.wfR
  have regS := FanNativeWires.Regular.of_wellFormed h.wfS
  cases hl : Readback.label r.net m with
  | some tg => exact ReadbackSockets.label_of_mem regS ((h.nodes m tg).mp (PassiveReadNormal.label_live hl))
  | none =>
    cases hs : Readback.label s.net (f.name m) with
    | none => rfl
    | some tg =>
      have hR := ReadbackSockets.label_of_mem regR ((h.nodes m tg).mpr (PassiveReadNormal.label_live hs))
      rw [hl] at hR; cases hR

theorem PrefixBisim.atFuel_eq {p : Source.Addr} {t₁ t₂ : Term} {A₁ A₂ : Placement}
    {r s : RefState} {f : Names} (h : PrefixBisim p t₁ t₂ A₁ A₂ r s f) (k : Nat) :
    FrontCopyTerminal.atFuel s k = FrontCopyTerminal.atFuel r k := by
  have go : ∀ m (env : List Nat) (stR stS : FanContext.Context GroupedStackOrder.Key) (sink : Endpoint),
      (∀ q, stS (mapKey p q) = stR q) →
      LineageRootObservation.read s.net (keyAt s) m ⟨env.map f.name, stS, renameEndpoint f.name sink⟩ =
        LineageRootObservation.read r.net (keyAt r) m ⟨env, stR, sink⟩ := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _; rfl
    | succ m ih =>
      intro env stR stS sink hSt
      have hView : Readback.view s.net (renameEndpoint f.name sink) =
          (Readback.view r.net sink).rename f.name :=
        Readback.view_transport h.mate_eq h.label_eq sink
      simp only [LineageRootObservation.read, LineageRootObservation.visit, hView]
      cases hv : Readback.view r.net sink with
      | binder n =>
        simp only [Readback.View.rename]
        have hEq : ((env.map f.name).finIdxOf? (f.name n)).map (fun i => i.val) =
            (env.finIdxOf? n).map (fun i => i.val) := by
          simpa only [List.idxOf?_eq_map_finIdxOf?_val] using Readback.idx_rename (fun eq => f.injective eq) env n
        cases h1 : (env.map f.name).finIdxOf? (f.name n) <;> cases h2 : env.finIdxOf? n <;> simp_all
      | abstraction n =>
        simp only [Readback.View.rename]
        exact congrArg (Option.map Term.lam) (ih (n :: env) stR stS (.port n 2) hSt)
      | application fn arg =>
        simp only [Readback.View.rename]
        rw [ih env stR stS fn hSt, ih env stR stS arg hSt]
      | follow src =>
        cases src with
        | pin _ => rfl
        | port n slot =>
          cases slot with
          | succ _ => rfl
          | zero =>
            have hV : Readback.View.rename f.name (Readback.View.follow (.port n 0)) =
                Readback.View.follow (.port (f.name n) 0) := rfl
            rw [hV]
            dsimp only
            have hGeom := PassiveReadNormal.geometry r.net sink
            rw [hv] at hGeom
            cases hGeom with
            | @follow n' sl' hLab hMate =>
              have hLive : (n, .dupNeg) ∈ r.net.nodes := PassiveReadNormal.label_live hLab
              have hK : keyAt s (f.name n) = (keyAt r n).map (mapKey p) := h.keyAt_eq hLive (.inr rfl)
              have hMateR : Readback.mate r.net sink = some (.port n sl') :=
                ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed h.wfR) hMate
              have hMateS : Readback.mate s.net (renameEndpoint f.name sink) = some (.port (f.name n) sl') := by
                rw [h.mate_eq, hMateR]; rfl
              rw [hK, hMateS, hMateR]
              cases hk : keyAt r n with
              | none => rfl
              | some key =>
                simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
                exact ih env (FanContext.push key (sl' == 2) stR)
                  (FanContext.push (mapKey p key) (sl' == 2) stS) (.port n 0)
                  (fun q => by
                    by_cases hqk : q = key
                    · subst hqk; simp [FanContext.push, hSt]
                    · have hne : mapKey p q ≠ mapKey p key := fun eq => hqk (mapKey_inj p eq)
                      simp [FanContext.push, hqk, hne, hSt])
      | stuck =>
        simp only [Readback.View.rename, h.mate_eq]
        cases hm : Readback.mate r.net sink with
        | none => rfl
        | some ep =>
          cases ep with
          | pin _ => rfl
          | port n slot =>
            cases slot with
            | succ _ => rfl
            | zero =>
              simp only [Option.map_some, renameEndpoint, h.label_eq]
              cases hl : Readback.label r.net n with
              | none => rfl
              | some tg =>
                cases tg with
                | dupPos =>
                  have hLive : (n, .dupPos) ∈ r.net.nodes := PassiveReadNormal.label_live hl
                  rw [h.keyAt_eq hLive (.inl rfl)]
                  simp only [beq_self_eq_true, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
                  cases hk : keyAt r n with
                  | none => rfl
                  | some key =>
                    simp only [Option.map_some, Option.bind_some, hSt key]
                    cases hb : stR key with
                    | nil => rfl
                    | cons bit tail =>
                      have hSt' : ∀ q, (fun j => if j = mapKey p key then tail else stS j) (mapKey p q) =
                          (fun j => if j = key then tail else stR j) q := by
                        intro q
                        by_cases hqk : q = key
                        · subst hqk; simp
                        · have hne : mapKey p q ≠ mapKey p key := fun eq => hqk (mapKey_inj p eq)
                          simp [hqk, hne, hSt]
                      cases bit <;> exact ih env _ _ (.port n _) hSt'
                | lam | app | lapp | frc | nfrcNeg | nfrcPos | eraNeg | eraPos | dupNeg => rfl
  exact go k [] (fun _ => []) (fun _ => []) (.pin 0) (fun _ => rfl)

theorem PrefixBisim.fanObservation_iff {p : Source.Addr} {t₁ t₂ : Term} {A₁ A₂ : Placement}
    {r s : RefState} {f : Names} (h : PrefixBisim p t₁ t₂ A₁ A₂ r s f) (v : Term) :
    fanObservation.denotes r v ↔ fanObservation.denotes s v := by
  change RetainedRoot.atRoot (graphOf r.net) (fun w => ∃ k, FrontCopyTerminal.atFuel r k = some w) v ↔
    RetainedRoot.atRoot (graphOf s.net) (fun w => ∃ k, FrontCopyTerminal.atFuel s k = some w) v
  rw [h.graphOf_eq]
  simp only [RetainedRoot.atRoot]
  cases Readback.graphRoot? (graphOf s.net) with
  | some _ => exact Iff.rfl
  | none =>
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, (h.atFuel_eq k).trans hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, (h.atFuel_eq k).symm.trans hk⟩

theorem PrefixBisim.step {p : Source.Addr} {t₁ t₂ : Term} {A₁ A₂ : Placement}
    {r s u : RefState} {f : Names} {fr : Frame}
    (sim : PrefixBisim p t₁ t₂ A₁ A₂ r s f) (edge : RefFire compareRequests r fr u) :
    ∃ frS v f', RefFire compareRequests s frS v ∧
      frS.action = fr.action ∧ PrefixBisim p t₁ t₂ A₁ A₂ u v f' := by
  cases edge with
  | @fire i j a b rhs live rule =>
    have liveS : ActiveAt nativeSignature s.net (f.name i) (f.name j) a b :=
      ⟨fun h => live.1 (f.injective h), (sim.nodes i a).mp live.2.1, (sim.nodes j b).mp live.2.2.1,
       live.2.2.2.1, live.2.2.2.2.1, sim.wires _ _ live.2.2.2.2.2⟩
    have hRuleAndAct : nativeRhs (compareRequests s (f.name i) (f.name j)) a b = some rhs ∧
        actionOf a b (compareRequests s (f.name i) (f.name j)) = actionOf a b (compareRequests r i j) := by
      by_cases hFans : a = .dupPos ∧ b = .dupNeg
      · have hCmp := sim.compareRequests_eq live.2.1 live.2.2.1 (.inl hFans.1) (.inr hFans.2)
        exact ⟨hCmp ▸ rule, by rw [hCmp]⟩
      · have hOff : (a == .dupPos && b == .dupNeg) = false := by
          cases ha : a <;> cases hb : b <;> first | exact False.elim (hFans ⟨ha, hb⟩) | rfl
        have hRhs : nativeRhs (compareRequests s (f.name i) (f.name j)) a b =
            nativeRhs (compareRequests r i j) a b := by
          cases h1 : compareRequests s (f.name i) (f.name j) <;> cases h2 : compareRequests r i j
          · rfl
          · exact oracle_irrelevant_off_fans a b hFans
          · exact (oracle_irrelevant_off_fans a b hFans).symm
          · rfl
        exact ⟨hRhs.trans rule, by simp [actionOf, hOff]⟩
    obtain ⟨ruleS, hActEq⟩ := hRuleAndAct
    let stepR := RefFire.fire (oracle := compareRequests) live rule
    let stepS := RefFire.fire (oracle := compareRequests) liveS ruleS
    let v : RefState := ⟨contract nativeSignature s.net (f.name i) (f.name j) a b rhs,
      frameOf compareRequests s (f.name i) (f.name j) a b :: s.past⟩
    have hTyped := nativeRhs_valid a b _ rhs rule
    let f' := adjustRange f r.net.nextId s.net.nextId rhs.nodes.length
    have hAdj := adjustRange_spec f r.net.nextId s.net.nextId rhs.nodes.length
    have hOld : ∀ m tg, (m, tg) ∈ r.net.nodes → f'.name m = f.name m := fun m tg hm =>
      hAdj.1 m (r.net.lt_nextId_of_mem hm) (s.net.lt_nextId_of_mem ((sim.nodes m tg).mp hm))
    have hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (r.net.nextId + k) = s.net.nextId + k := fun k tg hm =>
      hAdj.2 k (nativeRhs_node_ids_lt rule hm)
    have hNodes' : ∀ m tg, (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ↔
        (f'.name m, tg) ∈ v.net.nodes := by
      intro m tg
      change (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ↔
        (f'.name m, tg) ∈ (contract nativeSignature s.net (f.name i) (f.name j) a b rhs).nodes
      rw [FanExchangeGraph.contract_member, FanExchangeGraph.contract_member]
      constructor
      · rintro (⟨hm, hmi, hmj⟩ | ⟨k, hk, rfl⟩)
        · rw [hOld m tg hm]
          exact .inl ⟨(sim.nodes m tg).mp hm, fun h => hmi (f.injective h), fun h => hmj (f.injective h)⟩
        · rw [hNew k tg hk]; exact .inr ⟨k, hk, rfl⟩
      · rintro (⟨hmS, hmi, hmj⟩ | ⟨k, hk, hEq⟩)
        · have hmR : (f.undo (f'.name m), tg) ∈ r.net.nodes := (sim.nodes _ tg).mpr (by simpa [f.right] using hmS)
          have hEqM : m = f.undo (f'.name m) := (f'.injective (by rw [hOld _ tg hmR, f.right])).symm
          have hmR' : (m, tg) ∈ r.net.nodes := hEqM.symm ▸ hmR
          refine .inl ⟨hmR', fun h => hmi (by rw [hOld m tg hmR', h]), fun h => hmj (by rw [hOld m tg hmR', h])⟩
        · exact .inr ⟨k, hk, f'.injective (hEq.trans (hNew k tg hk).symm)⟩
    have hWires' := contract_hasWire_rename sim.wfR sim.wfS live liveS hTyped sim.wires hOld hNew
    have hBaseR' := base_preserved_step stepR sim.baseR
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup A₂ t₂ := base_preserved_step stepS sim.baseS
    refine ⟨_, v, f', stepS, hActEq, contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      hNodes', hWires', hBaseR', hBaseS', ?_⟩
    intro m tg hmU hFanTg; rw [FanExchangeGraph.contract_member] at hmU
    rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
    · rw [hOld m tg hmR]; change requestAt v (f.name m) = _
      simp only [requestAt, hBaseR', hBaseS']
      rw [request_preserved_step stepS ((sim.nodes m tg).mp hmR) (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
          request_preserved_step stepR hmR hmi hmj]
      simpa only [requestAt, sim.baseR, sim.baseS] using sim.reqs m tg hmR hFanTg
    · rw [hNew k tg hk]; change requestAt v (s.net.nextId + k) = _
      simp only [requestAt, hBaseR', hBaseS']
      rw [request_born_step stepS k, request_born_step stepR k]
      have hPosS : (frameOf compareRequests s (f.name i) (f.name j) a b).positiveId = f.name i := rfl
      have hNegS : (frameOf compareRequests s (f.name i) (f.name j) a b).negativeId = f.name j := rfl
      have hPosR : (frameOf compareRequests r i j a b).positiveId = i := rfl
      have hNegR : (frameOf compareRequests r i j a b).negativeId = j := rfl
      have hFrS : (frameOf compareRequests s (f.name i) (f.name j) a b).action =
          (frameOf compareRequests r i j a b).action := hActEq
      rw [hPosS, hNegS, hPosR, hNegR, hFrS]
      cases hpair : (frameOf compareRequests r i j a b).action.pairing with
      | some pb =>
        cases pb with
        | true => rfl
        | false =>
          obtain ⟨rfl, rfl⟩ := pairing_false_is_fans hpair
          have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup A₂ t₂) s.past (f.name i) =
              (FrontCopyFanHistory.history (SourceForkRequests.lookup A₁ t₁) r.past i).map (mapDescriptor p) := by
            simpa only [requestAt, sim.baseR, sim.baseS] using sim.reqs i .dupPos live.2.1 (.inl rfl)
          have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup A₂ t₂) s.past (f.name j) =
              (FrontCopyFanHistory.history (SourceForkRequests.lookup A₁ t₁) r.past j).map (mapDescriptor p) := by
            simpa only [requestAt, sim.baseR, sim.baseS] using sim.reqs j .dupNeg live.2.2.1 (.inr rfl)
          rw [hP, hN]
          dsimp only [Bind.bind, Option.bind]
          cases FrontCopyFanHistory.history (SourceForkRequests.lookup A₁ t₁) r.past i with
          | none => rfl
          | some dp =>
            cases FrontCopyFanHistory.history (SourceForkRequests.lookup A₁ t₁) r.past j with
            | none => rfl
            | some dn => exact mapDescriptor_born p dp dn k
      | none =>
        by_cases hp : (frameOf compareRequests r i j a b).action.positive = .dupPos
        · have ha : a = .dupPos := hp
          have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup A₂ t₂) s.past (f.name i) =
              (FrontCopyFanHistory.history (SourceForkRequests.lookup A₁ t₁) r.past i).map (mapDescriptor p) := by
            simpa only [requestAt, sim.baseR, sim.baseS] using sim.reqs i a live.2.1 (.inl ha)
          simp only [hp, ↓reduceIte, hP, Option.map_map]
          congr 1
        · by_cases hn : (frameOf compareRequests r i j a b).action.negative = .dupNeg
          · have hb : b = .dupNeg := hn
            have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup A₂ t₂) s.past (f.name j) =
                (FrontCopyFanHistory.history (SourceForkRequests.lookup A₁ t₁) r.past j).map (mapDescriptor p) := by
              simpa only [requestAt, sim.baseR, sim.baseS] using sim.reqs j b live.2.2.1 (.inr hb)
            simp only [hp, hn, ↓reduceIte, hN, Option.map_map]
            congr 1
          · simp [hp, hn]

theorem PrefixBisim.trace {p : Source.Addr} {t₁ t₂ : Term} {A₁ A₂ : Placement}
    {r s z : RefState} {f : Names} {fs : List Frame}
    (sim : PrefixBisim p t₁ t₂ A₁ A₂ r s f) (tr : Trace (RefFire compareRequests) fs r z) :
    ∃ fs' z' f', Trace (RefFire compareRequests) fs' s z' ∧
      fs'.map Frame.action = fs.map Frame.action ∧ PrefixBisim p t₁ t₂ A₁ A₂ z z' f' := by
  induction tr generalizing s f with
  | nil => exact ⟨[], s, f, .nil, rfl, sim⟩
  | @cons r₁ fr r₂ rest z₁ edge _ ih =>
    obtain ⟨frS, s₂, f₂, edgeS, hAct, sim2⟩ := sim.step edge
    obtain ⟨fs', z', f', tr', hActs, simZ⟩ := ih sim2
    exact ⟨frS :: fs', z', f', .cons edgeS tr', by simp [hAct, hActs], simZ⟩

/-! #### Relocation of `CompiledForks.lookup` and `emit` for Arbitrary Closed Subterms -/

private theorem tree_find_none_of_not_mem {α : Type} {t : Compiler.BinderUsePartition.Tree α} {id : Nat}
    (h : ∀ x ∈ t.nodes, x.1 ≠ id) : t.find id = none := by
  induction t with
  | erase _ => rfl
  | leaf _ => rfl
  | fork n l r ihl ihr =>
    have hNe : n ≠ id := h (n, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
    have hL : l.find id = none := ihl (fun x hx => h x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
    have hR : r.find id = none := ihr (fun x hx => h x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
    simp [Compiler.BinderUsePartition.Tree.find, hNe, hL, hR]

private theorem range'_add (s a b : Nat) :
    List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, List.range'_succ, List.range'_succ, List.cons_append, ih (s + 1),
      show s + 1 + a = s + (a + 1) by omega]

private theorem tree_nodes_eq_range_decomp {α : Type} {n s : Nat}
    {l r : Compiler.BinderUsePartition.Tree α}
    (h : ((Compiler.BinderUsePartition.Tree.fork n l r).nodes.map Prod.fst).reverse =
      List.range' s (Compiler.BinderUsePartition.Tree.fork n l r).nodes.length) :
    n = s ∧
    (l.nodes.map Prod.fst).reverse = List.range' (s + 1) l.nodes.length ∧
    (r.nodes.map Prod.fst).reverse = List.range' (s + 1 + l.nodes.length) r.nodes.length := by
  simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.reverse_append,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.length_append, List.length_singleton] at h
  have hRhs : List.range' s (r.nodes.length + l.nodes.length + 1) =
      s :: (List.range' (s + 1) l.nodes.length ++ List.range' (s + 1 + l.nodes.length) r.nodes.length) := by
    have hLen : r.nodes.length + l.nodes.length + 1 = (l.nodes.length + r.nodes.length) + 1 := by omega
    rw [hLen, List.range'_succ, range'_add]
  rw [hRhs] at h
  obtain ⟨rfl, hTail⟩ := List.cons.inj h
  have hLenL : (l.nodes.map Prod.fst).reverse.length = (List.range' (n + 1) l.nodes.length).length := by simp
  exact ⟨rfl, List.append_inj hTail hLenL⟩

private theorem tree_find_relocate {t₁ t₂ : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)}
    {s₁ s₂ : Nat}
    (hUses : t₁.uses.map Prod.fst = t₂.uses.map Prod.fst)
    (hBal1 : t₁.Balanced) (hBal2 : t₂.Balanced)
    (hIds1 : (t₁.nodes.map Prod.fst).reverse = List.range' s₁ t₁.nodes.length)
    (hIds2 : (t₂.nodes.map Prod.fst).reverse = List.range' s₂ t₂.nodes.length) :
    t₁.nodes.length = t₂.nodes.length ∧
    ∀ k, (t₁.find (s₁ + k)).map (fun p => (p.1.uses.map Prod.fst, p.2.uses.map Prod.fst)) =
         (t₂.find (s₂ + k)).map (fun p => (p.1.uses.map Prod.fst, p.2.uses.map Prod.fst)) := by
  induction t₁ generalizing t₂ s₁ s₂ with
  | erase n₁ =>
    cases t₂ with
    | erase n₂ => exact ⟨rfl, fun _ => rfl⟩
    | leaf _ => simp [Compiler.BinderUsePartition.Tree.uses] at hUses
    | fork _ l₂ r₂ =>
      have hLen := congrArg List.length hUses
      simp only [Compiler.BinderUsePartition.Tree.uses, List.length_map, List.length_append, List.length_nil] at hLen
      have := hBal2.1; omega
  | leaf u₁ =>
    cases t₂ with
    | erase _ => simp [Compiler.BinderUsePartition.Tree.uses] at hUses
    | leaf _ => exact ⟨rfl, fun _ => rfl⟩
    | fork _ l₂ r₂ =>
      have hLen := congrArg List.length hUses
      simp only [Compiler.BinderUsePartition.Tree.uses, List.length_map, List.length_append, List.length_singleton] at hLen
      have := hBal2.1; have := hBal2.2.1; omega
  | fork n₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | erase _ =>
      have hLen := congrArg List.length hUses
      simp only [Compiler.BinderUsePartition.Tree.uses, List.length_map, List.length_append, List.length_nil] at hLen
      have := hBal1.1; omega
    | leaf _ =>
      have hLen := congrArg List.length hUses
      simp only [Compiler.BinderUsePartition.Tree.uses, List.length_map, List.length_append, List.length_singleton] at hLen
      have := hBal1.1; have := hBal1.2.1; omega
    | fork n₂ l₂ r₂ =>
      obtain ⟨rfl, hL1Ids, hR1Ids⟩ := tree_nodes_eq_range_decomp hIds1
      obtain ⟨rfl, hL2Ids, hR2Ids⟩ := tree_nodes_eq_range_decomp hIds2
      have hTot : l₁.uses.length + r₁.uses.length = l₂.uses.length + r₂.uses.length := by
        have hLen := congrArg List.length hUses
        simpa [Compiler.BinderUsePartition.Tree.uses] using hLen
      have hLLen : l₁.uses.length = l₂.uses.length := by
        rw [hBal1.2.2.1, hBal2.2.2.1, hTot]
      simp only [Compiler.BinderUsePartition.Tree.uses, List.map_append] at hUses
      obtain ⟨hLUses, hRUses⟩ := List.append_inj hUses (by simpa using hLLen)
      obtain ⟨hLNodes, hLFind⟩ := ihl hLUses hBal1.2.2.2.1 hBal2.2.2.2.1 hL1Ids hL2Ids
      obtain ⟨hRNodes, hRFind⟩ := ihr hRUses hBal1.2.2.2.2 hBal2.2.2.2.2 hR1Ids hR2Ids
      refine ⟨by simp [Compiler.BinderUsePartition.Tree.nodes, hLNodes, hRNodes], fun k => ?_⟩
      cases k with
      | zero =>
        simp [Compiler.BinderUsePartition.Tree.find, hLUses, hRUses]
      | succ j =>
        have hNe1 : n₁ ≠ n₁ + (j + 1) := by omega
        have hNe2 : n₂ ≠ n₂ + (j + 1) := by omega
        simp only [Compiler.BinderUsePartition.Tree.find, if_neg hNe1, if_neg hNe2]
        have hL := hLFind j
        have hEq1 : n₁ + (j + 1) = (n₁ + 1) + j := by omega
        have hEq2 : n₂ + (j + 1) = (n₂ + 1) + j := by omega
        rw [hEq1, hEq2]
        cases hl1 : l₁.find ((n₁ + 1) + j) with
        | some p₁ =>
          rw [hl1] at hL
          cases hl2 : l₂.find ((n₂ + 1) + j) with
          | none => rw [hl2] at hL; cases hL
          | some p₂ =>
            rw [hl2] at hL
            simpa [Option.orElse] using hL
        | none =>
          rw [hl1] at hL
          cases hl2 : l₂.find ((n₂ + 1) + j) with
          | some _ => rw [hl2] at hL; cases hL
          | none =>
            simp only [Option.orElse]
            by_cases hlt : j < l₁.nodes.length
            · have hNone1 : r₁.find (n₁ + 1 + j) = none := by
                apply tree_find_none_of_not_mem
                intro x hx
                have hMem : x.1 ∈ List.range' (n₁ + 1 + l₁.nodes.length) r₁.nodes.length := by
                  rw [← hR1Ids, List.mem_reverse]
                  exact List.mem_map.mpr ⟨x, hx, rfl⟩
                have := range'_ge hMem; omega
              have hNone2 : r₂.find (n₂ + 1 + j) = none := by
                apply tree_find_none_of_not_mem
                intro x hx
                have hMem : x.1 ∈ List.range' (n₂ + 1 + l₂.nodes.length) r₂.nodes.length := by
                  rw [← hR2Ids, List.mem_reverse]
                  exact List.mem_map.mpr ⟨x, hx, rfl⟩
                have := range'_ge hMem; omega
              rw [hNone1, hNone2]
            · let m := j - l₁.nodes.length
              have h1 : n₁ + 1 + j = (n₁ + 1 + l₁.nodes.length) + m := by omega
              have h2 : n₂ + 1 + j = (n₂ + 1 + l₂.nodes.length) + m := by omega
              rw [h1, h2]
              exact hRFind m

private theorem fromOrigin_eq_of_parts {d₁ d₂ : Compiler.CompiledForks.Origin}
    (hO : d₁.owner = d₂.owner)
    (hL : d₁.left.uses.map Prod.fst = d₂.left.uses.map Prod.fst)
    (hR : d₁.right.uses.map Prod.fst = d₂.right.uses.map Prod.fst) :
    SourceForkRequests.fromOrigin d₁ = SourceForkRequests.fromOrigin d₂ := by
  have hAbs : ∀ (d : Compiler.CompiledForks.Origin) (xs : List (Source.Addr × Endpoint)),
      SourceForkRequests.absolute d xs = (xs.map Prod.fst).map (fun u => d.owner ++ .body :: u) := by
    intro d xs; simp [SourceForkRequests.absolute, List.map_map, Function.comp_def]
  unfold SourceForkRequests.fromOrigin
  rw [hAbs d₁ d₁.left.uses, hAbs d₁ d₁.right.uses, hAbs d₂ d₂.left.uses, hAbs d₂ d₂.right.uses, hO, hL, hR]
  cases hr₁ : d₁.right.uses with
  | nil =>
    cases hr₂ : d₂.right.uses with
    | nil => rfl
    | cons _ _ => rw [hr₁, hr₂] at hR; simp at hR
  | cons x₁ tl₁ =>
    cases hr₂ : d₂.right.uses with
    | nil => rw [hr₁, hr₂] at hR; simp at hR
    | cons x₂ tl₂ =>
      rw [hr₁, hr₂] at hR
      simp only [List.map_cons, List.cons.injEq] at hR
      simp [hR.1]

private theorem fromOrigin_under (br : Branch) (d : Compiler.CompiledForks.Origin) :
    SourceForkRequests.fromOrigin { d with owner := br :: d.owner } =
      (SourceForkRequests.fromOrigin d).map (mapRequest [br]) := by
  unfold SourceForkRequests.fromOrigin
  cases d.right.uses with
  | nil => rfl
  | cons h tl =>
    simp [SourceForkRequests.absolute, mapRequest, List.map_map, Function.comp_def]

private theorem emit_nodes_bound (A : Placement) (p : Source.Addr) (sink : Endpoint)
    (s : Compiler.Builder) (t : Term) (hB : ∀ z ∈ s.nodes, z.1 < s.next) :
    s.next ≤ (Compiler.emit A p sink s t).1.next ∧
    (∀ z ∈ (Compiler.emit A p sink s t).1.nodes, z.1 < (Compiler.emit A p sink s t).1.next) ∧
    (∀ j, s.next ≤ j → j < (Compiler.emit A p sink s t).1.next →
      ∃ tg, (j, tg) ∈ (Compiler.emit A p sink s t).1.nodes) := by
  induction t generalizing p sink s with
  | var _ => exact ⟨Nat.le_refl _, hB, fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2)⟩
  | lam b ih =>
    let s1 := (s.cell .lam).link sink (.port s.next 0)
    have hB1 : ∀ z ∈ s1.nodes, z.1 < s1.next := by
      intro z hz; simp only [s1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons] at hz
      rcases hz with rfl | hOld
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hB z hOld) (Nat.lt_succ_self _)
    obtain ⟨hLe1, hB2, hCov1⟩ := ih (p ++ [.body]) (.port s.next 2) s1 hB1
    let body := Compiler.emit A (p ++ [.body]) (.port s.next 2) s1 b
    have hLe1' : s.next + 1 ≤ body.1.next := hLe1
    let sites := Compiler.useLocations A (p ++ [.body]) (.port s.next 2) s1 0 b
    have hSinks : sites.map Prod.snd = Compiler.binderSinks body.2 := Compiler.binder_locations ..
    have hOutEq : (Compiler.emit A p sink s (.lam b)).1 =
        Compiler.bindTree body.1 (.port s.next 1) (sites.map Prod.snd) := by
      simp [Compiler.emit, body, hSinks, s1]
    obtain ⟨hNext, hNodes, _⟩ := Compiler.BinderUsePartition.build_layout Prod.snd body.1 (.port s.next 1) sites
    have hSpec := Compiler.BinderUsePartition.layout_spec body.1.next sites
    rw [hOutEq]
    refine ⟨by rw [hNext]; omega, ?_, ?_⟩
    · intro z hz
      rw [hNodes] at hz
      rw [hNext]
      rcases List.mem_append.mp hz with hNew | hOld
      · have hMem : z.1 ∈ List.range' body.1.next (Compiler.BinderUsePartition.layout body.1.next sites).nodes.length := by
          rw [← hSpec.2.2, List.mem_reverse]; exact List.mem_map.mpr ⟨z, hNew, rfl⟩
        obtain ⟨k, hk, hEq⟩ := List.mem_range'.mp hMem; omega
      · exact Nat.lt_of_lt_of_le (hB2 z hOld) (Nat.le_add_right _ _)
    · intro j hj1 hj2
      rw [hNext] at hj2
      rw [hNodes]
      by_cases hjlt : j < body.1.next
      · by_cases hjEq : j = s.next
        · subst hjEq
          exact ⟨.lam, List.mem_append_right _ ((Compiler.CompiledForks.emit_extends ..).nodes (by simp [s1, Compiler.Builder.cell, Compiler.Builder.link]))⟩
        · obtain ⟨tg, htg⟩ := hCov1 j (by simp [s1, Compiler.Builder.cell, Compiler.Builder.link]; omega) hjlt
          exact ⟨tg, List.mem_append_right _ htg⟩
      · have hMem : j ∈ List.range' body.1.next (Compiler.BinderUsePartition.layout body.1.next sites).nodes.length :=
          List.mem_range'.mpr ⟨j - body.1.next, by omega, by omega⟩
        rw [← hSpec.2.2, List.mem_reverse] at hMem
        obtain ⟨⟨j', tg⟩, htg, hEq⟩ := List.mem_map.mp hMem
        dsimp only at hEq; subst hEq
        exact ⟨tg, List.mem_append_left _ htg⟩
  | app f a ihf iha =>
    let d := A p
    let s1 := (s.cell (if d then .app else .lapp)).link sink (.port s.next (if d then 2 else 0))
    have hB1 : ∀ z ∈ s1.nodes, z.1 < s1.next := by
      intro z hz; simp only [s1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons] at hz
      rcases hz with rfl | hOld
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hB z hOld) (Nat.lt_succ_self _)
    let fn := Endpoint.port s.next (if d then 0 else 2)
    obtain ⟨hLe1, hB2, hCov1⟩ := ihf (p ++ [.fn]) fn s1 hB1
    let body := (Compiler.emit A (p ++ [.fn]) fn s1 f).1
    have hLe1' : s.next + 1 ≤ body.next := hLe1
    obtain ⟨hLe2, hB3, hCov2⟩ := iha (p ++ [.arg]) (.port s.next 1) body hB2
    have hAppEq : (Compiler.emit A p sink s (.app f a)).1 =
        (Compiler.emit A (p ++ [.arg]) (.port s.next 1) body a).1 := by
      cases hAct : A p <;> simp [Compiler.emit, body, fn, s1, d, hAct]
    have hExtF : Compiler.CompiledForks.Extends s1 body :=
      Compiler.CompiledForks.emit_extends A (p ++ [.fn]) fn s1 f
    have hExtA : Compiler.CompiledForks.Extends body (Compiler.emit A (p ++ [.arg]) (.port s.next 1) body a).1 :=
      Compiler.CompiledForks.emit_extends A (p ++ [.arg]) (.port s.next 1) body a
    rw [hAppEq]
    refine ⟨by omega, hB3, ?_⟩
    intro j hj1 hj2
    by_cases hjlt : j < body.next
    · by_cases hjEq : j = s.next
      · subst hjEq
        exact ⟨if d then .app else .lapp, hExtA.nodes (hExtF.nodes (by simp [s1, Compiler.Builder.cell, Compiler.Builder.link]))⟩
      · obtain ⟨tg, htg⟩ := hCov1 j (by simp [s1, Compiler.Builder.cell, Compiler.Builder.link]; omega) hjlt
        exact ⟨tg, hExtA.nodes htg⟩
    · exact hCov2 j (by omega) hj2

private theorem emit_scoped_uses {A : Placement} {p : Source.Addr} {sink : Endpoint}
    {s : Compiler.Builder} {t : Term} {d : Nat} (ht : t.Scoped d) :
    ∀ u ∈ (Compiler.emit A p sink s t).2, u.1 < d := by
  induction t generalizing p sink s d with
  | var i =>
    intro u hu; simp [Compiler.emit] at hu; subst hu; exact ht
  | lam b ih =>
    intro u hu
    simp only [Compiler.emit] at hu
    obtain ⟨⟨i, e⟩, hMem, hEq⟩ := List.mem_filterMap.mp hu
    cases i with
    | zero => cases hEq
    | succ k =>
      cases hEq
      have hLt := ih ht (k + 1, e) hMem
      exact Nat.lt_of_succ_lt_succ hLt
  | app f a ihf iha =>
    intro u hu
    simp only [Compiler.emit, List.mem_append] at hu
    rcases hu with hf | ha
    · exact ihf ht.1 u hf
    · exact iha ht.2 u ha

private theorem emit_closed_uses_nil {A : Placement} {p : Source.Addr} {sink : Endpoint}
    {s : Compiler.Builder} {t : Term} (ct : t.Closed) :
    (Compiler.emit A p sink s t).2 = [] := by
  cases h : (Compiler.emit A p sink s t).2 with
  | nil => rfl
  | cons u _ =>
    have := emit_scoped_uses ct u (h ▸ List.mem_cons_self ..)
    exact False.elim (Nat.not_lt_zero _ this)

private theorem compiledForks_lookup_ge {A : Placement} {id : Nat} {p : Source.Addr}
    {sink : Endpoint} {s : Compiler.Builder} {t : Term} {d : Compiler.CompiledForks.Origin}
    (hB : ∀ z ∈ s.nodes, z.1 < s.next)
    (hNot : (id, Tag.dupNeg) ∉ s.nodes)
    (hHit : Compiler.CompiledForks.lookup A id p sink s t = some d) :
    s.next ≤ id := by
  induction t generalizing p sink s d with
  | var _ => cases hHit
  | lam b ih =>
    let s1 := (s.cell .lam).link sink (.port s.next 0)
    have hB1 : ∀ z ∈ s1.nodes, z.1 < s1.next := by
      intro z hz; simp only [s1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons] at hz
      rcases hz with rfl | hOld
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hB z hOld) (Nat.lt_succ_self _)
    let body := (Compiler.emit A (p ++ [.body]) (.port s.next 2) s1 b).1
    unfold Compiler.CompiledForks.lookup at hHit
    dsimp only at hHit
    split at hHit
    · next hAlloc =>
      let sites := Compiler.useLocations A (p ++ [.body]) (.port s.next 2) s1 0 b
      have hSinks : sites.map Prod.snd = Compiler.binderSinks (Compiler.emit A (p ++ [.body]) (.port s.next 2) s1 b).2 :=
        Compiler.binder_locations ..
      have hOutEq : (Compiler.emit A p sink s (.lam b)).1 = Compiler.bindTree body (.port s.next 1) (sites.map Prod.snd) := by
        simp [body, hSinks, Compiler.emit, s1]
      rw [hOutEq] at hAlloc
      have hAllocEq := Compiler.BinderUsePartition.allocated_eq Prod.snd body (.port s.next 1) sites
      rw [hAllocEq] at hAlloc
      have hSpec := Compiler.BinderUsePartition.layout_spec body.next sites
      have hMem : id ∈ List.range' body.next (Compiler.BinderUsePartition.layout body.next sites).nodes.length := by
        rw [← hSpec.2.2, List.mem_reverse]; exact List.mem_map.mpr ⟨(id, .dupNeg), hAlloc, rfl⟩
      have hLe := (emit_nodes_bound A (p ++ [Branch.body]) (.port s.next 2) s1 b hB1).1
      change s.next + 1 ≤ body.next at hLe
      have := range'_ge hMem; omega
    · obtain ⟨d', hSub, _⟩ := Option.map_eq_some_iff.mp hHit
      have hNot1 : (id, Tag.dupNeg) ∉ s1.nodes := by simpa [s1, Compiler.Builder.cell, Compiler.Builder.link] using hNot
      have := ih hB1 hNot1 hSub
      simp [s1, Compiler.Builder.cell, Compiler.Builder.link] at this; omega
  | app f a ihf iha =>
    let act := A p
    let s1 := (s.cell (if act then .app else .lapp)).link sink (.port s.next (if act then 2 else 0))
    have hB1 : ∀ z ∈ s1.nodes, z.1 < s1.next := by
      intro z hz; simp only [s1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons] at hz
      rcases hz with rfl | hOld
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hB z hOld) (Nat.lt_succ_self _)
    let fn := Endpoint.port s.next (if act then 0 else 2)
    let body := (Compiler.emit A (p ++ [.fn]) fn s1 f).1
    have hLookup : Compiler.CompiledForks.lookup A id p sink s (.app f a) =
        if (id, Tag.dupNeg) ∈ body.nodes then
          (Compiler.CompiledForks.lookup A id (p ++ [.fn]) fn s1 f).map (fun d => { d with owner := .fn :: d.owner })
        else
          (Compiler.CompiledForks.lookup A id (p ++ [.arg]) (.port s.next 1) body a).map (fun d => { d with owner := .arg :: d.owner }) := rfl
    rw [hLookup] at hHit
    split at hHit
    · next hIn =>
      obtain ⟨d', hSub, _⟩ := Option.map_eq_some_iff.mp hHit
      have hNot1 : (id, Tag.dupNeg) ∉ s1.nodes := by
        cases hAct : act <;> simpa [s1, hAct, Compiler.Builder.cell, Compiler.Builder.link] using hNot
      have := ihf hB1 hNot1 hSub
      simp [s1, Compiler.Builder.cell, Compiler.Builder.link] at this; omega
    · next hNotIn =>
      obtain ⟨d', hSub, _⟩ := Option.map_eq_some_iff.mp hHit
      obtain ⟨hLe1, hB2, _⟩ := emit_nodes_bound A (p ++ [.fn]) fn s1 f hB1
      change s.next + 1 ≤ body.next at hLe1
      have hSubGe : body.next ≤ id := iha hB2 hNotIn hSub
      omega

private theorem compiledForks_lookup_mem {A : Placement} {id : Nat} {p : Source.Addr}
    {sink : Endpoint} {s : Compiler.Builder} {t : Term} {d : Compiler.CompiledForks.Origin}
    (hHit : Compiler.CompiledForks.lookup A id p sink s t = some d) :
    (id, Tag.dupNeg) ∈ (Compiler.emit A p sink s t).1.nodes := by
  induction t generalizing p sink s d with
  | var _ => cases hHit
  | lam b ih =>
    let s1 := (s.cell .lam).link sink (.port s.next 0)
    let body := Compiler.emit A (p ++ [.body]) (.port s.next 2) s1 b
    let sites := Compiler.useLocations A (p ++ [.body]) (.port s.next 2) s1 0 b
    have hSinks : sites.map Prod.snd = Compiler.binderSinks body.2 := Compiler.binder_locations ..
    have hOut : (Compiler.emit A p sink s (.lam b)).1 = Compiler.bindTree body.1 (.port s.next 1) (sites.map Prod.snd) := by
      simp [Compiler.emit, body, hSinks, s1]
    unfold Compiler.CompiledForks.lookup at hHit; dsimp only at hHit
    split at hHit
    · next hAl =>
      rw [hOut] at hAl ⊢
      rw [(Compiler.BinderUsePartition.build_layout Prod.snd body.1 (.port s.next 1) sites).2.1]
      rw [Compiler.BinderUsePartition.allocated_eq] at hAl
      exact List.mem_append_left _ hAl
    · obtain ⟨_, hSub, _⟩ := Option.map_eq_some_iff.mp hHit
      exact (Compiler.CompiledForks.bind_extends ..).nodes (ih hSub)
  | app f a ihf iha =>
    let act := A p
    let s1 := (s.cell (if act then .app else .lapp)).link sink (.port s.next (if act then 2 else 0))
    let fn := Endpoint.port s.next (if act then 0 else 2)
    let body := (Compiler.emit A (p ++ [.fn]) fn s1 f).1
    have hLookup : Compiler.CompiledForks.lookup A id p sink s (.app f a) =
        if (id, Tag.dupNeg) ∈ body.nodes then
          (Compiler.CompiledForks.lookup A id (p ++ [.fn]) fn s1 f).map (fun d => { d with owner := .fn :: d.owner })
        else
          (Compiler.CompiledForks.lookup A id (p ++ [.arg]) (.port s.next 1) body a).map (fun d => { d with owner := .arg :: d.owner }) := rfl
    have hAppEq : (Compiler.emit A p sink s (.app f a)).1 =
        (Compiler.emit A (p ++ [.arg]) (.port s.next 1) body a).1 := rfl
    rw [hLookup] at hHit; rw [hAppEq]
    split at hHit
    · next hIn => exact (Compiler.CompiledForks.emit_extends A (p ++ [.arg]) (.port s.next 1) body a).nodes hIn
    · obtain ⟨_, hSub, _⟩ := Option.map_eq_some_iff.mp hHit
      exact iha hSub


private theorem emit_relocate_size {A B : Placement} {p q : Source.Addr}
    {srcX srcY : Endpoint} {x y : Compiler.Builder} {t : Term}
    (hSrcX : epLtNext x.next srcX)
    (paths : Compiler.IdentityOperandEmission.Placements A B p q) :
    let node : Nat → Nat := fun n => y.next + (n - x.next)
    let ep : Endpoint → Endpoint := fun e =>
      if e = srcX then srcY else match e with | .pin k => .pin k | .port n s => .port (node n) s
    Compiler.IdentityOperandEmission.Fragments x y node ep srcX
      (Compiler.emit A p srcX x t).1 (Compiler.emit B q srcY y t).1 := by
  let node : Nat → Nat := fun n => y.next + (n - x.next)
  let ep : Endpoint → Endpoint := fun e =>
    if e = srcX then srcY else match e with | .pin k => .pin k | .port n s => .port (node n) s
  have hRen : Compiler.IdentityOperandEmission.Relocation x y node ep :=
    ⟨fun k => by simp [node], fun k s => by
      have hNe : Endpoint.port (x.next + k) s ≠ srcX := by
        cases srcX with
        | pin _ => intro h; cases h
        | port m _ =>
          intro h; have := (Endpoint.port.inj h).1; simp [epLtNext] at hSrcX; omega
      simp [ep, hNe, node]⟩
  have hEpSrc : ep srcX = srcY := by simp [ep]
  have hRel := (Compiler.IdentityOperandEmission.emit_relocate hRen paths t srcX).1
  rwa [hEpSrc] at hRel

private theorem compiledForks_lookup_relocate {A B : Placement} {p q : Source.Addr}
    {srcX srcY : Endpoint} {x y : Compiler.Builder} {t : Term}
    (hxB : ∀ z ∈ x.nodes, z.1 < x.next) (hyB : ∀ z ∈ y.nodes, z.1 < y.next)
    (hSrcX : epLtNext x.next srcX) (hSrcY : epLtNext y.next srcY)
    (paths : Compiler.IdentityOperandEmission.Placements A B p q) :
    ∀ k, (Compiler.CompiledForks.lookup B (y.next + k) q srcY y t).bind SourceForkRequests.fromOrigin =
         (Compiler.CompiledForks.lookup A (x.next + k) p srcX x t).bind SourceForkRequests.fromOrigin := by
  induction t generalizing p q srcX srcY x y with
  | var _ => intro _; rfl
  | lam b ih =>
    intro k
    let sx1 := (x.cell .lam).link srcX (.port x.next 0)
    let sy1 := (y.cell .lam).link srcY (.port y.next 0)
    have hBx1 : ∀ z ∈ sx1.nodes, z.1 < sx1.next := by
      intro z hz; simp only [sx1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons] at hz
      rcases hz with rfl | hOld
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hxB z hOld) (Nat.lt_succ_self _)
    have hBy1 : ∀ z ∈ sy1.nodes, z.1 < sy1.next := by
      intro z hz; simp only [sy1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons] at hz
      rcases hz with rfl | hOld
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hyB z hOld) (Nat.lt_succ_self _)
    have hPlB : Compiler.IdentityOperandEmission.Placements A B (p ++ [.body]) (q ++ [.body]) :=
      fun ds => by simpa [List.append_assoc] using paths (.body :: ds)
    have hFrag := emit_relocate_size (t := b) (srcX := .port x.next 2) (srcY := .port y.next 2)
      (x := sx1) (y := sy1) (by simp [epLtNext, sx1, Compiler.Builder.cell, Compiler.Builder.link]) hPlB
    obtain ⟨szB, _, _, hNextBx, hNextBy, _, _, _, _, _, _⟩ := hFrag
    let bodyX := (Compiler.emit A (p ++ [.body]) (.port x.next 2) sx1 b).1
    let bodyY := (Compiler.emit B (q ++ [.body]) (.port y.next 2) sy1 b).1
    let sitesX := Compiler.useLocations A (p ++ [.body]) (.port x.next 2) sx1 0 b
    let sitesY := Compiler.useLocations B (q ++ [.body]) (.port y.next 2) sy1 0 b
    have hSitesEq : sitesX.map Prod.fst = sitesY.map Prod.fst := by
      rw [Compiler.location_paths, Compiler.location_paths]
    let tX := Compiler.BinderUsePartition.layout bodyX.next sitesX
    let tY := Compiler.BinderUsePartition.layout bodyY.next sitesY
    have hSpX := Compiler.BinderUsePartition.layout_spec bodyX.next sitesX
    have hSpY := Compiler.BinderUsePartition.layout_spec bodyY.next sitesY
    have hTreeRel := tree_find_relocate (t₁ := tX) (t₂ := tY)
      (by rw [hSpX.1, hSpY.1, hSitesEq]) hSpX.2.1 hSpY.2.1 hSpX.2.2 hSpY.2.2
    have hAllocX : Compiler.BinderUsePartition.allocated bodyX (Compiler.emit A p srcX x (.lam b)).1 = tX.nodes := by
      have hSinks : sitesX.map Prod.snd = Compiler.binderSinks (Compiler.emit A (p ++ [.body]) (.port x.next 2) sx1 b).2 :=
        Compiler.binder_locations ..
      have hOut : (Compiler.emit A p srcX x (.lam b)).1 = Compiler.bindTree bodyX (.port x.next 1) (sitesX.map Prod.snd) := by
        simp [Compiler.emit, bodyX, hSinks, sx1]
      rw [hOut]
      exact Compiler.BinderUsePartition.allocated_eq Prod.snd bodyX (.port x.next 1) sitesX
    have hAllocY : Compiler.BinderUsePartition.allocated bodyY (Compiler.emit B q srcY y (.lam b)).1 = tY.nodes := by
      have hSinks : sitesY.map Prod.snd = Compiler.binderSinks (Compiler.emit B (q ++ [.body]) (.port y.next 2) sy1 b).2 :=
        Compiler.binder_locations ..
      have hOut : (Compiler.emit B q srcY y (.lam b)).1 = Compiler.bindTree bodyY (.port y.next 1) (sitesY.map Prod.snd) := by
        simp [Compiler.emit, bodyY, hSinks, sy1]
      rw [hOut]
      exact Compiler.BinderUsePartition.allocated_eq Prod.snd bodyY (.port y.next 1) sitesY
    have hSxNext : sx1.next = x.next + 1 := rfl
    have hSyNext : sy1.next = y.next + 1 := rfl
    have hBodyXNext : bodyX.next = x.next + (1 + szB) := by change bodyX.next = _; rw [hNextBx, hSxNext]; omega
    have hBodyYNext : bodyY.next = y.next + (1 + szB) := by change bodyY.next = _; rw [hNextBy, hSyNext]; omega
    unfold Compiler.CompiledForks.lookup
    dsimp only
    change (if (y.next + k, .dupNeg) ∈ Compiler.BinderUsePartition.allocated bodyY (Compiler.emit B q srcY y (.lam b)).1
            then (tY.find (y.next + k)).map (fun p => ⟨[], b, sitesY, p.1, p.2⟩)
            else (Compiler.CompiledForks.lookup B (y.next + k) (q ++ [.body]) (.port y.next 2) sy1 b).map
              (fun d => { d with owner := .body :: d.owner })).bind SourceForkRequests.fromOrigin =
           (if (x.next + k, .dupNeg) ∈ Compiler.BinderUsePartition.allocated bodyX (Compiler.emit A p srcX x (.lam b)).1
            then (tX.find (x.next + k)).map (fun p => ⟨[], b, sitesX, p.1, p.2⟩)
            else (Compiler.CompiledForks.lookup A (x.next + k) (p ++ [.body]) (.port x.next 2) sx1 b).map
              (fun d => { d with owner := .body :: d.owner })).bind SourceForkRequests.fromOrigin
    rw [hAllocX, hAllocY]
    by_cases hlt : k < 1 + szB
    · have hNotX : (x.next + k, .dupNeg) ∉ tX.nodes := by
        intro hm
        have hMem : x.next + k ∈ List.range' bodyX.next tX.nodes.length := by
          rw [← hSpX.2.2, List.mem_reverse]; exact List.mem_map.mpr ⟨_, hm, rfl⟩
        have := range'_ge hMem; omega
      have hNotY : (y.next + k, .dupNeg) ∉ tY.nodes := by
        intro hm
        have hMem : y.next + k ∈ List.range' bodyY.next tY.nodes.length := by
          rw [← hSpY.2.2, List.mem_reverse]; exact List.mem_map.mpr ⟨_, hm, rfl⟩
        have := range'_ge hMem; omega
      rw [if_neg hNotY, if_neg hNotX]
      cases k with
      | zero =>
        have hNoneX : Compiler.CompiledForks.lookup A x.next (p ++ [.body]) (.port x.next 2) sx1 b = none := by
          cases h : Compiler.CompiledForks.lookup A x.next (p ++ [.body]) (.port x.next 2) sx1 b with
          | none => rfl
          | some d =>
            have hNotSx : (x.next, Tag.dupNeg) ∉ sx1.nodes := by
              simp only [sx1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons, Prod.mk.injEq, not_or]
              exact ⟨(fun h => by cases h.2), fun hm => Nat.lt_irrefl _ (hxB _ hm)⟩
            have := compiledForks_lookup_ge hBx1 hNotSx h; omega
        have hNoneY : Compiler.CompiledForks.lookup B y.next (q ++ [.body]) (.port y.next 2) sy1 b = none := by
          cases h : Compiler.CompiledForks.lookup B y.next (q ++ [.body]) (.port y.next 2) sy1 b with
          | none => rfl
          | some d =>
            have hNotSy : (y.next, Tag.dupNeg) ∉ sy1.nodes := by
              simp only [sy1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons, Prod.mk.injEq, not_or]
              exact ⟨(fun h => by cases h.2), fun hm => Nat.lt_irrefl _ (hyB _ hm)⟩
            have := compiledForks_lookup_ge hBy1 hNotSy h; omega
        simp [hNoneX, hNoneY]
      | succ j =>
        have hSub := ih (srcX := .port x.next 2) (srcY := .port y.next 2) hBx1 hBy1
          (show x.next < x.next + 1 from Nat.lt_succ_self _)
          (show y.next < y.next + 1 from Nat.lt_succ_self _) hPlB j
        have h1 : x.next + (j + 1) = sx1.next + j := by omega
        have h2 : y.next + (j + 1) = sy1.next + j := by omega
        rw [h1, h2]
        have hMapBind : ∀ (o : Option Compiler.CompiledForks.Origin),
            (o.map (fun d => { d with owner := Branch.body :: d.owner })).bind SourceForkRequests.fromOrigin =
              (o.bind SourceForkRequests.fromOrigin).map (mapRequest [.body]) := by
          intro o; cases o with | none => rfl | some d => exact fromOrigin_under .body d
        rw [hMapBind, hMapBind, hSub]
    · let m := k - (1 + szB)
      have h1 : x.next + k = bodyX.next + m := by omega
      have h2 : y.next + k = bodyY.next + m := by omega
      have hFindM := hTreeRel.2 m
      have hMemIff : (y.next + k, Tag.dupNeg) ∈ tY.nodes ↔ (x.next + k, Tag.dupNeg) ∈ tX.nodes := by
        rw [h1, h2]
        have hDupIff : ∀ (t : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)) (id : Nat),
            (id, Tag.dupNeg) ∈ t.nodes ↔ (t.find id).isSome = true := by
          intro t id
          induction t with
          | erase _ => simp [Compiler.BinderUsePartition.Tree.nodes, Compiler.BinderUsePartition.Tree.find]
          | leaf _ => simp [Compiler.BinderUsePartition.Tree.nodes, Compiler.BinderUsePartition.Tree.find]
          | fork n l r ihl ihr =>
            simp only [Compiler.BinderUsePartition.Tree.nodes, Compiler.BinderUsePartition.Tree.find,
              List.mem_append, List.mem_singleton, Prod.mk.injEq, and_true]
            by_cases hn : n = id
            · subst hn; simp
            · have hne : id ≠ n := Ne.symm hn
              simp only [if_neg hn, hne, or_false]
              cases hl : l.find id with
              | some _ =>
                have hInL : (id, Tag.dupNeg) ∈ l.nodes := (ihl).mpr (by simp [hl])
                simp [Option.orElse, hInL]
              | none =>
                have hNotL : (id, Tag.dupNeg) ∉ l.nodes := fun h => by have := (ihl).mp h; simp [hl] at this
                simp [Option.orElse, hNotL, ihr]
        rw [hDupIff, hDupIff]
        cases hx : tX.find (bodyX.next + m) <;> cases hy : tY.find (bodyY.next + m) <;> simp [hx, hy] at hFindM ⊢
      by_cases hInX : (x.next + k, Tag.dupNeg) ∈ tX.nodes
      · rw [if_pos (hMemIff.mpr hInX), if_pos hInX, h1, h2]
        cases hx : tX.find (bodyX.next + m) with
        | none =>
          rw [hx] at hFindM
          cases hy : tY.find (bodyY.next + m) with
          | none => rfl
          | some _ => rw [hy] at hFindM; cases hFindM
        | some pX =>
          rw [hx] at hFindM
          cases hy : tY.find (bodyY.next + m) with
          | none => rw [hy] at hFindM; cases hFindM
          | some pY =>
            rw [hy] at hFindM
            obtain ⟨hLP, hRP⟩ := Prod.mk.inj (Option.some.inj hFindM)
            exact fromOrigin_eq_of_parts rfl hLP.symm hRP.symm
      · rw [if_neg (fun h => hInX (hMemIff.mp h)), if_neg hInX]
        have hNotBodyX : (x.next + k, Tag.dupNeg) ∉ bodyX.nodes := fun hm => by
          have := (emit_nodes_bound A (p ++ [.body]) (.port x.next 2) sx1 b hBx1).2.1 _ hm
          omega
        have hNotBodyY : (y.next + k, Tag.dupNeg) ∉ bodyY.nodes := fun hm => by
          have := (emit_nodes_bound B (q ++ [.body]) (.port y.next 2) sy1 b hBy1).2.1 _ hm
          omega
        have hNoneX : Compiler.CompiledForks.lookup A (x.next + k) (p ++ [.body]) (.port x.next 2) sx1 b = none := by
          cases h : Compiler.CompiledForks.lookup A (x.next + k) (p ++ [.body]) (.port x.next 2) sx1 b with
          | none => rfl
          | some _ => exact False.elim (hNotBodyX (compiledForks_lookup_mem h))
        have hNoneY : Compiler.CompiledForks.lookup B (y.next + k) (q ++ [.body]) (.port y.next 2) sy1 b = none := by
          cases h : Compiler.CompiledForks.lookup B (y.next + k) (q ++ [.body]) (.port y.next 2) sy1 b with
          | none => rfl
          | some _ => exact False.elim (hNotBodyY (compiledForks_lookup_mem h))
        simp [hNoneX, hNoneY]
  | app f a ihf iha =>
    intro k
    have hActEq : A p = B q := by simpa using paths []
    let act := A p
    let sx1 := (x.cell (if act then .app else .lapp)).link srcX (.port x.next (if act then 2 else 0))
    let sy1 := (y.cell (if act then .app else .lapp)).link srcY (.port y.next (if act then 2 else 0))
    have hBx1 : ∀ z ∈ sx1.nodes, z.1 < sx1.next := by
      intro z hz; simp only [sx1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons] at hz
      rcases hz with rfl | hOld
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hxB z hOld) (Nat.lt_succ_self _)
    have hBy1 : ∀ z ∈ sy1.nodes, z.1 < sy1.next := by
      intro z hz; simp only [sy1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons] at hz
      rcases hz with rfl | hOld
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hyB z hOld) (Nat.lt_succ_self _)
    have hPlF : Compiler.IdentityOperandEmission.Placements A B (p ++ [.fn]) (q ++ [.fn]) :=
      fun ds => by simpa [List.append_assoc] using paths (.fn :: ds)
    have hPlA : Compiler.IdentityOperandEmission.Placements A B (p ++ [.arg]) (q ++ [.arg]) :=
      fun ds => by simpa [List.append_assoc] using paths (.arg :: ds)
    let fnX := Endpoint.port x.next (if act then 0 else 2)
    let fnY := Endpoint.port y.next (if act then 0 else 2)
    have hFragF := emit_relocate_size (t := f) (srcX := fnX) (srcY := fnY)
      (x := sx1) (y := sy1) (by simp [epLtNext, fnX, sx1, Compiler.Builder.cell, Compiler.Builder.link]) hPlF
    obtain ⟨szF, nsF, _, hNextFx, hNextFy, hNodesFx, hNodesFy, _, _, hIdsF, _⟩ := hFragF
    let bodyX := (Compiler.emit A (p ++ [.fn]) fnX sx1 f).1
    let bodyY := (Compiler.emit B (q ++ [.fn]) fnY sy1 f).1
    obtain ⟨hLeFx, hBBx, _⟩ := emit_nodes_bound A (p ++ [.fn]) fnX sx1 f hBx1
    obtain ⟨hLeFy, hBBy, _⟩ := emit_nodes_bound B (q ++ [.fn]) fnY sy1 f hBy1
    have hMapBind : ∀ (br : Branch) (o : Option Compiler.CompiledForks.Origin),
        (o.map (fun d => { d with owner := br :: d.owner })).bind SourceForkRequests.fromOrigin =
          (o.bind SourceForkRequests.fromOrigin).map (mapRequest [br]) := by
      intro br o; cases o with | none => rfl | some d => exact fromOrigin_under br d
    have hLookupX : Compiler.CompiledForks.lookup A (x.next + k) p srcX x (.app f a) =
        if (x.next + k, Tag.dupNeg) ∈ bodyX.nodes then
          (Compiler.CompiledForks.lookup A (x.next + k) (p ++ [.fn]) fnX sx1 f).map (fun d => { d with owner := .fn :: d.owner })
        else
          (Compiler.CompiledForks.lookup A (x.next + k) (p ++ [.arg]) (.port x.next 1) bodyX a).map (fun d => { d with owner := .arg :: d.owner }) := rfl
    have hLookupY : Compiler.CompiledForks.lookup B (y.next + k) q srcY y (.app f a) =
        if (y.next + k, Tag.dupNeg) ∈ bodyY.nodes then
          (Compiler.CompiledForks.lookup B (y.next + k) (q ++ [.fn]) fnY sy1 f).map (fun d => { d with owner := .fn :: d.owner })
        else
          (Compiler.CompiledForks.lookup B (y.next + k) (q ++ [.arg]) (.port y.next 1) bodyY a).map (fun d => { d with owner := .arg :: d.owner }) := by
      have hStep : Compiler.CompiledForks.lookup B (y.next + k) q srcY y (.app f a) =
          let active := B q
          let start := (y.cell (if active then .app else .lapp)).link srcY (.port y.next (if active then 2 else 0))
          let fn := Endpoint.port y.next (if active then 0 else 2)
          let body := (Compiler.emit B (q ++ [.fn]) fn start f).1
          if (y.next + k, Tag.dupNeg) ∈ body.nodes then
            (Compiler.CompiledForks.lookup B (y.next + k) (q ++ [.fn]) fn start f).map (fun d => { d with owner := .fn :: d.owner })
          else
            (Compiler.CompiledForks.lookup B (y.next + k) (q ++ [.arg]) (.port y.next 1) body a).map (fun d => { d with owner := .arg :: d.owner }) := rfl
      rw [hStep]
      dsimp only
      rw [← hActEq]
    rw [hLookupX, hLookupY]
    have hInBodyIff : (y.next + k, Tag.dupNeg) ∈ bodyY.nodes ↔ (x.next + k, Tag.dupNeg) ∈ bodyX.nodes := by
      change (y.next + k, Tag.dupNeg) ∈ bodyY.nodes ↔ (x.next + k, Tag.dupNeg) ∈ bodyX.nodes
      rw [hNodesFx, hNodesFy, List.mem_append, List.mem_append]
      have hNotSx : (x.next + k, Tag.dupNeg) ∉ sx1.nodes := by
        intro hm; simp only [sx1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons] at hm
        rcases hm with hEq | hOld
        · cases hAct : act <;> simp [hAct] at hEq
        · have := hxB _ hOld; omega
      have hNotSy : (y.next + k, Tag.dupNeg) ∉ sy1.nodes := by
        intro hm; simp only [sy1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons] at hm
        rcases hm with hEq | hOld
        · cases hAct : act <;> simp [hAct] at hEq
        · have := hyB _ hOld; omega
      simp only [hNotSx, hNotSy, or_false, List.mem_map]
      constructor
      · rintro ⟨⟨id0, tg0⟩, hMem, hEq⟩
        simp only [Compiler.IdentityOperandEmission.mapNode, Prod.mk.injEq] at hEq
        obtain ⟨hIdEq, rfl⟩ := hEq
        have hGe := (hIdsF (id0, .dupNeg) hMem).1
        have hSxN : sx1.next = x.next + 1 := rfl
        have hSyN : sy1.next = y.next + 1 := rfl
        have hEqId : id0 = x.next + k := by omega
        rwa [← hEqId]
      · intro hMem
        have hGe := (hIdsF (x.next + k, .dupNeg) hMem).1
        have hSxN : sx1.next = x.next + 1 := rfl
        have hSyN : sy1.next = y.next + 1 := rfl
        exact ⟨(x.next + k, .dupNeg), hMem, by simp [Compiler.IdentityOperandEmission.mapNode]; omega⟩
    by_cases hIn : (x.next + k, Tag.dupNeg) ∈ bodyX.nodes
    · rw [if_pos (hInBodyIff.mpr hIn), if_pos hIn, hMapBind, hMapBind]
      cases k with
      | zero =>
        exfalso
        rw [hNodesFx, List.mem_append] at hIn
        rcases hIn with hNew | hOld
        · have := (hIdsF _ hNew).1; simp only [sx1, Compiler.Builder.cell, Compiler.Builder.link] at this; omega
        · simp only [sx1, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons] at hOld
          rcases hOld with hEq | hPrev
          · cases hAct : act <;> simp [hAct] at hEq
          · exact Nat.lt_irrefl _ (hxB _ hPrev)
      | succ j =>
        have hSub := ihf (srcX := fnX) (srcY := fnY) hBx1 hBy1
          (show x.next < x.next + 1 from Nat.lt_succ_self _)
          (show y.next < y.next + 1 from Nat.lt_succ_self _) hPlF j
        have h1 : x.next + (j + 1) = sx1.next + j := by change x.next + (j + 1) = (x.next + 1) + j; omega
        have h2 : y.next + (j + 1) = sy1.next + j := by change y.next + (j + 1) = (y.next + 1) + j; omega
        rw [h1, h2, hSub]
    · rw [if_neg (fun h => hIn (hInBodyIff.mp h)), if_neg hIn, hMapBind, hMapBind]
      have hSxN : sx1.next = x.next + 1 := rfl
      have hSyN : sy1.next = y.next + 1 := rfl
      have hBxNext : bodyX.next = x.next + (1 + szF) := by
        change (Compiler.emit A (p ++ [.fn]) fnX sx1 f).1.next = _; rw [hNextFx, hSxN]; omega
      have hByNext : bodyY.next = y.next + (1 + szF) := by
        change (Compiler.emit B (q ++ [.fn]) fnY sy1 f).1.next = _; rw [hNextFy, hSyN]; omega
      by_cases hlt : k < 1 + szF
      · have hNoneX : Compiler.CompiledForks.lookup A (x.next + k) (p ++ [.arg]) (.port x.next 1) bodyX a = none := by
          cases h : Compiler.CompiledForks.lookup A (x.next + k) (p ++ [.arg]) (.port x.next 1) bodyX a with
          | none => rfl
          | some d => have := compiledForks_lookup_ge hBBx hIn h; omega
        have hNoneY : Compiler.CompiledForks.lookup B (y.next + k) (q ++ [.arg]) (.port y.next 1) bodyY a = none := by
          cases h : Compiler.CompiledForks.lookup B (y.next + k) (q ++ [.arg]) (.port y.next 1) bodyY a with
          | none => rfl
          | some d => have := compiledForks_lookup_ge hBBy (fun h' => hIn (hInBodyIff.mp h')) h; omega
        simp [hNoneX, hNoneY]
      · let m := k - (1 + szF)
        have h1 : x.next + k = bodyX.next + m := by omega
        have h2 : y.next + k = bodyY.next + m := by omega
        rw [h1, h2]
        have hSub := iha (srcX := .port x.next 1) (srcY := .port y.next 1) hBBx hBBy
          (show x.next < bodyX.next from Nat.lt_of_succ_le hLeFx)
          (show y.next < bodyY.next from Nat.lt_of_succ_le hLeFy)
          hPlA m
        rw [hSub]

/-! #### Opaque Subterm Embedding & Unified Prefix Replay (`iterWrap` and `K X Ω`) -/


private theorem shiftOut_inj (B Δ : Nat) : Function.Injective (shiftOut B Δ) := by
  intro a b h
  unfold shiftOut at h
  split at h <;> split at h <;> omega

private theorem net_nextId_le {g : Net Tag} {m : Nat} (h : ∀ x ∈ g.nodes, x.1 < m) : g.nextId ≤ m := by
  rcases g with ⟨ns, ws⟩
  induction ns with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    rcases hd with ⟨i, tg⟩
    have hi : i + 1 ≤ m := h (i, tg) (List.mem_cons_self ..)
    have htl : (Net.mk tl ws).nextId ≤ m := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact Nat.max_le.mpr ⟨hi, htl⟩

private theorem net_nextId_eq_of_embed {B K : Nat} {gX g₀ g : Net Tag}
    (hKPos : 1 ≤ K) (hGXNext : gX.nextId = K + 1)
    (hGXMax : ∃ tg, (K, tg) ∈ gX.nodes)
    (hHasB : (B, Tag.lam) ∈ g₀.nodes)
    (hNodes : ∀ m tg, (m, tg) ∈ g.nodes ↔
      (m < B ∧ (m, tg) ∈ g₀.nodes) ∨
      (B ≤ m ∧ m < B + K ∧ (m - B + 1, tg) ∈ gX.nodes) ∨
      (B + K ≤ m ∧ (m - (K - 1), tg) ∈ g₀.nodes)) :
    g.nextId = g₀.nextId + (K - 1) := by
  have hB_lt : B < g₀.nextId := g₀.lt_nextId_of_mem hHasB
  obtain ⟨tgMax, hMaxMem⟩ := hGXMax
  have hMaxInG : (B + K - 1, tgMax) ∈ g.nodes :=
    (hNodes (B + K - 1) tgMax).mpr (.inr (.inl ⟨by omega, by omega, by simpa [show B + K - 1 - B + 1 = K by omega] using hMaxMem⟩))
  have hBK_le : B + K ≤ g.nextId := by
    have := g.lt_nextId_of_mem hMaxInG; omega
  apply Nat.le_antisymm
  · apply net_nextId_le
    rintro ⟨m, tg⟩ hm
    rcases (hNodes m tg).mp hm with ⟨hlt, _⟩ | ⟨_, hlt, _⟩ | ⟨hge, hm0⟩
    · omega
    · omega
    · have := g₀.lt_nextId_of_mem hm0; omega
  · have hLe : g₀.nextId ≤ g.nextId - (K - 1) := by
      apply net_nextId_le
      rintro ⟨m, tg⟩ hm
      by_cases hlt : m < B
      · omega
      · by_cases hEq : m = B
        · omega
        · have hmG : (m + (K - 1), tg) ∈ g.nodes :=
            (hNodes (m + (K - 1)) tg).mpr (.inr (.inr ⟨by omega, by simpa [show m + (K - 1) - (K - 1) = m by omega] using hm⟩))
          have := g.lt_nextId_of_mem hmG; omega
    omega

private theorem gX_internal_end_bounds {A' : Placement} {X : Term} (cX : X.Closed) {K : Nat}
    (hGXNext : (compileRoot A' X).nextId = K + 1)
    {z : Endpoint} (hz : z ∈ FanNativeWires.ends (compileRoot A' X).wires)
    (hz0 : z ≠ .port 0 0) (hz1 : z ≠ .port 0 1) (hzp : z ≠ .pin 0) :
    ∃ n s, z = .port n s ∧ 1 ≤ n ∧ n ≤ K := by
  have wfX := compileRoot_wellFormed A' X cX
  have hDecl := (ContractInventory.declared_ends wfX).mem_iff.mp hz
  rw [ContractInventory.keys] at hDecl
  rcases List.mem_append.mp hDecl with hPin | hCell
  · obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hPin
    simp only [List.length_singleton, List.mem_range] at hk
    have hk0 : k = 0 := by omega
    subst hk0; exact False.elim (hzp hEq.symm)
  · obtain ⟨⟨n, tg⟩, hm, hSl⟩ := List.mem_flatMap.mp hCell
    obtain ⟨s, hs, hEq⟩ := List.mem_map.mp hSl
    have hLt := (compileRoot A' X).lt_nextId_of_mem hm
    by_cases hn0 : n = 0
    · subst hn0
      have hExt : Compiler.CompiledForks.Extends ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩ (rootFragment A' X).1 :=
        Compiler.CompiledForks.emit_extends ..
      have h0Mem : (0, Tag.nfrcNeg) ∈ (compileRoot A' X).nodes := List.mem_reverse.mpr (hExt.nodes (by simp))
      have hTg := (FanNativeWires.Regular.of_wellFormed wfX).tag_eq hm h0Mem
      subst hTg
      simp only [nativeSignature, Tag.aux, List.length_cons, List.length_nil, List.mem_range] at hs
      match s with
      | 0 => exact False.elim (hz0 hEq.symm)
      | 1 => exact False.elim (hz1 hEq.symm)
      | _ + 2 => omega
    · exact ⟨n, s, hEq.symm, by omega, by omega⟩


private theorem opaqueEmbed_step {p : Source.Addr} {B K : Nat} {eX : Endpoint}
    {X T₀ T : Term} {A' A : Placement} {r₀ u₀ r : RefState} {fr₀ : Frame}
    (hEmb : OpaqueEmbed p B K eX X T₀ T A' A r₀ r)
    (edge₀ : RefFire compareRequests r₀ fr₀ u₀)
    (hNePos : fr₀.positiveId ≠ B) (hNeNeg : fr₀.negativeId ≠ B) :
    ∃ fr u, RefFire compareRequests r fr u ∧ fr.action = fr₀.action ∧
      OpaqueEmbed p B K eX X T₀ T A' A u₀ u := by
  rcases hEmb with ⟨cX, hKPos, hGXNext, hGXMax, ⟨slX, hEX⟩, wf0, wfR, hHasB, hLoopB,
    hNodes, hWiresOut, hWiresIn, hBase0, hBaseR, hReqOut, hReqIn⟩
  cases edge₀ with
  | @fire i j a b rhs live0 rule0 =>
    simp only [frameOf] at hNePos hNeNeg
    let Δ := K - 1
    let si := shiftOut B Δ i
    let sj := shiftOut B Δ j
    have hNextEq : r.net.nextId = r₀.net.nextId + Δ :=
      net_nextId_eq_of_embed hKPos hGXNext hGXMax hHasB hNodes
    have hMemShift : ∀ {m tg}, (m, tg) ∈ r₀.net.nodes → m ≠ B → (shiftOut B Δ m, tg) ∈ r.net.nodes := by
      intro m tg hm hne
      apply (hNodes _ tg).mpr
      by_cases hlt : m < B
      · exact .inl ⟨by simp [shiftOut, hlt], by simpa [shiftOut, hlt] using hm⟩
      · have hgt : B < m := by omega
        exact .inr (.inr ⟨by simp [shiftOut, hlt]; omega,
          by simpa [shiftOut, hlt, Δ, show m + Δ - Δ = m by omega] using hm⟩)
    have hShiftOutOfX : ∀ m, m ≠ B → shiftOut B Δ m < B ∨ B + K ≤ shiftOut B Δ m := by
      intro m hm; unfold shiftOut; split <;> omega
    have hSiOut := hShiftOutOfX i hNePos
    have hSjOut := hShiftOutOfX j hNeNeg
    have hWireIJ : r.net.HasWire (.port si 0) (.port sj 0) := by
      have hw := hWiresOut (.port i 0) (.port j 0) live0.2.2.2.2.2
        (fun h => hNePos (Endpoint.port.inj h).1) (fun h => hNePos (Endpoint.port.inj h).1)
        (fun h => hNeNeg (Endpoint.port.inj h).1) (fun h => hNeNeg (Endpoint.port.inj h).1)
      simpa [mapEpOut, hNePos, hNeNeg, si, sj] using hw
    have liveR : ActiveAt nativeSignature r.net si sj a b :=
      ⟨fun h => live0.1 (shiftOut_inj B Δ h), hMemShift live0.2.1 hNePos, hMemShift live0.2.2.1 hNeNeg,
       live0.2.2.2.1, live0.2.2.2.2.1, hWireIJ⟩
    have hCmpEq : compareRequests r si sj = compareRequests r₀ i j := by
      have hReqI : requestAt r si = requestAt r₀ i := hReqOut i a live0.2.1 hNePos
      have hReqJ : requestAt r sj = requestAt r₀ j := hReqOut j b live0.2.2.1 hNeNeg
      simp only [compareRequests, keyAt, hReqI, hReqJ]
    have ruleR : nativeRhs (compareRequests r si sj) a b = some rhs := hCmpEq ▸ rule0
    have hActEq : actionOf a b (compareRequests r si sj) = actionOf a b (compareRequests r₀ i j) := by rw [hCmpEq]
    let step0 := RefFire.fire (oracle := compareRequests) live0 rule0
    let stepR := RefFire.fire (oracle := compareRequests) liveR ruleR
    let u : RefState := ⟨contract nativeSignature r.net si sj a b rhs,
      frameOf compareRequests r si sj a b :: r.past⟩
    have hTyped := nativeRhs_valid a b _ rhs rule0
    have wf0' := contract_wellFormed wf0 live0 hTyped
    have wfR' := contract_wellFormed wfR liveR hTyped
    have hHasB' : (B, Tag.lam) ∈ (contract nativeSignature r₀.net i j a b rhs).nodes :=
      contract_retains_node hHasB hNePos.symm hNeNeg.symm
    have hLoopB' : (contract nativeSignature r₀.net i j a b rhs).HasWire (.port B 1) (.port B 2) :=
      hLoopB.elim (fun w => .inl (contract_retains_wire w ⟨hNePos.symm, hNeNeg.symm⟩ ⟨hNePos.symm, hNeNeg.symm⟩))
        (fun w => .inr (contract_retains_wire w ⟨hNePos.symm, hNeNeg.symm⟩ ⟨hNePos.symm, hNeNeg.symm⟩))
    have hNodes' : ∀ m tg, (m, tg) ∈ u.net.nodes ↔
        (m < B ∧ (m, tg) ∈ (contract nativeSignature r₀.net i j a b rhs).nodes) ∨
        (B ≤ m ∧ m < B + K ∧ (m - B + 1, tg) ∈ (compileRoot A' X).nodes) ∨
        (B + K ≤ m ∧ (m - Δ, tg) ∈ (contract nativeSignature r₀.net i j a b rhs).nodes) := by
      intro m tg
      change (m, tg) ∈ (contract nativeSignature r.net si sj a b rhs).nodes ↔ _
      rw [FanExchangeGraph.contract_member, FanExchangeGraph.contract_member, FanExchangeGraph.contract_member]
      have hBLt0 : B < r₀.net.nextId := r₀.net.lt_nextId_of_mem hHasB
      constructor
      · rintro (⟨hmR, hmsi, hmsj⟩ | ⟨k, hk, rfl⟩)
        · rcases (hNodes m tg).mp hmR with ⟨hlt, hm0⟩ | ⟨h1, h2, hmX⟩ | ⟨hge, hm0⟩
          · have hmi : m ≠ i := fun h => hmsi (by subst h; simp [si, shiftOut, hlt])
            have hmj : m ≠ j := fun h => hmsj (by subst h; simp [sj, shiftOut, hlt])
            exact .inl ⟨hlt, .inl ⟨hm0, hmi, hmj⟩⟩
          · exact .inr (.inl ⟨h1, h2, hmX⟩)
          · have hmi : m - Δ ≠ i := fun h => hmsi (by
              have : i = m - Δ := h.symm
              have hnotlt : ¬ i < B := by omega
              simp [si, shiftOut, hnotlt]; omega)
            have hmj : m - Δ ≠ j := fun h => hmsj (by
              have : j = m - Δ := h.symm
              have hnotlt : ¬ j < B := by omega
              simp [sj, shiftOut, hnotlt]; omega)
            exact .inr (.inr ⟨hge, .inl ⟨hm0, hmi, hmj⟩⟩)
        · exact .inr (.inr ⟨by omega, .inr ⟨k, hk, by omega⟩⟩)
      · rintro (⟨hlt, ⟨hm0, hmi, hmj⟩ | ⟨k, _, hEq⟩⟩ | ⟨h1, h2, hmX⟩ | ⟨hge, ⟨hm0, hmi, hmj⟩ | ⟨k, hk, hEq⟩⟩)
        · have hmsi : m ≠ si := fun h => hmi (shiftOut_inj B Δ (by simp [shiftOut, hlt]; exact h))
          have hmsj : m ≠ sj := fun h => hmj (shiftOut_inj B Δ (by simp [shiftOut, hlt]; exact h))
          exact .inl ⟨(hNodes m tg).mpr (.inl ⟨hlt, hm0⟩), hmsi, hmsj⟩
        · omega
        · exact .inl ⟨(hNodes m tg).mpr (.inr (.inl ⟨h1, h2, hmX⟩)), by omega, by omega⟩
        · have hmsi : m ≠ si := fun h => hmi (by
            have h1 : shiftOut B Δ (m - Δ) = m := by unfold shiftOut; split <;> omega
            exact shiftOut_inj B Δ (h1.trans h))
          have hmsj : m ≠ sj := fun h => hmj (by
            have h1 : shiftOut B Δ (m - Δ) = m := by unfold shiftOut; split <;> omega
            exact shiftOut_inj B Δ (h1.trans h))
          exact .inl ⟨(hNodes m tg).mpr (.inr (.inr ⟨hge, hm0⟩)), hmsi, hmsj⟩
        · exact .inr ⟨k, hk, by omega⟩
    have hWiresIn' : ∀ x y, (compileRoot A' X).HasWire x y →
        x ≠ .port 0 0 → y ≠ .port 0 0 → x ≠ .port 0 1 → y ≠ .port 0 1 →
        x ≠ .pin 0 → y ≠ .pin 0 → u.net.HasWire (shiftEpIn B x) (shiftEpIn B y) := by
      intro x y hxy hx0 hy0 hx1 hy1 hxp hyp
      have hAw : ∀ z, z ∈ FanNativeWires.ends (compileRoot A' X).wires →
          z ≠ .port 0 0 → z ≠ .port 0 1 → z ≠ .pin 0 → (shiftEpIn B z).away si sj := by
        intro z hz hz0 hz1 hzp
        obtain ⟨n, s, rfl, hn1, hnK⟩ := gX_internal_end_bounds cX hGXNext hz hz0 hz1 hzp
        simp only [shiftEpIn, Endpoint.away]
        exact ⟨by omega, by omega⟩
      have hwR := hWiresIn x y hxy hx0 hy0 hx1 hy1 hxp hyp
      have hAwX := hAw x (FanNativeWires.end_of_wire hxy) hx0 hx1 hxp
      have hAwY := hAw y (FanNativeWires.end_of_wire hxy.symm) hy0 hy1 hyp
      exact hwR.elim (fun w => .inl (contract_retains_wire w hAwX hAwY))
        (fun w => .inr (contract_retains_wire w hAwY hAwX))
    have hWiresOut' : ∀ x y, (contract nativeSignature r₀.net i j a b rhs).HasWire x y →
        x ≠ .port B 1 → x ≠ .port B 2 → y ≠ .port B 1 → y ≠ .port B 2 →
        u.net.HasWire (mapEpOut B Δ eX x) (mapEpOut B Δ eX y) := by
      intro x y hxy hx1 hx2 hy1 hy2
      have hReg0' := FanNativeWires.Regular.of_wellFormed wf0'
      have hMapInj : ∀ {e₁ e₂ : Endpoint},
          e₁ ∈ FanNativeWires.ends (contract nativeSignature r₀.net i j a b rhs).wires →
          e₂ ∈ FanNativeWires.ends (contract nativeSignature r₀.net i j a b rhs).wires →
          e₁ ≠ .port B 1 → e₁ ≠ .port B 2 → e₂ ≠ .port B 1 → e₂ ≠ .port B 2 →
          mapEpOut B Δ eX e₁ = mapEpOut B Δ eX e₂ → e₁ = e₂ := by
        intro e₁ e₂ he1 he2 h1a h1b h2a h2b hEq
        have hBOnly0 : ∀ {e}, e ∈ FanNativeWires.ends (contract nativeSignature r₀.net i j a b rhs).wires →
            e ≠ .port B 1 → e ≠ .port B 2 → ∀ s, e = .port B s → s = 0 := by
          intro e he ha hb s hEs
          subst hEs
          obtain ⟨tg, hm, hs⟩ := hReg0'.declared he
          have hTg := hReg0'.tag_eq hm hHasB'
          subst hTg
          simp only [Tag.aux, List.length_cons, List.length_nil] at hs
          match s with
          | 0 => rfl
          | 1 => exact False.elim (ha rfl)
          | 2 => exact False.elim (hb rfl)
          | _ + 3 => omega
        cases e₁ with
        | pin k₁ =>
          cases e₂ with
          | pin k₂ => simpa [mapEpOut] using hEq
          | port n₂ s₂ =>
            simp only [mapEpOut] at hEq
            split at hEq
            · split at hEq <;> (try rw [hEX] at hEq) <;> cases hEq
            · cases hEq
        | port n₁ s₁ =>
          cases e₂ with
          | pin k₂ =>
            simp only [mapEpOut] at hEq
            split at hEq
            · split at hEq <;> (try rw [hEX] at hEq) <;> cases hEq
            · cases hEq
          | port n₂ s₂ =>
            by_cases hn1 : n₁ = B
            · subst n₁
              have hs1 : s₁ = 0 := hBOnly0 he1 h1a h1b s₁ rfl
              subst hs1
              by_cases hn2 : n₂ = B
              · subst n₂
                have hs2 : s₂ = 0 := hBOnly0 he2 h2a h2b s₂ rfl
                subst hs2; rfl
              · simp only [mapEpOut, ↓reduceIte, hn2, hEX] at hEq
                have hOut := hShiftOutOfX n₂ hn2
                have := (Endpoint.port.inj hEq).1; omega
            · by_cases hn2 : n₂ = B
              · subst n₂
                have hs2 : s₂ = 0 := hBOnly0 he2 h2a h2b s₂ rfl
                subst hs2
                simp only [mapEpOut, hn1, ↓reduceIte, hEX] at hEq
                have hOut := hShiftOutOfX n₁ hn1
                have := (Endpoint.port.inj hEq).1; omega
              · simp only [mapEpOut, hn1, hn2, ↓reduceIte] at hEq
                obtain ⟨hN, hS⟩ := Endpoint.port.inj hEq
                rw [shiftOut_inj B Δ hN, hS]
      obtain ⟨hne, walk⟩ := (hasWire_iff wf0 live0 hTyped x y).mp hxy
      apply (hasWire_iff wfR liveR hTyped _ _).mpr
      refine ⟨fun hEq => hne (hMapInj (FanNativeWires.end_of_wire hxy)
        (FanNativeWires.end_of_wire hxy.symm) hx1 hx2 hy1 hy2 hEq), ?_⟩
      let hMapJoint : Joint → Joint := fun
        | .socket k => .socket k
        | .outer e => .outer (mapEpOut B Δ eX e)
      let goodJ : Joint → Prop := fun
        | .socket _ => True
        | .outer e => e ≠ .port B 1 ∧ e ≠ .port B 2
      let ws0 := staged nativeSignature r₀.net i j a rhs
      let wsR := staged nativeSignature r.net si sj a rhs
      have hBLt0 : B < r₀.net.nextId := r₀.net.lt_nextId_of_mem hHasB
      have hOldEnd : ∀ {e : Endpoint} {z : Joint}, e ≠ .port B 1 → e ≠ .port B 2 →
          oldEnd i j (nativeSignature.aux a).length e = some z →
          oldEnd si sj (nativeSignature.aux a).length (mapEpOut B Δ eX e) = some (hMapJoint z) := by
        intro e z he1 he2 hz
        cases e with
        | pin k => simp only [oldEnd, Option.some.injEq] at hz; subst hz; rfl
        | port m s =>
          by_cases hmB : m = B
          · subst m
            have hmi : B ≠ i := hNePos.symm
            have hmj : B ≠ j := hNeNeg.symm
            cases s with
            | zero =>
              simp only [oldEnd, beq_eq_false_iff_ne.mpr hmi, beq_eq_false_iff_ne.mpr hmj, Bool.false_eq_true,
                ↓reduceIte, Option.some.injEq] at hz
              subst z
              have hBsi : B ≠ si := by omega
              have hBsj : B ≠ sj := by omega
              simp [mapEpOut, hEX, oldEnd, hBsi, hBsj, hMapJoint]
            | succ s' =>
              simp only [oldEnd, beq_eq_false_iff_ne.mpr hmi, beq_eq_false_iff_ne.mpr hmj, Bool.false_eq_true,
                ↓reduceIte, Option.some.injEq] at hz
              subst z
              have hBsi : B ≠ si := by omega
              have hBsj : B ≠ sj := by omega
              simp [mapEpOut, oldEnd, hBsi, hBsj, hMapJoint]
          · simp only [mapEpOut, hmB, ↓reduceIte]
            by_cases hmi : m = i
            · subst m
              cases s with
              | zero => simp [oldEnd] at hz
              | succ s' => simp [oldEnd] at hz; subst z; simp [oldEnd, si, hMapJoint]
            · by_cases hmj : m = j
              · subst m
                have hji : sj ≠ si := fun h => live0.1 (shiftOut_inj B Δ h.symm)
                cases s with
                | zero => simp [oldEnd, hmi] at hz
                | succ s' => simp [oldEnd, hmi] at hz; subst z; simp [oldEnd, sj, hji, hMapJoint]
              · have h1 : shiftOut B Δ m ≠ si := fun h => hmi (shiftOut_inj B Δ h)
                have h2 : shiftOut B Δ m ≠ sj := fun h => hmj (shiftOut_inj B Δ h)
                simp only [oldEnd, beq_eq_false_iff_ne.mpr hmi, beq_eq_false_iff_ne.mpr hmj, Bool.false_eq_true,
                  ↓reduceIte, Option.some.injEq] at hz
                subst z
                simp [oldEnd, h1, h2, hMapJoint, mapEpOut, hmB]
      have hNewEnd : ∀ {e : Endpoint}, newEnd r.net.nextId e = hMapJoint (newEnd r₀.net.nextId e) := by
        intro e; cases e with
        | pin _ => rfl
        | port k s =>
          have hNeB : r₀.net.nextId + k ≠ B := by omega
          have hNotLt : ¬ (r₀.net.nextId + k < B) := by omega
          simp [newEnd, hMapJoint, mapEpOut, hNeB, shiftOut, hNotLt, hNextEq]; omega
      have hEdge : ∀ {u' v' : Joint}, (u', v') ∈ ws0 →
          (goodJ u' ↔ goodJ v') ∧ (goodJ u' → Walk wsR (hMapJoint u') (hMapJoint v')) := by
        intro u' v' huv
        rcases List.mem_append.mp huv with hold | hnew
        · obtain ⟨⟨e1, e2⟩, hmem, hboth⟩ := List.mem_filterMap.mp hold
          change both (oldEnd i j (nativeSignature.aux a).length) (e1, e2) = some (u', v') at hboth
          cases ho1 : oldEnd i j (nativeSignature.aux a).length e1 with
          | none => simp [both, ho1] at hboth
          | some u0 =>
            cases ho2 : oldEnd i j (nativeSignature.aux a).length e2 with
            | none => simp [both, ho1, ho2] at hboth
            | some v0 =>
              simp [both, ho1, ho2] at hboth; obtain ⟨rfl, rfl⟩ := hboth
              have hNoLoop : (e1 ≠ .port B 1 ∧ e1 ≠ .port B 2) ↔ (e2 ≠ .port B 1 ∧ e2 ≠ .port B 2) := by
                have hU := ends_unique wf0
                constructor
                · rintro ⟨h1a, h1b⟩
                  refine ⟨fun h => ?_, fun h => ?_⟩
                  · subst h; exact h1b (unique_mate hU (.inr hmem) hLoopB)
                  · subst h; exact h1a (unique_mate hU (.inr hmem) hLoopB.symm)
                · rintro ⟨h2a, h2b⟩
                  refine ⟨fun h => ?_, fun h => ?_⟩
                  · subst h; exact h2b (unique_mate hU (.inl hmem) hLoopB)
                  · subst h; exact h2a (unique_mate hU (.inl hmem) hLoopB.symm)
              have hGoodOfOld : ∀ {e : Endpoint} {z : Joint},
                  oldEnd i j (nativeSignature.aux a).length e = some z →
                  (goodJ z ↔ e ≠ .port B 1 ∧ e ≠ .port B 2) := by
                intro e z ho
                cases e with
                | pin _ => simp only [oldEnd, Option.some.injEq] at ho; subst z; simp [goodJ]
                | port m s =>
                  by_cases hmB : m = B
                  · subst m
                    have hmi : B ≠ i := hNePos.symm
                    have hmj : B ≠ j := hNeNeg.symm
                    simp only [oldEnd, beq_eq_false_iff_ne.mpr hmi, beq_eq_false_iff_ne.mpr hmj,
                      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ho
                    subst z; simp [goodJ]
                  · have hne1 : Endpoint.port m s ≠ .port B 1 := fun h => hmB (Endpoint.port.inj h).1
                    have hne2 : Endpoint.port m s ≠ .port B 2 := fun h => hmB (Endpoint.port.inj h).1
                    cases z with
                    | socket _ => simp [goodJ, hne1, hne2]
                    | outer e' =>
                      have hEqE : e' = .port m s := by
                        simp only [oldEnd] at ho
                        split at ho
                        · cases s <;> simp at ho
                        · split at ho
                          · cases s <;> simp at ho
                          · exact (Joint.outer.inj (Option.some.inj ho)).symm
                      subst e'; simp [goodJ, hne1, hne2]
              have hG1 : goodJ u0 ↔ (e1 ≠ .port B 1 ∧ e1 ≠ .port B 2) := hGoodOfOld ho1
              have hG2 : goodJ v0 ↔ (e2 ≠ .port B 1 ∧ e2 ≠ .port B 2) := hGoodOfOld ho2
              refine ⟨hG1.trans (hNoLoop.trans hG2.symm), fun hgu => ?_⟩
              have ⟨he1a, he1b⟩ := hG1.mp hgu
              have ⟨he2a, he2b⟩ := hNoLoop.mp ⟨he1a, he1b⟩
              have hwR := hWiresOut e1 e2 (.inl hmem) he1a he1b he2a he2b
              have h1 : oldEnd si sj (nativeSignature.aux a).length (mapEpOut B (K - 1) eX e1) = some (hMapJoint u0) :=
                hOldEnd he1a he1b ho1
              have h2 : oldEnd si sj (nativeSignature.aux a).length (mapEpOut B (K - 1) eX e2) = some (hMapJoint v0) :=
                hOldEnd he2a he2b ho2
              refine hwR.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
                change both (oldEnd si sj (nativeSignature.aux a).length) _ = _; simp [both, h1, h2]⟩)))
                (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
                  change both (oldEnd si sj (nativeSignature.aux a).length) _ = _; simp [both, h2, h1]⟩))).symm)
        · obtain ⟨⟨e1, e2⟩, hmem, hEq⟩ := List.mem_map.mp hnew
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          have hGN : ∀ e, goodJ (newEnd r₀.net.nextId e) := by
            intro e; cases e with
            | pin _ => trivial
            | port k _ => simp [newEnd, goodJ]; exact ⟨by omega, by omega⟩
          refine ⟨⟨fun _ => hGN e2, fun _ => hGN e1⟩, fun _ => ?_⟩
          rw [← hNewEnd, ← hNewEnd]
          exact Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(e1, e2), hmem, rfl⟩))
      have hWalk : ∀ {u' v' : Joint}, Walk ws0 u' v' →
          (goodJ u' ↔ goodJ v') ∧ (goodJ u' → Walk wsR (hMapJoint u') (hMapJoint v')) := by
        intro u' v' w; induction w with
        | refl _ => exact ⟨Iff.rfl, fun _ => .refl _⟩
        | edge m => exact hEdge m
        | symm _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.mpr h)).symm⟩
        | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, fun h => (ih1.2 h).trans (ih2.2 (ih1.1.mp h))⟩
      exact (hWalk walk).2 ⟨hx1, hx2⟩
    have hBase0' := base_preserved_step step0 hBase0
    have hBaseR' : (fun id => (SourcePlacementRecovery.fork? u id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup A T := base_preserved_step stepR hBaseR
    refine ⟨_, u, stepR, hActEq, cX, hKPos, hGXNext, hGXMax, ⟨slX, hEX⟩, wf0', wfR',
      hHasB', hLoopB', hNodes', hWiresOut', hWiresIn', hBase0', hBaseR', ?_, ?_⟩
    · intro m tg hm0' hmB
      rw [FanExchangeGraph.contract_member] at hm0'
      rcases hm0' with ⟨hm0, hmi, hmj⟩ | ⟨k, _, rfl⟩
      · have hmsi : shiftOut B Δ m ≠ si := fun h => hmi (shiftOut_inj B Δ h)
        have hmsj : shiftOut B Δ m ≠ sj := fun h => hmj (shiftOut_inj B Δ h)
        change requestAt u (shiftOut B Δ m) = _
        simp only [requestAt, hBase0', hBaseR']
        rw [request_preserved_step stepR (hMemShift hm0 hmB) hmsi hmsj,
            request_preserved_step step0 hm0 hmi hmj]
        simpa only [requestAt, hBase0, hBaseR] using hReqOut m tg hm0 hmB
      · have hBLt0 : B < r₀.net.nextId := r₀.net.lt_nextId_of_mem hHasB
        have hShiftNew : shiftOut B Δ (r₀.net.nextId + k) = r.net.nextId + k := by
          unfold shiftOut; rw [if_neg (by omega), hNextEq]; omega
        rw [hShiftNew]
        change requestAt u (r.net.nextId + k) = _
        simp only [requestAt, hBase0', hBaseR']
        rw [request_born_step stepR k, request_born_step step0 k]
        have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup A T) r.past si =
            FrontCopyFanHistory.history (SourceForkRequests.lookup A T₀) r₀.past i := by
          simpa only [requestAt, hBase0, hBaseR] using hReqOut i a live0.2.1 hNePos
        have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup A T) r.past sj =
            FrontCopyFanHistory.history (SourceForkRequests.lookup A T₀) r₀.past j := by
          simpa only [requestAt, hBase0, hBaseR] using hReqOut j b live0.2.2.1 hNeNeg
        have hPosR : (frameOf compareRequests r si sj a b).positiveId = si := rfl
        have hNegR : (frameOf compareRequests r si sj a b).negativeId = sj := rfl
        have hPos0 : (frameOf compareRequests r₀ i j a b).positiveId = i := rfl
        have hNeg0 : (frameOf compareRequests r₀ i j a b).negativeId = j := rfl
        have hActF : (frameOf compareRequests r si sj a b).action =
            (frameOf compareRequests r₀ i j a b).action := hActEq
        rw [hPosR, hNegR, hPos0, hNeg0, hActF, hP, hN]
    · intro m tg hmX hm0
      have hmLt : m < K + 1 := hGXNext ▸ (compileRoot A' X).lt_nextId_of_mem hmX
      have hmR : (B + m - 1, tg) ∈ r.net.nodes :=
        (hNodes (B + m - 1) tg).mpr (.inr (.inl ⟨by omega, by omega, by simpa [show B + m - 1 - B + 1 = m by omega] using hmX⟩))
      have hmsi : B + m - 1 ≠ si := by omega
      have hmsj : B + m - 1 ≠ sj := by omega
      change requestAt u (B + m - 1) = _
      simp only [requestAt, hBaseR']
      rw [request_preserved_step stepR hmR hmsi hmsj]
      simpa only [requestAt, hBaseR] using hReqIn m tg hmX hm0


private theorem mkBij_spec (target : Nat → Nat) (n : Nat)
    (hInj : ∀ i j, i < n → j < n → target i = target j → i = j) :
    ∀ i < n, (mkBij target n).name i = target i := by
  induction n with
  | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro i hi
    have hPrev := ih (fun a b ha hb => hInj a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb))
    by_cases hik : i = k
    · subst i; exact (mkBij target k).adjust_at k (target k)
    · have hilt : i < k := by omega
      have hEq := hPrev i hilt
      have h1 : (mkBij target k).name i ≠ (mkBij target k).name k := fun h =>
        hik ((mkBij target k).injective h)
      have h2 : (mkBij target k).name i ≠ target k := fun h =>
        hik (hInj i k hi (Nat.lt_succ_self k) (hEq.symm.trans h))
      exact ((mkBij target k).adjust_away _ _ i h1 h2).trans hEq

private theorem opaque_subterm_replay {p : Source.Addr} {B K q : Nat} {eX : Endpoint}
    {X T₀ T : Term} {A' A : Placement} {fs : List Frame} {r₀ : RefState}
    (hEmb0 : OpaqueEmbed p B K eX X T₀ T A' A (refInit A T₀) (refInit A T))
    (hRootWireX : (compileRoot A' X).HasWire (.port 0 0) (.port 1 (rootEntrySlot A' X)))
    (hEXEq : eX = .port B (rootEntrySlot A' X))
    (tr₀ : Trace (RefFire compareRequests) fs (refInit A T₀) r₀)
    (hAvoid : ∀ f ∈ fs, f.positiveId ≠ B ∧ f.negativeId ≠ B)
    (hQMem : (q, Tag.nfrcNeg) ∈ r₀.net.nodes)
    (hOnly : ∀ m tg, (m, tg) ∈ r₀.net.nodes → (m = q ∧ tg = Tag.nfrcNeg) ∨ (m = B ∧ tg = Tag.lam))
    (hPinQ : r₀.net.HasWire (.pin 0) (.port q 1))
    (hQB : r₀.net.HasWire (.port q 0) (.port B 0)) :
    ∃ fs' r' φ,
      Trace (RefFire compareRequests) fs' (refInit A T) r' ∧
      fs'.map Frame.action = fs.map Frame.action ∧
      PrefixBisim p X T A' A (refInit A' X) r' φ := by
  have go : ∀ {fs : List Frame} {s₀ z₀ s : RefState},
      Trace (RefFire compareRequests) fs s₀ z₀ →
      (∀ f ∈ fs, f.positiveId ≠ B ∧ f.negativeId ≠ B) →
      OpaqueEmbed p B K eX X T₀ T A' A s₀ s →
      ∃ fs' z, Trace (RefFire compareRequests) fs' s z ∧
        fs'.map Frame.action = fs.map Frame.action ∧
        OpaqueEmbed p B K eX X T₀ T A' A z₀ z := by
    intro fs s₀ z₀ s tr
    induction tr generalizing s with
    | nil => intro _ hE; exact ⟨[], s, .nil, rfl, hE⟩
    | @cons a₁ fr a₂ rest z₁ edge _ ih =>
      intro hAv hE
      have hHead := hAv fr (List.mem_cons_self ..)
      obtain ⟨fr', s₂, edge', hAct, hE2⟩ := opaqueEmbed_step hE edge hHead.1 hHead.2
      obtain ⟨fs', z, tr', hActs, hEZ⟩ := ih (fun f hf => hAv f (List.mem_cons_of_mem _ hf)) hE2
      exact ⟨fr' :: fs', z, .cons edge' tr', by simp [hAct, hActs], hEZ⟩
  obtain ⟨fs', r', tr', hActs, hEmbZ⟩ := go tr₀ hAvoid hEmb0
  rcases hEmbZ with ⟨cX, hKPos, hGXNext, _, _, wf0, wfR, hHasB, _, hNodes, hWiresOut, hWiresIn, _, hBaseR, _, hReqIn⟩
  have hQBNe : q ≠ B := by
    intro hEq; subst hEq
    have := (FanNativeWires.Regular.of_wellFormed wf0).tag_eq hQMem hHasB
    cases this
  let Δ := K - 1
  let q' := shiftOut B Δ q
  have hQOut : q' < B ∨ B + K ≤ q' := by unfold q' shiftOut; split <;> omega
  let target : Nat → Nat := fun m => if m = 0 then q' else B + m - 1
  let φ : Names := mkBij target (K + 1)
  have hPhi : ∀ m ≤ K, φ.name m = target m := fun m hm =>
    mkBij_spec target (K + 1) (fun i j hi hj hEq => by
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
      · omega
      · simp only [target, hi0, hj0, ↓reduceIte] at hEq; omega
      · simp only [target, hi0, hj0, ↓reduceIte] at hEq; omega
      · simp only [target, hi0, hj0, ↓reduceIte] at hEq; omega) m (by omega)
  have wfX : (compileRoot A' X).WellFormed nativeSignature [.neg] := compileRoot_wellFormed A' X cX
  have hExtX : Compiler.CompiledForks.Extends ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩ (rootFragment A' X).1 :=
    Compiler.CompiledForks.emit_extends ..
  have h0MemX : (0, Tag.nfrcNeg) ∈ (compileRoot A' X).nodes := List.mem_reverse.mpr (hExtX.nodes (by simp))
  have hPin0X : (compileRoot A' X).HasWire (.pin 0) (.port 0 1) := .inl (List.mem_reverse.mpr (hExtX.wires (by simp)))
  have hQMemR : (q', Tag.nfrcNeg) ∈ r'.net.nodes := by
    apply (hNodes q' .nfrcNeg).mpr
    by_cases hlt : q < B
    · exact .inl ⟨by simp [q', shiftOut, hlt], by simpa [q', shiftOut, hlt] using hQMem⟩
    · exact .inr (.inr ⟨by simp [q', shiftOut, hlt]; omega,
        by simpa [q', shiftOut, hlt, Δ, show q + Δ - Δ = q by omega] using hQMem⟩)
  refine ⟨fs', r', φ, tr', hActs, wfX, wfR, ?_, ?_, base_of_steps (o := compareRequests) cX .nil, hBaseR, ?_⟩
  · intro m tg
    constructor
    · intro hm
      have hLt : m < K + 1 := hGXNext ▸ (compileRoot A' X).lt_nextId_of_mem hm
      rw [hPhi m (by omega)]
      by_cases hm0 : m = 0
      · subst hm0
        have hTg := (FanNativeWires.Regular.of_wellFormed wfX).tag_eq hm h0MemX
        subst hTg; simpa [target] using hQMemR
      · simp only [target, hm0, ↓reduceIte]
        exact (hNodes (B + m - 1) tg).mpr (.inr (.inl ⟨by omega, by omega, by simpa [show B + m - 1 - B + 1 = m by omega] using hm⟩))
    · intro hmR
      rcases (hNodes (φ.name m) tg).mp hmR with ⟨hlt, hm0⟩ | ⟨h1, h2, hmX⟩ | ⟨hge, hm0⟩
      · rcases hOnly (φ.name m) tg hm0 with ⟨hEqQ, rfl⟩ | ⟨hEqB, _⟩
        · have hQlt : q < B := by omega
          have hPhi0 : φ.name 0 = q := by rw [hPhi 0 (Nat.zero_le _)]; simp [target, q', shiftOut, hQlt]
          have hm0' : m = 0 := φ.injective (hEqQ.trans hPhi0.symm)
          subst hm0'; exact h0MemX
        · omega
      · let m' := φ.name m - B + 1
        have hm'Le : m' ≤ K := by omega
        have hm'Pos : m' ≠ 0 := by omega
        have hPhiM' : φ.name m' = φ.name m := by
          rw [hPhi m' hm'Le]; simp only [target, hm'Pos, ↓reduceIte]; omega
        have hmEq : m = m' := φ.injective hPhiM'.symm
        rwa [hmEq]
      · rcases hOnly (φ.name m - Δ) tg hm0 with ⟨hEqQ, rfl⟩ | ⟨hEqB, _⟩
        · have hQge : ¬ q < B := by omega
          have hPhi0 : φ.name 0 = φ.name m := by
            rw [hPhi 0 (Nat.zero_le _)]; simp only [target, ↓reduceIte, q', shiftOut, hQge]; omega
          have hm0' : m = 0 := φ.injective hPhi0.symm
          subst hm0'; exact h0MemX
        · omega
  · intro x y hxy
    have hU := ends_unique wfX
    have hPinQR : r'.net.HasWire (.pin 0) (.port q' 1) := by
      have hw := hWiresOut (.pin 0) (.port q 1) hPinQ (by intro h; cases h) (by intro h; cases h)
        (fun h => hQBNe (Endpoint.port.inj h).1) (fun h => hQBNe (Endpoint.port.inj h).1)
      simpa [mapEpOut, hQBNe, q'] using hw
    have hQBR : r'.net.HasWire (.port q' 0) eX := by
      have hw := hWiresOut (.port q 0) (.port B 0) hQB
        (fun h => hQBNe (Endpoint.port.inj h).1) (fun h => hQBNe (Endpoint.port.inj h).1)
        (by intro h; cases h) (by intro h; cases h)
      simpa [mapEpOut, hQBNe, q'] using hw
    have hPhi0 : φ.name 0 = q' := by rw [hPhi 0 (Nat.zero_le _)]; simp [target]
    have hPhi1 : φ.name 1 = B := by rw [hPhi 1 hKPos]; simp [target]
    by_cases hxPin : x = .pin 0
    · subst hxPin
      have hy : y = .port 0 1 := unique_mate hU hxy hPin0X
      subst hy; simpa [renameEndpoint, hPhi0] using hPinQR
    · by_cases hyPin : y = .pin 0
      · subst hyPin
        have hx : x = .port 0 1 := unique_mate hU hxy.symm hPin0X
        subst hx; simpa [renameEndpoint, hPhi0] using hPinQR.symm
      · by_cases hx01 : x = .port 0 1
        · subst hx01
          have hy : y = .pin 0 := unique_mate hU hxy hPin0X.symm
          exact False.elim (hyPin hy)
        · by_cases hy01 : y = .port 0 1
          · subst hy01
            have hx : x = .pin 0 := unique_mate hU hxy.symm hPin0X.symm
            exact False.elim (hxPin hx)
          · by_cases hx00 : x = .port 0 0
            · subst hx00
              have hy : y = .port 1 (rootEntrySlot A' X) := unique_mate hU hxy hRootWireX
              subst hy; simpa [renameEndpoint, hPhi0, hPhi1, hEXEq] using hQBR
            · by_cases hy00 : y = .port 0 0
              · subst hy00
                have hx : x = .port 1 (rootEntrySlot A' X) := unique_mate hU hxy.symm hRootWireX
                subst hx; simpa [renameEndpoint, hPhi0, hPhi1, hEXEq] using hQBR.symm
              · obtain ⟨nx, sx, rfl, hnx1, hnxK⟩ := gX_internal_end_bounds cX hGXNext
                  (FanNativeWires.end_of_wire hxy) hx00 hx01 hxPin
                obtain ⟨ny, sy, rfl, hny1, hnyK⟩ := gX_internal_end_bounds cX hGXNext
                  (FanNativeWires.end_of_wire hxy.symm) hy00 hy01 hyPin
                have hPx : φ.name nx = B + nx - 1 := by rw [hPhi nx hnxK]; simp [target, show nx ≠ 0 by omega]
                have hPy : φ.name ny = B + ny - 1 := by rw [hPhi ny hnyK]; simp [target, show ny ≠ 0 by omega]
                have hw := hWiresIn (.port nx sx) (.port ny sy) hxy hx00 hy00 hx01 hy01 hxPin hyPin
                simpa [renameEndpoint, shiftEpIn, hPx, hPy] using hw
  · intro m tg hm hFan
    have hmNe0 : m ≠ 0 := by
      intro h0; subst h0
      have hTg := (FanNativeWires.Regular.of_wellFormed wfX).tag_eq hm h0MemX
      rcases hFan with h1 | h2 <;> rw [hTg] at * <;> cases ‹Tag.nfrcNeg = _›
    have hLt : m < K + 1 := hGXNext ▸ (compileRoot A' X).lt_nextId_of_mem hm
    rw [hPhi m (by omega)]
    simp only [target, hmNe0, ↓reduceIte]
    exact hReqIn m tg hm hmNe0

private theorem emit_closed_decomp {A A' : Placement} {p : Source.Addr} {sink : Endpoint}
    {s : Compiler.Builder} {X : Term} (cX : X.Closed)
    (hPl : ∀ ds, A (p ++ ds) = A' ds) :
    let gX := compileRoot A' X
    let K := gX.nextId - 1
    let res := Compiler.emit A p sink s X
    1 ≤ K ∧ gX.nextId = K + 1 ∧ (∃ tg, (K, tg) ∈ gX.nodes) ∧
    gX.HasWire (.port 0 0) (.port 1 (rootEntrySlot A' X)) ∧
    res.1.next = s.next + K ∧ res.2 = [] ∧
    (∃ nsX wsX, res.1.nodes = nsX ++ s.nodes ∧ res.1.wires = wsX ++ s.wires ∧
      (∀ m tg, (m, tg) ∈ nsX ↔ s.next ≤ m ∧ m < s.next + K ∧ (m - s.next + 1, tg) ∈ gX.nodes) ∧
      (sink, .port s.next (rootEntrySlot A' X)) ∈ wsX ∧
      (∀ x y, gX.HasWire x y → x ≠ .port 0 0 → y ≠ .port 0 0 → x ≠ .port 0 1 → y ≠ .port 0 1 →
        x ≠ .pin 0 → y ≠ .pin 0 → (shiftEpIn s.next x, shiftEpIn s.next y) ∈ wsX ∨ (shiftEpIn s.next y, shiftEpIn s.next x) ∈ wsX)) := by
  intro gX K res
  let seed : Compiler.Builder := ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩
  have hSeedB : ∀ z ∈ seed.nodes, z.1 < seed.next := by simp [seed]
  obtain ⟨hLeX, hBX, hCovX⟩ := emit_nodes_bound A' [] (.port 0 0) seed X hSeedB
  have hGXNextEq : gX.nextId = (Compiler.emit A' [] (.port 0 0) seed X).1.next := by
    have hRoot : gX = ⟨(Compiler.emit A' [] (.port 0 0) seed X).1.nodes.reverse,
        (Compiler.emit A' [] (.port 0 0) seed X).1.wires.reverse⟩ := rfl
    apply Nat.le_antisymm
    · apply net_nextId_le
      rintro ⟨m, tg⟩ hm; exact hBX (m, tg) (List.mem_reverse.mp hm)
    · cases hN : (Compiler.emit A' [] (.port 0 0) seed X).1.next with
      | zero => omega
      | succ m =>
        by_cases hm0 : m = 0
        · subst hm0
          have h0 : (0, Tag.nfrcNeg) ∈ gX.nodes :=
            List.mem_reverse.mpr ((Compiler.CompiledForks.emit_extends ..).nodes (by simp))
          have := gX.lt_nextId_of_mem h0; omega
        · obtain ⟨tg, htg⟩ := hCovX m (by simp [seed]; omega) (by rw [hN]; omega)
          have := gX.lt_nextId_of_mem (List.mem_reverse.mpr htg); omega
  have hGe2 : 2 ≤ (Compiler.emit A' [] (.port 0 0) seed X).1.next ∧
      (.port 0 0, .port 1 (rootEntrySlot A' X)) ∈ (Compiler.emit A' [] (.port 0 0) seed X).1.wires := by
    cases X with
    | var i => exact False.elim (Nat.not_lt_zero i cX)
    | lam b =>
      let s1 := (seed.cell .lam).link (.port 0 0) (.port 1 0)
      have hB1 : ∀ z ∈ s1.nodes, z.1 < s1.next := by simp [s1, seed, Compiler.Builder.cell, Compiler.Builder.link]
      have hLe1 : 2 ≤ (Compiler.emit A' [.body] (.port 1 2) s1 b).1.next :=
        (emit_nodes_bound A' [.body] (.port 1 2) s1 b hB1).1
      have hBindLe : ∀ (st : Compiler.Builder) src us, st.next ≤ (Compiler.bindTree st src us).next := by
        intro st src us
        have := (Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) st src us).1
        simp only [List.map_id] at this; omega
      have hLamEq : (Compiler.emit A' [] (.port 0 0) seed (.lam b)).1 =
          Compiler.bindTree (Compiler.emit A' [.body] (.port 1 2) s1 b).1 (.port 1 1)
            (Compiler.binderSinks (Compiler.emit A' [.body] (.port 1 2) s1 b).2) := rfl
      have e1 := Compiler.CompiledForks.emit_extends A' [.body] (.port 1 2) s1 b
      have e2 := Compiler.CompiledForks.bind_extends (Compiler.emit A' [.body] (.port 1 2) s1 b).1 (.port 1 1)
        (Compiler.binderSinks (Compiler.emit A' [.body] (.port 1 2) s1 b).2)
      rw [hLamEq]
      refine ⟨Nat.le_trans hLe1 (hBindLe _ _ _),
        e2.wires (e1.wires (by simp [s1, rootEntrySlot, Compiler.Builder.cell, Compiler.Builder.link]))⟩
    | app f a =>
      let act := A' []
      let s1 := (seed.cell (if act then .app else .lapp)).link (.port 0 0) (.port 1 (if act then 2 else 0))
      have hB1 : ∀ z ∈ s1.nodes, z.1 < s1.next := by
        cases h : act <;> simp [s1, h, seed, Compiler.Builder.cell, Compiler.Builder.link]
      let fn := Endpoint.port 1 (if act then 0 else 2)
      obtain ⟨hLe1, hB2, _⟩ := emit_nodes_bound A' [.fn] fn s1 f hB1
      have hLe1' : 2 ≤ (Compiler.emit A' [.fn] fn s1 f).1.next := hLe1
      have hLe2 := (emit_nodes_bound A' [.arg] (.port 1 1) (Compiler.emit A' [.fn] fn s1 f).1 a hB2).1
      have hAppEq : (Compiler.emit A' [] (.port 0 0) seed (.app f a)).1 =
          (Compiler.emit A' [.arg] (.port 1 1) (Compiler.emit A' [.fn] fn s1 f).1 a).1 := rfl
      have e1 := Compiler.CompiledForks.emit_extends A' [.fn] fn s1 f
      have e2 := Compiler.CompiledForks.emit_extends A' [.arg] (.port 1 1) (Compiler.emit A' [.fn] fn s1 f).1 a
      rw [hAppEq]
      refine ⟨Nat.le_trans hLe1' hLe2,
        e2.wires (e1.wires (by simp [s1, rootEntrySlot, act, Compiler.Builder.cell, Compiler.Builder.link]))⟩
  have hKDef : K = gX.nextId - 1 := rfl
  have hKPos : 1 ≤ K := by omega
  have hGXNext : gX.nextId = K + 1 := by omega
  obtain ⟨tgK, hTgK⟩ := hCovX K (by simp [seed]; omega) (by omega)
  have hRootWire : gX.HasWire (.port 0 0) (.port 1 (rootEntrySlot A' X)) :=
    .inl (List.mem_reverse.mpr hGe2.2)
  let node : Nat → Nat := fun n => s.next + (n - 1)
  let ep : Endpoint → Endpoint := fun e =>
    if e = .port 0 0 then sink else match e with | .pin k => .pin k | .port n sl => .port (node n) sl
  have hRen : Compiler.IdentityOperandEmission.Relocation seed s node ep :=
    ⟨fun k => by simp [seed, node], fun k sl => by simp [seed, ep, node]⟩
  have hPaths : Compiler.IdentityOperandEmission.Placements A' A [] p := fun ds => (hPl ds).symm
  have hRel := (Compiler.IdentityOperandEmission.emit_relocate hRen hPaths X (.port 0 0)).1
  have hEp0 : ep (.port 0 0) = sink := by simp [ep]
  rw [hEp0] at hRel
  obtain ⟨kSz, ns0, ws0, hNextL, hNextR, hNodesL, hNodesR, hWiresL, hWiresR, hIdsL, hEndsL⟩ := hRel
  have hKSzEq : kSz = K := by
    change (Compiler.emit A' [] (.port 0 0) seed X).1.next = 1 + kSz at hNextL
    omega
  subst hKSzEq
  refine ⟨hKPos, hGXNext, ⟨tgK, List.mem_reverse.mpr hTgK⟩, hRootWire, hNextR, emit_closed_uses_nil cX,
    ns0.map (Compiler.IdentityOperandEmission.mapNode node), ws0.map (Compiler.IdentityOperandEmission.mapWire ep),
    hNodesR, hWiresR, ?_, ?_, ?_⟩
  · intro m tg
    simp only [List.mem_map, Compiler.IdentityOperandEmission.mapNode, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨m0, tg0⟩, hm0, hEqM, hEqTg⟩
      dsimp only at hEqTg
      rw [hEqTg] at hm0
      have ⟨h1, h2⟩ := hIdsL (m0, tg) hm0
      simp only [seed] at h1
      refine ⟨by simp only [node] at hEqM; omega, by simp only [node] at hEqM; omega, ?_⟩
      have hEqM0 : m - s.next + 1 = m0 := by simp only [node] at hEqM; omega
      rw [hEqM0]
      exact List.mem_reverse.mpr (hNodesL ▸ List.mem_append_left _ hm0)
    · rintro ⟨h1, h2, hmGX⟩
      have hmL : (m - s.next + 1, tg) ∈ ns0 ++ seed.nodes := hNodesL ▸ List.mem_reverse.mp hmGX
      rcases List.mem_append.mp hmL with hIn | hSeed
      · exact ⟨(m - s.next + 1, tg), hIn, by simp only [node]; omega, rfl⟩
      · simp [seed] at hSeed
  · have hInWs0 : (.port 0 0, .port 1 (rootEntrySlot A' X)) ∈ ws0 := by
      have hMem := hWiresL ▸ hGe2.2
      rcases List.mem_append.mp hMem with hIn | hSeed
      · exact hIn
      · simp [seed] at hSeed
    have hMapW : Compiler.IdentityOperandEmission.mapWire ep (.port 0 0, .port 1 (rootEntrySlot A' X)) =
        (sink, .port s.next (rootEntrySlot A' X)) := by
      simp [Compiler.IdentityOperandEmission.mapWire, ep, node]
    exact hMapW ▸ List.mem_map.mpr ⟨_, hInWs0, rfl⟩
  · intro x y hxy hx0 hy0 hx1 hy1 hxp hyp
    have hShiftEp : ∀ z, z ∈ FanNativeWires.ends gX.wires →
        z ≠ .port 0 0 → z ≠ .port 0 1 → z ≠ .pin 0 → ep z = shiftEpIn s.next z := by
      intro z hz hz0 hz1 hzp
      obtain ⟨n, sl, rfl, hn1, _⟩ := gX_internal_end_bounds cX hGXNext hz hz0 hz1 hzp
      simp only [ep, hz0, ↓reduceIte, shiftEpIn, node, Endpoint.port.injEq, and_true]
      omega
    have hEx := hShiftEp x (FanNativeWires.end_of_wire hxy) hx0 hx1 hxp
    have hEy := hShiftEp y (FanNativeWires.end_of_wire hxy.symm) hy0 hy1 hyp
    rcases hxy with hw | hw
    · have hwL := hWiresL ▸ List.mem_reverse.mp hw
      rcases List.mem_append.mp hwL with hIn | hSeed
      · left
        have hM : Compiler.IdentityOperandEmission.mapWire ep (x, y) ∈
            ws0.map (Compiler.IdentityOperandEmission.mapWire ep) := List.mem_map.mpr ⟨(x, y), hIn, rfl⟩
        simpa [Compiler.IdentityOperandEmission.mapWire, hEx, hEy] using hM
      · simp [seed] at hSeed; exact False.elim (hxp hSeed.1)
    · have hwL := hWiresL ▸ List.mem_reverse.mp hw
      rcases List.mem_append.mp hwL with hIn | hSeed
      · right
        have hM : Compiler.IdentityOperandEmission.mapWire ep (y, x) ∈
            ws0.map (Compiler.IdentityOperandEmission.mapWire ep) := List.mem_map.mpr ⟨(y, x), hIn, rfl⟩
        simpa [Compiler.IdentityOperandEmission.mapWire, hEx, hEy] using hM
      · simp [seed] at hSeed; exact False.elim (hyp hSeed.1)

private theorem opaqueEmbed_app_init {U X : Term} {A A' : Placement}
    (cU : U.Closed) (cX : X.Closed) (hPlX : ∀ ds, A (.arg :: ds) = A' ds) :
    let seed : Compiler.Builder := ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩
    let act := A []
    let s1 := (seed.cell (if act then .app else .lapp)).link (.port 0 0) (.port 1 (if act then 2 else 0))
    let fn := Endpoint.port 1 (if act then 0 else 2)
    let afterFn := (Compiler.emit A [.fn] fn s1 U).1
    let B := afterFn.next
    let K := (compileRoot A' X).nextId - 1
    OpaqueEmbed [.arg] B K (.port B (rootEntrySlot A' X)) X (.app U idTerm) (.app U X) A' A
      (refInit A (.app U idTerm)) (refInit A (.app U X)) ∧
    (compileRoot A' X).HasWire (.port 0 0) (.port 1 (rootEntrySlot A' X)) := by
  intro seed act s1 fn afterFn B K
  have hB1 : ∀ z ∈ s1.nodes, z.1 < s1.next := by
    cases h : act <;> simp [s1, h, seed, Compiler.Builder.cell, Compiler.Builder.link]
  obtain ⟨hLeAF, hBAF, _⟩ := emit_nodes_bound A [.fn] fn s1 U hB1
  have hDecomp := emit_closed_decomp (A := A) (A' := A') (p := [.arg]) (sink := .port 1 1) (s := afterFn) cX hPlX
  obtain ⟨hKPos, hGXNext, hGXMax, hRootWireX, hNextT, _, nsX, wsX, hNodesT, hWiresT, hNsX, hSinkX, hWsX⟩ := hDecomp
  have hT0Eq : (rootFragment A (.app U idTerm)).1 =
      ((afterFn.cell .lam).link (.port 1 1) (.port B 0)).link (.port B 1) (.port B 2) := rfl
  have hTEq : (rootFragment A (.app U X)).1 = (Compiler.emit A [.arg] (.port 1 1) afterFn X).1 := rfl
  have hNodes0 : (compileRoot A (.app U idTerm)).nodes =
      ((B, Tag.lam) :: afterFn.nodes).reverse := by
    change (rootFragment A (.app U idTerm)).1.nodes.reverse = _
    rw [hT0Eq]; rfl
  have hWires0 : (compileRoot A (.app U idTerm)).wires =
      ((.port B 1, .port B 2) :: (.port 1 1, .port B 0) :: afterFn.wires).reverse := by
    change (rootFragment A (.app U idTerm)).1.wires.reverse = _
    rw [hT0Eq]; rfl
  have hNodesR : (compileRoot A (.app U X)).nodes = (nsX ++ afterFn.nodes).reverse := by
    change (rootFragment A (.app U X)).1.nodes.reverse = _
    rw [hTEq, hNodesT]
  have hWiresR : (compileRoot A (.app U X)).wires = (wsX ++ afterFn.wires).reverse := by
    change (rootFragment A (.app U X)).1.wires.reverse = _
    rw [hTEq, hWiresT]
  have hMemN0 : ∀ m tg, (m, tg) ∈ (compileRoot A (.app U idTerm)).nodes ↔
      (m = B ∧ tg = .lam) ∨ (m, tg) ∈ afterFn.nodes := by
    intro m tg; rw [hNodes0, List.mem_reverse, List.mem_cons, Prod.mk.injEq]
  have hMemNR : ∀ m tg, (m, tg) ∈ (compileRoot A (.app U X)).nodes ↔
      (m, tg) ∈ nsX ∨ (m, tg) ∈ afterFn.nodes := by
    intro m tg; rw [hNodesR, List.mem_reverse, List.mem_append]
  have hHasB : (B, Tag.lam) ∈ (refInit A (.app U idTerm)).net.nodes :=
    (hMemN0 B .lam).mpr (.inl ⟨rfl, rfl⟩)
  have hLoopB : (refInit A (.app U idTerm)).net.HasWire (.port B 1) (.port B 2) :=
    .inl (by change _ ∈ (compileRoot A (.app U idTerm)).wires; rw [hWires0, List.mem_reverse]; simp)
  have cT0 : (Term.app U idTerm).Closed := ⟨cU, idTerm_closed⟩
  have cT : (Term.app U X).Closed := ⟨cU, cX⟩
  have hLeAF' : 2 ≤ B := hLeAF
  have h1LtB : 1 < B := by omega
  have hBDef : B = afterFn.next := rfl
  have hBAF' : ∀ z ∈ afterFn.nodes, z.1 < B := hBAF
  refine ⟨⟨cX, hKPos, hGXNext, hGXMax, ⟨rootEntrySlot A' X, rfl⟩,
    compileRoot_wellFormed A (.app U idTerm) cT0,
    compileRoot_wellFormed A (.app U X) cT,
    hHasB, hLoopB, ?_, ?_, ?_,
    base_of_steps (o := compareRequests) cT0 .nil,
    base_of_steps (o := compareRequests) cT .nil, ?_, ?_⟩, hRootWireX⟩
  · intro m tg
    change (m, tg) ∈ (compileRoot A (.app U X)).nodes ↔ _
    rw [hMemNR, hNsX]
    constructor
    · rintro (⟨h1, h2, hX⟩ | hAF)
      · exact .inr (.inl ⟨h1, h2, hX⟩)
      · exact .inl ⟨hBAF' _ hAF, (hMemN0 m tg).mpr (.inr hAF)⟩
    · rintro (⟨hlt, hm0⟩ | ⟨h1, h2, hX⟩ | ⟨hge, hm0⟩)
      · rcases (hMemN0 m tg).mp hm0 with ⟨rfl, _⟩ | hAF
        · omega
        · exact .inr hAF
      · exact .inl ⟨h1, h2, hX⟩
      · rcases (hMemN0 _ tg).mp hm0 with ⟨hEq, _⟩ | hAF
        · omega
        · have := hBAF' _ hAF; omega
  · intro x y hxy hx1 hx2 hy1 hy2
    have hMapAF : ∀ e, e ∈ FanNativeWires.ends afterFn.wires → mapEpOut B (K - 1) (.port B (rootEntrySlot A' X)) e = e := by
      intro e he
      cases e with
      | pin _ => rfl
      | port m s =>
        have hmLt : m < B := by
          have wf0 := compileRoot_wellFormed A (.app U idTerm) cT0
          have he0 : Endpoint.port m s ∈ FanNativeWires.ends (compileRoot A (.app U idTerm)).wires := by
            obtain ⟨⟨u, v⟩, hw, hEnd⟩ := List.mem_flatMap.mp he
            exact List.mem_flatMap.mpr ⟨(u, v), by rw [hWires0, List.mem_reverse]; simp [hw], hEnd⟩
          obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf0).declared he0
          rcases (hMemN0 m tg).mp hm with ⟨rfl, _⟩ | hAF
          · have hWAF : ∀ w ∈ afterFn.wires, epLtNext B w.1 ∧ epLtNext B w.2 := by
              have hEm := Compiler.IdentityOperandEmission.emit_relocate
                (A := A) (B := A) (p := [.fn]) (q := [.fn])
                (a := s1) (b := s1) (node := id) (ep := id)
                ⟨fun _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) U fn
              obtain ⟨_, _, wsU, _, _, _, _, hWL, _, _, hEndsU⟩ := hEm.1
              intro w hw
              rw [hWL] at hw
              rcases List.mem_append.mp hw with hU | hS1
              · have ⟨h1, h2⟩ := hEndsU w hU
                have hEp : ∀ e, Compiler.IdentityOperandEmission.InFragment fn s1.next afterFn.next e → epLtNext B e := by
                  intro e he'; rcases he' with rfl | ⟨i, sl, rfl, _, hlt⟩
                  · simp only [epLtNext, fn]; omega
                  · exact hlt
                exact ⟨hEp w.1 h1, hEp w.2 h2⟩
              · simp only [s1, seed, Compiler.Builder.cell, Compiler.Builder.link, List.mem_cons, List.not_mem_nil,
                  or_false] at hS1
                rcases hS1 with rfl | rfl
                · simp only [epLtNext]; exact ⟨by omega, by omega⟩
                · simp only [epLtNext]; exact ⟨trivial, by omega⟩
            obtain ⟨⟨u, v⟩, hw, hEnd⟩ := List.mem_flatMap.mp he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hEnd
            rcases hEnd with rfl | rfl
            · exact (hWAF _ hw).1
            · exact (hWAF _ hw).2
          · exact hBAF' _ hAF
        simp [mapEpOut, show m ≠ B by omega, shiftOut, hmLt]
    have hMap1 : mapEpOut B (K - 1) (.port B (rootEntrySlot A' X)) (.port 1 1) = .port 1 1 := by
      simp [mapEpOut, show (1 : Nat) ≠ B by omega, shiftOut, h1LtB]
    have hMapB0 : mapEpOut B (K - 1) (.port B (rootEntrySlot A' X)) (.port B 0) = .port B (rootEntrySlot A' X) := by
      simp [mapEpOut]
    rcases hxy with hw | hw
    · change (x, y) ∈ (compileRoot A (.app U idTerm)).wires at hw
      rw [hWires0, List.mem_reverse, List.mem_cons, List.mem_cons] at hw
      rcases hw with hEq | hEq | hAF
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact False.elim (hx1 rfl)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rw [hMap1, hMapB0]
        exact .inl (by change _ ∈ (compileRoot A (.app U X)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_left _ hSinkX)
      · rw [hMapAF x (FanNativeWires.end_of_wire (g := ⟨afterFn.nodes, afterFn.wires⟩) (.inl hAF)),
            hMapAF y (FanNativeWires.end_of_wire (g := ⟨afterFn.nodes, afterFn.wires⟩) (.inr hAF))]
        exact .inl (by change _ ∈ (compileRoot A (.app U X)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_right _ hAF)
    · change (y, x) ∈ (compileRoot A (.app U idTerm)).wires at hw
      rw [hWires0, List.mem_reverse, List.mem_cons, List.mem_cons] at hw
      rcases hw with hEq | hEq | hAF
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact False.elim (hy1 rfl)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rw [hMap1, hMapB0]
        exact .inr (by change _ ∈ (compileRoot A (.app U X)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_left _ hSinkX)
      · rw [hMapAF y (FanNativeWires.end_of_wire (g := ⟨afterFn.nodes, afterFn.wires⟩) (.inl hAF)),
            hMapAF x (FanNativeWires.end_of_wire (g := ⟨afterFn.nodes, afterFn.wires⟩) (.inr hAF))]
        exact .inr (by change _ ∈ (compileRoot A (.app U X)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_right _ hAF)
  · intro x y hxy hx0 hy0 hx1 hy1 hxp hyp
    rcases hWsX x y hxy hx0 hy0 hx1 hy1 hxp hyp with h1 | h2
    · exact .inl (by change _ ∈ (compileRoot A (.app U X)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_left _ h1)
    · exact .inr (by change _ ∈ (compileRoot A (.app U X)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_left _ h2)
  · intro m tg hm0 hmB
    rcases (hMemN0 m tg).mp hm0 with ⟨rfl, _⟩ | hAF
    · exact False.elim (hmB rfl)
    · have hmLt : m < B := hBAF' _ hAF
      simp only [shiftOut, hmLt, ↓reduceIte]
      rw [requestAt_of_refInit cT m, requestAt_of_refInit cT0 m]
      congr 1
      have hLookStep : ∀ (Y : Term),
          SourceForkRequests.lookup A (.app U Y) m =
            (if (m, Tag.dupNeg) ∈ afterFn.nodes then
               (Compiler.CompiledForks.lookup A m [.fn] fn s1 U).map (fun d => { d with owner := .fn :: d.owner })
             else
               (Compiler.CompiledForks.lookup A m [.arg] (.port 1 1) afterFn Y).map (fun d => { d with owner := .arg :: d.owner })).bind
              SourceForkRequests.fromOrigin := fun _ => rfl
      rw [hLookStep X, hLookStep idTerm]
      by_cases hDup : (m, Tag.dupNeg) ∈ afterFn.nodes
      · simp [hDup]
      · have hNot0 : Compiler.CompiledForks.lookup A m [.arg] (.port 1 1) afterFn idTerm = none := by
          cases h : Compiler.CompiledForks.lookup A m [.arg] (.port 1 1) afterFn idTerm with
          | none => rfl
          | some d => have hGe : B ≤ m := compiledForks_lookup_ge hBAF hDup h; omega
        have hNotR : Compiler.CompiledForks.lookup A m [.arg] (.port 1 1) afterFn X = none := by
          cases h : Compiler.CompiledForks.lookup A m [.arg] (.port 1 1) afterFn X with
          | none => rfl
          | some d => have hGe : B ≤ m := compiledForks_lookup_ge hBAF hDup h; omega
        simp [hDup, hNot0, hNotR]
  · intro m tg hmX hm0
    rw [requestAt_of_refInit cT (B + m - 1), requestAt_of_refInit cX m]
    have hNotAF : (B + m - 1, Tag.dupNeg) ∉ afterFn.nodes := fun hm => by
      have := hBAF' _ hm; omega
    have hRel := compiledForks_lookup_relocate (A := A') (B := A) (p := []) (q := [.arg])
      (srcX := .port 0 0) (srcY := .port 1 1) (x := seed) (y := afterFn) (t := X)
      (by simp [seed]) hBAF (by simp [epLtNext, seed])
      (show 1 < afterFn.next by omega)
      (fun ds => (hPlX ds).symm) (m - 1)
    have h1 : seed.next + (m - 1) = m := by simp [seed]; omega
    have h2 : afterFn.next + (m - 1) = B + m - 1 := by simp [B]; omega
    rw [h1, h2] at hRel
    have hLookT : SourceForkRequests.lookup A (.app U X) (B + m - 1) =
        (SourceForkRequests.lookup A' X m).map (mapRequest [.arg]) := by
      have hLookStep : SourceForkRequests.lookup A (.app U X) (B + m - 1) =
          (if (B + m - 1, Tag.dupNeg) ∈ afterFn.nodes then
             (Compiler.CompiledForks.lookup A (B + m - 1) [.fn] fn s1 U).map (fun d => { d with owner := .fn :: d.owner })
           else
             (Compiler.CompiledForks.lookup A (B + m - 1) [.arg] (.port 1 1) afterFn X).map (fun d => { d with owner := .arg :: d.owner })).bind
            SourceForkRequests.fromOrigin := rfl
      rw [hLookStep, if_neg hNotAF]
      have hMapBind : ∀ (o : Option Compiler.CompiledForks.Origin),
          (o.map (fun d => { d with owner := Branch.arg :: d.owner })).bind SourceForkRequests.fromOrigin =
            (o.bind SourceForkRequests.fromOrigin).map (mapRequest [.arg]) := by
        intro o; cases o with | none => rfl | some d => exact fromOrigin_under .arg d
      rw [hMapBind, hRel]
      rfl
    rw [hLookT, Option.map_map, Option.map_map]
    rfl

private theorem opaqueEmbed_kOmega_init {X : Term} {A A' : Placement}
    (cX : X.Closed) (hPlX : ∀ ds, A (.fn :: .arg :: ds) = A' ds) :
    let K := (compileRoot A' X).nextId - 1
    OpaqueEmbed [.fn, .arg] 6 K (.port 6 (rootEntrySlot A' X)) X kIdOmega
      (.app (.app kTerm X) omegaTerm) A' A
      (refInit A kIdOmega) (refInit A (.app (.app kTerm X) omegaTerm)) ∧
    (compileRoot A' X).HasWire (.port 0 0) (.port 1 (rootEntrySlot A' X)) := by
  intro K
  let seed : Compiler.Builder := ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩
  let act1 := A []
  let s1 := (seed.cell (if act1 then .app else .lapp)).link (.port 0 0) (.port 1 (if act1 then 2 else 0))
  let fn1 := Endpoint.port 1 (if act1 then 0 else 2)
  let act2 := A [.fn]
  let s2 := (s1.cell (if act2 then .app else .lapp)).link fn1 (.port 2 (if act2 then 2 else 0))
  let fn2 := Endpoint.port 2 (if act2 then 0 else 2)
  let afterK := (Compiler.emit A [.fn, .fn] fn2 s2 kTerm).1
  have hAfterKNext : afterK.next = 6 := rfl
  have hAfterKNodes : afterK.nodes =
      [(5, .eraNeg), (4, .lam), (3, .lam), (2, if act2 then .app else .lapp),
       (1, if act1 then .app else .lapp), (0, .nfrcNeg)] := rfl
  have hAfterKWiresEq : afterK.wires =
      [(.port 3 1, .port 4 2), (.port 4 1, .port 5 0), (.port 3 2, .port 4 0),
       (fn2, .port 3 0), (fn1, .port 2 (if act2 then 2 else 0)),
       (.port 0 0, .port 1 (if act1 then 2 else 0)), (.pin 0, .port 0 1)] := rfl
  have hAfterKB : ∀ z ∈ afterK.nodes, z.1 < 6 := by
    intro z hz; rw [hAfterKNodes] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  have hAfterKNoDup : ∀ id, (id, Tag.dupNeg) ∉ afterK.nodes := by
    intro id hm; rw [hAfterKNodes] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
    · cases h
    · split at h <;> cases h
    · split at h <;> cases h
    · cases h
  have hAfterKWires : ∀ w ∈ afterK.wires, epLtNext 6 w.1 ∧ epLtNext 6 w.2 := by
    intro w hw; rw [hAfterKWiresEq] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp only [epLtNext]; omega, by simp only [epLtNext]; omega⟩
    · exact ⟨by simp only [epLtNext]; omega, by simp only [epLtNext]; omega⟩
    · exact ⟨by simp only [epLtNext]; omega, by simp only [epLtNext]; omega⟩
    · exact ⟨by simp only [epLtNext, fn2]; omega, by simp only [epLtNext]; omega⟩
    · exact ⟨by simp only [epLtNext, fn1]; omega, by simp only [epLtNext]; omega⟩
    · exact ⟨by simp only [epLtNext]; omega, by simp only [epLtNext]; omega⟩
    · exact ⟨trivial, by simp only [epLtNext]; omega⟩
  have hDecomp := emit_closed_decomp (A := A) (A' := A') (p := [.fn, .arg]) (sink := .port 2 1) (s := afterK) cX hPlX
  obtain ⟨hKPos, hGXNext, hGXMax, hRootWireX, hNextAfterX, _, nsX, wsX, hNodesAfterX, hWiresAfterX, hNsX, hSinkX, hWsX⟩ := hDecomp
  rw [hAfterKNext] at hNextAfterX hNsX hSinkX hWsX
  let afterId : Compiler.Builder := ((afterK.cell .lam).link (.port 2 1) (.port 6 0)).link (.port 6 1) (.port 6 2)
  let afterX : Compiler.Builder := (Compiler.emit A [.fn, .arg] (.port 2 1) afterK X).1
  have hAfterIdNext : afterId.next = 7 := by simp [afterId, Compiler.Builder.cell, Compiler.Builder.link, hAfterKNext]
  have hAfterXNext : afterX.next = 6 + K := hNextAfterX
  let Δ := K - 1
  let nodeOm : Nat → Nat := fun n => n + Δ
  let epOm : Endpoint → Endpoint := fun e =>
    if e = .port 1 1 then .port 1 1
    else match e with | .pin k => .pin k | .port n s => .port (n + Δ) s
  have hRenOm : Compiler.IdentityOperandEmission.Relocation afterId afterX nodeOm epOm :=
    ⟨fun k => by simp [nodeOm, hAfterIdNext, hAfterXNext, Δ]; omega,
     fun k s => by
       have hNe : Endpoint.port (afterId.next + k) s ≠ .port 1 1 := by
         intro h; have := (Endpoint.port.inj h).1; omega
       simp only [epOm, hNe, ↓reduceIte, Endpoint.port.injEq, and_true]
       rw [hAfterIdNext, hAfterXNext]; omega⟩
  have hRelOm := (Compiler.IdentityOperandEmission.emit_relocate hRenOm
    (A := A) (B := A) (p := [.arg]) (q := [.arg]) (fun _ => rfl) omegaTerm (.port 1 1)).1
  have hEp11 : epOm (.port 1 1) = .port 1 1 := by simp [epOm]
  rw [hEp11] at hRelOm
  obtain ⟨kOm, nsOm, wsOm, hNextOm0, hNextOmR, hNodesOm0, hNodesOmR, hWiresOm0, hWiresOmR, hIdsOm, hEndsOm⟩ := hRelOm
  have hT0Root : (rootFragment A kIdOmega).1 = (Compiler.emit A [.arg] (.port 1 1) afterId omegaTerm).1 := rfl
  have hTRoot : (rootFragment A (.app (.app kTerm X) omegaTerm)).1 =
      (Compiler.emit A [.arg] (.port 1 1) afterX omegaTerm).1 := rfl
  have hNodes0 : (compileRoot A kIdOmega).nodes = (nsOm ++ (6, Tag.lam) :: afterK.nodes).reverse := by
    change (rootFragment A kIdOmega).1.nodes.reverse = _
    rw [hT0Root, hNodesOm0]; rfl
  have hWires0 : (compileRoot A kIdOmega).wires =
      (wsOm ++ (.port 6 1, .port 6 2) :: (.port 2 1, .port 6 0) :: afterK.wires).reverse := by
    change (rootFragment A kIdOmega).1.wires.reverse = _
    rw [hT0Root, hWiresOm0]; rfl
  have hNodesR : (compileRoot A (.app (.app kTerm X) omegaTerm)).nodes =
      (nsOm.map (Compiler.IdentityOperandEmission.mapNode nodeOm) ++ nsX ++ afterK.nodes).reverse := by
    change (rootFragment A (.app (.app kTerm X) omegaTerm)).1.nodes.reverse = _
    rw [hTRoot, hNodesOmR, show afterX.nodes = nsX ++ afterK.nodes from hNodesAfterX, List.append_assoc]
  have hWiresR : (compileRoot A (.app (.app kTerm X) omegaTerm)).wires =
      (wsOm.map (Compiler.IdentityOperandEmission.mapWire epOm) ++ wsX ++ afterK.wires).reverse := by
    change (rootFragment A (.app (.app kTerm X) omegaTerm)).1.wires.reverse = _
    rw [hTRoot, hWiresOmR, show afterX.wires = wsX ++ afterK.wires from hWiresAfterX, List.append_assoc]
  have hHas6 : (6, Tag.lam) ∈ (refInit A kIdOmega).net.nodes := by
    change (6, Tag.lam) ∈ (compileRoot A kIdOmega).nodes
    rw [hNodes0, List.mem_reverse]; simp
  have hLoop6 : (refInit A kIdOmega).net.HasWire (.port 6 1) (.port 6 2) :=
    .inl (by change _ ∈ (compileRoot A kIdOmega).wires; rw [hWires0, List.mem_reverse]; simp)
  have hMemN0 : ∀ m tg, (m, tg) ∈ (compileRoot A kIdOmega).nodes ↔
      (m, tg) ∈ nsOm ∨ (m = 6 ∧ tg = .lam) ∨ (m, tg) ∈ afterK.nodes := by
    intro m tg; rw [hNodes0, List.mem_reverse, List.mem_append, List.mem_cons, Prod.mk.injEq]
  have hMemNR : ∀ m tg, (m, tg) ∈ (compileRoot A (.app (.app kTerm X) omegaTerm)).nodes ↔
      (m, tg) ∈ nsOm.map (Compiler.IdentityOperandEmission.mapNode nodeOm) ∨
      (m, tg) ∈ nsX ∨ (m, tg) ∈ afterK.nodes := by
    intro m tg; rw [hNodesR, List.mem_reverse, List.mem_append, List.mem_append, or_assoc]
  have hAfIdB : ∀ z ∈ afterId.nodes, z.1 < afterId.next := by
    intro z hz; rw [hAfterIdNext]
    simp only [afterId, Compiler.Builder.cell, Compiler.Builder.link, hAfterKNext, List.mem_cons] at hz
    rcases hz with rfl | hOld
    · decide
    · have := hAfterKB z hOld; omega
  have hAfXB : ∀ z ∈ afterX.nodes, z.1 < afterX.next := by
    intro z hz; rw [hAfterXNext]
    rw [show afterX.nodes = nsX ++ afterK.nodes from hNodesAfterX, List.mem_append] at hz
    rcases hz with hIn | hOld
    · exact ((hNsX z.1 z.2).mp hIn).2.1
    · have := hAfterKB z hOld; omega
  have cTX : (Term.app (.app kTerm X) omegaTerm).Closed := ⟨⟨kTerm_closed, cX⟩, omegaTerm_closed⟩
  refine ⟨⟨cX, hKPos, hGXNext, hGXMax, ⟨rootEntrySlot A' X, rfl⟩,
    compileRoot_wellFormed A kIdOmega kIdOmega_closed,
    compileRoot_wellFormed A (.app (.app kTerm X) omegaTerm) cTX,
    hHas6, hLoop6, ?_, ?_, ?_,
    base_of_steps (o := compareRequests) kIdOmega_closed .nil,
    base_of_steps (o := compareRequests) cTX .nil, ?_, ?_⟩, hRootWireX⟩
  · intro m tg
    change (m, tg) ∈ (compileRoot A (.app (.app kTerm X) omegaTerm)).nodes ↔ _
    rw [hMemNR, hNsX]
    constructor
    · rintro (hOm | ⟨h1, h2, hX⟩ | hK)
      · obtain ⟨⟨m0, tg0⟩, hm0, hEq⟩ := List.mem_map.mp hOm
        obtain ⟨hEqM, hEqTg⟩ := Prod.mk.inj hEq
        dsimp only at hEqTg; rw [hEqTg] at hm0
        have hGe := (hIdsOm (m0, tg) hm0).1
        rw [hAfterIdNext] at hGe
        exact .inr (.inr ⟨by simp only [nodeOm, Δ] at hEqM; omega,
          (hMemN0 _ tg).mpr (.inl (by simpa [← hEqM, nodeOm, Δ, show m0 + Δ - Δ = m0 by omega] using hm0))⟩)
      · exact .inr (.inl ⟨h1, h2, hX⟩)
      · exact .inl ⟨hAfterKB _ hK, (hMemN0 m tg).mpr (.inr (.inr hK))⟩
    · rintro (⟨hlt, hm0⟩ | ⟨h1, h2, hX⟩ | ⟨hge, hm0⟩)
      · rcases (hMemN0 m tg).mp hm0 with hOm | ⟨rfl, _⟩ | hK
        · have := (hIdsOm (m, tg) hOm).1; rw [hAfterIdNext] at this; omega
        · omega
        · exact .inr (.inr hK)
      · exact .inr (.inl ⟨h1, h2, hX⟩)
      · rcases (hMemN0 _ tg).mp hm0 with hOm | ⟨hEq, _⟩ | hK
        · exact .inl (List.mem_map.mpr ⟨(m - Δ, tg), hOm, by simp [Compiler.IdentityOperandEmission.mapNode, nodeOm, Δ]; omega⟩)
        · omega
        · have := hAfterKB _ hK; omega
  · intro x y hxy hx1 hx2 hy1 hy2
    have hMapAK : ∀ e, epLtNext 6 e → mapEpOut 6 Δ (.port 6 (rootEntrySlot A' X)) e = e := by
      intro e he; cases e with
      | pin _ => rfl
      | port m s => simp [epLtNext] at he; simp [mapEpOut, show m ≠ 6 by omega, shiftOut, he]
    have hMapOm : ∀ e, Compiler.IdentityOperandEmission.InFragment (.port 1 1) afterId.next (Compiler.emit A [.arg] (.port 1 1) afterId omegaTerm).1.next e →
        mapEpOut 6 Δ (.port 6 (rootEntrySlot A' X)) e = epOm e := by
      intro e he
      rcases he with rfl | ⟨n, s, rfl, h1, _⟩
      · simp [mapEpOut, shiftOut, epOm]
      · rw [hAfterIdNext] at h1
        have hNe1 : Endpoint.port n s ≠ .port 1 1 := fun h => by have := (Endpoint.port.inj h).1; omega
        simp [mapEpOut, show n ≠ 6 by omega, shiftOut, show ¬ (n < 6) by omega, epOm, hNe1]
    have hMap2 : mapEpOut 6 Δ (.port 6 (rootEntrySlot A' X)) (.port 2 1) = .port 2 1 := by simp [mapEpOut, shiftOut]
    have hMap60 : mapEpOut 6 Δ (.port 6 (rootEntrySlot A' X)) (.port 6 0) = .port 6 (rootEntrySlot A' X) := by simp [mapEpOut]
    rcases hxy with hw | hw
    · change (x, y) ∈ (compileRoot A kIdOmega).wires at hw
      rw [hWires0, List.mem_reverse, List.mem_append, List.mem_cons, List.mem_cons] at hw
      rcases hw with hOm | hEq | hEq | hAK
      · have ⟨h1, h2⟩ := hEndsOm (x, y) hOm
        rw [hMapOm x h1, hMapOm y h2]
        exact .inl (by change _ ∈ (compileRoot A (.app (.app kTerm X) omegaTerm)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨(x, y), hOm, rfl⟩)))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact False.elim (hx1 rfl)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rw [hMap2, hMap60]
        exact .inl (by change _ ∈ (compileRoot A (.app (.app kTerm X) omegaTerm)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_left _ (List.mem_append_right _ hSinkX))
      · have ⟨h1, h2⟩ := hAfterKWires (x, y) hAK
        rw [hMapAK x h1, hMapAK y h2]
        exact .inl (by change _ ∈ (compileRoot A (.app (.app kTerm X) omegaTerm)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_right _ hAK)
    · change (y, x) ∈ (compileRoot A kIdOmega).wires at hw
      rw [hWires0, List.mem_reverse, List.mem_append, List.mem_cons, List.mem_cons] at hw
      rcases hw with hOm | hEq | hEq | hAK
      · have ⟨h1, h2⟩ := hEndsOm (y, x) hOm
        rw [hMapOm y h1, hMapOm x h2]
        exact .inr (by change _ ∈ (compileRoot A (.app (.app kTerm X) omegaTerm)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨(y, x), hOm, rfl⟩)))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact False.elim (hy1 rfl)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rw [hMap2, hMap60]
        exact .inr (by change _ ∈ (compileRoot A (.app (.app kTerm X) omegaTerm)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_left _ (List.mem_append_right _ hSinkX))
      · have ⟨h1, h2⟩ := hAfterKWires (y, x) hAK
        rw [hMapAK y h1, hMapAK x h2]
        exact .inr (by change _ ∈ (compileRoot A (.app (.app kTerm X) omegaTerm)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_right _ hAK)
  · intro x y hxy hx0 hy0 hx1 hy1 hxp hyp
    rcases hWsX x y hxy hx0 hy0 hx1 hy1 hxp hyp with h1 | h2
    · exact .inl (by change _ ∈ (compileRoot A (.app (.app kTerm X) omegaTerm)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_left _ (List.mem_append_right _ h1))
    · exact .inr (by change _ ∈ (compileRoot A (.app (.app kTerm X) omegaTerm)).wires; rw [hWiresR, List.mem_reverse]; exact List.mem_append_left _ (List.mem_append_right _ h2))
  · intro m tg hm0 hm6
    rw [requestAt_of_refInit cTX (shiftOut 6 Δ m),
        requestAt_of_refInit kIdOmega_closed m]
    congr 1
    rcases (hMemN0 m tg).mp hm0 with hOm | ⟨rfl, _⟩ | hK
    · have hGe := (hIdsOm (m, tg) hOm).1
      rw [hAfterIdNext] at hGe
      have hNotLt : ¬ m < 6 := by omega
      simp only [shiftOut, hNotLt, ↓reduceIte]
      have hNotAfId : (m, Tag.dupNeg) ∉ afterId.nodes := fun hm => by have := hAfIdB _ hm; omega
      have hNotAfX : (m + Δ, Tag.dupNeg) ∉ afterX.nodes := fun hm => by have := hAfXB _ hm; omega
      have hRel := compiledForks_lookup_relocate (A := A) (B := A) (p := [.arg]) (q := [.arg])
        (srcX := .port 1 1) (srcY := .port 1 1) (x := afterId) (y := afterX) (t := omegaTerm)
        hAfIdB hAfXB (by simp [epLtNext, hAfterIdNext]) (by simp [epLtNext, hAfterXNext]; omega)
        (fun _ => rfl) (m - 7)
      have h1 : afterId.next + (m - 7) = m := by omega
      have h2 : afterX.next + (m - 7) = m + Δ := by omega
      rw [h1, h2] at hRel
      have hAfIdEq : (Compiler.emit A [.fn] fn1 s1 (.app kTerm idTerm)).1 = afterId := rfl
      have hAfXEq : (Compiler.emit A [.fn] fn1 s1 (.app kTerm X)).1 = afterX := rfl
      have hLookTop : ∀ (Y : Term) (id : Nat),
          SourceForkRequests.lookup A (.app (.app kTerm Y) omegaTerm) id =
            (if (id, Tag.dupNeg) ∈ (Compiler.emit A [.fn] fn1 s1 (.app kTerm Y)).1.nodes then
               (Compiler.CompiledForks.lookup A id [.fn] fn1 s1 (.app kTerm Y)).map (fun d => { d with owner := .fn :: d.owner })
             else
               (Compiler.CompiledForks.lookup A id [.arg] (.port 1 1) (Compiler.emit A [.fn] fn1 s1 (.app kTerm Y)).1 omegaTerm).map
                 (fun d => { d with owner := .arg :: d.owner })).bind SourceForkRequests.fromOrigin := fun _ _ => rfl
      rw [hLookTop X (m + Δ), show kIdOmega = .app (.app kTerm idTerm) omegaTerm from rfl,
          hLookTop idTerm m, hAfXEq, hAfIdEq, if_neg hNotAfX, if_neg hNotAfId]
      have hMapBind : ∀ (o : Option Compiler.CompiledForks.Origin),
          (o.map (fun d => { d with owner := Branch.arg :: d.owner })).bind SourceForkRequests.fromOrigin =
            (o.bind SourceForkRequests.fromOrigin).map (mapRequest [.arg]) := by
        intro o; cases o with | none => rfl | some d => exact fromOrigin_under .arg d
      rw [hMapBind, hMapBind, hRel]
    · exact False.elim (hm6 rfl)
    · have hmLt : m < 6 := hAfterKB _ hK
      simp only [shiftOut, hmLt, ↓reduceIte]
      have hNot0 : (m, Tag.dupNeg) ∉ (compileRoot A kIdOmega).nodes := fun hm => by
        rcases (hMemN0 m .dupNeg).mp hm with hOm | ⟨_, hEq⟩ | hInK
        · have := (hIdsOm (m, .dupNeg) hOm).1; rw [hAfterIdNext] at this; omega
        · cases hEq
        · exact hAfterKNoDup m hInK
      have hNotR : (m, Tag.dupNeg) ∉ (compileRoot A (.app (.app kTerm X) omegaTerm)).nodes := fun hm => by
        rcases (hMemNR m .dupNeg).mp hm with hOm | hInX | hInK
        · obtain ⟨⟨m0, _⟩, hm0, hEq⟩ := List.mem_map.mp hOm
          have := (hIdsOm _ hm0).1; rw [hAfterIdNext] at this
          have hM := (Prod.mk.inj hEq).1; simp only [nodeOm] at hM; omega
        · have := ((hNsX m .dupNeg).mp hInX).1; omega
        · exact hAfterKNoDup m hInK
      have hNone0 : SourceForkRequests.lookup A kIdOmega m = none := by
        cases h : SourceForkRequests.lookup A kIdOmega m with
        | none => rfl
        | some q => exact False.elim (hNot0 ((SourceForkRequests.domain A kIdOmega m).mp (by simp [h])))
      have hNoneR : SourceForkRequests.lookup A (.app (.app kTerm X) omegaTerm) m = none := by
        cases h : SourceForkRequests.lookup A (.app (.app kTerm X) omegaTerm) m with
        | none => rfl
        | some q => exact False.elim (hNotR ((SourceForkRequests.domain A (.app (.app kTerm X) omegaTerm) m).mp (by simp [h])))
      rw [hNone0, hNoneR]
  · intro m tg hmX hm0
    rw [requestAt_of_refInit cTX (6 + m - 1), requestAt_of_refInit cX m]
    have hLtM : m < K + 1 := hGXNext ▸ (compileRoot A' X).lt_nextId_of_mem hmX
    have hNotAK : (6 + m - 1, Tag.dupNeg) ∉ afterK.nodes := fun hm => by have := hAfterKB _ hm; omega
    have hRel := compiledForks_lookup_relocate (A := A') (B := A) (p := []) (q := [.fn, .arg])
      (srcX := .port 0 0) (srcY := .port 2 1) (x := seed) (y := afterK) (t := X)
      (by simp [seed]) (by intro z hz; rw [hAfterKNext]; exact hAfterKB z hz)
      (by simp [epLtNext, seed]) (by simp [epLtNext, hAfterKNext])
      (fun ds => (hPlX ds).symm) (m - 1)
    have h1 : seed.next + (m - 1) = m := by simp [seed]; omega
    have h2 : afterK.next + (m - 1) = 6 + m - 1 := by rw [hAfterKNext]; omega
    rw [h1, h2] at hRel
    have hLookT : SourceForkRequests.lookup A (.app (.app kTerm X) omegaTerm) (6 + m - 1) =
        (SourceForkRequests.lookup A' X m).map (mapRequest [.fn, .arg]) := by
      by_cases hDupX : (m, Tag.dupNeg) ∈ (compileRoot A' X).nodes
      · have hInAfX : (6 + m - 1, Tag.dupNeg) ∈ afterX.nodes := by
          rw [show afterX.nodes = nsX ++ afterK.nodes from hNodesAfterX]
          have hmEq : 6 + m - 1 - 6 + 1 = m := by omega
          exact List.mem_append_left _ ((hNsX (6 + m - 1) .dupNeg).mpr ⟨by omega, by omega, hmEq.symm ▸ hDupX⟩)
        have hAfXEq : (Compiler.emit A [.fn] fn1 s1 (.app kTerm X)).1 = afterX := rfl
        have hLookTop : SourceForkRequests.lookup A (.app (.app kTerm X) omegaTerm) (6 + m - 1) =
            (if (6 + m - 1, Tag.dupNeg) ∈ (Compiler.emit A [.fn] fn1 s1 (.app kTerm X)).1.nodes then
               (Compiler.CompiledForks.lookup A (6 + m - 1) [.fn] fn1 s1 (.app kTerm X)).map (fun d => { d with owner := .fn :: d.owner })
             else
               (Compiler.CompiledForks.lookup A (6 + m - 1) [.arg] (.port 1 1) (Compiler.emit A [.fn] fn1 s1 (.app kTerm X)).1 omegaTerm).map
                 (fun d => { d with owner := .arg :: d.owner })).bind SourceForkRequests.fromOrigin := rfl
        have hLookMid : Compiler.CompiledForks.lookup A (6 + m - 1) [.fn] fn1 s1 (.app kTerm X) =
            if (6 + m - 1, Tag.dupNeg) ∈ afterK.nodes then
              (Compiler.CompiledForks.lookup A (6 + m - 1) [.fn, .fn] fn2 s2 kTerm).map (fun d => { d with owner := .fn :: d.owner })
            else
              (Compiler.CompiledForks.lookup A (6 + m - 1) [.fn, .arg] (.port 2 1) afterK X).map (fun d => { d with owner := .arg :: d.owner }) := rfl
        have hMapBind : ∀ (br : Branch) (o : Option Compiler.CompiledForks.Origin),
            (o.map (fun d => { d with owner := br :: d.owner })).bind SourceForkRequests.fromOrigin =
              (o.bind SourceForkRequests.fromOrigin).map (mapRequest [br]) := by
          intro br o; cases o with | none => rfl | some d => exact fromOrigin_under br d
        rw [hLookTop, hAfXEq, if_pos hInAfX, hMapBind .fn, hLookMid, if_neg hNotAK, hMapBind .arg, hRel, Option.map_map]
        have hComp : mapRequest [.fn] ∘ mapRequest [.arg] = mapRequest [.fn, .arg] := by
          funext q; cases q; simp [mapRequest, List.map_map, Function.comp_def]
        rw [hComp]; rfl
      · have hNotT : (6 + m - 1, Tag.dupNeg) ∉ (compileRoot A (.app (.app kTerm X) omegaTerm)).nodes := fun hm => by
          rcases (hMemNR (6 + m - 1) .dupNeg).mp hm with hOm | hInX | hInK
          · obtain ⟨⟨m0, _⟩, hm0, hEq⟩ := List.mem_map.mp hOm
            have := (hIdsOm _ hm0).1; rw [hAfterIdNext] at this
            have hM := (Prod.mk.inj hEq).1; simp only [nodeOm, Δ] at hM; omega
          · have hIn := ((hNsX (6 + m - 1) .dupNeg).mp hInX).2.2
            have hmEq : 6 + m - 1 - 6 + 1 = m := by omega
            exact hDupX (hmEq ▸ hIn)
          · exact hNotAK hInK
        have hNoneX : SourceForkRequests.lookup A' X m = none := by
          cases h : SourceForkRequests.lookup A' X m with
          | none => rfl
          | some q => exact False.elim (hDupX ((SourceForkRequests.domain A' X m).mp (by simp [h])))
        have hNoneT : SourceForkRequests.lookup A (.app (.app kTerm X) omegaTerm) (6 + m - 1) = none := by
          cases h : SourceForkRequests.lookup A (.app (.app kTerm X) omegaTerm) (6 + m - 1) with
          | none => rfl
          | some q => exact False.elim (hNotT ((SourceForkRequests.domain A (.app (.app kTerm X) omegaTerm) (6 + m - 1)).mp (by rw [h]; rfl)))
        rw [hNoneX, hNoneT]; rfl
    rw [hLookT, Option.map_map, Option.map_map]; rfl

/-! #### Fast `B`-Avoiding Prefix-Script Checker (`replayPrefixScript`) & Parametric Chains -/


private theorem eqEndpointFast_iff {e₁ e₂ : Endpoint} : eqEndpointFast e₁ e₂ = true ↔ e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> simp [eqEndpointFast]


private theorem hasWire_of_hasWireFast {g : Net Tag} {e₁ e₂ : Endpoint}
    (h : hasWireFast g.wires e₁ e₂ = true) : g.HasWire e₁ e₂ := by
  obtain ⟨⟨u, v⟩, hm, hc⟩ := List.any_eq_true.mp h
  rcases Bool.or_eq_true_iff.mp hc with h1 | h2
  · obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1
    exact .inl (eqEndpointFast_iff.mp h1a ▸ eqEndpointFast_iff.mp h1b ▸ hm)
  · obtain ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp h2
    exact .inr (eqEndpointFast_iff.mp h2a ▸ eqEndpointFast_iff.mp h2b ▸ hm)


private theorem isNfrcNegTag_iff {tg : Tag} : isNfrcNegTag tg = true ↔ tg = .nfrcNeg := by cases tg <;> decide
private theorem isLamTag_iff {tg : Tag} : isLamTag tg = true ↔ tg = .lam := by cases tg <;> decide


private theorem replayPrefixScript_sound {t : Term} {A : Placement} (ct : t.Closed)
    {B q : Nat} {script : List (Nat × Nat)} {stZ : ActionStats}
    (hRun : replayPrefixScript A t B q script = some stZ) :
    ∃ fs r,
      Trace (RefFire compareRequests) fs (refInit A t) r ∧
      (∀ f ∈ fs, f.positiveId ≠ B ∧ f.negativeId ≠ B) ∧
      actionStats (fs.map Frame.action) = stZ ∧
      (q, Tag.nfrcNeg) ∈ r.net.nodes ∧
      (∀ m tg, (m, tg) ∈ r.net.nodes → (m = q ∧ tg = Tag.nfrcNeg) ∨ (m = B ∧ tg = Tag.lam)) ∧
      r.net.HasWire (.pin 0) (.port q 1) ∧
      r.net.HasWire (.port q 0) (.port B 0) := by
  have go : ∀ (sc : List (Nat × Nat)) (g : Net Tag) (r : RefState)
      (env : List (Nat × ResidualRequests.Descriptor)) (acc : List Action),
      g.WellFormed nativeSignature [.neg] →
      r.net.WellFormed nativeSignature [.neg] →
      g.nodes.Perm r.net.nodes →
      (∀ u v, g.HasWire u v ↔ r.net.HasWire u v) →
      (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup A t →
      (∀ p ∈ env, ∃ tg, (p.1, tg) ∈ r.net.nodes ∧ isFanTag tg = true) →
      (∀ id tg, (id, tg) ∈ r.net.nodes → isFanTag tg = true →
        env.lookup id = FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past id) →
      replayPrefixScriptAux B q g env (actionStats acc) sc = some stZ →
      ∃ fs z, Trace (RefFire compareRequests) fs r z ∧
        (∀ f ∈ fs, f.positiveId ≠ B ∧ f.negativeId ≠ B) ∧
        actionStats (fs.map Frame.action ++ acc) = stZ ∧
        (q, Tag.nfrcNeg) ∈ z.net.nodes ∧
        (∀ m tg, (m, tg) ∈ z.net.nodes → (m = q ∧ tg = Tag.nfrcNeg) ∨ (m = B ∧ tg = Tag.lam)) ∧
        z.net.HasWire (.pin 0) (.port q 1) ∧
        z.net.HasWire (.port q 0) (.port B 0) := by
    intro sc
    induction sc with
    | nil =>
      intro g r env acc _ _ hN hW _ _ _ hr
      simp only [replayPrefixScriptAux] at hr
      split at hr
      next hCond =>
        obtain rfl := Option.some.inj hr
        simp only [Bool.and_eq_true] at hCond
        obtain ⟨⟨⟨hAll, hAnyQ⟩, hWPin⟩, hWQB⟩ := hCond
        obtain ⟨⟨nq, tgq⟩, hMq, hCondQ⟩ := List.any_eq_true.mp hAnyQ
        obtain ⟨hEqQ, hEqTg⟩ := Bool.and_eq_true_iff.mp hCondQ
        have hQMem : (q, Tag.nfrcNeg) ∈ r.net.nodes :=
          hN.mem_iff.mp (beq_iff_eq.mp hEqQ ▸ isNfrcNegTag_iff.mp hEqTg ▸ hMq)
        refine ⟨[], r, .nil, (fun _ h => by cases h), rfl, hQMem, ?_,
          (hW _ _).mp (hasWire_of_hasWireFast hWPin), (hW _ _).mp (hasWire_of_hasWireFast hWQB)⟩
        intro m tg hm
        rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hAll (m, tg) (hN.mem_iff.mpr hm)) with h1 | h2
        · obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1
          exact .inl ⟨beq_iff_eq.mp h1a, isNfrcNegTag_iff.mp h1b⟩
        · obtain ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp h2
          exact .inr ⟨beq_iff_eq.mp h2a, isLamTag_iff.mp h2b⟩
      next => cases hr
    | cons ij rest ih =>
      rcases ij with ⟨i, j⟩
      intro g r env acc wfg wfr hN hW hBase hDom hInv hr
      simp only [replayPrefixScriptAux] at hr
      split at hr
      · cases hr
      · next hNotB =>
        have hNeB : i ≠ B ∧ j ≠ B := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hNotB; exact hNotB
        cases hi : fLookup i g.nodes with
        | none => rw [hi] at hr; cases hr
        | some a =>
          cases hj : fLookup j g.nodes with
          | none => rw [hi, hj] at hr; cases hr
          | some b =>
            rw [hi, hj] at hr; dsimp only at hr
            split at hr
            next hCond =>
              have hC1 := (Bool.and_eq_true_iff.mp hCond).1
              have hWireB := (Bool.and_eq_true_iff.mp hCond).2
              have hPosA := isPosTag_iff.mp (Bool.and_eq_true_iff.mp hC1).1
              have hNegB := isNegTag_iff.mp (Bool.and_eq_true_iff.mp hC1).2
              have hNeIJ : i ≠ j := by
                intro hEq; subst hEq; rw [hi] at hj; cases Option.some.inj hj; rw [hPosA] at hNegB; cases hNegB
              have live : ActiveAt nativeSignature r.net i j a b :=
                ⟨hNeIJ, hN.mem_iff.mp (fLookup_mem hi), hN.mem_iff.mp (fLookup_mem hj),
                 hPosA, hNegB, (hW _ _).mp (hasWire_of_hasPrincipalWire hWireB)⟩
              let bit : Bool :=
                if isDupPosTag a && isDupNegTag b then
                  match fLookup i env, fLookup j env with
                  | some p, some n => beqKeyFast (p.owner, p.base.cut) (n.owner, n.base.cut)
                  | _, _ => false
                else false
              cases hR : nativeRhs bit a b with
              | none => rw [hR] at hr; cases hr
              | some rhs =>
                rw [hR] at hr; dsimp only at hr
                have hBitEq : bit = (if a == Tag.dupPos && b == Tag.dupNeg then compareRequests r i j else false) := by
                  by_cases hfan : (isDupPosTag a && isDupNegTag b) = true
                  · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hfan
                    have ha' : a = Tag.dupPos := isDupPosTag_iff.mp ha
                    have hb' : b = Tag.dupNeg := isDupNegTag_iff.mp hb
                    simp only [bit, ↓reduceIte, ha', hb', beq_self_eq_true, Bool.and_self, fLookup_eq]
                    rw [hInv i .dupPos (ha' ▸ live.2.1) rfl, hInv j .dupNeg (hb' ▸ live.2.2.1) rfl]
                    have hKey : (match FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i,
                        FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j with
                        | some p, some n => beqKeyFast (p.owner, p.base.cut) (n.owner, n.base.cut)
                        | _, _ => false) =
                        fastCompare (SourceForkRequests.lookup A t) r i j := by
                      unfold fastCompare
                      cases FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i with
                      | none => rfl
                      | some p =>
                        cases FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j with
                        | none => rfl
                        | some n => exact beqKeyFast_eq_beq _ _
                    rw [hKey]; exact fastCompare_eq_compareRequests hBase i j
                  · have hfanF : (a == Tag.dupPos && b == Tag.dupNeg) = false := by
                      cases h1 : a <;> cases h2 : b <;> simp [isDupPosTag, isDupNegTag, h1, h2] at hfan ⊢
                    simp [bit, hfan, hfanF]
                have edgeCmp : RefFire compareRequests r ⟨r.net, i, j, actionOf a b bit⟩
                    ⟨contract nativeSignature r.net i j a b rhs,
                     ⟨r.net, i, j, actionOf a b bit⟩ :: r.past⟩ := by
                  by_cases hfan : a = Tag.dupPos ∧ b = Tag.dupNeg
                  · have hc : (a == Tag.dupPos && b == Tag.dupNeg) = true := by simp [hfan.1, hfan.2]
                    have hb : bit = compareRequests r i j := by rw [hBitEq, hc]; rfl
                    rw [hb] at hR ⊢; exact RefFire.fire live hR
                  · have hc : (a == Tag.dupPos && b == Tag.dupNeg) = false := by
                      cases h1 : a <;> cases h2 : b <;> first | exact False.elim (hfan ⟨h1, h2⟩) | rfl
                    have hb : bit = false := by rw [hBitEq, hc]; rfl
                    rw [hb] at hR ⊢
                    have hRhs : nativeRhs (compareRequests r i j) a b = some rhs := by
                      cases ho : compareRequests r i j
                      · exact hR
                      · exact (oracle_irrelevant_off_fans a b hfan).symm.trans hR
                    have hAct : actionOf a b false = actionOf a b (compareRequests r i j) := by simp [actionOf, hc]
                    rw [hAct]; exact RefFire.fire live hRhs
                have hNextEq : fNextId g.nodes 0 = r.net.nextId := (fNextId_eq g).trans (nextId_perm hN)
                have ⟨wfg', hN', hW'⟩ :=
                  fContractPart_step_equiv wfg wfr hN hW live (nativeRhs_valid a b bit rhs hR)
                have ⟨hDom', hInv'⟩ := stepDescMapFan_valid (A := A) (t := t) wfr live hR hDom hInv
                rw [bumpStats_eq acc (actionOf a b bit)] at hr
                have hr' : replayPrefixScriptAux B q (fContractPart g (fNextId g.nodes 0) i j a b rhs)
                    (stepDescMapFan env r.net.nextId i j a b bit rhs)
                    (actionStats (actionOf a b bit :: acc)) rest = some stZ := by
                  simpa only [hNextEq] using hr
                obtain ⟨fs, z, tr, hAv', hSt, hQm, hOnly, hWP, hWQ⟩ :=
                  ih _ _ _ (actionOf a b bit :: acc) wfg' (edgeCmp.wellFormed wfr) hN' hW'
                    (base_preserved_step edgeCmp hBase) hDom' hInv' hr'
                refine ⟨_ :: fs, z, .cons edgeCmp tr, ?_, ?_, hQm, hOnly, hWP, hWQ⟩
                · intro f hf
                  rcases List.mem_cons.mp hf with rfl | hTl
                  · exact hNeB
                  · exact hAv' f hTl
                · rw [List.map_cons, List.cons_append]
                  exact (actionStats_perm List.perm_middle.symm).trans hSt
            next => cases hr
  have hDom0 : ∀ p ∈ initDescMap A t, ∃ tg, (p.1, tg) ∈ (refInit A t).net.nodes ∧ isFanTag tg = true := by
    intro p hp
    obtain ⟨⟨id, tg⟩, hFilt, hMap⟩ := List.mem_filterMap.mp hp
    obtain ⟨hMem, hTg⟩ := List.mem_filter.mp hFilt
    obtain ⟨q', _, hEqP⟩ := Option.map_eq_some_iff.mp hMap
    have hTg' : tg = Tag.dupNeg := isDupNegTag_iff.mp hTg
    rw [← hEqP]; exact ⟨tg, hMem, by rw [hTg']; rfl⟩
  obtain ⟨fs, r, tr, hAv, hSt, hQm, hOnly, hWP, hWQ⟩ := go script (compileRoot A t) (refInit A t) (initDescMap A t) []
    (compileRoot_wellFormed A t ct) (compileRoot_wellFormed A t ct)
    (List.Perm.refl _) (fun _ _ => Iff.rfl)
    (base_of_steps (o := compareRequests) ct .nil)
    hDom0 (fun id _ _ _ => initDescMap_lookup ct id) hRun
  rw [List.append_nil] at hSt
  exact ⟨fs, r, tr, hAv, hSt, hQm, hOnly, hWP, hWQ⟩


private theorem readsRoot_of_graphOf_eq {g₁ g₂ : Net Tag} {v : Term} (h : graphOf g₁ = graphOf g₂) :
    ReadsRoot g₁ v ↔ ReadsRoot g₂ v := by
  have h1 : ReadsRoot g₁ v ↔ Readback.graphRoot? (graphOf g₁) = some v := Readback.graphRoot_spec (graphOf g₁) v
  have h2 : ReadsRoot g₂ v ↔ Readback.graphRoot? (graphOf g₂) = some v := Readback.graphRoot_spec (graphOf g₂) v
  rw [h1, h2, h]

private theorem requestAt_preserved_of_step {A : Placement} {t : Term} {fs : List Frame}
    {r u : RefState} {fr : Frame} (ct : t.Closed)
    (tr : Trace (RefFire compareRequests) fs (refInit A t) r)
    (step : RefFire compareRequests r fr u) {m : Nat} {tg : Tag}
    (hm : (m, tg) ∈ r.net.nodes) (h1 : m ≠ fr.positiveId) (h2 : m ≠ fr.negativeId) :
    requestAt u m = requestAt r m := by
  have hBase := base_of_steps (o := compareRequests) ct tr.steps
  have hBase' := base_preserved_step step hBase
  simp only [requestAt, hBase, hBase']
  cases step with
  | fire live rule =>
    exact request_preserved_step (RefFire.fire live rule) hm h1 h2

private theorem iterWrap_prefix_chain {U : Term} {A : Placement} {B q : Nat}
    {stepSt : ActionStats} {script : List (Nat × Nat)}
    (cU : U.Closed) (hU : U.Reduces idTerm) (hPl : ∀ ds, A (.arg :: ds) = A ds)
    (hB : (Compiler.emit A [.fn] (Endpoint.port 1 (if A [] then 0 else 2))
      (((⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩ : Compiler.Builder).cell (if A [] then .app else .lapp)).link
        (.port 0 0) (.port 1 (if A [] then 2 else 0))) U).1.next = B)
    (hPref : replayPrefixScript A (.app U idTerm) B q script = some stepSt) (n : Nat) :
    ∀ out, MaximalRun (RefStep compareRequests) (refInit A (iterWrap U n idTerm)) out →
      ∃ z, out = some (stepSt.steps * n + 2, z) ∧
        actionStats (z.past.map Frame.action) = scaleAddIdStats stepSt n ∧
        FanFree z.net ∧
        ReadsRoot z.net idTerm ∧
        fanObservation.denotes z idTerm ∧
        LampingNeededCertificate.CoversNeeded (iterWrap_closed cU idTerm_closed n) z.net (keyAt z) := by
  have hEx : ∀ k, ∃ fs z,
      Trace (RefFire compareRequests) fs (refInit A (iterWrap U k idTerm)) z ∧
      NoActivePair nativeSignature z.net ∧
      actionStats (fs.map Frame.action) = scaleAddIdStats stepSt k ∧
      FanFree z.net ∧ ReadsRoot z.net idTerm := by
    intro k
    induction k with
    | zero =>
      have wf0 := compileRoot_wellFormed A idTerm idTerm_closed
      have hNode0 : (0, Tag.nfrcNeg) ∈ (refInit A idTerm).net.nodes := by
        change (0, Tag.nfrcNeg) ∈ ([(0, Tag.nfrcNeg), (1, Tag.lam)] : List (Nat × Tag)); decide
      have hPin0 : (refInit A idTerm).net.HasWire (.pin 0) (.port 0 1) :=
        .inl (by change _ ∈ ([(.pin 0, .port 0 1), (.port 0 0, .port 1 0), (.port 1 1, .port 1 2)] : List Wire); decide)
      have hBare : BareId (refInit A idTerm).net 1 (.port 0 0) :=
        ⟨by change (1, Tag.lam) ∈ ([(0, Tag.nfrcNeg), (1, Tag.lam)] : List (Nat × Tag)); decide,
         .inl (by change _ ∈ ([(.pin 0, .port 0 1), (.port 0 0, .port 1 0), (.port 1 1, .port 1 2)] : List Wire); decide),
         .inl (by change _ ∈ ([(.pin 0, .port 0 1), (.port 0 0, .port 1 0), (.port 1 1, .port 1 2)] : List Wire); decide)⟩
      have hOnly : ∀ m tg, (m, tg) ∈ (refInit A idTerm).net.nodes → m = 0 ∨ m = 1 := by
        intro m tg hm
        change (m, tg) ∈ [(0, Tag.nfrcNeg), (1, Tag.lam)] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      obtain ⟨fs, z, _, tr, hSt, hStop, hFF, hRd, _⟩ := bare_id_nfrc_finish wf0 hNode0 hPin0 hBare hOnly
      exact ⟨fs, z, tr, hStop, by rw [hSt]; simp [scaleAddIdStats], hFF, hRd⟩
    | succ k ih =>
      obtain ⟨fsSub, zSub, trSub, stopSub, hStSub, hFFSub, hRdSub⟩ := ih
      have cUId : (Term.app U idTerm).Closed := ⟨cU, idTerm_closed⟩
      obtain ⟨fs0, r0, tr0, hAv0, hSt0, hQm0, hOnly0, hWP0, hWQ0⟩ :=
        replayPrefixScript_sound (A := A) cUId hPref
      obtain ⟨hEmb0, hRootX⟩ := opaqueEmbed_app_init cU (iterWrap_closed cU idTerm_closed k) hPl
      rw [hB] at hEmb0
      obtain ⟨fs1, r1, φ, tr1, hActs1, sim1⟩ :=
        opaque_subterm_replay hEmb0 hRootX rfl tr0 hAv0 hQm0 hOnly0 hWP0 hWQ0
      obtain ⟨fs2, z, φ2, tr2, hActs2, sim2⟩ := sim1.trace trSub
      have hAll := trace_append tr1 tr2
      have hStAll : actionStats ((fs1 ++ fs2).map Frame.action) = scaleAddIdStats stepSt (k + 1) := by
        rw [List.map_append, actionStats_append, hActs1, hSt0, hActs2, hStSub]
        simp only [scaleAddIdStats]
        congr 1 <;> (rw [Nat.mul_succ]; omega)
      have hStop : NoActivePair nativeSignature z.net :=
        noActivePair_of_graphOf_eq sim2.wfR sim2.wfS sim2.graphOf_eq stopSub
      have hFF : FanFree z.net := fanFree_of_graphOf_eq sim2.graphOf_eq hFFSub
      have hRd : ReadsRoot z.net idTerm :=
        (readsRoot_of_graphOf_eq sim2.graphOf_eq).mp hRdSub
      exact ⟨fs1 ++ fs2, z, hAll, hStop, hStAll, hFF, hRd⟩
  obtain ⟨fs, z, tr, hStop, hSt, hFF, hRd⟩ := hEx n
  have ct := iterWrap_closed cU idTerm_closed n
  have hnf : (iterWrap U n idTerm).NormalFormOf idTerm := ⟨iterWrap_reduces_id hU n, rfl⟩
  have hObs : fanObservation.denotes z idTerm :=
    (FanFreeReadback.retained_iff z (dupPosFree_of_fanFree hFF) idTerm).mpr hRd
  have hCov : LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) :=
    coversNeeded_of_dupPosFree_readsRoot ct hnf tr hStop (dupPosFree_of_fanFree hFF) hRd
  intro out run
  cases run with
  | finite steps term =>
    obtain ⟨gs, tr', hLen'⟩ := steps.labels
    have stop' := (ref_terminal_iff _ _).mp term
    obtain ⟨_, _, _, hStEq, hFFEq, _, hRdEq, hObsEq, hCovEq⟩ :=
      compareRequests_global_schedule_independence ct tr tr' hStop stop'
    have hStG : actionStats (gs.map Frame.action) = scaleAddIdStats stepSt n := hStEq.symm.trans hSt
    have hLenG : gs.length = stepSt.steps * n + 2 := by
      simpa [actionStats, scaleAddIdStats] using congrArg ActionStats.steps hStG
    exact ⟨_, by rw [← hLen', hLenG], (history_actionStats tr').trans hStG,
      hFFEq.mp hFF, (hRdEq idTerm).mp hRd, (hObsEq idTerm).mp hObs, hCovEq.mp hCov⟩
  | infinite inf =>
    obtain ⟨_, preSteps⟩ := inf.prefixOfLength (fs.length + 1)
    obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
    have hLe := (compareRequests_uniform_completion ct tr hStop trPre).1
    omega

/-! ## Section 5: Honest Erasing-Divergence Boundary (`f Ω`, `K I Ω`, `(λx. I) Ω`) & Grand Placement Trichotomy -/

private theorem omega_cycle_half1 {A : Placement} {t : Term} {fs0 : List Frame} {r : RefState}
    {a l₁ b₁ f₁ l₂ b₂ f₂ : Nat} {d₁ d₂ : ResidualRequests.Descriptor} {ext : Endpoint}
    (ct : t.Closed) (tr0 : Trace (RefFire compareRequests) fs0 (refInit A t) r)
    (hOm : HasOmegaLoop r a l₁ b₁ f₁ l₂ b₂ f₂ d₁ d₂ ext) :
    ∃ (fs : List Frame) (r3 : RefState) (B1 B2 : Nat),
      Trace (RefFire compareRequests) fs r r3 ∧ fs.length = 3 ∧
      b₁ < B1 ∧ b₂ < B1 ∧ B1 + 4 ≤ B2 ∧ b₁ ≠ b₂ ∧ epLtNext B1 ext ∧ ext.away b₁ b₂ ∧
      (b₁, Tag.app) ∈ r3.net.nodes ∧ (b₂, Tag.app) ∈ r3.net.nodes ∧
      (B1 + 0, Tag.lam) ∈ r3.net.nodes ∧ (B1 + 1, Tag.lam) ∈ r3.net.nodes ∧
      (B1 + 3, Tag.dupNeg) ∈ r3.net.nodes ∧
      (B2 + 0, Tag.dupNeg) ∈ r3.net.nodes ∧ (B2 + 1, Tag.dupNeg) ∈ r3.net.nodes ∧
      (B2 + 2, Tag.dupPos) ∈ r3.net.nodes ∧ (B2 + 3, Tag.dupPos) ∈ r3.net.nodes ∧
      r3.net.HasWire ext (.port b₁ 2) ∧
      r3.net.HasWire (.port (B1 + 0) 0) (.port b₁ 0) ∧
      r3.net.HasWire (.port (B1 + 1) 0) (.port b₁ 1) ∧
      r3.net.HasWire (.port (B1 + 0) 2) (.port (B1 + 3) 1) ∧
      r3.net.HasWire (.port (B1 + 1) 2) (.port (B1 + 3) 2) ∧
      r3.net.HasWire (.port (B1 + 3) 0) (.port b₂ 2) ∧
      r3.net.HasWire (.port (B2 + 0) 0) (.port (B1 + 0) 1) ∧
      r3.net.HasWire (.port (B2 + 1) 0) (.port (B1 + 1) 1) ∧
      r3.net.HasWire (.port (B2 + 2) 0) (.port b₂ 0) ∧
      r3.net.HasWire (.port (B2 + 3) 0) (.port b₂ 1) ∧
      r3.net.HasWire (.port (B2 + 0) 1) (.port (B2 + 2) 1) ∧
      r3.net.HasWire (.port (B2 + 0) 2) (.port (B2 + 3) 1) ∧
      r3.net.HasWire (.port (B2 + 1) 1) (.port (B2 + 2) 2) ∧
      r3.net.HasWire (.port (B2 + 1) 2) (.port (B2 + 3) 2) ∧
      requestAt r3 (B1 + 3) = some d₁.asFront ∧
      requestAt r3 (B2 + 0) = some (FrontCopyFanHistory.copied d₁.asFront d₂ false) ∧
      requestAt r3 (B2 + 1) = some (FrontCopyFanHistory.copied d₁.asFront d₂ true) ∧
      requestAt r3 (B2 + 2) = some d₁.asFront ∧
      requestAt r3 (B2 + 3) = some d₁.asFront := by
  have wfr : r.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr0.steps
  have ⟨hAL1, hAB1, hAF1, hAL2, hAB2, hAF2, hL1B1, hL1F1, hL1L2, hL1B2, hL1F2,
        hB1F1, hB1L2, hB1B2, hB1F2, hF1L2, hF1B2, hF1F2, hL2B2, hL2F2, hB2F2⟩ := hOm.distinct
  have hExtAw : ∀ x y, x ∈ [a, l₁, b₁, f₁, l₂, b₂, f₂] → y ∈ [a, l₁, b₁, f₁, l₂, b₂, f₂] → ext.away x y :=
    fun _ _ hx hy => hOm.awayExt.away_of_awayList hx hy
  -- Step 1: Beta (l₁, a)
  have hAct1 : ActiveAt nativeSignature r.net l₁ a .lam .app :=
    ⟨hAL1.symm, hOm.nodeL1, hOm.nodeA, rfl, rfl, hOm.wFn.symm⟩
  have hRhs1 : nativeRhs (compareRequests r l₁ a) .lam .app = some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by
    cases compareRequests r l₁ a <;> rfl
  obtain ⟨r1, s1, hNet1⟩ := step_intro (o := compareRequests) hAct1 hRhs1
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := s1.wellFormed wfr
  have hTyp1 := nativeRhs_valid .lam .app _ _ hRhs1
  have tr01 : Trace (RefFire compareRequests) (fs0 ++ [_]) (refInit A t) r1 := trace_append tr0 (.cons s1 .nil)
  have hB1_1 : (b₁, Tag.app) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hOm.nodeB1 hL1B1.symm hAB1.symm
  have hF1_1 : (f₁, Tag.dupNeg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hOm.nodeF1 hL1F1.symm hAF1.symm
  have hL2_1 : (l₂, Tag.lam) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hOm.nodeL2 hL1L2.symm hAL2.symm
  have hB2_1 : (b₂, Tag.app) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hOm.nodeB2 hL1B2.symm hAB2.symm
  have hF2_1 : (f₂, Tag.dupNeg) ∈ r1.net.nodes := hNet1.symm ▸ contract_hasNode_old hOm.nodeF2 hL1F2.symm hAF2.symm
  have hExtNeB1 : ext ≠ .port b₁ 2 := by intro h; subst h; exact hOm.awayExt (by simp)
  have hW1_ext : r1.net.HasWire ext (.port b₁ 2) :=
    hNet1.symm ▸ contract_hasWire_pass (sock₁ := 3) (sock₂ := 1) wfr hAct1 hTyp1
      (hExtAw l₁ a (by simp) (by simp)) ⟨hL1B1.symm, hAB1.symm⟩ hExtNeB1
      (by simp [oldEnd, nativeSignature, Tag.aux, hAL1]) (by simp [oldEnd]) hOm.wOut hOm.wB1.symm (.inr (by simp))
  have hW1_l2f1 : r1.net.HasWire (.port l₂ 0) (.port f₁ 0) :=
    hNet1.symm ▸ contract_hasWire_pass (sock₁ := 2) (sock₂ := 0) wfr hAct1 hTyp1
      ⟨hL1L2.symm, hAL2.symm⟩ ⟨hL1F1.symm, hAF1.symm⟩ (fun h => hF1L2 (Endpoint.port.inj h).1.symm)
      (by simp [oldEnd, nativeSignature, Tag.aux, hAL1]) (by simp [oldEnd]) hOm.wArg.symm hOm.wF1.symm (.inr (by simp))
  have hW1_u11 : r1.net.HasWire (.port f₁ 1) (.port b₁ 0) :=
    hNet1.symm ▸ contract_hasWire_old hOm.wU11 ⟨hL1F1.symm, hAF1.symm⟩ ⟨hL1B1.symm, hAB1.symm⟩
  have hW1_u12 : r1.net.HasWire (.port f₁ 2) (.port b₁ 1) :=
    hNet1.symm ▸ contract_hasWire_old hOm.wU12 ⟨hL1F1.symm, hAF1.symm⟩ ⟨hL1B1.symm, hAB1.symm⟩
  have hW1_b2 : r1.net.HasWire (.port l₂ 2) (.port b₂ 2) :=
    hNet1.symm ▸ contract_hasWire_old hOm.wB2 ⟨hL1L2.symm, hAL2.symm⟩ ⟨hL1B2.symm, hAB2.symm⟩
  have hW1_f2 : r1.net.HasWire (.port l₂ 1) (.port f₂ 0) :=
    hNet1.symm ▸ contract_hasWire_old hOm.wF2 ⟨hL1L2.symm, hAL2.symm⟩ ⟨hL1F2.symm, hAF2.symm⟩
  have hW1_u21 : r1.net.HasWire (.port f₂ 1) (.port b₂ 0) :=
    hNet1.symm ▸ contract_hasWire_old hOm.wU21 ⟨hL1F2.symm, hAF2.symm⟩ ⟨hL1B2.symm, hAB2.symm⟩
  have hW1_u22 : r1.net.HasWire (.port f₂ 2) (.port b₂ 1) :=
    hNet1.symm ▸ contract_hasWire_old hOm.wU22 ⟨hL1F2.symm, hAF2.symm⟩ ⟨hL1B2.symm, hAB2.symm⟩
  have hReqF1_1 : requestAt r1 f₁ = some d₁ := by
    rw [requestAt_step ct tr0 s1 f₁]; simp [FrontCopyFanHistory.advance, frameOf, r.net.lt_nextId_of_mem hOm.nodeF1, hL1F1.symm, hAF1.symm, hOm.req1]
  have hReqF2_1 : requestAt r1 f₂ = some d₂ := by
    rw [requestAt_step ct tr0 s1 f₂]; simp [FrontCopyFanHistory.advance, frameOf, r.net.lt_nextId_of_mem hOm.nodeF2, hL1F2.symm, hAF2.symm, hOm.req2]
  -- Step 2: Copy lam (l₂, f₁)
  let B1 := r1.net.nextId
  have hB1Lt : b₁ < B1 := r1.net.lt_nextId_of_mem hB1_1
  have hB2Lt : b₂ < B1 := r1.net.lt_nextId_of_mem hB2_1
  have hF2Lt : f₂ < B1 := r1.net.lt_nextId_of_mem hF2_1
  have hExtLt : epLtNext B1 ext := by
    cases ext with
    | pin _ => trivial
    | port m s =>
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf1).declared (FanNativeWires.end_of_wire hW1_ext)
      exact r1.net.lt_nextId_of_mem hm
  have hAct2 : ActiveAt nativeSignature r1.net l₂ f₁ .lam .dupNeg :=
    ⟨hF1L2.symm, hL2_1, hF1_1, rfl, rfl, hW1_l2f1⟩
  have hRhs2 : nativeRhs (compareRequests r1 l₂ f₁) .lam .dupNeg =
      some ⟨[(0, .lam), (1, .lam), (2, .dupPos), (3, .dupNeg)],
        [(.pin 2, .port 0 0), (.pin 3, .port 1 0), (.pin 0, .port 2 0), (.pin 1, .port 3 0),
         (.port 0 1, .port 2 1), (.port 0 2, .port 3 1), (.port 1 1, .port 2 2), (.port 1 2, .port 3 2)]⟩ := by
    cases compareRequests r1 l₂ f₁ <;> rfl
  obtain ⟨r2, s2, hNet2⟩ := step_intro (o := compareRequests) hAct2 hRhs2
  have wf2 : r2.net.WellFormed nativeSignature [.neg] := s2.wellFormed wf1
  have hTyp2 := nativeRhs_valid .lam .dupNeg _ _ hRhs2
  have tr02 : Trace (RefFire compareRequests) ((fs0 ++ [_]) ++ [_]) (refInit A t) r2 := trace_append tr01 (.cons s2 .nil)
  have hB1_2 : (b₁, Tag.app) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hB1_1 hB1L2 hB1F1
  have hB2_2 : (b₂, Tag.app) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hB2_1 hL2B2.symm hF1B2.symm
  have hF2_2 : (f₂, Tag.dupNeg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_old hF2_1 hL2F2.symm hF1F2.symm
  have hN10_2 : (B1 + 0, Tag.lam) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hN11_2 : (B1 + 1, Tag.lam) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hN12_2 : (B1 + 2, Tag.dupPos) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hN13_2 : (B1 + 3, Tag.dupNeg) ∈ r2.net.nodes := hNet2.symm ▸ contract_hasNode_new (by simp)
  have hW2_ext : r2.net.HasWire ext (.port b₁ 2) :=
    hNet2.symm ▸ contract_hasWire_old hW1_ext (hExtAw l₂ f₁ (by simp) (by simp)) ⟨hB1L2, hB1F1⟩
  have hW2_0b1 : r2.net.HasWire (.port (B1 + 0) 0) (.port b₁ 0) :=
    (hNet2.symm ▸ contract_hasWire_boundary (ext := .port b₁ 0) (sock := 2) wf1 hAct2 hTyp2 ⟨hB1L2, hB1F1⟩ (by simp [oldEnd, nativeSignature, Tag.aux, hF1L2]) hW1_u11.symm (.inl (by simp))).symm
  have hW2_1b1 : r2.net.HasWire (.port (B1 + 1) 0) (.port b₁ 1) :=
    (hNet2.symm ▸ contract_hasWire_boundary (ext := .port b₁ 1) (sock := 3) wf1 hAct2 hTyp2 ⟨hB1L2, hB1F1⟩ (by simp [oldEnd, nativeSignature, Tag.aux, hF1L2]) hW1_u12.symm (.inl (by simp))).symm
  have hW2_2f2 : r2.net.HasWire (.port (B1 + 2) 0) (.port f₂ 0) :=
    (hNet2.symm ▸ contract_hasWire_boundary (ext := .port f₂ 0) (sock := 0) wf1 hAct2 hTyp2 ⟨hL2F2.symm, hF1F2.symm⟩ (by simp [oldEnd]) hW1_f2.symm (.inl (by simp))).symm
  have hW2_3b2 : r2.net.HasWire (.port (B1 + 3) 0) (.port b₂ 2) :=
    (hNet2.symm ▸ contract_hasWire_boundary (ext := .port b₂ 2) (sock := 1) wf1 hAct2 hTyp2 ⟨hL2B2.symm, hF1B2.symm⟩ (by simp [oldEnd]) hW1_b2.symm (.inl (by simp))).symm
  have hW2_02 : r2.net.HasWire (.port (B1 + 0) 1) (.port (B1 + 2) 1) := hNet2.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp))
  have hW2_03 : r2.net.HasWire (.port (B1 + 0) 2) (.port (B1 + 3) 1) := hNet2.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp))
  have hW2_12 : r2.net.HasWire (.port (B1 + 1) 1) (.port (B1 + 2) 2) := hNet2.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp))
  have hW2_13 : r2.net.HasWire (.port (B1 + 1) 2) (.port (B1 + 3) 2) := hNet2.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp))
  have hW2_u21 : r2.net.HasWire (.port f₂ 1) (.port b₂ 0) :=
    hNet2.symm ▸ contract_hasWire_old hW1_u21 ⟨hL2F2.symm, hF1F2.symm⟩ ⟨hL2B2.symm, hF1B2.symm⟩
  have hW2_u22 : r2.net.HasWire (.port f₂ 2) (.port b₂ 1) :=
    hNet2.symm ▸ contract_hasWire_old hW1_u22 ⟨hL2F2.symm, hF1F2.symm⟩ ⟨hL2B2.symm, hF1B2.symm⟩
  have hReqF2_2 : requestAt r2 f₂ = some d₂ := by
    rw [requestAt_preserved_of_step ct tr01 s2 hF2_1 hL2F2.symm hF1F2.symm, hReqF2_1]
  have hReqN12_2 : requestAt r2 (B1 + 2) = some d₁.asFront := by
    rw [requestAt_step ct tr01 s2 (B1 + 2)]; simp [FrontCopyFanHistory.advance, frameOf, actionOf, B1, not_add_lt, hReqF1_1]
  have hReqN13_2 : requestAt r2 (B1 + 3) = some d₁.asFront := by
    rw [requestAt_step ct tr01 s2 (B1 + 3)]; simp [FrontCopyFanHistory.advance, frameOf, actionOf, B1, not_add_lt, hReqF1_1]
  -- Step 3: COMM (B1 + 2, f₂)
  let B2 := r2.net.nextId
  have hB1LtB2 : B1 + 4 ≤ B2 := by have := r2.net.lt_nextId_of_mem hN13_2; omega
  have hCmp3 : compareRequests r2 (B1 + 2) f₂ = false := by
    simp only [compareRequests, keyAt, hReqN12_2, hReqF2_2, Option.map_some, beq_eq_false_iff_ne]
    exact hOm.keyNe
  have hAct3 : ActiveAt nativeSignature r2.net (B1 + 2) f₂ .dupPos .dupNeg :=
    ⟨add_ne_of_lt hF2Lt, hN12_2, hF2_2, rfl, rfl, hW2_2f2⟩
  have hRhs3 : nativeRhs (compareRequests r2 (B1 + 2) f₂) .dupPos .dupNeg =
      some ⟨[(0, .dupNeg), (1, .dupNeg), (2, .dupPos), (3, .dupPos)],
        [(.pin 0, .port 0 0), (.pin 1, .port 1 0), (.pin 2, .port 2 0), (.pin 3, .port 3 0),
         (.port 0 1, .port 2 1), (.port 0 2, .port 3 1), (.port 1 1, .port 2 2), (.port 1 2, .port 3 2)]⟩ := by
    rw [hCmp3]; rfl
  obtain ⟨r3, s3, hNet3⟩ := step_intro (o := compareRequests) hAct3 hRhs3
  have hTyp3 := nativeRhs_valid .dupPos .dupNeg _ _ hRhs3
  have hExtAw3 : ext.away (B1 + 2) f₂ := by
    cases ext with
    | pin _ => trivial
    | port m _ => exact ⟨by simp [epLtNext] at hExtLt; omega, fun h => hOm.awayExt (by simp [h])⟩
  have hB1Aw3 : (Endpoint.port b₁ 2).away (B1 + 2) f₂ := ⟨ne_of_lt_add hB1Lt, hB1F2⟩
  have hN10Aw3 : ∀ s, (Endpoint.port (B1 + 0) s).away (B1 + 2) f₂ := fun _ => ⟨add_ne_add_iff (by decide), add_ne_of_lt hF2Lt⟩
  have hN11Aw3 : ∀ s, (Endpoint.port (B1 + 1) s).away (B1 + 2) f₂ := fun _ => ⟨add_ne_add_iff (by decide), add_ne_of_lt hF2Lt⟩
  have hN13Aw3 : ∀ s, (Endpoint.port (B1 + 3) s).away (B1 + 2) f₂ := fun _ => ⟨add_ne_add_iff (by decide), add_ne_of_lt hF2Lt⟩
  have hB2Aw3 : ∀ s, (Endpoint.port b₂ s).away (B1 + 2) f₂ := fun _ => ⟨ne_of_lt_add hB2Lt, hB2F2⟩
  refine ⟨[_, _, _], r3, B1, B2, .cons s1 (.cons s2 (.cons s3 .nil)), rfl,
    hB1Lt, hB2Lt, hB1LtB2, hB1B2, hExtLt, hExtAw b₁ b₂ (by simp) (by simp),
    hNet3.symm ▸ contract_hasNode_old hB1_2 (ne_of_lt_add hB1Lt) hB1F2,
    hNet3.symm ▸ contract_hasNode_old hB2_2 (ne_of_lt_add hB2Lt) hB2F2,
    hNet3.symm ▸ contract_hasNode_old hN10_2 (add_ne_add_iff (by decide)) (add_ne_of_lt hF2Lt),
    hNet3.symm ▸ contract_hasNode_old hN11_2 (add_ne_add_iff (by decide)) (add_ne_of_lt hF2Lt),
    hNet3.symm ▸ contract_hasNode_old hN13_2 (add_ne_add_iff (by decide)) (add_ne_of_lt hF2Lt),
    hNet3.symm ▸ contract_hasNode_new (by simp),
    hNet3.symm ▸ contract_hasNode_new (by simp),
    hNet3.symm ▸ contract_hasNode_new (by simp),
    hNet3.symm ▸ contract_hasNode_new (by simp),
    hNet3.symm ▸ contract_hasWire_old hW2_ext hExtAw3 hB1Aw3,
    hNet3.symm ▸ contract_hasWire_old hW2_0b1 (hN10Aw3 0) ⟨ne_of_lt_add hB1Lt, hB1F2⟩,
    hNet3.symm ▸ contract_hasWire_old hW2_1b1 (hN11Aw3 0) ⟨ne_of_lt_add hB1Lt, hB1F2⟩,
    hNet3.symm ▸ contract_hasWire_old hW2_03 (hN10Aw3 2) (hN13Aw3 1),
    hNet3.symm ▸ contract_hasWire_old hW2_13 (hN11Aw3 2) (hN13Aw3 2),
    hNet3.symm ▸ contract_hasWire_old hW2_3b2 (hN13Aw3 0) (hB2Aw3 2),
    (hNet3.symm ▸ contract_hasWire_boundary (ext := .port (B1 + 0) 1) (sock := 0) wf2 hAct3 hTyp3 (hN10Aw3 1) (by simp [oldEnd]) hW2_02 (.inl (by simp))).symm,
    (hNet3.symm ▸ contract_hasWire_boundary (ext := .port (B1 + 1) 1) (sock := 1) wf2 hAct3 hTyp3 (hN11Aw3 1) (by simp [oldEnd]) hW2_12 (.inl (by simp))).symm,
    (hNet3.symm ▸ contract_hasWire_boundary (ext := .port b₂ 0) (sock := 2) wf2 hAct3 hTyp3 (hB2Aw3 0) (by simp [oldEnd, nativeSignature, Tag.aux, (add_ne_of_lt hF2Lt).symm]) hW2_u21.symm (.inl (by simp))).symm,
    (hNet3.symm ▸ contract_hasWire_boundary (ext := .port b₂ 1) (sock := 3) wf2 hAct3 hTyp3 (hB2Aw3 1) (by simp [oldEnd, nativeSignature, Tag.aux, (add_ne_of_lt hF2Lt).symm]) hW2_u22.symm (.inl (by simp))).symm,
    hNet3.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp)),
    hNet3.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp)),
    hNet3.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp)),
    hNet3.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [requestAt_preserved_of_step ct tr02 s3 hN13_2 (by simp only [frameOf]; omega) (by simp only [frameOf]; omega), hReqN13_2]
  · rw [requestAt_step ct tr02 s3 (B2 + 0)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B2, hCmp3, hReqN12_2, hReqF2_2, FrontCopyFanHistory.born]
  · rw [requestAt_step ct tr02 s3 (B2 + 1)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B2, not_add_lt, hCmp3, hReqN12_2, hReqF2_2, FrontCopyFanHistory.born]
  · rw [requestAt_step ct tr02 s3 (B2 + 2)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B2, not_add_lt, hCmp3, hReqN12_2, hReqF2_2, FrontCopyFanHistory.born, ResidualRequests.Descriptor.asFront]
  · rw [requestAt_step ct tr02 s3 (B2 + 3)]
    simp [FrontCopyFanHistory.advance, frameOf, actionOf, B2, not_add_lt, hCmp3, hReqN12_2, hReqF2_2, FrontCopyFanHistory.born, ResidualRequests.Descriptor.asFront]

private theorem omega_cycle_half2 {A : Placement} {t : Term} {fs3 : List Frame} {r3 : RefState}
    {b₁ b₂ B1 B2 : Nat} {d₁ d₂ : ResidualRequests.Descriptor} {ext : Endpoint}
    (ct : t.Closed) (tr3 : Trace (RefFire compareRequests) fs3 (refInit A t) r3)
    (hB1Lt : b₁ < B1) (hB2Lt : b₂ < B1) (hB1LtB2 : B1 + 4 ≤ B2) (hB1B2 : b₁ ≠ b₂)
    (hExtLt : epLtNext B1 ext) (hExtAw : ext.away b₁ b₂)
    (hGroupNe : d₁.base.left ≠ d₁.base.right ∧ d₂.base.left ≠ d₂.base.right)
    (hB1 : (b₁, Tag.app) ∈ r3.net.nodes) (hB2 : (b₂, Tag.app) ∈ r3.net.nodes)
    (hN10 : (B1 + 0, Tag.lam) ∈ r3.net.nodes) (hN11 : (B1 + 1, Tag.lam) ∈ r3.net.nodes)
    (hN13 : (B1 + 3, Tag.dupNeg) ∈ r3.net.nodes)
    (hN20 : (B2 + 0, Tag.dupNeg) ∈ r3.net.nodes) (hN21 : (B2 + 1, Tag.dupNeg) ∈ r3.net.nodes)
    (hN22 : (B2 + 2, Tag.dupPos) ∈ r3.net.nodes) (hN23 : (B2 + 3, Tag.dupPos) ∈ r3.net.nodes)
    (hW_ext : r3.net.HasWire ext (.port b₁ 2))
    (hW_0b1 : r3.net.HasWire (.port (B1 + 0) 0) (.port b₁ 0))
    (hW_1b1 : r3.net.HasWire (.port (B1 + 1) 0) (.port b₁ 1))
    (hW_03 : r3.net.HasWire (.port (B1 + 0) 2) (.port (B1 + 3) 1))
    (hW_13 : r3.net.HasWire (.port (B1 + 1) 2) (.port (B1 + 3) 2))
    (hW_3b2 : r3.net.HasWire (.port (B1 + 3) 0) (.port b₂ 2))
    (hW_20_10 : r3.net.HasWire (.port (B2 + 0) 0) (.port (B1 + 0) 1))
    (hW_21_11 : r3.net.HasWire (.port (B2 + 1) 0) (.port (B1 + 1) 1))
    (hW_22_b2 : r3.net.HasWire (.port (B2 + 2) 0) (.port b₂ 0))
    (hW_23_b2 : r3.net.HasWire (.port (B2 + 3) 0) (.port b₂ 1))
    (hW_20_22 : r3.net.HasWire (.port (B2 + 0) 1) (.port (B2 + 2) 1))
    (hW_20_23 : r3.net.HasWire (.port (B2 + 0) 2) (.port (B2 + 3) 1))
    (hW_21_22 : r3.net.HasWire (.port (B2 + 1) 1) (.port (B2 + 2) 2))
    (hW_21_23 : r3.net.HasWire (.port (B2 + 1) 2) (.port (B2 + 3) 2))
    (hReq13 : requestAt r3 (B1 + 3) = some d₁.asFront)
    (hReq20 : requestAt r3 (B2 + 0) = some (FrontCopyFanHistory.copied d₁.asFront d₂ false))
    (hReq21 : requestAt r3 (B2 + 1) = some (FrontCopyFanHistory.copied d₁.asFront d₂ true))
    (hReq22 : requestAt r3 (B2 + 2) = some d₁.asFront)
    (hReq23 : requestAt r3 (B2 + 3) = some d₁.asFront) :
    ∃ (fs : List Frame) (r6 : RefState) (B3 : Nat),
      Trace (RefFire compareRequests) fs r3 r6 ∧ fs.length = 3 ∧
      HasOmegaLoop r6 b₁ (B1 + 0) (B3 + 0) (B2 + 0) (B1 + 1) (B3 + 1) (B2 + 1)
        (FrontCopyFanHistory.copied d₁.asFront d₂ false)
        (FrontCopyFanHistory.copied d₁.asFront d₂ true) ext := by
  have wf3 : r3.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed ct tr3.steps
  let B3 := r3.net.nextId
  have hB2LtB3 : B2 + 4 ≤ B3 := by have := r3.net.lt_nextId_of_mem hN23; omega
  -- Step 4: Copy app (B2 + 2, b₂)
  have hAct4 : ActiveAt nativeSignature r3.net (B2 + 2) b₂ .dupPos .app :=
    ⟨by omega, hN22, hB2, rfl, rfl, hW_22_b2⟩
  have hRhs4 : nativeRhs (compareRequests r3 (B2 + 2) b₂) .dupPos .app =
      some ⟨[(0, .app), (1, .app), (2, .dupNeg), (3, .dupPos)],
        [(.pin 0, .port 0 0), (.pin 1, .port 1 0), (.pin 2, .port 2 0), (.pin 3, .port 3 0),
         (.port 0 1, .port 2 1), (.port 0 2, .port 3 1), (.port 1 1, .port 2 2), (.port 1 2, .port 3 2)]⟩ := by
    cases compareRequests r3 (B2 + 2) b₂ <;> rfl
  obtain ⟨r4, s4, hNet4⟩ := step_intro (o := compareRequests) hAct4 hRhs4
  have wf4 : r4.net.WellFormed nativeSignature [.neg] := s4.wellFormed wf3
  have hTyp4 := nativeRhs_valid .dupPos .app _ _ hRhs4
  have tr04 : Trace (RefFire compareRequests) (fs3 ++ [_]) (refInit A t) r4 := trace_append tr3 (.cons s4 .nil)
  have hExtAw4 : ext.away (B2 + 2) b₂ := by
    cases ext with
    | pin _ => trivial
    | port m _ => exact ⟨by simp [epLtNext] at hExtLt; omega, hExtAw.2⟩
  have hB1_4 : (b₁, Tag.app) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_old hB1 (by omega) hB1B2
  have hN10_4 : (B1 + 0, Tag.lam) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_old hN10 (by omega) (by omega)
  have hN11_4 : (B1 + 1, Tag.lam) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_old hN11 (by omega) (by omega)
  have hN13_4 : (B1 + 3, Tag.dupNeg) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_old hN13 (by omega) (by omega)
  have hN20_4 : (B2 + 0, Tag.dupNeg) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_old hN20 (by omega) (by omega)
  have hN21_4 : (B2 + 1, Tag.dupNeg) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_old hN21 (by omega) (by omega)
  have hN23_4 : (B2 + 3, Tag.dupPos) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_old hN23 (by omega) (by omega)
  have hN30_4 : (B3 + 0, Tag.app) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_new (by simp)
  have hN31_4 : (B3 + 1, Tag.app) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_new (by simp)
  have hN32_4 : (B3 + 2, Tag.dupNeg) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_new (by simp)
  have hN33_4 : (B3 + 3, Tag.dupPos) ∈ r4.net.nodes := hNet4.symm ▸ contract_hasNode_new (by simp)
  have hW4_ext : r4.net.HasWire ext (.port b₁ 2) := hNet4.symm ▸ contract_hasWire_old hW_ext hExtAw4 ⟨by omega, hB1B2⟩
  have hW4_0b1 : r4.net.HasWire (.port (B1 + 0) 0) (.port b₁ 0) := hNet4.symm ▸ contract_hasWire_old hW_0b1 ⟨by omega, by omega⟩ ⟨by omega, hB1B2⟩
  have hW4_1b1 : r4.net.HasWire (.port (B1 + 1) 0) (.port b₁ 1) := hNet4.symm ▸ contract_hasWire_old hW_1b1 ⟨by omega, by omega⟩ ⟨by omega, hB1B2⟩
  have hW4_03 : r4.net.HasWire (.port (B1 + 0) 2) (.port (B1 + 3) 1) := hNet4.symm ▸ contract_hasWire_old hW_03 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW4_13 : r4.net.HasWire (.port (B1 + 1) 2) (.port (B1 + 3) 2) := hNet4.symm ▸ contract_hasWire_old hW_13 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW4_20_10 : r4.net.HasWire (.port (B2 + 0) 0) (.port (B1 + 0) 1) := hNet4.symm ▸ contract_hasWire_old hW_20_10 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW4_21_11 : r4.net.HasWire (.port (B2 + 1) 0) (.port (B1 + 1) 1) := hNet4.symm ▸ contract_hasWire_old hW_21_11 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW4_20_23 : r4.net.HasWire (.port (B2 + 0) 2) (.port (B2 + 3) 1) := hNet4.symm ▸ contract_hasWire_old hW_20_23 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW4_21_23 : r4.net.HasWire (.port (B2 + 1) 2) (.port (B2 + 3) 2) := hNet4.symm ▸ contract_hasWire_old hW_21_23 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW4_20_30 : r4.net.HasWire (.port (B2 + 0) 1) (.port (B3 + 0) 0) :=
    hNet4.symm ▸ contract_hasWire_boundary (sock := 0) wf3 hAct4 hTyp4 ⟨by omega, by omega⟩ (by simp [oldEnd]) hW_20_22 (.inl (by simp))
  have hW4_21_31 : r4.net.HasWire (.port (B2 + 1) 1) (.port (B3 + 1) 0) :=
    hNet4.symm ▸ contract_hasWire_boundary (sock := 1) wf3 hAct4 hTyp4 ⟨by omega, by omega⟩ (by simp [oldEnd]) hW_21_22 (.inl (by simp))
  have hW4_23_32 : r4.net.HasWire (.port (B2 + 3) 0) (.port (B3 + 2) 0) :=
    hNet4.symm ▸ contract_hasWire_boundary (sock := 2) wf3 hAct4 hTyp4 ⟨by omega, by omega⟩ (by simp [oldEnd, nativeSignature, Tag.aux, show b₂ ≠ B2 + 2 by omega]) hW_23_b2 (.inl (by simp))
  have hW4_13_33 : r4.net.HasWire (.port (B1 + 3) 0) (.port (B3 + 3) 0) :=
    hNet4.symm ▸ contract_hasWire_boundary (sock := 3) wf3 hAct4 hTyp4 ⟨by omega, by omega⟩ (by simp [oldEnd, nativeSignature, Tag.aux, show b₂ ≠ B2 + 2 by omega]) hW_3b2 (.inl (by simp))
  have hW4_30_32 : r4.net.HasWire (.port (B3 + 0) 1) (.port (B3 + 2) 1) := hNet4.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp))
  have hW4_30_33 : r4.net.HasWire (.port (B3 + 0) 2) (.port (B3 + 3) 1) := hNet4.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp))
  have hW4_31_32 : r4.net.HasWire (.port (B3 + 1) 1) (.port (B3 + 2) 2) := hNet4.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp))
  have hW4_31_33 : r4.net.HasWire (.port (B3 + 1) 2) (.port (B3 + 3) 2) := hNet4.symm ▸ contract_internal_wire _ _ _ _ _ _ (.inl (by simp))
  have hReq13_4 : requestAt r4 (B1 + 3) = some d₁.asFront := by
    rw [requestAt_preserved_of_step ct tr3 s4 hN13 (by simp only [frameOf]; omega) (by simp only [frameOf]; omega), hReq13]
  have hReq20_4 : requestAt r4 (B2 + 0) = some (FrontCopyFanHistory.copied d₁.asFront d₂ false) := by
    rw [requestAt_preserved_of_step ct tr3 s4 hN20 (by simp only [frameOf]; omega) (by simp only [frameOf]; omega), hReq20]
  have hReq21_4 : requestAt r4 (B2 + 1) = some (FrontCopyFanHistory.copied d₁.asFront d₂ true) := by
    rw [requestAt_preserved_of_step ct tr3 s4 hN21 (by simp only [frameOf]; omega) (by simp only [frameOf]; omega), hReq21]
  have hReq23_4 : requestAt r4 (B2 + 3) = some d₁.asFront := by
    rw [requestAt_preserved_of_step ct tr3 s4 hN23 (by simp only [frameOf]; omega) (by simp only [frameOf]; omega), hReq23]
  have hReq32_4 : requestAt r4 (B3 + 2) = some d₁.asFront := by
    rw [requestAt_step ct tr3 s4 (B3 + 2)]; simp [FrontCopyFanHistory.advance, frameOf, actionOf, B3, not_add_lt, hReq22, ResidualRequests.Descriptor.asFront]
  have hReq33_4 : requestAt r4 (B3 + 3) = some d₁.asFront := by
    rw [requestAt_step ct tr3 s4 (B3 + 3)]; simp [FrontCopyFanHistory.advance, frameOf, actionOf, B3, not_add_lt, hReq22, ResidualRequests.Descriptor.asFront]
  -- Step 5: ANN (B2 + 3, B3 + 2)
  have hCmp5 : compareRequests r4 (B2 + 3) (B3 + 2) = true := compareRequests_eq_true_of_same hReq23_4 hReq32_4
  have hAct5 : ActiveAt nativeSignature r4.net (B2 + 3) (B3 + 2) .dupPos .dupNeg :=
    ⟨by omega, hN23_4, hN32_4, rfl, rfl, hW4_23_32⟩
  have hRhs5 : nativeRhs (compareRequests r4 (B2 + 3) (B3 + 2)) .dupPos .dupNeg =
      some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by rw [hCmp5]; rfl
  obtain ⟨r5, s5, hNet5⟩ := step_intro (o := compareRequests) hAct5 hRhs5
  have wf5 : r5.net.WellFormed nativeSignature [.neg] := s5.wellFormed wf4
  have hTyp5 := nativeRhs_valid .dupPos .dupNeg _ _ hRhs5
  have tr05 : Trace (RefFire compareRequests) ((fs3 ++ [_]) ++ [_]) (refInit A t) r5 := trace_append tr04 (.cons s5 .nil)
  have hExtAw5 : ext.away (B2 + 3) (B3 + 2) := by
    cases ext with | pin _ => trivial | port m _ => simp [epLtNext] at hExtLt; exact ⟨by omega, by omega⟩
  have hB1_5 : (b₁, Tag.app) ∈ r5.net.nodes := hNet5.symm ▸ contract_hasNode_old hB1_4 (by omega) (by omega)
  have hN10_5 : (B1 + 0, Tag.lam) ∈ r5.net.nodes := hNet5.symm ▸ contract_hasNode_old hN10_4 (by omega) (by omega)
  have hN11_5 : (B1 + 1, Tag.lam) ∈ r5.net.nodes := hNet5.symm ▸ contract_hasNode_old hN11_4 (by omega) (by omega)
  have hN13_5 : (B1 + 3, Tag.dupNeg) ∈ r5.net.nodes := hNet5.symm ▸ contract_hasNode_old hN13_4 (by omega) (by omega)
  have hN20_5 : (B2 + 0, Tag.dupNeg) ∈ r5.net.nodes := hNet5.symm ▸ contract_hasNode_old hN20_4 (by omega) (by omega)
  have hN21_5 : (B2 + 1, Tag.dupNeg) ∈ r5.net.nodes := hNet5.symm ▸ contract_hasNode_old hN21_4 (by omega) (by omega)
  have hN30_5 : (B3 + 0, Tag.app) ∈ r5.net.nodes := hNet5.symm ▸ contract_hasNode_old hN30_4 (by omega) (by omega)
  have hN31_5 : (B3 + 1, Tag.app) ∈ r5.net.nodes := hNet5.symm ▸ contract_hasNode_old hN31_4 (by omega) (by omega)
  have hN33_5 : (B3 + 3, Tag.dupPos) ∈ r5.net.nodes := hNet5.symm ▸ contract_hasNode_old hN33_4 (by omega) (by omega)
  have hW5_ext : r5.net.HasWire ext (.port b₁ 2) := hNet5.symm ▸ contract_hasWire_old hW4_ext hExtAw5 ⟨by omega, by omega⟩
  have hW5_0b1 : r5.net.HasWire (.port (B1 + 0) 0) (.port b₁ 0) := hNet5.symm ▸ contract_hasWire_old hW4_0b1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW5_1b1 : r5.net.HasWire (.port (B1 + 1) 0) (.port b₁ 1) := hNet5.symm ▸ contract_hasWire_old hW4_1b1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW5_03 : r5.net.HasWire (.port (B1 + 0) 2) (.port (B1 + 3) 1) := hNet5.symm ▸ contract_hasWire_old hW4_03 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW5_13 : r5.net.HasWire (.port (B1 + 1) 2) (.port (B1 + 3) 2) := hNet5.symm ▸ contract_hasWire_old hW4_13 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW5_20_10 : r5.net.HasWire (.port (B2 + 0) 0) (.port (B1 + 0) 1) := hNet5.symm ▸ contract_hasWire_old hW4_20_10 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW5_21_11 : r5.net.HasWire (.port (B2 + 1) 0) (.port (B1 + 1) 1) := hNet5.symm ▸ contract_hasWire_old hW4_21_11 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW5_20_30 : r5.net.HasWire (.port (B2 + 0) 1) (.port (B3 + 0) 0) := hNet5.symm ▸ contract_hasWire_old hW4_20_30 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW5_21_31 : r5.net.HasWire (.port (B2 + 1) 1) (.port (B3 + 1) 0) := hNet5.symm ▸ contract_hasWire_old hW4_21_31 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW5_13_33 : r5.net.HasWire (.port (B1 + 3) 0) (.port (B3 + 3) 0) := hNet5.symm ▸ contract_hasWire_old hW4_13_33 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW5_30_33 : r5.net.HasWire (.port (B3 + 0) 2) (.port (B3 + 3) 1) := hNet5.symm ▸ contract_hasWire_old hW4_30_33 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW5_31_33 : r5.net.HasWire (.port (B3 + 1) 2) (.port (B3 + 3) 2) := hNet5.symm ▸ contract_hasWire_old hW4_31_33 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hW5_20_30_1 : r5.net.HasWire (.port (B2 + 0) 2) (.port (B3 + 0) 1) :=
    hNet5.symm ▸ contract_hasWire_pass (sock₁ := 0) (sock₂ := 2) wf4 hAct5 hTyp5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by intro h; have := (Endpoint.port.inj h).1; omega)
      (by simp [oldEnd]) (by simp only [oldEnd, nativeSignature, Tag.aux, List.length_cons, List.length_nil, beq_self_eq_true, beq_eq_false_iff_ne.mpr (show B3 + 2 ≠ B2 + 3 by omega), Bool.false_eq_true, ↓reduceIte]; rfl) hW4_20_23 hW4_30_32 (.inl (by simp))
  have hW5_21_31_1 : r5.net.HasWire (.port (B2 + 1) 2) (.port (B3 + 1) 1) :=
    hNet5.symm ▸ contract_hasWire_pass (sock₁ := 1) (sock₂ := 3) wf4 hAct5 hTyp5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by intro h; have := (Endpoint.port.inj h).1; omega)
      (by simp [oldEnd]) (by simp only [oldEnd, nativeSignature, Tag.aux, List.length_cons, List.length_nil, beq_self_eq_true, beq_eq_false_iff_ne.mpr (show B3 + 2 ≠ B2 + 3 by omega), Bool.false_eq_true, ↓reduceIte]; rfl) hW4_21_23 hW4_31_32 (.inl (by simp))
  have hReq13_5 : requestAt r5 (B1 + 3) = some d₁.asFront := by
    rw [requestAt_preserved_of_step ct tr04 s5 hN13_4 (by simp only [frameOf]; omega) (by simp only [frameOf]; omega), hReq13_4]
  have hReq20_5 : requestAt r5 (B2 + 0) = some (FrontCopyFanHistory.copied d₁.asFront d₂ false) := by
    rw [requestAt_preserved_of_step ct tr04 s5 hN20_4 (by simp only [frameOf]; omega) (by simp only [frameOf]; omega), hReq20_4]
  have hReq21_5 : requestAt r5 (B2 + 1) = some (FrontCopyFanHistory.copied d₁.asFront d₂ true) := by
    rw [requestAt_preserved_of_step ct tr04 s5 hN21_4 (by simp only [frameOf]; omega) (by simp only [frameOf]; omega), hReq21_4]
  have hReq33_5 : requestAt r5 (B3 + 3) = some d₁.asFront := by
    rw [requestAt_preserved_of_step ct tr04 s5 hN33_4 (by simp only [frameOf]; omega) (by simp only [frameOf]; omega), hReq33_4]
  -- Step 6: ANN (B3 + 3, B1 + 3)
  have hCmp6 : compareRequests r5 (B3 + 3) (B1 + 3) = true := compareRequests_eq_true_of_same hReq33_5 hReq13_5
  have hAct6 : ActiveAt nativeSignature r5.net (B3 + 3) (B1 + 3) .dupPos .dupNeg :=
    ⟨by omega, hN33_5, hN13_5, rfl, rfl, hW5_13_33.symm⟩
  have hRhs6 : nativeRhs (compareRequests r5 (B3 + 3) (B1 + 3)) .dupPos .dupNeg =
      some ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ := by rw [hCmp6]; rfl
  obtain ⟨r6, s6, hNet6⟩ := step_intro (o := compareRequests) hAct6 hRhs6
  have hTyp6 := nativeRhs_valid .dupPos .dupNeg _ _ hRhs6
  have hExtAw6 : ext.away (B3 + 3) (B1 + 3) := by
    cases ext with | pin _ => trivial | port m _ => simp [epLtNext] at hExtLt; exact ⟨by omega, by omega⟩
  have hReq20_6 : requestAt r6 (B2 + 0) = some (FrontCopyFanHistory.copied d₁.asFront d₂ false) := by
    rw [requestAt_preserved_of_step ct tr05 s6 hN20_5 (by simp only [frameOf]; omega) (by simp only [frameOf]; omega), hReq20_5]
  have hReq21_6 : requestAt r6 (B2 + 1) = some (FrontCopyFanHistory.copied d₁.asFront d₂ true) := by
    rw [requestAt_preserved_of_step ct tr05 s6 hN21_5 (by simp only [frameOf]; omega) (by simp only [frameOf]; omega), hReq21_5]
  have hKeyNe' : ((FrontCopyFanHistory.copied d₁.asFront d₂ false).owner, (FrontCopyFanHistory.copied d₁.asFront d₂ false).base.cut) ≠
      ((FrontCopyFanHistory.copied d₁.asFront d₂ true).owner, (FrontCopyFanHistory.copied d₁.asFront d₂ true).base.cut) := by
    intro hEq
    have hOw := (Prod.mk.inj hEq).1
    exact hGroupNe.1 (GroupedRequestOrigins.History.copy.inj hOw).2.1
  have hExtAwOut : ext.awayList [b₁, B1 + 0, B3 + 0, B2 + 0, B1 + 1, B3 + 1, B2 + 1] := by
    cases ext with
    | pin _ => trivial
    | port m _ =>
      simp only [Endpoint.awayList, List.mem_cons, List.not_mem_nil, or_false, not_or]
      simp only [epLtNext] at hExtLt
      exact ⟨hExtAw.1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨[_, _, _], r6, B3, .cons s4 (.cons s5 (.cons s6 .nil)), rfl,
    ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega,
      by omega, by omega, by omega,
      by omega, by omega, by omega⟩,
     hNet6.symm ▸ contract_hasNode_old hB1_5 (by omega) (by omega),
     hNet6.symm ▸ contract_hasNode_old hN10_5 (by omega) (by omega),
     hNet6.symm ▸ contract_hasNode_old hN30_5 (by omega) (by omega),
     hNet6.symm ▸ contract_hasNode_old hN20_5 (by omega) (by omega),
     hNet6.symm ▸ contract_hasNode_old hN11_5 (by omega) (by omega),
     hNet6.symm ▸ contract_hasNode_old hN31_5 (by omega) (by omega),
     hNet6.symm ▸ contract_hasNode_old hN21_5 (by omega) (by omega),
     hNet6.symm ▸ contract_hasWire_old hW5_ext hExtAw6 ⟨by omega, by omega⟩,
     (hNet6.symm ▸ contract_hasWire_old hW5_0b1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).symm,
     (hNet6.symm ▸ contract_hasWire_old hW5_1b1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).symm,
     (hNet6.symm ▸ contract_hasWire_pass (ext₁ := .port (B3 + 0) 2) (ext₂ := .port (B1 + 0) 2) (sock₁ := 0) (sock₂ := 2) wf5 hAct6 hTyp6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by intro h; have := (Endpoint.port.inj h).1; omega)
        (by simp [oldEnd]) (by simp only [oldEnd, nativeSignature, Tag.aux, List.length_cons, List.length_nil, beq_self_eq_true, beq_eq_false_iff_ne.mpr (show B1 + 3 ≠ B3 + 3 by omega), Bool.false_eq_true, ↓reduceIte]; rfl) hW5_30_33 hW5_03 (.inl (by simp))).symm,
     (hNet6.symm ▸ contract_hasWire_old hW5_20_10 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).symm,
     hNet6.symm ▸ contract_hasWire_old hW5_20_30 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
     hNet6.symm ▸ contract_hasWire_old hW5_20_30_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
     (hNet6.symm ▸ contract_hasWire_pass (ext₁ := .port (B3 + 1) 2) (ext₂ := .port (B1 + 1) 2) (sock₁ := 1) (sock₂ := 3) wf5 hAct6 hTyp6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by intro h; have := (Endpoint.port.inj h).1; omega)
        (by simp [oldEnd]) (by simp only [oldEnd, nativeSignature, Tag.aux, List.length_cons, List.length_nil, beq_self_eq_true, beq_eq_false_iff_ne.mpr (show B1 + 3 ≠ B3 + 3 by omega), Bool.false_eq_true, ↓reduceIte]; rfl) hW5_31_33 hW5_13 (.inl (by simp))).symm,
     (hNet6.symm ▸ contract_hasWire_old hW5_21_11 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).symm,
     hNet6.symm ▸ contract_hasWire_old hW5_21_31 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
     hNet6.symm ▸ contract_hasWire_old hW5_21_31_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
     hExtAwOut, hReq20_6, hReq21_6, hKeyNe', ⟨hGroupNe.2, hGroupNe.2⟩⟩⟩

private theorem omega_cycle_step {A : Placement} {t : Term} {fs0 : List Frame} {r : RefState}
    {a l₁ b₁ f₁ l₂ b₂ f₂ : Nat} {d₁ d₂ : ResidualRequests.Descriptor} {ext : Endpoint}
    (ct : t.Closed) (tr0 : Trace (RefFire compareRequests) fs0 (refInit A t) r)
    (hOm : HasOmegaLoop r a l₁ b₁ f₁ l₂ b₂ f₂ d₁ d₂ ext) :
    ∃ (fs : List Frame) (r' : RefState) (a' l₁' b₁' f₁' l₂' b₂' f₂' : Nat)
      (d₁' d₂' : ResidualRequests.Descriptor),
      Trace (RefFire compareRequests) fs r r' ∧ fs.length = 6 ∧
      HasOmegaLoop r' a' l₁' b₁' f₁' l₂' b₂' f₂' d₁' d₂' ext := by
  obtain ⟨fs1, r3, B1, B2, tr1, hLen1, hB1Lt, hB2Lt, hB1LtB2, hB1B2, hExtLt, hExtAw,
    hB1, hB2, hN10, hN11, hN13, hN20, hN21, hN22, hN23,
    hW_ext, hW_0b1, hW_1b1, hW_03, hW_13, hW_3b2, hW_20_10, hW_21_11, hW_22_b2, hW_23_b2,
    hW_20_22, hW_20_23, hW_21_22, hW_21_23, hReq13, hReq20, hReq21, hReq22, hReq23⟩ :=
    omega_cycle_half1 ct tr0 hOm
  obtain ⟨fs2, r6, B3, tr2, hLen2, hOm'⟩ :=
    omega_cycle_half2 ct (trace_append tr0 tr1) hB1Lt hB2Lt hB1LtB2 hB1B2 hExtLt hExtAw hOm.groupNe
      hB1 hB2 hN10 hN11 hN13 hN20 hN21 hN22 hN23
      hW_ext hW_0b1 hW_1b1 hW_03 hW_13 hW_3b2 hW_20_10 hW_21_11 hW_22_b2 hW_23_b2
      hW_20_22 hW_20_23 hW_21_22 hW_21_23 hReq13 hReq20 hReq21 hReq22 hReq23
  exact ⟨fs1 ++ fs2, r6, _, _, _, _, _, _, _, _, _, trace_append tr1 tr2, by simp [hLen1, hLen2], hOm'⟩

private theorem infiniteRun_of_positive_steps {α : Type} {R : α → α → Prop} {P : α → Prop} {x₀ : α}
    (h0 : P x₀) (hStep : ∀ x, P x → ∃ n y, 0 < n ∧ Steps R n x y ∧ P y) :
    InfiniteRun R x₀ := by
  have toList : ∀ {n} {x y : α}, Steps R n x y → ∃ l : List α,
      l.length = n ∧ (match l with | [] => x = y | z :: _ => R x z) ∧
      (∀ i (hi : i + 1 < l.length), R l[i] l[i + 1]) ∧
      (∀ (hPos : 0 < l.length), l[l.length - 1] = y) := by
    intro n x y st
    induction st with
    | nil => exact ⟨[], rfl, rfl, (fun _ hi => by cases hi), (fun h => by cases h)⟩
    | @cons a b c m edge rest ih =>
      obtain ⟨l, hLen, hHead, hAdj, hLast⟩ := ih
      refine ⟨b :: l, by simp [hLen], edge, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          cases l with
          | nil => simp at hi
          | cons d ds => simpa using hHead
        | succ j => exact hAdj j (by simpa using hi)
      · intro _
        cases l with
        | nil => simpa using hHead
        | cons d ds => simpa using hLast (by simp)
  let Good (st : α × List α) : Prop :=
    (match st.2 with
     | [] => P st.1
     | y :: ys => R st.1 y ∧ (∀ i (hi : i + 1 < (y :: ys).length), R (y :: ys)[i] (y :: ys)[i + 1]) ∧
                 P ((y :: ys)[ys.length]'(by simp)))
  have hAdv : ∀ st : { p : α × List α // Good p },
      ∃ st' : { p : α × List α // Good p }, R st.val.1 st'.val.1 := by
    rintro ⟨⟨x, l⟩, hG⟩
    cases l with
    | nil =>
      obtain ⟨n, y, hn, steps, hy⟩ := hStep x hG
      obtain ⟨ls, hLen, hHead, hAdj, hLast⟩ := toList steps
      cases ls with
      | nil => simp at hLen; omega
      | cons z zs =>
        have hGood' : Good (z, zs) := by
          cases zs with
          | nil =>
            have hEq : z = y := by simpa using hLast (by simp)
            rwa [hEq]
          | cons w ws =>
            refine ⟨hAdj 0 (by simp), fun i hi => hAdj (i + 1) (by simpa using hi), ?_⟩
            have hEq : (w :: ws)[ws.length] = y := by simpa using hLast (by simp)
            rwa [hEq]
        exact ⟨⟨(z, zs), hGood'⟩, hHead⟩
    | cons z zs =>
      obtain ⟨hXZ, hAdj, hP⟩ := hG
      have hGood' : Good (z, zs) := by
        cases zs with
        | nil => simpa using hP
        | cons w ws =>
          refine ⟨hAdj 0 (by simp), fun i hi => hAdj (i + 1) (by simpa using hi), ?_⟩
          simpa using hP
      exact ⟨⟨(z, zs), hGood'⟩, hXZ⟩
  let seq : Nat → { p : α × List α // Good p } :=
    Nat.rec ⟨(x₀, []), h0⟩ (fun _ st => (hAdv st).choose)
  exact ⟨fun n => (seq n).val.1, rfl, fun n => (hAdv (seq n)).choose_spec⟩

private theorem compile_app_omega_init {f : Term} {A : Placement}
    (cf : f.Closed) (hNoGate : ¬ HasOmegaGate A) :
    ∃ a l₁ b₁ f₁ l₂ b₂ f₂ d₁ d₂,
      HasOmegaLoop (refInit A (.app f omegaTerm)) a l₁ b₁ f₁ l₂ b₂ f₂ d₁ d₂ (.port 1 1) := by
  have hBits : A [.arg] = true ∧ A [.arg, .fn, .body] = true ∧ A [.arg, .arg, .body] = true := by
    unfold HasOmegaGate at hNoGate
    exact Classical.byContradiction (fun h => hNoGate h)
  obtain ⟨hA0, hA1, hA2⟩ := hBits
  let seed : Compiler.Builder := ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩
  let act := A []
  let s1 := (seed.cell (if act then .app else .lapp)).link (.port 0 0) (.port 1 (if act then 2 else 0))
  let fn := Endpoint.port 1 (if act then 0 else 2)
  let afterFn := (Compiler.emit A [.fn] fn s1 f).1
  have hB1 : ∀ z ∈ s1.nodes, z.1 < s1.next := by
    cases h : act <;> simp [s1, h, seed, Compiler.Builder.cell, Compiler.Builder.link]
  obtain ⟨hLeAF, hBAF, _⟩ := emit_nodes_bound A [.fn] fn s1 f hB1
  have hLeAF' : 2 ≤ afterFn.next := hLeAF
  have h1LtB : 1 < afterFn.next := by omega
  let B := afterFn.next
  let a := B
  let l₁ := B + 1
  let b₁ := B + 2
  let f₁ := B + 3
  let l₂ := B + 4
  let b₂ := B + 5
  let f₂ := B + 6
  have hRootEq : (rootFragment A (.app f omegaTerm)).1 =
      (Compiler.emit A [.arg] (.port 1 1) afterFn omegaTerm).1 := rfl
  have hEmitDup : ∀ (p : Source.Addr) (sink : Endpoint) (s : Compiler.Builder),
      A (p ++ [.body]) = true →
      (Compiler.emit A p sink s dupTerm).1 =
        ⟨s.next + 3,
         (s.next + 2, .dupNeg) :: (s.next + 1, .app) :: (s.next, .lam) :: s.nodes,
         (.port (s.next + 2) 2, .port (s.next + 1) 1) ::
         (.port (s.next + 2) 1, .port (s.next + 1) 0) ::
         (.port s.next 1, .port (s.next + 2) 0) ::
         (.port s.next 2, .port (s.next + 1) 2) ::
         (sink, .port s.next 0) :: s.wires⟩ := by
    intro p sink s hAct
    unfold dupTerm
    simp only [Compiler.emit, hAct, ↓reduceIte,
      Compiler.bindTree, Compiler.bindTreeAux, Compiler.binderSinks, Compiler.outerUses,
      Compiler.Builder.cell, Compiler.Builder.link, List.cons_append, List.nil_append,
      List.filterMap_cons, List.filterMap_nil, List.length_cons, List.length_nil,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  have hOmFnEq : (Compiler.emit A [.arg, .fn] (.port B 0) ((afterFn.cell .app).link (.port 1 1) (.port B 2)) dupTerm).1 =
      ⟨B + 4, (f₁, .dupNeg) :: (b₁, .app) :: (l₁, .lam) :: (a, .app) :: afterFn.nodes,
       (.port f₁ 2, .port b₁ 1) :: (.port f₁ 1, .port b₁ 0) :: (.port l₁ 1, .port f₁ 0) ::
       (.port l₁ 2, .port b₁ 2) :: (.port a 0, .port l₁ 0) :: (.port 1 1, .port a 2) :: afterFn.wires⟩ := by
    simpa [Compiler.Builder.cell, Compiler.Builder.link, a, l₁, b₁, f₁, B] using
      hEmitDup [.arg, .fn] (.port B 0) ((afterFn.cell .app).link (.port 1 1) (.port B 2)) hA1
  have hEmitOm : (Compiler.emit A [.arg] (.port 1 1) afterFn omegaTerm).1 =
      ⟨B + 7,
       (f₂, .dupNeg) :: (b₂, .app) :: (l₂, .lam) :: (f₁, .dupNeg) :: (b₁, .app) :: (l₁, .lam) :: (a, .app) :: afterFn.nodes,
       (.port f₂ 2, .port b₂ 1) :: (.port f₂ 1, .port b₂ 0) :: (.port l₂ 1, .port f₂ 0) ::
       (.port l₂ 2, .port b₂ 2) :: (.port a 1, .port l₂ 0) ::
       (.port f₁ 2, .port b₁ 1) :: (.port f₁ 1, .port b₁ 0) :: (.port l₁ 1, .port f₁ 0) ::
       (.port l₁ 2, .port b₁ 2) :: (.port a 0, .port l₁ 0) :: (.port 1 1, .port a 2) :: afterFn.wires⟩ := by
    have hStepOm : (Compiler.emit A [.arg] (.port 1 1) afterFn omegaTerm).1 =
        (Compiler.emit A [.arg, .arg] (.port B 1)
          (Compiler.emit A [.arg, .fn] (.port B 0) ((afterFn.cell .app).link (.port 1 1) (.port B 2)) dupTerm).1 dupTerm).1 := by
      unfold omegaTerm Compiler.emit; simp only [hA0, ↓reduceIte]; rfl
    rw [hStepOm, hOmFnEq]
    simpa [a, l₁, b₁, f₁, l₂, b₂, f₂, B] using
      hEmitDup [.arg, .arg] (.port B 1) _ hA2
  have hNodesEq : (compileRoot A (.app f omegaTerm)).nodes =
      ((f₂, .dupNeg) :: (b₂, .app) :: (l₂, .lam) :: (f₁, .dupNeg) :: (b₁, .app) :: (l₁, .lam) :: (a, .app) :: afterFn.nodes).reverse := by
    change (rootFragment A (.app f omegaTerm)).1.nodes.reverse = _
    rw [hRootEq, hEmitOm]
  have hWiresEq : (compileRoot A (.app f omegaTerm)).wires =
      ((.port f₂ 2, .port b₂ 1) :: (.port f₂ 1, .port b₂ 0) :: (.port l₂ 1, .port f₂ 0) ::
       (.port l₂ 2, .port b₂ 2) :: (.port a 1, .port l₂ 0) ::
       (.port f₁ 2, .port b₁ 1) :: (.port f₁ 1, .port b₁ 0) :: (.port l₁ 1, .port f₁ 0) ::
       (.port l₁ 2, .port b₁ 2) :: (.port a 0, .port l₁ 0) :: (.port 1 1, .port a 2) :: afterFn.wires).reverse := by
    change (rootFragment A (.app f omegaTerm)).1.wires.reverse = _
    rw [hRootEq, hEmitOm]
  have hF1Mem : (f₁, Tag.dupNeg) ∈ (compileRoot A (.app f omegaTerm)).nodes := by
    rw [hNodesEq, List.mem_reverse]; simp
  have hF2Mem : (f₂, Tag.dupNeg) ∈ (compileRoot A (.app f omegaTerm)).nodes := by
    rw [hNodesEq, List.mem_reverse]; simp
  obtain ⟨q₁, hQ1⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain A (.app f omegaTerm) f₁).mpr hF1Mem)
  obtain ⟨q₂, hQ2⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain A (.app f omegaTerm) f₂).mpr hF2Mem)
  have hTruth1 := SourceForkRequests.truth hQ1
  have hTruth2 := SourceForkRequests.truth hQ2
  have hGrp1 : q₁.left ≠ q₁.right := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos hTruth1.nonemptyLeft
    intro hEq; exact hTruth1.separate u hu (hEq ▸ hu)
  have hGrp2 : q₂.left ≠ q₂.right := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos hTruth2.nonemptyLeft
    intro hEq; exact hTruth2.separate u hu (hEq ▸ hu)
  have hOwnerNe : q₁.owner ≠ q₂.owner := by
    obtain ⟨o₁, hL1, _, hO1, _, _, _⟩ := SourceForkRequests.lookup_spec hQ1
    obtain ⟨o₂, hL2, _, hO2, _, _, _⟩ := SourceForkRequests.lookup_spec hQ2
    have hBAF' : ∀ z ∈ afterFn.nodes, z.1 < B := hBAF
    have hNotAF1 : (f₁, Tag.dupNeg) ∉ afterFn.nodes := fun hm => by have := hBAF' _ hm; omega
    have hNotAF2 : (f₂, Tag.dupNeg) ∉ afterFn.nodes := fun hm => by have := hBAF' _ hm; omega
    have hLookTop : ∀ (id : Nat), Compiler.CompiledForks.rootLookup A (.app f omegaTerm) id =
        if (id, Tag.dupNeg) ∈ afterFn.nodes then
          (Compiler.CompiledForks.lookup A id [.fn] fn s1 f).map (fun d => { d with owner := .fn :: d.owner })
        else
          (Compiler.CompiledForks.lookup A id [.arg] (.port 1 1) afterFn omegaTerm).map (fun d => { d with owner := .arg :: d.owner }) := fun _ => rfl
    rw [hLookTop f₁, if_neg hNotAF1] at hL1
    rw [hLookTop f₂, if_neg hNotAF2] at hL2
    obtain ⟨o₁', hL1', hEqO1⟩ := Option.map_eq_some_iff.mp hL1
    obtain ⟨o₂', hL2', hEqO2⟩ := Option.map_eq_some_iff.mp hL2
    let omFn := (Compiler.emit A [.arg, .fn] (.port B 0) ((afterFn.cell .app).link (.port 1 1) (.port B 2)) dupTerm).1
    have hLookOm : ∀ (id : Nat), Compiler.CompiledForks.lookup A id [.arg] (.port 1 1) afterFn omegaTerm =
        if (id, Tag.dupNeg) ∈ omFn.nodes then
          (Compiler.CompiledForks.lookup A id [.arg, .fn] (.port B 0) ((afterFn.cell .app).link (.port 1 1) (.port B 2)) dupTerm).map
            (fun d => { d with owner := .fn :: d.owner })
        else
          (Compiler.CompiledForks.lookup A id [.arg, .arg] (.port B 1) omFn dupTerm).map
            (fun d => { d with owner := .arg :: d.owner }) := by
      intro id; unfold omegaTerm Compiler.CompiledForks.lookup; simp only [hA0, ↓reduceIte]; rfl
    rw [hLookOm f₁] at hL1'
    rw [hLookOm f₂] at hL2'
    have hF1In : (f₁, Tag.dupNeg) ∈ omFn.nodes := by dsimp only [omFn]; rw [hOmFnEq]; simp
    have hF2NotIn : (f₂, Tag.dupNeg) ∉ omFn.nodes := by
      dsimp only [omFn]; rw [hOmFnEq]; simp only [List.mem_cons, Prod.mk.injEq, not_or]
      exact ⟨by omega, by omega, by omega, by omega, hNotAF2⟩
    rw [if_pos hF1In] at hL1'
    rw [if_neg hF2NotIn] at hL2'
    obtain ⟨o₁'', _, hEqO1'⟩ := Option.map_eq_some_iff.mp hL1'
    obtain ⟨o₂'', _, hEqO2'⟩ := Option.map_eq_some_iff.mp hL2'
    rw [hO1, hO2, ← hEqO1, ← hEqO2, ← hEqO1', ← hEqO2']
    intro hEq; cases hEq
  have ctOm : (Term.app f omegaTerm).Closed := ⟨cf, omegaTerm_closed⟩
  have hReq1 : requestAt (refInit A (.app f omegaTerm)) f₁ = some (ResidualRequests.Descriptor.initial q₁) := by
    rw [requestAt_of_refInit ctOm f₁, hQ1]; rfl
  have hReq2 : requestAt (refInit A (.app f omegaTerm)) f₂ = some (ResidualRequests.Descriptor.initial q₂) := by
    rw [requestAt_of_refInit ctOm f₂, hQ2]; rfl
  have hKeyNe : ((ResidualRequests.Descriptor.initial q₁).owner, (ResidualRequests.Descriptor.initial q₁).base.cut) ≠
      ((ResidualRequests.Descriptor.initial q₂).owner, (ResidualRequests.Descriptor.initial q₂).base.cut) := by
    intro hEq
    exact hOwnerNe (GroupedRequestOrigins.History.source.inj (Prod.mk.inj hEq).1)
  refine ⟨a, l₁, b₁, f₁, l₂, b₂, f₂, ResidualRequests.Descriptor.initial q₁, ResidualRequests.Descriptor.initial q₂,
    ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega,
      by omega, by omega, by omega,
      by omega, by omega, by omega⟩,
     by change (a, Tag.app) ∈ (compileRoot A (.app f omegaTerm)).nodes; rw [hNodesEq, List.mem_reverse]; simp,
     by change (l₁, Tag.lam) ∈ (compileRoot A (.app f omegaTerm)).nodes; rw [hNodesEq, List.mem_reverse]; simp,
     by change (b₁, Tag.app) ∈ (compileRoot A (.app f omegaTerm)).nodes; rw [hNodesEq, List.mem_reverse]; simp,
     hF1Mem,
     by change (l₂, Tag.lam) ∈ (compileRoot A (.app f omegaTerm)).nodes; rw [hNodesEq, List.mem_reverse]; simp,
     by change (b₂, Tag.app) ∈ (compileRoot A (.app f omegaTerm)).nodes; rw [hNodesEq, List.mem_reverse]; simp,
     hF2Mem,
     .inl (by change _ ∈ (compileRoot A (.app f omegaTerm)).wires; rw [hWiresEq, List.mem_reverse]; simp),
     .inl (by change _ ∈ (compileRoot A (.app f omegaTerm)).wires; rw [hWiresEq, List.mem_reverse]; simp),
     .inl (by change _ ∈ (compileRoot A (.app f omegaTerm)).wires; rw [hWiresEq, List.mem_reverse]; simp),
     .inl (by change _ ∈ (compileRoot A (.app f omegaTerm)).wires; rw [hWiresEq, List.mem_reverse]; simp),
     .inl (by change _ ∈ (compileRoot A (.app f omegaTerm)).wires; rw [hWiresEq, List.mem_reverse]; simp),
     .inl (by change _ ∈ (compileRoot A (.app f omegaTerm)).wires; rw [hWiresEq, List.mem_reverse]; simp),
     .inl (by change _ ∈ (compileRoot A (.app f omegaTerm)).wires; rw [hWiresEq, List.mem_reverse]; simp),
     .inl (by change _ ∈ (compileRoot A (.app f omegaTerm)).wires; rw [hWiresEq, List.mem_reverse]; simp),
     .inl (by change _ ∈ (compileRoot A (.app f omegaTerm)).wires; rw [hWiresEq, List.mem_reverse]; simp),
     .inl (by change _ ∈ (compileRoot A (.app f omegaTerm)).wires; rw [hWiresEq, List.mem_reverse]; simp),
     .inl (by change _ ∈ (compileRoot A (.app f omegaTerm)).wires; rw [hWiresEq, List.mem_reverse]; simp),
     by simp only [Endpoint.awayList, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
     hReq1, hReq2, hKeyNe, ⟨hGrp1, hGrp2⟩⟩⟩

/-- **HEADLINE THEOREM (Universal Eager-`Ω` All-Schedule Divergence)**:
    for EVERY closed λ-term `f : Term` (including erasing contexts `K I`, `λx. I`, `K (C_2 C_3)`,
    `K (sharedIdTower n)`) and EVERY placement `A : Placement` failing `HasOmegaGate A` (in
    particular optimal-sharing `allAPP`!):
    1. `refInit A (.app f Ω)` admits an explicit infinite `compareRequests` execution (`InfiniteRun`);
    2. EVERY maximal `compareRequests` schedule diverges (`∀ out, MaximalRun ... out → out = none`);
    3. EVERY maximal physical `FrontCopyMachine.implementation` schedule diverges!
    Mathematically explains WHY eager `.app` cannot erase `Ω` via `eraNeg` (`.app` has negative
    principal facing the function, so `eraNeg` arriving at `.app`'s output aux slot 2 is permanently
    inert while `Ω` self-reproduces every 6 steps) and WHY `s8s10-bookkeeping` uses `allLAPP` for
    unconditional neededness `O4`! -/
theorem app_omega_eager_all_diverge {f : Term} {A : Placement}
    (cf : f.Closed) (hNoGate : ¬ HasOmegaGate A) :
    InfiniteRun (RefStep compareRequests) (refInit A (.app f omegaTerm)) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit A (.app f omegaTerm)) out → out = none) ∧
    (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
      (start FrontCopyMachine.implementation A (.app f omegaTerm) ⟨cf, omegaTerm_closed⟩) out →
      out = none) := by
  have ct : (Term.app f omegaTerm).Closed := ⟨cf, omegaTerm_closed⟩
  let P (r : RefState) : Prop :=
    ∃ fs a l₁ b₁ f₁ l₂ b₂ f₂ d₁ d₂,
      Trace (RefFire compareRequests) fs (refInit A (.app f omegaTerm)) r ∧
      HasOmegaLoop r a l₁ b₁ f₁ l₂ b₂ f₂ d₁ d₂ (.port 1 1)
  have hP0 : P (refInit A (.app f omegaTerm)) := by
    obtain ⟨a, l₁, b₁, f₁, l₂, b₂, f₂, d₁, d₂, hOm⟩ := compile_app_omega_init cf hNoGate
    exact ⟨[], a, l₁, b₁, f₁, l₂, b₂, f₂, d₁, d₂, .nil, hOm⟩
  have hStep : ∀ r, P r → ∃ n r', 0 < n ∧ Steps (RefStep compareRequests) n r r' ∧ P r' := by
    rintro r ⟨fs0, a, l₁, b₁, f₁, l₂, b₂, f₂, d₁, d₂, tr0, hOm⟩
    obtain ⟨fs, r', a', l₁', b₁', f₁', l₂', b₂', f₂', d₁', d₂', tr, hLen, hOm'⟩ :=
      omega_cycle_step ct tr0 hOm
    exact ⟨6, r', by decide, hLen ▸ tr.steps, fs0 ++ fs, a', l₁', b₁', f₁', l₂', b₂', f₂', d₁', d₂',
      trace_append tr0 tr, hOm'⟩
  have hInf : InfiniteRun (RefStep compareRequests) (refInit A (.app f omegaTerm)) :=
    infiniteRun_of_positive_steps hP0 hStep
  have hRefNone : ∀ out, MaximalRun (RefStep compareRequests) (refInit A (.app f omegaTerm)) out → out = none := by
    intro out run
    cases run with
    | infinite _ => rfl
    | finite steps term =>
      obtain ⟨fs, tr, hLen⟩ := steps.labels
      have stop : NoActivePair nativeSignature _ := (ref_terminal_iff _ _).mp term
      obtain ⟨_, preSteps⟩ := hInf.prefixOfLength (fs.length + 1)
      obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
      have hLe := (compareRequests_uniform_completion ct tr stop trPre).1
      omega
  refine ⟨hInf, hRefNone, ?_⟩
  intro out run
  cases run with
  | infinite _ => rfl
  | finite steps term =>
    obtain ⟨cs, phys, _⟩ := steps.labels
    obtain ⟨fs, z, tr, _, hRel, _⟩ := ref_trace_of_physical_frontCopy ct phys
    have hTermZ := ref_terminal_of_physical_frontCopy hRel term
    have hBad := hRefNone (some (fs.length, z)) (.finite tr.steps hTermZ)
    cases hBad

/-- **Honest Boundary Theorem (`allAPP` Does NOT Satisfy Unconditional `O4` Expansion Closure)**:
    unlike lazy `allLAPP` (which unconditionally closes `∀ t v, t.Closed → t.NormalFormOf v → O4CertAt allLAPP t v`),
    optimal-sharing `allAPP` FAILS universal `O4` completeness on erasing terms with diverging arguments
    such as `K I Ω` (`kIdOmega.NormalFormOf idTerm`, yet EVERY `allAPP` schedule diverges)! -/
theorem allAPP_not_expansionClosed :
    ¬ (∀ t v, t.Closed → t.NormalFormOf v → O4CertAt allAPP t v) := by
  intro hAll
  obtain ⟨fs, z, tr, stop, _, _⟩ := hAll kIdOmega idTerm kIdOmega_closed kIdOmega_normalFormOf
  have cKI : (Term.app kTerm idTerm).Closed := ⟨kTerm_closed, idTerm_closed⟩
  have hDiv := (app_omega_eager_all_diverge (A := allAPP) cKI (fun h => h ⟨rfl, rfl, rfl⟩)).2.1
  have hBad := hDiv (some (fs.length, z)) (.finite tr.steps ((ref_terminal_iff _ _).mpr stop))
  cases hBad

/-- **Honest Boundary Theorem (No Halting Schedule Exists for `allAPP` on `K I Ω` or `(λx. I) Ω`)**. -/
theorem allAPP_not_universally_complete :
    ¬ (∀ t v, t.Closed → t.NormalFormOf v →
        ∃ out, MaximalRun (RefStep compareRequests) (refInit allAPP t) out ∧ out.isSome = true) := by
  intro hAll
  obtain ⟨out, run, hSome⟩ := hAll lamIdOmega idTerm lamIdOmega_closed lamIdOmega_normalFormOf
  have hDiv := (app_omega_eager_all_diverge (A := allAPP) (show (Term.lam idTerm).Closed by simp [idTerm, Term.Closed, Term.Scoped]) (fun h => h ⟨rfl, rfl, rfl⟩)).2.1
  rw [hDiv out run] at hSome
  cases hSome

private theorem kOmega_prefix_lift {X v : Term} {A A' : Placement} {q : Nat}
    {prefSt : ActionStats} {script : List (Nat × Nat)}
    (cX : X.Closed) (hPlX : ∀ ds, A (.fn :: .arg :: ds) = A' ds)
    (hPref : replayPrefixScript A kIdOmega 6 q script = some prefSt)
    {fsX : List Frame} {zX : RefState}
    (trX : Trace (RefFire compareRequests) fsX (refInit A' X) zX)
    (stopX : NoActivePair nativeSignature zX.net)
    (hObsX : fanObservation.denotes zX v) :
    ∃ fs z φ,
      Trace (RefFire compareRequests) fs (refInit A (.app (.app kTerm X) omegaTerm)) z ∧
      NoActivePair nativeSignature z.net ∧
      actionStats (fs.map Frame.action) =
        ⟨prefSt.steps + (actionStats (fsX.map Frame.action)).steps,
         prefSt.betas + (actionStats (fsX.map Frame.action)).betas,
         prefSt.comms + (actionStats (fsX.map Frame.action)).comms,
         prefSt.anns + (actionStats (fsX.map Frame.action)).anns,
         prefSt.dupApps + (actionStats (fsX.map Frame.action)).dupApps,
         prefSt.lappDups + (actionStats (fsX.map Frame.action)).lappDups,
         prefSt.rotations + (actionStats (fsX.map Frame.action)).rotations⟩ ∧
      PrefixBisim [.fn, .arg] X (.app (.app kTerm X) omegaTerm) A' A zX z φ ∧
      fanObservation.denotes z v := by
  obtain ⟨fs0, r0, tr0, hAv0, hSt0, hQm0, hOnly0, hWP0, hWQ0⟩ :=
    replayPrefixScript_sound (A := A) kIdOmega_closed hPref
  obtain ⟨hEmb0, hRootX⟩ := opaqueEmbed_kOmega_init cX hPlX
  obtain ⟨fs1, r1, φ1, tr1, hActs1, sim1⟩ :=
    opaque_subterm_replay hEmb0 hRootX rfl tr0 hAv0 hQm0 hOnly0 hWP0 hWQ0
  obtain ⟨fs2, z, φ2, tr2, hActs2, sim2⟩ := sim1.trace trX
  have hAll := trace_append tr1 tr2
  have hStop : NoActivePair nativeSignature z.net :=
    noActivePair_of_graphOf_eq sim2.wfR sim2.wfS sim2.graphOf_eq stopX
  have hStAll : actionStats ((fs1 ++ fs2).map Frame.action) =
      ⟨prefSt.steps + (actionStats (fsX.map Frame.action)).steps,
       prefSt.betas + (actionStats (fsX.map Frame.action)).betas,
       prefSt.comms + (actionStats (fsX.map Frame.action)).comms,
       prefSt.anns + (actionStats (fsX.map Frame.action)).anns,
       prefSt.dupApps + (actionStats (fsX.map Frame.action)).dupApps,
       prefSt.lappDups + (actionStats (fsX.map Frame.action)).lappDups,
       prefSt.rotations + (actionStats (fsX.map Frame.action)).rotations⟩ := by
    rw [List.map_append, actionStats_append, hActs1, hSt0, hActs2]
  exact ⟨fs1 ++ fs2, z, φ2, hAll, hStop, hStAll, sim2, (sim2.fanObservation_iff v).mp hObsX⟩


private theorem lamOmPlace_compile_eq (A : Placement) :
    compileRoot (lamOmPlace (A []) (A [.arg]) (A [.arg, .fn, .body]) (A [.arg, .arg, .body])) lamIdOmega =
      compileRoot A lamIdOmega := by
  have hAg : SourcePlacementRecovery.Agrees
      (lamOmPlace (A []) (A [.arg]) (A [.arg, .fn, .body]) (A [.arg, .arg, .body])) A [] lamIdOmega := by
    refine ⟨by simp [lamOmPlace, beqAddrFast], trivial,
      by simp [lamOmPlace, beqAddrFast, beqBranchFast],
      ⟨by simp [lamOmPlace, beqAddrFast, beqBranchFast], trivial, trivial⟩,
      ⟨by simp [lamOmPlace, beqAddrFast, beqBranchFast], trivial, trivial⟩⟩
  simp only [compileRoot, rootFragment, SourcePlacementRecovery.emit_eq lamIdOmega _ _ _ hAg]

/-! ### Section 4A / 4C / 5 (Deferred Parallel Kernel Certificates) -/


private theorem church22_allAPP_cert :
    let ct : (Term.app (church 2) (church 2)).Closed := ⟨church_closed 2, church_closed 2⟩
    let exp : ActionStats := ⟨25, 5, 1, 3, 2, 0, 0⟩
    (∃ fs z, Trace (RefFire compareRequests) fs (refInit allAPP (Term.app (church 2) (church 2))) z ∧
      NoActivePair nativeSignature z.net ∧ actionStats (fs.map Frame.action) = exp ∧
      fanObservation.denotes z (church 4) ∧
      LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) ∧
      ¬ DupPosFree z.net ∧ ((some [true, true] : Option (List Bool)).isSome → ∀ w, ¬ ReadsRoot z.net w)) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP (Term.app (church 2) (church 2))) out →
      ∃ z', out = some (25, z') ∧ actionStats (z'.past.map Frame.action) = exp ∧
        fanObservation.denotes z' (church 4) ∧ LampingNeededCertificate.CoversNeeded ct z'.net (keyAt z')) := by
  have ct : (Term.app (church 2) (church 2)).Closed := ⟨church_closed 2, church_closed 2⟩
  exact certify_script_full (A := allAPP) ct church22_normalFormOf
    scriptC22AppHead 60 ⟨25, 5, 1, 3, 2, 0, 0⟩ true (some [true, true]) church22_allAPP_dec

/-- **Concrete 3-Schedule `O1` Confluence Witness on Optimal-Sharing `allAPP` (`C_2 C_2 → C_4`)**:
    left-first (`selHead`), right-first (`selLast`), and eager-fan-first (`selFanFirst`) schedules
    all terminate in **25 steps** (`5` β, `1` COMM, `3` ANN, `2` `DUP+×APP`, `0` `LAPP×DUP−`) at the
    exact same shared terminal `graphOf` denoting `C_4` under `FrontCopyTerminal.fanObservation`. -/
theorem church22_allAPP_three_schedules_o1 :
    let t := Term.app (church 2) (church 2)
    let exp : ActionStats := ⟨25, 5, 1, 3, 2, 0, 0⟩
    ∃ fs₁ z₁ fs₂ z₂ fs₃ z₃,
      Trace (RefFire compareRequests) fs₁ (refInit allAPP t) z₁ ∧
      Trace (RefFire compareRequests) fs₂ (refInit allAPP t) z₂ ∧
      Trace (RefFire compareRequests) fs₃ (refInit allAPP t) z₃ ∧
      NoActivePair nativeSignature z₁.net ∧
      NoActivePair nativeSignature z₂.net ∧
      NoActivePair nativeSignature z₃.net ∧
      graphOf z₁.net = graphOf z₂.net ∧
      graphOf z₂.net = graphOf z₃.net ∧
      actionStats (fs₁.map Frame.action) = exp ∧
      actionStats (fs₂.map Frame.action) = exp ∧
      actionStats (fs₃.map Frame.action) = exp ∧
      fanObservation.denotes z₁ (church 4) ∧
      fanObservation.denotes z₂ (church 4) ∧
      fanObservation.denotes z₃ (church 4) := by
  have ct : (Term.app (church 2) (church 2)).Closed := ⟨church_closed 2, church_closed 2⟩
  obtain ⟨⟨fs₁, z₁, tr₁, stop₁, st₁, obs₁, _, _⟩, _⟩ := church22_allAPP_cert
  have hRun2 := church22_allAPP_last_dec
  have hRun3 := church22_allAPP_fan_dec
  obtain ⟨⟨g₂, env₂, st₂'⟩, hEq2⟩ := Option.isSome_iff_exists.mp hRun2
  obtain ⟨⟨g₃, env₃, st₃'⟩, hEq3⟩ := Option.isSome_iff_exists.mp hRun3
  obtain ⟨fs₂, z₂, tr₂, _, _, stop₂, _, _⟩ := replayScript_sound ct hEq2
  obtain ⟨fs₃, z₃, tr₃, _, _, stop₃, _, _⟩ := replayScript_sound ct hEq3
  obtain ⟨eq12, stEq12, obsEq12, _⟩ := o1_confluence_allAPP ct tr₁ tr₂ stop₁ stop₂
  obtain ⟨eq23, stEq23, obsEq23, _⟩ := o1_confluence_allAPP ct tr₂ tr₃ stop₂ stop₃
  have st₂ : actionStats (fs₂.map Frame.action) = ⟨25, 5, 1, 3, 2, 0, 0⟩ := stEq12.symm.trans st₁
  have st₃ : actionStats (fs₃.map Frame.action) = ⟨25, 5, 1, 3, 2, 0, 0⟩ := stEq23.symm.trans st₂
  have obs₂ : fanObservation.denotes z₂ (church 4) := (obsEq12 (church 4)).mp obs₁
  have obs₃ : fanObservation.denotes z₃ (church 4) := (obsEq23 (church 4)).mp obs₂
  exact ⟨fs₁, z₁, fs₂, z₂, fs₃, z₃, tr₁, tr₂, tr₃, stop₁, stop₂, stop₃, eq12, eq23,
    st₁, st₂, st₃, obs₁, obs₂, obs₃⟩

private theorem church22_allLAPP_cert :
    let ct : (Term.app (church 2) (church 2)).Closed := ⟨church_closed 2, church_closed 2⟩
    let exp : ActionStats := ⟨47, 6, 2, 6, 0, 5, 10⟩
    (∃ fs z, Trace (RefFire compareRequests) fs (refInit allLAPP (Term.app (church 2) (church 2))) z ∧
      NoActivePair nativeSignature z.net ∧ actionStats (fs.map Frame.action) = exp ∧
      fanObservation.denotes z (church 4) ∧
      LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) ∧
      DupPosFree z.net ∧ ReadsRoot z.net (church 4)) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP (Term.app (church 2) (church 2))) out →
      ∃ z', out = some (47, z') ∧ actionStats (z'.past.map Frame.action) = exp ∧
        fanObservation.denotes z' (church 4) ∧ LampingNeededCertificate.CoversNeeded ct z'.net (keyAt z')) := by
  have ct : (Term.app (church 2) (church 2)).Closed := ⟨church_closed 2, church_closed 2⟩
  exact certify_script_full (A := allLAPP) ct church22_normalFormOf
    scriptC22Lapp 60 ⟨47, 6, 2, 6, 0, 5, 10⟩ false none church22_allLAPP_dec

/-- **Church `C_2 C_2 → C_4`: Exact `allAPP` vs `allLAPP` Agreement & Strict Sharing Cost Advantage**.
    - Agreement: BOTH halt on EVERY `compareRequests` schedule and denote `C_4` under
      `FrontCopyTerminal.fanObservation` and `LampingNeededCertificate.CoversNeeded`;
    - Sharing geometry: `allAPP` produces a genuinely shared normal form (`¬ DupPosFree`, ordinary
      `ReadsRoot` blocked by shared `DUP+`), whereas `allLAPP` unfolds to a `DupPosFree` tree (`ReadsRoot C_4`);
    - Strict cost advantage: `allAPP` (`25` steps, `5` β, `1` COMM, `3` ANN, `2` `DUP+×APP`, `0` `LAPP×DUP−`)
      strictly dominates `allLAPP` (`47` steps, `6` β, `2` COMM, `6` ANN, `0` `DUP+×APP`, `5` `LAPP×DUP−`)! -/
theorem church22_allAPP_vs_allLAPP :
    let t := Term.app (church 2) (church 2)
    let stApp : ActionStats := ⟨25, 5, 1, 3, 2, 0, 0⟩
    let stLapp : ActionStats := ⟨47, 6, 2, 6, 0, 5, 10⟩
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP t) out →
      ∃ z, out = some (25, z) ∧ actionStats (z.past.map Frame.action) = stApp ∧
        fanObservation.denotes z (church 4) ∧ ¬ DupPosFree z.net ∧ ∀ w, ¬ ReadsRoot z.net w) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP t) out →
      ∃ z, out = some (47, z) ∧ actionStats (z.past.map Frame.action) = stLapp ∧
        fanObservation.denotes z (church 4) ∧ DupPosFree z.net ∧ ReadsRoot z.net (church 4)) ∧
    stApp.steps < stLapp.steps ∧ stApp.betas < stLapp.betas ∧
    stApp.comms < stLapp.comms ∧ stApp.anns < stLapp.anns ∧
    0 < stApp.dupApps ∧ stApp.lappDups = 0 ∧ 0 < stLapp.lappDups ∧ stLapp.dupApps = 0 := by
  have ct : (Term.app (church 2) (church 2)).Closed := ⟨church_closed 2, church_closed 2⟩
  obtain ⟨⟨fsA, zA, trA, stopA, _, _, _, hShA⟩, hAllA⟩ := church22_allAPP_cert
  obtain ⟨⟨fsL, zL, trL, stopL, _, _, _, hShL⟩, hAllL⟩ := church22_allLAPP_cert
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, rfl, by decide, rfl⟩
  · intro out run
    obtain ⟨z, rfl, hSt, hObs, _⟩ := hAllA out run
    cases run with
    | finite steps term =>
      obtain ⟨gs, tr', _⟩ := steps.labels
      have stop' := (ref_terminal_iff _ _).mp term
      obtain ⟨_, _, _, _, _, hDP, hRd, _, _⟩ := compareRequests_global_schedule_independence ct trA tr' stopA stop'
      exact ⟨z, rfl, hSt, hObs, fun h => hShA.1 (hDP.mpr h), fun w hw => hShA.2 rfl w ((hRd w).mpr hw)⟩
  · intro out run
    obtain ⟨z, rfl, hSt, hObs, _⟩ := hAllL out run
    cases run with
    | finite steps term =>
      obtain ⟨gs, tr', _⟩ := steps.labels
      have stop' := (ref_terminal_iff _ _).mp term
      obtain ⟨_, _, _, _, _, hDP, hRd, _, _⟩ := compareRequests_global_schedule_independence ct trL tr' stopL stop'
      exact ⟨z, rfl, hSt, hObs, hDP.mp hShL.1, (hRd (church 4)).mp hShL.2⟩

private theorem church32_allAPP_cert :
    let ct : (Term.app (church 3) (church 2)).Closed := ⟨church_closed 3, church_closed 2⟩
    let exp : ActionStats := ⟨40, 8, 2, 6, 4, 0, 0⟩
    (∃ fs z, Trace (RefFire compareRequests) fs (refInit allAPP (Term.app (church 3) (church 2))) z ∧
      NoActivePair nativeSignature z.net ∧ actionStats (fs.map Frame.action) = exp ∧
      fanObservation.denotes z (church 8) ∧
      LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) ∧
      ¬ DupPosFree z.net ∧ ((none : Option (List Bool)).isSome → ∀ w, ¬ ReadsRoot z.net w)) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP (Term.app (church 3) (church 2))) out →
      ∃ z', out = some (40, z') ∧ actionStats (z'.past.map Frame.action) = exp ∧
        fanObservation.denotes z' (church 8) ∧ LampingNeededCertificate.CoversNeeded ct z'.net (keyAt z')) := by
  have ct : (Term.app (church 3) (church 2)).Closed := ⟨church_closed 3, church_closed 2⟩
  exact certify_script_full (A := allAPP) ct church32_normalFormOf
    scriptC32App 90 ⟨40, 8, 2, 6, 4, 0, 0⟩ true none church32_allAPP_dec

private theorem church32_allLAPP_cert :
    let ct : (Term.app (church 3) (church 2)).Closed := ⟨church_closed 3, church_closed 2⟩
    let exp : ActionStats := ⟨114, 14, 6, 18, 0, 16, 22⟩
    (∃ fs z, Trace (RefFire compareRequests) fs (refInit allLAPP (Term.app (church 3) (church 2))) z ∧
      NoActivePair nativeSignature z.net ∧ actionStats (fs.map Frame.action) = exp ∧
      fanObservation.denotes z (church 8) ∧
      LampingNeededCertificate.CoversNeeded ct z.net (keyAt z) ∧
      DupPosFree z.net ∧ ReadsRoot z.net (church 8)) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP (Term.app (church 3) (church 2))) out →
      ∃ z', out = some (114, z') ∧ actionStats (z'.past.map Frame.action) = exp ∧
        fanObservation.denotes z' (church 8) ∧ LampingNeededCertificate.CoversNeeded ct z'.net (keyAt z')) := by
  have ct : (Term.app (church 3) (church 2)).Closed := ⟨church_closed 3, church_closed 2⟩
  exact certify_script_full (A := allLAPP) ct church32_normalFormOf
    scriptC32Lapp 90 ⟨114, 14, 6, 18, 0, 16, 22⟩ false none church32_allLAPP_dec

/-- **Church `C_3 C_2 → C_8`: Exact `allAPP` vs `allLAPP` Agreement & Nearly 3× Sharing Speedup**.
    - Agreement: BOTH halt on EVERY schedule and denote `C_8` under `FrontCopyTerminal.fanObservation`;
    - Strict cost advantage: `allAPP` (`40` steps, `8` β, `2` COMM, `6` ANN, `4` `DUP+×APP`, `0` `LAPP×DUP−`)
      vs `allLAPP` (`114` steps, `14` β, `6` COMM, `18` ANN, `0` `DUP+×APP`, `16` `LAPP×DUP−`)! -/
theorem church32_allAPP_vs_allLAPP :
    let t := Term.app (church 3) (church 2)
    let stApp : ActionStats := ⟨40, 8, 2, 6, 4, 0, 0⟩
    let stLapp : ActionStats := ⟨114, 14, 6, 18, 0, 16, 22⟩
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP t) out →
      ∃ z, out = some (40, z) ∧ actionStats (z.past.map Frame.action) = stApp ∧
        fanObservation.denotes z (church 8) ∧ ¬ DupPosFree z.net) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP t) out →
      ∃ z, out = some (114, z) ∧ actionStats (z.past.map Frame.action) = stLapp ∧
        fanObservation.denotes z (church 8) ∧ DupPosFree z.net ∧ ReadsRoot z.net (church 8)) ∧
    stApp.steps < stLapp.steps ∧ 2 * stApp.steps < stLapp.steps ∧
    stApp.betas < stLapp.betas ∧ stApp.comms < stLapp.comms ∧ stApp.anns < stLapp.anns ∧
    0 < stApp.dupApps ∧ stApp.lappDups = 0 ∧ 0 < stLapp.lappDups := by
  have ct : (Term.app (church 3) (church 2)).Closed := ⟨church_closed 3, church_closed 2⟩
  obtain ⟨⟨fsA, zA, trA, stopA, _, _, _, hShA⟩, hAllA⟩ := church32_allAPP_cert
  obtain ⟨⟨fsL, zL, trL, stopL, _, _, _, hShL⟩, hAllL⟩ := church32_allLAPP_cert
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, rfl, by decide⟩
  · intro out run
    obtain ⟨z, rfl, hSt, hObs, _⟩ := hAllA out run
    cases run with
    | finite steps term =>
      obtain ⟨gs, tr', _⟩ := steps.labels
      have stop' := (ref_terminal_iff _ _).mp term
      obtain ⟨_, _, _, _, _, hDP, _, _, _⟩ := compareRequests_global_schedule_independence ct trA tr' stopA stop'
      exact ⟨z, rfl, hSt, hObs, fun h => hShA.1 (hDP.mpr h)⟩
  · intro out run
    obtain ⟨z, rfl, hSt, hObs, _⟩ := hAllL out run
    cases run with
    | finite steps term =>
      obtain ⟨gs, tr', _⟩ := steps.labels
      have stop' := (ref_terminal_iff _ _).mp term
      obtain ⟨_, _, _, _, _, hDP, hRd, _, _⟩ := compareRequests_global_schedule_independence ct trL tr' stopL stop'
      exact ⟨z, rfl, hSt, hObs, hDP.mp hShL.1, (hRd (church 8)).mp hShL.2⟩


private theorem lamOm_14_halting_check (b0 b1 b2 b3 : Bool) (hGate : ¬ (b1 = true ∧ b2 = true ∧ b3 = true)) :
    (match replayScript (lamOmPlace b0 b1 b2 b3) lamIdOmega (lamOmScript b0 b1 b2 b3) with
     | none => false
     | some (g, _, _) =>
       g.nodes.all (fun x => !isFanTag x.2) && (fReadAt g 10 [] (.pin 0) == some idTerm)) = true := by
  cases b0 <;> cases b1
  · exact lamOm_check_00 b2 b3
  · exact lamOm_check_01 b2 b3 (fun h => hGate ⟨rfl, h⟩)
  · exact lamOm_check_10 b2 b3
  · exact lamOm_check_11 b2 b3 (fun h => hGate ⟨rfl, h⟩)

/-- **HEADLINE THEOREM (`∀ n`, `COMM`-Bearing `commIdChain n` Sharing Cost Separation)**:
    on `commIdChain n = iterWrap ((C_2 C_2) I) n I → I`:
    - BOTH `allAPP` and `allLAPP` halt unconditionally on EVERY schedule at a `FanFree` net reading `I`;
    - `allAPP` uses **`21n + 2` steps** (`9n` β, `n` COMM, `5n` ANN, `2n` `DUP+×APP`, `0` `LAPP×DUP−`);
    - `allLAPP` uses **`47n + 2` steps** (`12n` β, `2n` COMM, `9n` ANN, `0` `DUP+×APP`, `5n` `LAPP×DUP−`, `12n` rot);
    - For every `n ≥ 1`, `allAPP` strictly dominates `allLAPP` on steps, β, COMM, ANN, and `LAPP×DUP−`,
      while exercising `2n > 0` true `DUP+ × APP` sharing interactions! -/
theorem commIdChain_allAPP_vs_allLAPP (n : Nat) :
    let t := commIdChain n
    let stApp : ActionStats := ⟨21 * n + 2, 9 * n, n, 5 * n, 2 * n, 0, 0⟩
    let stLapp : ActionStats := ⟨47 * n + 2, 12 * n, 2 * n, 9 * n, 0, 5 * n, 12 * n⟩
    t.NormalFormOf idTerm ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP t) out →
      ∃ z, out = some (21 * n + 2, z) ∧ actionStats (z.past.map Frame.action) = stApp ∧
        FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP t) out →
      ∃ z, out = some (47 * n + 2, z) ∧ actionStats (z.past.map Frame.action) = stLapp ∧
        FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm) ∧
    (1 ≤ n →
      stApp.steps < stLapp.steps ∧ 2 * stApp.steps < stLapp.steps + 2 ∧
      stApp.betas < stLapp.betas ∧ stApp.comms < stLapp.comms ∧ stApp.anns < stLapp.anns ∧
      0 < stApp.dupApps ∧ stApp.lappDups = 0 ∧ 0 < stLapp.lappDups) := by
  intro t stApp stLapp
  have hApp := iterWrap_prefix_chain (U := commId) (A := allAPP) (B := 15) (q := 0)
    commId_closed commId_reduces_id (fun _ => rfl) rfl commId_app_pref n
  have hLapp := iterWrap_prefix_chain (U := commId) (A := allLAPP) (B := 15) (q := 83)
    commId_closed commId_reduces_id (fun _ => rfl) rfl commId_lapp_pref n
  refine ⟨commIdChain_normalFormOf n, ?_, ?_, ?_⟩
  · intro out run
    obtain ⟨z, hOut, hSt, hFF, hRd, hObs, _⟩ := hApp out run
    exact ⟨z, hOut, by simpa [scaleAddIdStats, stApp] using hSt, hFF, hRd, hObs⟩
  · intro out run
    obtain ⟨z, hOut, hSt, hFF, hRd, hObs, _⟩ := hLapp out run
    exact ⟨z, hOut, by simpa [scaleAddIdStats, stLapp] using hSt, hFF, hRd, hObs⟩
  · intro h1; simp only [stApp, stLapp]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, trivial, by omega⟩

/-- **HEADLINE THEOREM (`∀ n`, `selfDoubleChain n` Sharing Cost Separation)**:
    on `selfDoubleChain n = iterWrap (D (λx. x (x I))) n I → I`:
    - BOTH `allAPP` and `allLAPP` halt unconditionally on EVERY schedule at a `FanFree` net reading `I`;
    - `allAPP` uses **`29n + 2` steps** (`9n` β, `2n` COMM, `8n` ANN, `4n` `DUP+×APP`, `0` `LAPP×DUP−`);
    - `allLAPP` uses **`55n + 2` steps** (`12n` β, `3n` COMM, `12n` ANN, `0` `DUP+×APP`, `7n` `LAPP×DUP−`, `12n` rot);
    - For every `n ≥ 1`, `allAPP` strictly dominates `allLAPP` on steps, β, COMM, ANN, and `LAPP×DUP−`,
      while exercising `4n > 0` true `DUP+ × APP` sharing interactions! -/
theorem selfDoubleChain_allAPP_vs_allLAPP (n : Nat) :
    let t := selfDoubleChain n
    let stApp : ActionStats := ⟨29 * n + 2, 9 * n, 2 * n, 8 * n, 4 * n, 0, 0⟩
    let stLapp : ActionStats := ⟨55 * n + 2, 12 * n, 3 * n, 12 * n, 0, 7 * n, 12 * n⟩
    t.NormalFormOf idTerm ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP t) out →
      ∃ z, out = some (29 * n + 2, z) ∧ actionStats (z.past.map Frame.action) = stApp ∧
        FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP t) out →
      ∃ z, out = some (55 * n + 2, z) ∧ actionStats (z.past.map Frame.action) = stLapp ∧
        FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm) ∧
    (1 ≤ n →
      stApp.steps < stLapp.steps ∧ stApp.betas < stLapp.betas ∧
      stApp.comms < stLapp.comms ∧ stApp.anns < stLapp.anns ∧
      0 < stApp.dupApps ∧ stApp.lappDups = 0 ∧ 0 < stLapp.lappDups) := by
  intro t stApp stLapp
  have hApp := iterWrap_prefix_chain (U := selfDouble) (A := allAPP) (B := 11) (q := 0)
    selfDouble_closed selfDouble_reduces_id (fun _ => rfl) rfl selfDouble_app_pref n
  have hLapp := iterWrap_prefix_chain (U := selfDouble) (A := allLAPP) (B := 11) (q := 13)
    selfDouble_closed selfDouble_reduces_id (fun _ => rfl) rfl selfDouble_lapp_pref n
  refine ⟨selfDoubleChain_normalFormOf n, ?_, ?_, ?_⟩
  · intro out run
    obtain ⟨z, hOut, hSt, hFF, hRd, hObs, _⟩ := hApp out run
    exact ⟨z, hOut, by simpa [scaleAddIdStats, stApp] using hSt, hFF, hRd, hObs⟩
  · intro out run
    obtain ⟨z, hOut, hSt, hFF, hRd, hObs, _⟩ := hLapp out run
    exact ⟨z, hOut, by simpa [scaleAddIdStats, stLapp] using hSt, hFF, hRd, hObs⟩
  · intro h1; simp only [stApp, stLapp]
    exact ⟨by omega, by omega, by omega, by omega, by omega, trivial, by omega⟩

/-- **HEADLINE THEOREM (Honest Erasing-Divergence Boundary on `K I Ω`)**:
    1. `allAPP`: diverges on EVERY native `compareRequests` and physical `FrontCopyMachine.implementation` schedule;
    2. `allLAPP`: halts unconditionally on EVERY schedule in **`17` steps** (`⟨17, 2, 0, 0, 0, 0, 2⟩`) at a
       `FanFree` net reading `idTerm` (via `LAPP × ERANEG` demand-gated erasure!);
    3. `mixedArgGate` (freezing ONLY `[.arg]`): halts unconditionally on EVERY schedule in **`15` steps**
       (`⟨15, 2, 0, 0, 0, 0, 0⟩`), strictly beating `allLAPP` (`15 < 17`) while still safely erasing `Ω`! -/
theorem k_id_omega_allAPP_vs_allLAPP_boundary :
    kIdOmega.NormalFormOf idTerm ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP kIdOmega) out → out = none) ∧
    (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
      (start FrontCopyMachine.implementation allAPP kIdOmega kIdOmega_closed) out → out = none) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP kIdOmega) out →
      ∃ z, out = some (17, z) ∧ actionStats (z.past.map Frame.action) = ⟨17, 2, 0, 0, 0, 0, 2⟩ ∧
        FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit mixedArgGate kIdOmega) out →
      ∃ z, out = some (15, z) ∧ actionStats (z.past.map Frame.action) = ⟨15, 2, 0, 0, 0, 0, 0⟩ ∧
        FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm) := by
  have hDiv := app_omega_eager_all_diverge (A := allAPP) (f := .app kTerm idTerm)
    ⟨kTerm_closed, idTerm_closed⟩ (fun h => h ⟨rfl, rfl, rfl⟩)
  have hIdRun : ∀ (A' : Placement), ∃ fs z,
      Trace (RefFire compareRequests) fs (refInit A' idTerm) z ∧
      NoActivePair nativeSignature z.net ∧
      actionStats (fs.map Frame.action) = ⟨2, 0, 0, 0, 0, 0, 0⟩ ∧
      FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm := by
    intro A'
    have wf0 := compileRoot_wellFormed A' idTerm idTerm_closed
    have hOnly : ∀ m tg, (m, tg) ∈ (refInit A' idTerm).net.nodes → m = 0 ∨ m = 1 := by
      intro m tg hm
      change (m, tg) ∈ [(0, Tag.nfrcNeg), (1, Tag.lam)] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hNode0 : (0, Tag.nfrcNeg) ∈ (refInit A' idTerm).net.nodes := by
      change (0, Tag.nfrcNeg) ∈ ([(0, Tag.nfrcNeg), (1, Tag.lam)] : List (Nat × Tag)); decide
    have hPin0 : (refInit A' idTerm).net.HasWire (.pin 0) (.port 0 1) :=
      .inl (by change _ ∈ ([(.pin 0, .port 0 1), (.port 0 0, .port 1 0), (.port 1 1, .port 1 2)] : List Wire); decide)
    have hBare : BareId (refInit A' idTerm).net 1 (.port 0 0) :=
      ⟨by change (1, Tag.lam) ∈ ([(0, Tag.nfrcNeg), (1, Tag.lam)] : List (Nat × Tag)); decide,
       .inl (by change _ ∈ ([(.pin 0, .port 0 1), (.port 0 0, .port 1 0), (.port 1 1, .port 1 2)] : List Wire); decide),
       .inl (by change _ ∈ ([(.pin 0, .port 0 1), (.port 0 0, .port 1 0), (.port 1 1, .port 1 2)] : List Wire); decide)⟩
    obtain ⟨fs, z, _, tr, hSt, hStop, hFF, hRd, _⟩ := bare_id_nfrc_finish wf0 hNode0 hPin0 hBare hOnly
    exact ⟨fs, z, tr, hStop, hSt, hFF, hRd, (FanFreeReadback.retained_iff z (dupPosFree_of_fanFree hFF) idTerm).mpr hRd⟩
  obtain ⟨fsIL, zIL, trIL, stopIL, hStIL, hFFIL, hRdIL, hObsIL⟩ := hIdRun allLAPP
  obtain ⟨fsIM, zIM, trIM, stopIM, hStIM, hFFIM, hRdIM, hObsIM⟩ := hIdRun allAPP
  obtain ⟨fsL, zL, φL, trL, stopL, hStL, simL, hObsL⟩ :=
    kOmega_prefix_lift (A := allLAPP) (A' := allLAPP) idTerm_closed (fun _ => rfl) kIdOmega_lapp_pref trIL stopIL hObsIL
  obtain ⟨fsM, zM, φM, trM, stopM, hStM, simM, hObsM⟩ :=
    kOmega_prefix_lift (A := mixedArgGate) (A' := allAPP) idTerm_closed (fun _ => rfl) kIdOmega_mixed_pref trIM stopIM hObsIM
  rw [hStIL] at hStL; rw [hStIM] at hStM
  have hFFL : FanFree zL.net := fanFree_of_graphOf_eq simL.graphOf_eq hFFIL
  have hRdL : ReadsRoot zL.net idTerm := (readsRoot_of_graphOf_eq simL.graphOf_eq).mp hRdIL
  have hFFM : FanFree zM.net := fanFree_of_graphOf_eq simM.graphOf_eq hFFIM
  have hRdM : ReadsRoot zM.net idTerm := (readsRoot_of_graphOf_eq simM.graphOf_eq).mp hRdIM
  refine ⟨kIdOmega_normalFormOf, hDiv.2.1, hDiv.2.2, ?_, ?_⟩
  · intro out run
    cases run with
    | finite steps term =>
      obtain ⟨gs, tr', hLen'⟩ := steps.labels
      have stop' := (ref_terminal_iff _ _).mp term
      obtain ⟨_, _, _, hStEq, hFFEq, _, hRdEq, hObsEq, _⟩ :=
        compareRequests_global_schedule_independence kIdOmega_closed trL tr' stopL stop'
      have hStG : actionStats (gs.map Frame.action) = ⟨17, 2, 0, 0, 0, 0, 2⟩ := hStEq.symm.trans hStL
      have hLenG : gs.length = 17 := by simpa [actionStats] using congrArg ActionStats.steps hStG
      exact ⟨_, by rw [← hLen', hLenG], (history_actionStats tr').trans hStG,
        hFFEq.mp hFFL, (hRdEq idTerm).mp hRdL, (hObsEq idTerm).mp hObsL⟩
    | infinite inf =>
      obtain ⟨_, preSteps⟩ := inf.prefixOfLength (fsL.length + 1)
      obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
      have := (compareRequests_uniform_completion kIdOmega_closed trL stopL trPre).1; omega
  · intro out run
    cases run with
    | finite steps term =>
      obtain ⟨gs, tr', hLen'⟩ := steps.labels
      have stop' := (ref_terminal_iff _ _).mp term
      obtain ⟨_, _, _, hStEq, hFFEq, _, hRdEq, hObsEq, _⟩ :=
        compareRequests_global_schedule_independence kIdOmega_closed trM tr' stopM stop'
      have hStG : actionStats (gs.map Frame.action) = ⟨15, 2, 0, 0, 0, 0, 0⟩ := hStEq.symm.trans hStM
      have hLenG : gs.length = 15 := by simpa [actionStats] using congrArg ActionStats.steps hStG
      exact ⟨_, by rw [← hLen', hLenG], (history_actionStats tr').trans hStG,
        hFFEq.mp hFFM, (hRdEq idTerm).mp hRdM, (hObsEq idTerm).mp hObsM⟩
    | infinite inf =>
      obtain ⟨_, preSteps⟩ := inf.prefixOfLength (fsM.length + 1)
      obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
      have := (compareRequests_uniform_completion kIdOmega_closed trM stopM trPre).1; omega

/-- **HEADLINE THEOREM (Complete 16-Placement Dichotomy for `(λx. I) Ω` Over ALL `A : Placement`)**:
    classifies ALL `2^4 = 16` equivalence classes of placements on `lamIdOmega = (λx. I) Ω`
    (14 halting vs 2 diverging):
    - `HasOmegaGate A` → `refInit A lamIdOmega` halts unconditionally on EVERY `compareRequests`
      schedule at a `FanFree` net reading `idTerm` (`ReadsRoot`, `fanObservation`, `CoversNeeded`);
    - `¬ HasOmegaGate A` → `refInit A lamIdOmega` diverges on EVERY native and physical schedule;
    - Exact equivalence: **`HasOmegaGate A ↔ O4CertAt A lamIdOmega idTerm`**! -/
theorem lam_id_omega_complete_16_placement_dichotomy :
    (AffinePlacements.markings lamIdOmega).length = 16 ∧
    (∀ A : Placement,
      (HasOmegaGate A →
        ∀ out, MaximalRun (RefStep compareRequests) (refInit A lamIdOmega) out →
          ∃ n z, out = some (n, z) ∧ FanFree z.net ∧ ReadsRoot z.net idTerm ∧
            fanObservation.denotes z idTerm ∧
            LampingNeededCertificate.CoversNeeded lamIdOmega_closed z.net (keyAt z)) ∧
      (¬ HasOmegaGate A →
        (∀ out, MaximalRun (RefStep compareRequests) (refInit A lamIdOmega) out → out = none) ∧
        (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
          (start FrontCopyMachine.implementation A lamIdOmega lamIdOmega_closed) out → out = none)) ∧
      (HasOmegaGate A ↔ O4CertAt A lamIdOmega idTerm)) := by
  refine ⟨by decide, fun A => ?_⟩
  have hHalt : HasOmegaGate A →
      ∃ fs z, Trace (RefFire compareRequests) fs (refInit A lamIdOmega) z ∧
        NoActivePair nativeSignature z.net ∧ FanFree z.net ∧ ReadsRoot z.net idTerm ∧
        fanObservation.denotes z idTerm ∧
        LampingNeededCertificate.CoversNeeded lamIdOmega_closed z.net (keyAt z) ∧
        ∃ k, FrontCopyTerminal.atFuel z k = some idTerm := by
    intro hGate
    let A0 := lamOmPlace (A []) (A [.arg]) (A [.arg, .fn, .body]) (A [.arg, .arg, .body])
    have hCompEq : compileRoot A0 lamIdOmega = compileRoot A lamIdOmega := lamOmPlace_compile_eq A
    have hInitEq : refInit A0 lamIdOmega = refInit A lamIdOmega := by simp [refInit, hCompEq]
    have hChk := lamOm_14_halting_check (A []) (A [.arg]) (A [.arg, .fn, .body]) (A [.arg, .arg, .body]) hGate
    change (match replayScript A0 lamIdOmega
        (lamOmScript (A []) (A [.arg]) (A [.arg, .fn, .body]) (A [.arg, .arg, .body])) with
      | none => false
      | some (g, _, _) =>
        g.nodes.all (fun x => !isFanTag x.2) && (fReadAt g 10 [] (.pin 0) == some idTerm)) = true at hChk
    cases hRun : replayScript A0 lamIdOmega (lamOmScript (A []) (A [.arg]) (A [.arg, .fn, .body]) (A [.arg, .arg, .body])) with
    | none => rw [hRun] at hChk; cases hChk
    | some res =>
      rcases res with ⟨gZ, envZ, stZ⟩
      rw [hRun] at hChk
      obtain ⟨hNoFanB, hReadB⟩ := Bool.and_eq_true_iff.mp hChk
      obtain ⟨fs, z, tr, hNodesZ, hWiresZ, stop, _, _⟩ := replayScript_sound (A := A0) lamIdOmega_closed hRun
      have wfZ : z.net.WellFormed nativeSignature [.neg] := reference_compiled_wellFormed lamIdOmega_closed tr.steps
      rw [hInitEq] at tr
      have hFF : FanFree z.net := by
        intro id tg hm
        have hNot := List.all_eq_true.mp hNoFanB (id, tg) (hNodesZ.mem_iff.mpr hm)
        cases tg <;> simp [isFanTag] at hNot ⊢
      have hReadZ : Readback.readAt z.net 10 [] (.pin 0) = some idTerm :=
        fReadAt_sound wfZ hNodesZ hWiresZ 10 [] (.pin 0) (beq_iff_eq.mp hReadB)
      have hRd : ReadsRoot z.net idTerm := ⟨10, hReadZ⟩
      have hObs : fanObservation.denotes z idTerm :=
        (FanFreeReadback.retained_iff z (dupPosFree_of_fanFree hFF) idTerm).mpr hRd
      have hCov : LampingNeededCertificate.CoversNeeded lamIdOmega_closed z.net (keyAt z) :=
        coversNeeded_of_dupPosFree_readsRoot lamIdOmega_closed lamIdOmega_normalFormOf tr stop (dupPosFree_of_fanFree hFF) hRd
      have hNeg : ∀ n, (n, Tag.dupNeg) ∈ z.net.nodes → keyAt z n ≠ none := fun n hn =>
        False.elim ((hFF n .dupNeg hn).2 rfl)
      have hKeyed : FrontCopyTerminal.atFuel z 10 = some idTerm := by
        unfold FrontCopyTerminal.atFuel
        rw [FanFreeReadback.finite_read (keyAt z) (dupPosFree_of_fanFree hFF) hNeg]
        exact hReadZ
      exact ⟨fs, z, tr, stop, hFF, hRd, hObs, hCov, 10, hKeyed⟩
  have hDiv : ¬ HasOmegaGate A →
      (∀ out, MaximalRun (RefStep compareRequests) (refInit A lamIdOmega) out → out = none) ∧
      (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
        (start FrontCopyMachine.implementation A lamIdOmega lamIdOmega_closed) out → out = none) := by
    intro hNoGate
    have h := app_omega_eager_all_diverge (A := A) (f := .lam idTerm)
      (by simp [idTerm, Term.Closed, Term.Scoped]) hNoGate
    exact ⟨h.2.1, h.2.2⟩
  refine ⟨?_, hDiv, ?_⟩
  · intro hGate out run
    obtain ⟨fs, z, tr, stop, hFF, hRd, hObs, hCov, _⟩ := hHalt hGate
    cases run with
    | finite steps term =>
      obtain ⟨gs, tr', hLen'⟩ := steps.labels
      have stop' := (ref_terminal_iff _ _).mp term
      obtain ⟨_, _, _, _, hFFEq, _, hRdEq, hObsEq, hCovEq⟩ :=
        compareRequests_global_schedule_independence lamIdOmega_closed tr tr' stop stop'
      exact ⟨_, _, rfl, hFFEq.mp hFF, (hRdEq idTerm).mp hRd, (hObsEq idTerm).mp hObs, hCovEq.mp hCov⟩
    | infinite inf =>
      obtain ⟨_, preSteps⟩ := inf.prefixOfLength (fs.length + 1)
      obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
      have := (compareRequests_uniform_completion lamIdOmega_closed tr stop trPre).1; omega
  · constructor
    · intro hGate
      obtain ⟨fs, z, tr, stop, _, _, hObs, _, hKeyed⟩ := hHalt hGate
      exact ⟨fs, z, tr, stop, hObs, hKeyed⟩
    · rintro ⟨fs, z, tr, stop, _, _⟩
      exact Classical.byContradiction fun hNoGate => by
        have hBad := (hDiv hNoGate).1 (some (fs.length, z)) (.finite tr.steps ((ref_terminal_iff _ _).mpr stop))
        cases hBad

/-- **HEADLINE THEOREM (3-Way Placement Trichotomy on `K (C_2 C_3) Ω → C_9`)**:
    proves simultaneously (with ZERO extra `decide +kernel` beyond `kIdOmega`'s 15+13-step prefixes!):
    1. Purely eager `allAPP`: **diverges** on EVERY native and physical schedule (cannot erase `Ω`);
    2. Purely lazy `allLAPP`: **halts** on EVERY schedule in **`104` steps** (`6` COMM) reading `C_9` (`ReadsRoot`, `fanObservation`);
    3. Mixed `mixedArgGate` (freezing ONLY `[.arg]`): **halts** on EVERY schedule in **`49` steps** (`2` COMM)
       denoting `C_9` (`fanObservation`), strictly dominating BOTH `allAPP` (terminates!) and `allLAPP` (`49 < 104`, `2 < 6` COMM)! -/
theorem k_church23_omega_placement_trichotomy :
    kChurch23Omega.NormalFormOf (church 9) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP kChurch23Omega) out → out = none) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP kChurch23Omega) out →
      ∃ z, out = some (104, z) ∧
        (actionStats (z.past.map Frame.action)).steps = 104 ∧
        (actionStats (z.past.map Frame.action)).comms = 6 ∧
        fanObservation.denotes z (church 9) ∧ ReadsRoot z.net (church 9)) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit mixedArgGate kChurch23Omega) out →
      ∃ z, out = some (49, z) ∧
        (actionStats (z.past.map Frame.action)).steps = 49 ∧
        (actionStats (z.past.map Frame.action)).comms = 2 ∧
        fanObservation.denotes z (church 9) ∧ ¬ DupPosFree z.net ∧ ∀ w, ¬ ReadsRoot z.net w) := by
  have hDiv := (app_omega_eager_all_diverge (A := allAPP) (f := .app kTerm (.app (church 2) (church 3)))
    ⟨kTerm_closed, ⟨church_closed 2, church_closed 3⟩⟩ (fun h => h ⟨rfl, rfl, rfl⟩)).2.1
  have hC23 := church23_allAPP_vs_allLAPP
  have hExC23 : ∀ (e : FrontCopyControls.Marking),
      ∃ fs z, Trace (RefFire compareRequests) fs (refInit e.placement (Term.app (church 2) (church 3))) z ∧
        NoActivePair nativeSignature z.net ∧
        (actionStats (fs.map Frame.action)).steps = e.steps ∧
        (actionStats (fs.map Frame.action)).comms = (if e = .frozen then 6 else 2) ∧
        fanObservation.denotes z (church 9) ∧
        (if e = .frozen then ReadsRoot z.net (church 9) else ¬ DupPosFree z.net ∧ ∀ w, ¬ ReadsRoot z.net w) := by
    intro e
    obtain ⟨h, hVal, hPhys⟩ := GroupedChurchCounterexample.lift_trace
      (B := FrontCopyMachine.implementation) (FrontCopyControls.church_run e)
      (start FrontCopyMachine.implementation e.placement TwoCommReadbackExample.source TwoCommReadbackExample.closed) rfl
    have hTermH : Schedule.Terminal (RunStep FrontCopyMachine.implementation) h := by
      rintro v ⟨c, step⟩
      exact FrontCopyControls.church_terminal e v.val ⟨c, hVal ▸ (step : Fire FrontCopyMachine.machine h.val c v.val)⟩
    obtain ⟨fs, z, tr, _, hRel, _⟩ := ref_trace_of_physical_frontCopy TwoCommReadbackExample.closed hPhys
    have hTermZ := ref_terminal_of_physical_frontCopy hRel hTermH
    have hStopZ := (ref_terminal_iff _ _).mp hTermZ
    obtain ⟨z', hEq, hSt, hCm, hObs, hRd⟩ := (church23_of_frontCopyControls e).1 _ (.finite tr.steps hTermZ)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
    rw [history_actionStats tr] at hSt hCm
    exact ⟨fs, z, tr, hStopZ, hSt, hCm, hObs, hRd⟩
  obtain ⟨fsCL, zCL, trCL, stopCL, hStCL, hCmCL, hObsCL, hRdCL⟩ := hExC23 .frozen
  obtain ⟨fsCE, zCE, trCE, stopCE, hStCE, hCmCE, hObsCE, hRdCE⟩ := hExC23 .eager
  have cC23 : (Term.app (church 2) (church 3)).Closed := ⟨church_closed 2, church_closed 3⟩
  obtain ⟨fsL, zL, φL, trL, stopL, hStL, simL, hObsL⟩ :=
    kOmega_prefix_lift (A := allLAPP) (A' := allLAPP) cC23 (fun _ => rfl)
      kIdOmega_lapp_pref trCL stopCL hObsCL
  obtain ⟨fsM, zM, φM, trM, stopM, hStM, simM, hObsM⟩ :=
    kOmega_prefix_lift (A := mixedArgGate) (A' := allAPP) cC23 (fun _ => rfl)
      kIdOmega_mixed_pref trCE stopCE hObsCE
  have hStepsL : (actionStats (fsL.map Frame.action)).steps = 104 := by
    have := congrArg ActionStats.steps hStL; simp [hStCL, FrontCopyControls.Marking.steps] at this; exact this
  have hCommsL : (actionStats (fsL.map Frame.action)).comms = 6 := by
    have := congrArg ActionStats.comms hStL; simp [hCmCL] at this; exact this
  have hStepsM : (actionStats (fsM.map Frame.action)).steps = 49 := by
    have := congrArg ActionStats.steps hStM; simp [hStCE, FrontCopyControls.Marking.steps] at this; exact this
  have hCommsM : (actionStats (fsM.map Frame.action)).comms = 2 := by
    have := congrArg ActionStats.comms hStM; simp [hCmCE] at this; exact this
  have hRdL : ReadsRoot zL.net (church 9) := (readsRoot_of_graphOf_eq simL.graphOf_eq).mp (by simpa using hRdCL)
  have hShM : ¬ DupPosFree zM.net ∧ ∀ w, ¬ ReadsRoot zM.net w := by
    simp only [reduceCtorEq, ↓reduceIte] at hRdCE
    exact ⟨fun h => hRdCE.1 (dupPosFree_of_graphOf_eq simM.graphOf_eq.symm h),
           fun w hw => hRdCE.2 w ((readsRoot_of_graphOf_eq simM.graphOf_eq).mpr hw)⟩
  refine ⟨kChurch23Omega_normalFormOf, hDiv, ?_, ?_⟩
  · intro out run
    cases run with
    | finite steps term =>
      obtain ⟨gs, tr', hLen'⟩ := steps.labels
      have stop' := (ref_terminal_iff _ _).mp term
      obtain ⟨_, _, _, hStEq, _, _, hRdEq, hObsEq, _⟩ :=
        compareRequests_global_schedule_independence kChurch23Omega_closed trL tr' stopL stop'
      have hStG := (history_actionStats tr').trans hStEq.symm
      have hLenG : gs.length = 104 := by
        have h1 := congrArg ActionStats.steps hStEq
        simpa [actionStats] using h1.symm.trans hStepsL
      exact ⟨_, by rw [← hLen', hLenG], by rw [hStG, hStepsL], by rw [hStG, hCommsL],
        (hObsEq (church 9)).mp hObsL, (hRdEq (church 9)).mp hRdL⟩
    | infinite inf =>
      obtain ⟨_, preSteps⟩ := inf.prefixOfLength (fsL.length + 1)
      obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
      have := (compareRequests_uniform_completion kChurch23Omega_closed trL stopL trPre).1; omega
  · intro out run
    cases run with
    | finite steps term =>
      obtain ⟨gs, tr', hLen'⟩ := steps.labels
      have stop' := (ref_terminal_iff _ _).mp term
      obtain ⟨_, _, _, hStEq, _, hDPEq, hRdEq, hObsEq, _⟩ :=
        compareRequests_global_schedule_independence kChurch23Omega_closed trM tr' stopM stop'
      have hStG := (history_actionStats tr').trans hStEq.symm
      have hLenG : gs.length = 49 := by
        have h1 := congrArg ActionStats.steps hStEq
        simpa [actionStats] using h1.symm.trans hStepsM
      exact ⟨_, by rw [← hLen', hLenG], by rw [hStG, hStepsM], by rw [hStG, hCommsM],
        (hObsEq (church 9)).mp hObsM, fun h => hShM.1 (hDPEq.mpr h), fun w hw => hShM.2 w ((hRdEq w).mpr hw)⟩
    | infinite inf =>
      obtain ⟨_, preSteps⟩ := inf.prefixOfLength (fsM.length + 1)
      obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
      have := (compareRequests_uniform_completion kChurch23Omega_closed trM stopM trPre).1; omega

/-- **GRAND FINALE THEOREM (`∀ n`, Exponential 3-Way Placement Trichotomy on `K (D^n I) Ω → I`)**:
    unifies ALL THREE phenomena of optimal sharing and neededness in ONE parametric `∀ n : Nat` family:
    1. Purely eager **`allAPP`**: **diverges** on EVERY native and physical schedule (for ALL `n`);
    2. Purely lazy **`allLAPP`**: **halts** unconditionally on EVERY schedule, but at **EXPONENTIAL** cost
       **`12·2^n - 6n + 5` steps** (`2^(n+1)` β, `2^n - n - 1` COMM, `3·2^n - 2n - 3` ANN, `2^(n+1) - 2n - 2` `LAPP×DUP−`, `2^(n+1)` rot);
    3. Mixed demand-gated **`mixedArgGate`**: **halts** unconditionally on EVERY schedule at **LINEAR** cost
       **`4n + 15` steps** (`2n + 2` β, **`0` COMM**, `n` ANN, **`0` `LAPP×DUP−`**, **`0` rot**)!
    Strictly dominates BOTH `allAPP` (unconditional termination!) AND `allLAPP` (exponential speedup for all `n ≥ 1`,
    and strict simultaneous dominance on EVERY interaction counter for all `n ≥ 2`)! -/
theorem k_sharedIdTower_omega_grand_trichotomy (n : Nat) :
    let t := kTowerOmega n
    let stMixed : ActionStats := ⟨4 * n + 15, 2 * n + 2, 0, n, 0, 0, 0⟩
    let stLapp : ActionStats :=
      ⟨12 * 2 ^ n - 6 * n + 5, 2 ^ (n + 1), 2 ^ n - n - 1,
       3 * 2 ^ n - 2 * n - 3, 0, 2 ^ (n + 1) - 2 * n - 2, 2 ^ (n + 1)⟩
    t.NormalFormOf idTerm ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allAPP t) out → out = none) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit allLAPP t) out →
      ∃ z, out = some (12 * 2 ^ n - 6 * n + 5, z) ∧ actionStats (z.past.map Frame.action) = stLapp ∧
        FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm) ∧
    (∀ out, MaximalRun (RefStep compareRequests) (refInit mixedArgGate t) out →
      ∃ z, out = some (4 * n + 15, z) ∧ actionStats (z.past.map Frame.action) = stMixed ∧
        FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm) ∧
    (1 ≤ n → stMixed.steps < stLapp.steps) ∧
    (2 ≤ n →
      stMixed.steps < stLapp.steps ∧ stMixed.betas < stLapp.betas ∧
      stMixed.comms < stLapp.comms ∧ stMixed.anns < stLapp.anns ∧
      stMixed.lappDups < stLapp.lappDups ∧ stMixed.rotations < stLapp.rotations) := by
  intro t stMixed stLapp
  have hDiv := (app_omega_eager_all_diverge (A := allAPP) (f := .app kTerm (sharedIdTower n))
    ⟨kTerm_closed, sharedIdTower_closed n⟩ (fun h => h ⟨rfl, rfl, rfl⟩)).2.1
  have hSnoc : ∀ {k} {a b c : RefState}, Steps (RefStep compareRequests) k a b →
      RefStep compareRequests b c → Steps (RefStep compareRequests) (k + 1) a c := by
    intro k a b c st step
    induction st with
    | nil => exact .cons step .nil
    | cons e _ ih => exact .cons e (ih step)
  have hExMax : ∀ (x : RefState), ∃ out, MaximalRun (RefStep compareRequests) x out := by
    intro x
    by_cases hFin : ∃ k y, Steps (RefStep compareRequests) k x y ∧ Schedule.Terminal (RefStep compareRequests) y
    · obtain ⟨k, y, st, tm⟩ := hFin
      exact ⟨some (k, y), .finite st tm⟩
    · have hInf : InfiniteRun (RefStep compareRequests) x := by
        apply infiniteRun_of_positive_steps (P := fun y => ∃ k, Steps (RefStep compareRequests) k x y) ⟨0, .nil⟩
        rintro y ⟨k, st⟩
        have hNotTerm : ¬ Schedule.Terminal (RefStep compareRequests) y := fun tm => hFin ⟨k, y, st, tm⟩
        have hExNext : ∃ z, RefStep compareRequests y z :=
          Classical.byContradiction (fun h => hNotTerm (fun z hz => h ⟨z, hz⟩))
        obtain ⟨z, step⟩ := hExNext
        exact ⟨1, z, Nat.zero_lt_one, .cons step .nil, k + 1, hSnoc st step⟩
      exact ⟨none, .infinite hInf⟩
  have hExTower : ∀ (A' : Placement) (exp : ActionStats),
      (∀ out, MaximalRun (RefStep compareRequests) (refInit A' (sharedIdTower n)) out →
        ∃ z, out = some (exp.steps, z) ∧ actionStats (z.past.map Frame.action) = exp ∧
          FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm) →
      ∃ fs z, Trace (RefFire compareRequests) fs (refInit A' (sharedIdTower n)) z ∧
        NoActivePair nativeSignature z.net ∧ actionStats (fs.map Frame.action) = exp ∧
        FanFree z.net ∧ ReadsRoot z.net idTerm ∧ fanObservation.denotes z idTerm := by
    intro A' exp hAll
    obtain ⟨out, run⟩ := hExMax (refInit A' (sharedIdTower n))
    obtain ⟨z, rfl, hSt, hFF, hRd, hObs⟩ := hAll out run
    cases run with
    | finite steps term =>
      obtain ⟨fs, tr, _⟩ := steps.labels
      exact ⟨fs, z, tr, (ref_terminal_iff _ _).mp term, (history_actionStats tr).symm.trans hSt, hFF, hRd, hObs⟩
  have hGap := sharedIdTower_allAPP_vs_allLAPP_exponential_gap n
  let expL : ActionStats :=
    ⟨12 * 2 ^ n - 6 * n - 10, 2 ^ (n + 1) - 2, 2 ^ n - n - 1,
     3 * 2 ^ n - 2 * n - 3, 0, 2 ^ (n + 1) - 2 * n - 2, 2 ^ (n + 1) - 2⟩
  let expA : ActionStats := ⟨4 * n + 2, 2 * n, 0, n, 0, 0, 0⟩
  obtain ⟨fsTL, zTL, trTL, stopTL, hStTL, hFFTL, hRdTL, hObsTL⟩ := hExTower allLAPP expL hGap.2.2.1
  obtain ⟨fsTA, zTA, trTA, stopTA, hStTA, hFFTA, hRdTA, hObsTA⟩ := hExTower allAPP expA hGap.2.1
  obtain ⟨fsL, zL, φL, trL, stopL, hStL, simL, hObsL⟩ :=
    kOmega_prefix_lift (A := allLAPP) (A' := allLAPP) (sharedIdTower_closed n) (fun _ => rfl)
      kIdOmega_lapp_pref trTL stopTL hObsTL
  obtain ⟨fsM, zM, φM, trM, stopM, hStM, simM, hObsM⟩ :=
    kOmega_prefix_lift (A := mixedArgGate) (A' := allAPP) (sharedIdTower_closed n) (fun _ => rfl)
      kIdOmega_mixed_pref trTA stopTA hObsTA
  have hPow := two_pow_ge_succ n
  have hStLEq : actionStats (fsL.map Frame.action) = stLapp := by
    rw [hStL, hStTL]; simp only [stLapp, expL]; congr 1 <;> (try rw [Nat.pow_succ]) <;> omega
  have hStMEq : actionStats (fsM.map Frame.action) = stMixed := by
    rw [hStM, hStTA]; simp only [stMixed, expA]; congr 1 <;> omega
  have hFFL : FanFree zL.net := fanFree_of_graphOf_eq simL.graphOf_eq hFFTL
  have hRdL : ReadsRoot zL.net idTerm := (readsRoot_of_graphOf_eq simL.graphOf_eq).mp hRdTL
  have hFFM : FanFree zM.net := fanFree_of_graphOf_eq simM.graphOf_eq hFFTA
  have hRdM : ReadsRoot zM.net idTerm := (readsRoot_of_graphOf_eq simM.graphOf_eq).mp hRdTA
  refine ⟨kTowerOmega_normalFormOf n, hDiv, ?_, ?_, ?_, ?_⟩
  · intro out run
    cases run with
    | finite steps term =>
      obtain ⟨gs, tr', hLen'⟩ := steps.labels
      have stop' := (ref_terminal_iff _ _).mp term
      obtain ⟨_, _, _, hStEq, hFFEq, _, hRdEq, hObsEq, _⟩ :=
        compareRequests_global_schedule_independence (kTowerOmega_closed n) trL tr' stopL stop'
      have hStG : actionStats (gs.map Frame.action) = stLapp := hStEq.symm.trans hStLEq
      have hLenG : gs.length = 12 * 2 ^ n - 6 * n + 5 := by
        simpa [actionStats, stLapp] using congrArg ActionStats.steps hStG
      exact ⟨_, by rw [← hLen', hLenG], (history_actionStats tr').trans hStG,
        hFFEq.mp hFFL, (hRdEq idTerm).mp hRdL, (hObsEq idTerm).mp hObsL⟩
    | infinite inf =>
      obtain ⟨_, preSteps⟩ := inf.prefixOfLength (fsL.length + 1)
      obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
      have := (compareRequests_uniform_completion (kTowerOmega_closed n) trL stopL trPre).1; omega
  · intro out run
    cases run with
    | finite steps term =>
      obtain ⟨gs, tr', hLen'⟩ := steps.labels
      have stop' := (ref_terminal_iff _ _).mp term
      obtain ⟨_, _, _, hStEq, hFFEq, _, hRdEq, hObsEq, _⟩ :=
        compareRequests_global_schedule_independence (kTowerOmega_closed n) trM tr' stopM stop'
      have hStG : actionStats (gs.map Frame.action) = stMixed := hStEq.symm.trans hStMEq
      have hLenG : gs.length = 4 * n + 15 := by
        simpa [actionStats, stMixed] using congrArg ActionStats.steps hStG
      exact ⟨_, by rw [← hLen', hLenG], (history_actionStats tr').trans hStG,
        hFFEq.mp hFFM, (hRdEq idTerm).mp hRdM, (hObsEq idTerm).mp hObsM⟩
    | infinite inf =>
      obtain ⟨_, preSteps⟩ := inf.prefixOfLength (fsM.length + 1)
      obtain ⟨pre, trPre, hPreLen⟩ := preSteps.labels
      have := (compareRequests_uniform_completion (kTowerOmega_closed n) trM stopM trPre).1; omega
  · intro h1
    have := hGap.2.2.2.1 h1
    simp only [stMixed, stLapp] at this ⊢; omega
  · intro h2
    have := hGap.2.2.2.2 h2
    simp only [stMixed, stLapp] at this ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by rw [Nat.pow_succ]; omega⟩


end S8S10.PortOrigin.PlacementTrichotomy
