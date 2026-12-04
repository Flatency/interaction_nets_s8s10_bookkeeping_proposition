import S8S10.NativeSharingAccess
import S8S10.LampingFanDispatch

namespace S8S10.ClassicalNativeWires

open Lamping AG

/-- The two COMM orientations use the same native patch. AG orders its
    pair by level, whereas the native allocator orders its pair by polarity. -/
inductive Rule where
  | beta | ann | commPositive | commNegative | copyApp | copyLam

def Rule.schema (rule : Rule) (i j : Nat) (order : i < j) : Schema :=
  match rule with
  | .beta => .beta i
  | .ann => .fanCancel i
  | .commPositive | .commNegative => .fanAction .fan i j order
  | .copyApp => .fanAction .app i j order
  | .copyLam => .fanAction .lam i j order

def Rule.tags : Rule → Tag × Tag
  | .beta => (.lam, .app)
  | .copyApp => (.dupPos, .app)
  | .copyLam => (.lam, .dupNeg)
  | _ => (.dupPos, .dupNeg)

def Rule.positiveActive : Rule → Bool
  | .beta | .copyLam | .commNegative => false
  | _ => true

def Rule.bit : Rule → Bool
  | .ann => true
  | _ => false

private def auxNumber : (f : Op) → Aux f → Nat
  | .app, b => (!b).toNat
  | .lam, b | .fan, b => b.toNat
  | .cro, _ | .bra, _ => 0

def slot (f : Op) : Port (.op f) → Nat
  | .inl _ => 0
  | .inr a => 1 + auxNumber f a

private def boundary (s : Schema) (pos : Bool) : s.Frontier → Endpoint
  | .inl a => .pin ((if pos then 0 else 2) + auxNumber s.active a)
  | .inr b => .pin ((if pos then 2 else 0) + auxNumber s.passive b)

private def leftEnd (s : Schema) (pos : Bool) : AG.Endpoint s.left → Endpoint
  | .inl ⟨.inl (), p⟩ => .port (if pos then 0 else 1) (slot s.active p)
  | .inl ⟨.inr (), p⟩ => .port (if pos then 1 else 0) (slot s.passive p)
  | .inr (.inl a) => boundary s pos a
  | .inr (.inr ⟨e, _⟩) => nomatch e

private def wiresEnd (bij : Lamping.Graph.Bij Bool Bool) (front : Bool ⊕ Bool → Endpoint) :
    AG.Endpoint (AG.wires Bool Bool bij) → Endpoint
  | .inl ⟨x, _⟩ | .inr (.inr ⟨x, _⟩) => nomatch x
  | .inr (.inl a) => front a

private def gridEnd (f : Op) (i j : Nat) (swap : Bool) (front : Bool ⊕ Aux f → Endpoint) :
    AG.Endpoint (fanRight f i j) → Endpoint
  | .inl ⟨.inl b, p⟩ => .port ((if swap then 2 else 0) + b.toNat) (slot f p)
  | .inl ⟨.inr a, p⟩ => .port ((if swap then 0 else 2) + auxNumber f a) (slot .fan p)
  | .inr (.inl a) => front a
  | .inr (.inr ⟨e, _⟩) => nomatch e

def Rule.before (rule : Rule) (i j : Nat) (order : i < j) :=
  leftEnd (rule.schema i j order) rule.positiveActive

def Rule.after (rule : Rule) (i j : Nat) (order : i < j) :
    AG.Endpoint (rule.schema i j order).right.net → Endpoint :=
  match rule with
  | .beta => wiresEnd boolFlip (boundary (.beta i) false)
  | .ann => wiresEnd (.refl _) (boundary (.fanCancel i) true)
  | .commPositive => gridEnd .fan i j false (boundary (.fanAction .fan i j order) true)
  | .commNegative => gridEnd .fan i j true (boundary (.fanAction .fan i j order) false)
  | .copyApp => gridEnd .app i j false (boundary (.fanAction .app i j order) true)
  | .copyLam => gridEnd .lam i j false (boundary (.fanAction .lam i j order) false)

/-- The fixed boundary identification is identical on both sides of a cut. -/
theorem frontier (rule : Rule) (i j : Nat) (order : i < j) (a : (rule.schema i j order).Frontier) :
    rule.before i j order (.inr (.inl a)) = rule.after i j order (.inr (.inl a)) := by
  cases rule <;> rfl

/-- All ports of the classical redex have their actual mate in the native
    redex, including the function principal and both variable-binding ports. -/
theorem before_wire (rule : Rule) (i j : Nat) (order : i < j)
    (e : AG.Endpoint (rule.schema i j order).left) :
    Readback.mate (AffineAdminPatch.redex rule.tags.1 rule.tags.2) (rule.before i j order e) =
      some (rule.before i j order ((rule.schema i j order).left.wire e)) := by
  cases rule <;> rcases e with ⟨(_ | _), p⟩ | ((b | b) | ⟨empty, _⟩)
  all_goals first | exact nomatch empty | cases b <;> rfl | rcases p with _ | b <;> first | rfl | cases b <;> rfl

/-- The result uses the mate function of the upstream schema, including a
    transposition of the entire COMM grid when the negative fan is lower. -/
theorem after_wire (rule : Rule) (i j : Nat) (order : i < j)
    (e : AG.Endpoint (rule.schema i j order).right.net) :
    (nativeRhs rule.bit rule.tags.1 rule.tags.2).bind (Readback.mate · (rule.after i j order e)) =
      some (rule.after i j order ((rule.schema i j order).right.net.wire e)) := by
  cases rule <;> rcases e with ⟨node, p⟩ | ((b | b) | ⟨empty, _⟩)
  all_goals first
    | exact nomatch empty
    | cases b <;> rfl
    | rcases node with b | b <;> cases b <;> rcases p with _ | a <;> first | rfl | cases a <;> rfl
    | cases node

private theorem inj_of_nodup {α : Type} [Lamping.Graph.FiniteNames α] (f : α → Endpoint)
    (distinct : (Lamping.Graph.FiniteNames.all.map f).Nodup) : Function.Injective f := by
  have onList (xs : List α) (nodup : (xs.map f).Nodup) {x y : α}
      (hx : x ∈ xs) (hy : y ∈ xs) (same : f x = f y) : x = y := by
    induction xs with
    | nil => cases hx
    | cons head xs ih =>
      obtain ⟨new, rest⟩ := List.nodup_cons.mp nodup
      rcases List.mem_cons.mp hx with rfl | inX <;> rcases List.mem_cons.mp hy with rfl | inY
      · rfl
      · exact (new (List.mem_map.mpr ⟨_,inY,same.symm⟩)).elim
      · exact (new (List.mem_map.mpr ⟨_,inX,same⟩)).elim
      · exact ih rest inX inY
  exact fun x y eq => onList _ distinct (Lamping.Graph.FiniteNames.complete x)
    (Lamping.Graph.FiniteNames.complete y) eq

def physicalPorts (rule : Rule) (net : Net Tag) : List Endpoint :=
  (net.portList nativeSignature (rhsBoundary nativeSignature rule.tags.1 rule.tags.2)).map Prod.fst

private def enumerates (rule : Rule) (i j : Nat) (order : i < j) : Prop :=
  let left := Lamping.Graph.FiniteNames.all.map (rule.before i j order)
  let right := Lamping.Graph.FiniteNames.all.map (rule.after i j order)
  left.Nodup ∧ right.Nodup ∧
    left.Perm (physicalPorts rule (AffineAdminPatch.redex rule.tags.1 rule.tags.2)) ∧
    right.Perm (physicalPorts rule ((nativeRhs rule.bit rule.tags.1 rule.tags.2).getD ⟨[],[]⟩))

set_option maxRecDepth 8192 in
private theorem enumerates_at_zero (rule : Rule) : enumerates rule 0 1 (by decide) := by
  cases rule <;> unfold enumerates <;> decide +kernel

/-- Bijective on all declared native ports. In particular, no extra port of
    the native patch can introduce a route invisible to the classical one. -/
theorem exact_ports (rule : Rule) (i j : Nat) (order : i < j) :
    Function.Injective (rule.before i j order) ∧ Function.Injective (rule.after i j order) ∧
    (Lamping.Graph.FiniteNames.all.map (rule.before i j order)).Perm
      (physicalPorts rule (AffineAdminPatch.redex rule.tags.1 rule.tags.2)) ∧
    (Lamping.Graph.FiniteNames.all.map (rule.after i j order)).Perm
      (physicalPorts rule ((nativeRhs rule.bit rule.tags.1 rule.tags.2).getD ⟨[],[]⟩)) := by
  have enumerated : enumerates rule i j order := by
    have zero := enumerates_at_zero rule
    cases rule <;> exact zero
  exact ⟨inj_of_nodup _ enumerated.1, inj_of_nodup _ enumerated.2.1, enumerated.2.2⟩

/-- The physical wire test reflects as well as preserves each classical
    wire. This applies to the ports inside the patch as well as its boundary. -/
theorem reflects (rule : Rule) (i j : Nat) (order : i < j) :
    (∀ e f, Readback.mate (AffineAdminPatch.redex rule.tags.1 rule.tags.2) (rule.before i j order e) =
      some (rule.before i j order f) ↔ (rule.schema i j order).left.wire e = f) ∧
    (∀ e f, (nativeRhs rule.bit rule.tags.1 rule.tags.2).bind (Readback.mate · (rule.after i j order e)) =
      some (rule.after i j order f) ↔ (rule.schema i j order).right.net.wire e = f) := by
  obtain ⟨left,right,_⟩ := exact_ports rule i j order
  constructor <;> intro e f
  · rw [before_wire, Option.some.injEq]
    exact ⟨fun wire => left wire, congrArg _⟩
  · rw [after_wire, Option.some.injEq]
    exact ⟨fun wire => right wire, congrArg _⟩

structure Oriented where
  rule : Rule
  low : Nat
  high : Nat
  order : low < high

def fanRule (positive negative : Nat) : Oriented :=
  if h : positive < negative then ⟨.commPositive, positive, negative, h⟩ else
  if h : negative < positive then ⟨.commNegative, negative, positive, h⟩ else
  ⟨.ann, positive, positive + 1, Nat.lt_succ_self _⟩

/-- Dispatch before doing the port conversion. No candidate pairing or
    orientation is fed to the conversion. For cancellation only the low
    index occurs in the resulting schema. -/
theorem fan_dispatch (p n : Nat) :
    let r := fanRule p n
    ExposureScheduling.computeControlPairSchema .fan .fan p n =
      some (r.rule.schema r.low r.high r.order, !r.rule.positiveActive) ∧
    r.rule.bit = decide (p = n) := by
  rcases Nat.lt_trichotomy p n with lt | rfl | gt
  · simp [fanRule, lt, Nat.ne_of_lt lt, Rule.schema, Rule.positiveActive, Rule.bit,
      PortOrigin.LampingFanDispatch.forward_rule lt]
  · simp [fanRule, Rule.schema, Rule.positiveActive, Rule.bit, PortOrigin.LampingFanDispatch.equal_rule]
  · simp [fanRule, Nat.not_lt_of_ge (Nat.le_of_lt gt), gt, Nat.ne_of_gt gt, Rule.schema,
      Rule.positiveActive, Rule.bit, PortOrigin.LampingFanDispatch.reverse_rule gt]

theorem fan_support (p n : Nat) (x y : Bool) :
    PortOrigin.Patch.supports (fanRule p n).rule.bit x y = true ↔
      PortOrigin.LampingFanRoutes.Crosses p n x y := by
  rw [(fan_dispatch p n).2]
  exact PortOrigin.LampingFanRoutes.native_support p n x y

end S8S10.ClassicalNativeWires
