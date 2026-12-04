import S8S10.GroupedOperandRun
import S8S10.ReplicaOperandContact
import S8S10.DeepForkExample

namespace S8S10.PortOrigin.ReplicaAlternativeOrder

open GroupedOperandExample (source state closed reached port)
open FrontCopyFanHistory (compareRequests)
open DeepForkExample (fireFan)
open Schedule (Steps)
open PropagatedSocket (socket)

def crossing : ReplicaContact.Site :=
  ⟨[.arg], ⟨[.fn],[.fn,.body,.fn,.arg]⟩, ⟨[.fn],[.fn,.body,.arg]⟩,
    ⟨[.arg],[.arg,.body,.arg]⟩, true⟩

def operand (b : Bool) : ReplicaOperandContact.Site := ⟨crossing,b,[.arg,.body],b⟩

def early := fireFan false state 22 35

def frame (bit : Bool) (r : RefState) (p n : Nat) :=
  frameOf (fun _ _ _ => bit) r p n .dupPos .dupNeg

theorem fire (live : HistoryOracle.LiveFan r p n) (answer : o r p n = bit) :
    RefFire o r (frame bit r p n) (fireFan bit r p n) := by
  rw [← answer]
  have patch : nativeRhs (o r p n) .dupPos .dupNeg =
    some ((nativeRhs (o r p n) .dupPos .dupNeg).getD default) := by cases o r p n <;> rfl
  exact RefFire.fire live patch

theorem early_located : ReplicaContact.locate state 22 35 = some crossing := by decide +kernel

theorem early_live : HistoryOracle.LiveFan state 22 35 := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  decide +kernel

theorem early_edge : RefFire compareRequests state (frame false state 22 35) early :=
  fire early_live (ReplicaContact.physical closed reached early_live early_located)

theorem early_reached : Steps (RefStep compareRequests) 12 (refInit allLAPP source) early :=
  reached.snoc ⟨_,early_edge⟩

inductive Event where
  | original (argument : Bool)
  | replica (argument : Bool)
  deriving DecidableEq, Repr

def Event.ids : Event → Nat × Nat
  | .original b => (GroupedOperandExample.pos b, GroupedOperandExample.neg b)
  | .replica b => (if b then 41 else 40, if b then 30 else 31)

/-- The two columns allocated by this COMM have shifted because the older
    two fans are still live. The operand on the negative side is an older node. -/
theorem allocation (b : Bool) :
    (Event.replica b).ids.1 = state.net.nextId + (2 + b.toNat) ∧
    (operand b).variable = [.arg,.body,GroupedOperandExample.child b] := by
  cases b <;> decide +kernel

def Event.Origins (e : Event) (r : RefState) : Prop :=
  match e with
  | .original b =>
    ForkOperandReplay.locate r e.ids.1 e.ids.2 = some [] ∧
      ∀ arm, socket r e.ids.1 .dupPos arm = some (port b arm) ∧
        socket r e.ids.2 .dupNeg arm = some (port b arm)
  | .replica b => ReplicaOperandContact.locate r e.ids.1 e.ids.2 = some (operand b)

def Ready (r : RefState) (e : Event) :=
  HistoryOracle.LiveFan r e.ids.1 e.ids.2 ∧ e.Origins r

theorem Ready.bit (h : Ready r e) (pre : Steps (RefStep o) k (refInit allLAPP source) r) :
    compareRequests r e.ids.1 e.ids.2 = true := by
  cases e with
  | original b => exact (ForkOperandReplay.agreement closed pre h.1 h.2.1).2
  | replica b => exact ReplicaOperandContact.physical closed pre h.1 h.2

def Event.act (e : Event) (r : RefState) := fireFan true r e.ids.1 e.ids.2
def Event.label (e : Event) (r : RefState) := frame true r e.ids.1 e.ids.2

def endpoint (r : RefState) : List Event → RefState
  | [] => r
  | e :: es => endpoint (e.act r) es

def frames (r : RefState) : List Event → List Frame
  | [] => []
  | e :: es => e.label r :: frames (e.act r) es

/-- Producers and both lexical sockets (for the original pair) are recovered
    at the instant each event is chosen in this particular order. -/
def observed (r : RefState) : List Event → Prop
  | [] => True
  | e :: es => Ready r e ∧ observed (e.act r) es

private instance (r : RefState) (p n : Nat) : Decidable (HistoryOracle.LiveFan r p n) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

private instance (e : Event) (r : RefState) : Decidable (e.Origins r) := by
  cases e <;> unfold Event.Origins <;> infer_instance

private instance (r : RefState) (e : Event) : Decidable (Ready r e) := by
  unfold Ready
  infer_instance

private def check (r : RefState) : List Event → Bool
  | [] => true
  | e :: es => decide (Ready r e) && check (e.act r) es

private theorem checked (r : RefState) (es : List Event) : check r es = true ↔ observed r es := by
  induction es generalizing r with
  | nil => simp [check,observed]
  | cons e es ih => simp [check,observed,ih]

open Event (original replica)

def orders : List (List Event) :=
  [[original true, replica true, original false, replica false],
   [original true, original false, replica true, replica false],
   [original true, original false, replica false, replica true],
   [original false, replica false, original true, replica true],
   [original false, original true, replica false, replica true],
   [original false, original true, replica true, replica false]]

/-- Each old ANN connects the fresh column to the matching operand principal. -/
theorem enabled (b : Bool) :
    ¬ HistoryOracle.LiveFan early (replica b).ids.1 (replica b).ids.2 ∧
    HistoryOracle.LiveFan ((original b).act early) (replica b).ids.1 (replica b).ids.2 := by
  cases b <;> decide +kernel

private theorem certificate : orders.all (check early) = true := by decide +kernel

private theorem take_observed (ok : observed r es) (k : Nat) : observed r (es.take k) := by
  induction es generalizing r k with
  | nil => simp [observed]
  | cons e es ih =>
    cases k with
    | zero => trivial
    | succ k => exact ⟨ok.1,ih ok.2 k⟩

private theorem run (pre : Steps (RefStep compareRequests) k (refInit allLAPP source) r)
    (ok : observed r es) :
    Schedule.Trace (RefFire compareRequests) (frames r es) r (endpoint r es) := by
  induction es generalizing r k with
  | nil => exact .nil
  | cons e es ih =>
    have edge : RefFire compareRequests r (e.label r) (e.act r) := fire ok.1.1 (ok.1.bit pre)
    exact .cons edge (ih (pre.snoc ⟨_,edge⟩) ok.2)

/-- All six interleavings of the two old/new pairs and their prefixes recover
    the stated producers and sockets at the actual instant of contraction. -/
theorem all_orders (es : List Event) (order : es ∈ orders) (k : Nat) :
    observed early (es.take k) ∧ Schedule.Trace (RefFire compareRequests)
      (frames early (es.take k)) early (endpoint early (es.take k)) := by
  have full := (checked early es).mp (List.all_eq_true.mp certificate es order)
  exact ⟨take_observed full k,run early_reached (take_observed full k)⟩

def mixed : List Event := [original true,replica true,original false,replica false]

theorem mixed_schedule :
    observed early mixed ∧ Schedule.Trace (RefFire compareRequests)
      (frame false state 22 35 :: frames early mixed) state (endpoint early mixed) := by
  obtain ⟨seen,path⟩ := all_orders mixed (by decide) 4
  exact ⟨seen,.cons early_edge path⟩

def canonical := Nat.repeat (ReferenceDriver.tick compareRequests) 16 (refInit allLAPP source)

private def names : RepresentativeFire.Names :=
  let same : RepresentativeFire.Names := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  (same.adjust 38 36).adjust 39 37

private def sameTables (es : List Event) :=
  let g := (endpoint early es).net.renameNodes names.name
  decide (g.nodes.Perm canonical.net.nodes ∧ g.wires.Perm canonical.net.wires)

/-- The six interleavings reach the canonical step-16 net up to a single
    renaming of fresh addresses, with each slot and interface pin preserved. -/
theorem same_graph (es : List Event) (order : es ∈ orders) :
    graphOf (endpoint early es).net = graphOf canonical.net := by
  have all : orders.all sameTables = true := by decide +kernel
  have tables := of_decide_eq_true (List.all_eq_true.mp all es order)
  refine (graphOf_rename _ names.name names.undo names.left names.right).trans ?_
  exact Quot.sound (.order tables.1 tables.2)

end S8S10.PortOrigin.ReplicaAlternativeOrder
