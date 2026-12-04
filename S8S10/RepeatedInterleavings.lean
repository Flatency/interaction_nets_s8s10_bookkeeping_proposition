import S8S10.RepeatedMeetings

namespace S8S10.PortOrigin.RepeatedInterleavings

open RepeatedMeetings (input expected)

private def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

private theorem mem_words (w : List Bool) (n : Nat) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

/-- Each symbol advances that call's next step. Three steps belong to each call. -/
def orders : List (List Bool) := (words 6).filter (fun w => w.count true == 3)

theorem mem_orders (w : List Bool) : w ∈ orders ↔ w.length = 6 ∧ w.count true = 3 := by
  simp [orders, mem_words]

theorem twenty_orders : orders.length = 20 ∧ orders.Nodup := by decide

structure PrefixOrder where
  rightCallFirst : Bool
  copyActualFirst : Bool
  deriving Repr, DecidableEq

/-- The two outer calls allocate no cells when they contract, so their order
can be selected independently of the later copying of λx and its actual I.
The latter choice uses the corresponding checked structural-fan setup. -/
def prefixMoves (order : PrefixOrder) : List (Nat × Nat) :=
  let calls := if order.rightCallFirst then [(19,8),(18,6)] else [(18,6),(19,8)]
  (RepeatedMeetings.script false).take 2 ++ calls ++
    ((RepeatedMeetings.script order.copyActualFirst).drop 4).take 13

private structure Call where
  stage : Nat := 0
  app : Nat := 0
  copies : Nat := 0
  deriving Inhabited

private structure Plan where
  next : Nat := 53
  calls : Branches Call := ⟨{}, {}⟩
  moves : List (Nat × Nat) := []

/-- The prefix exposes the two suspended applications (22,23). The two λx
copies and the two I copies occupy (26,27) and (30,31) in allocation order.
A rotation allocates an APP and demand, beta allocates nothing, and copying I
allocates four nodes. Replay checks every proposed pair at its actual pre-state. -/
private def advance (order : PrefixOrder) (p : Plan) (b : Bool) : Plan := Id.run do
  let c := p.calls.get b
  let k := b.toNat
  let (pair, allocated, c') := match c.stage with
    | 0 => ((22 + k, if b then 51 else 48), 2, {c with stage := 1, app := p.next})
    | 1 => (((if order.copyActualFirst then 30 else 26) + k, c.app), 0, {c with stage := 2})
    | _ => (((if order.copyActualFirst then 26 else 30) + k, 38 + k), 4, {c with stage := 3, copies := p.next})
  return ⟨p.next + allocated, if b then ⟨p.calls.first, c'⟩ else ⟨c', p.calls.second⟩,
    pair :: p.moves⟩

private def plan (order : PrefixOrder) (w : List Bool) := w.foldl (advance order) {}

def script (order : PrefixOrder) (w : List Bool) : List (Nat × Nat) :=
  prefixMoves order ++ (plan order w).moves.reverse

def endpoint (order : PrefixOrder) (w : List Bool) : Lineage.State :=
  (Lineage.replay input (script order w)).getD default
def pos (order : PrefixOrder) (w : List Bool) (i : Bool) := ((plan order w).calls.get i).copies + 2
def neg (order : PrefixOrder) (w : List Bool) (i : Bool) := ((plan order w).calls.get i).copies + 3

private instance (g : Net Tag) (i j : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g i j a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

/-- Jointly verify the physical principals and every ordered binder/body mark.
The two ports of each I copy can also be located from the caller's x x sockets. -/
def Ends (order : PrefixOrder) (w : List Bool) (s : Lineage.State) : Prop :=
  ∀ i : Bool,
    ActiveAt nativeSignature s.ref.net (pos order w i) (neg order w i) .dupPos .dupNeg ∧
    ∀ j : Bool,
      let copy := (plan order w).calls.get i |>.copies
      Readback.mate s.ref.net (.port (34 + i.toNat) (RepeatedTrace.useSlot j)) =
        some (.port (copy + j.toNat) 0) ∧
      Readback.mate s.ref.net (.port (pos order w i) (1 + j.toNat)) =
        some (.port (copy + j.toNat) 1) ∧
      Readback.mate s.ref.net (.port (neg order w i) (1 + j.toNat)) =
        some (.port (copy + j.toNat) 2) ∧
      Lineage.atPort input s (pos order w i) j = some (expected .binder i j) ∧
      Lineage.atPort input s (neg order w i) j = some (expected .body i j)

private instance (order : PrefixOrder) (w : List Bool) (s : Lineage.State) : Decidable (Ends order w s) := by
  unfold Ends
  infer_instance

private def check (order : PrefixOrder) (w : List Bool) : Bool :=
  (script order w).length == 23 &&
    (Lineage.replay input (script order w)).any (fun s => decide (Ends order w s))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certificate (order : PrefixOrder) : orders.all (check order) = true := by
  obtain ⟨calls,copies⟩ := order
  cases calls <;> cases copies <;> decide +kernel

/-- All interleavings of the two rotation/beta/I-copy chains, with the order
within each chain fixed. Both final meetings are live in the same state. -/
theorem all_orders (order : PrefixOrder) (w : List Bool) (length : w.length = 6) (right : w.count true = 3) :
    Schedule.Steps (Lineage.Justified input) 23 RepeatedTrace.initial (endpoint order w).ref ∧
    Ends order w (endpoint order w) := by
  have ok := List.all_eq_true.mp (certificate order) w ((mem_orders w).mpr ⟨length, right⟩)
  obtain ⟨size, leaf⟩ := Bool.and_eq_true_iff.mp ok
  have count : (script order w).length = 23 := by simpa using size
  cases h : Lineage.replay input (script order w) with
  | none => simp [h] at leaf
  | some s =>
    have finish : Ends order w s := by simpa [h] using leaf
    have steps := Lineage.replay_justified h
    rw [count] at steps
    simpa [endpoint, h] using And.intro steps finish

theorem all_shuffles (w : List Bool) (length : w.length = 6) (right : w.count true = 3) :
    let order : PrefixOrder := ⟨false, false⟩
    Schedule.Steps (Lineage.Justified input) 23 RepeatedTrace.initial (endpoint order w).ref ∧
    Ends order w (endpoint order w) := all_orders _ w length right

theorem ports (order : PrefixOrder) (w : List Bool) (hw : w ∈ orders) (i j : Bool) :
    Lineage.atPort input (endpoint order w) (pos order w i) j = some (expected .binder i j) ∧
    Lineage.atPort input (endpoint order w) (neg order w i) j = some (expected .body i j) := by
  obtain ⟨len, right⟩ := (mem_orders w).mp hw
  exact (((all_orders order w len right).2 i).2 j).2.2.2

theorem source_marks (order : PrefixOrder) (w : List Bool) (hw : w ∈ orders) (i j : Bool) :
    (Lineage.atPort input (endpoint order w) (pos order w i) j).map Lineage.Port.request =
      RepeatedSource.useMark i j ∧
    (Lineage.atPort input (endpoint order w) (neg order w i) j).map Lineage.Port.request =
      RepeatedSource.useMark i j := by
  obtain ⟨p,n⟩ := ports order w hw i j
  rw [p,n,(RepeatedSource.dynamic_origins i j).2.1]
  exact ⟨rfl,rfl⟩

def schedules : List (List (Nat × Nat)) := [false, true].flatMap fun calls =>
  [false, true].flatMap fun copies => orders.map (script ⟨calls, copies⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem distinct_schedules : schedules.length = 80 ∧ schedules.Nodup := by decide +kernel

theorem includes_original_scripts :
    script ⟨false, false⟩ [true,true,true,false,false,false] = RepeatedMeetings.script false ∧
    script ⟨true, true⟩ [false,false,false,true,true,true] = RepeatedMeetings.script true := by decide

end S8S10.PortOrigin.RepeatedInterleavings
