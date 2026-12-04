import S8S10.Machine
import S8S10.PortOriginSource

namespace S8S10.PortOrigin.Trace

/-- A fixed choice of two physical principals. The script supplies no pairing bit. -/
structure Move where
  i : Nat
  j : Nat
  a : Tag
  b : Tag
  deriving Repr, DecidableEq

def Move.fire (m : Move) (r : RefState) : RefState :=
  ⟨contract nativeSignature r.net m.i m.j m.a m.b ((nativeRhs false m.a m.b).getD default),
   ⟨r.net,m.i,m.j,actionOf m.a m.b false⟩ :: r.past⟩

private instance (g : Net Tag) (u v : Endpoint) : Decidable (g.HasWire u v) := by
  unfold Net.HasWire
  infer_instance

private instance (g : Net Tag) (i j : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g i j a b) := by
  unfold ActiveAt
  infer_instance

private def Move.Legal (m : Move) (r : RefState) : Prop :=
  ActiveAt nativeSignature r.net m.i m.j m.a m.b ∧
  ¬ (m.a = .dupPos ∧ m.b = .dupNeg) ∧ (nativeRhs false m.a m.b).isSome = true

private instance (m : Move) (r : RefState) : Decidable (m.Legal r) := by
  unfold Move.Legal
  infer_instance

private theorem action_off {a b} (off : ¬ (a = .dupPos ∧ b = .dupNeg)) (v : Bool) :
    actionOf a b v = actionOf a b false := by
  cases a <;> cases b <;> first | rfl | simp_all

private theorem Move.step {m : Move} {r : RefState} (o : Oracle) (h : m.Legal r) :
    RefStep o r (m.fire r) := by
  obtain ⟨active, off, present⟩ := h
  have eq : nativeRhs (o r m.i m.j) m.a m.b = nativeRhs false m.a m.b := by
    cases o r m.i m.j with
    | false => rfl
    | true => exact (oracle_irrelevant_off_fans _ _ off).symm
  have rhs : nativeRhs (o r m.i m.j) m.a m.b = some ((nativeRhs false m.a m.b).getD default) := by
    rw [eq]
    cases v : nativeRhs false m.a m.b with
    | none => simp [v] at present
    | some rhs => rfl
  have step := RefFire.fire (oracle := o) active rhs
  unfold frameOf at step
  rw [action_off off] at step
  exact ⟨_, step⟩

/-- Negative demand with two labelled passive outputs, directly compiled at its principal. -/
def idSeed : Compiler.Builder :=
  ⟨1, [(0,.dupNeg)], [(.port 0 2,.pin 1), (.port 0 1,.pin 0)]⟩

def idStart : RefState :=
  let s := (Compiler.emit allLAPP [] (.port 0 0) idSeed Source.idTerm).1
  ⟨⟨s.nodes.reverse, s.wires.reverse⟩, []⟩

def openStart : RefState := ⟨compileRoot Source.openPlace Source.openSource, []⟩

def idMeet := (Move.mk 1 0 .lam .dupNeg).fire idStart
def openRotated := (Move.mk 1 0 .lapp .nfrcNeg).fire openStart
def openOuterBeta := (Move.mk 2 14 .lam .app).fire openRotated
def openBeforeY := (Move.mk 9 8 .lam .app).fire openOuterBeta
def openBeforeZ := (Move.mk 7 6 .lam .dupNeg).fire openBeforeY
def openMeet := (Move.mk 12 11 .lam .dupNeg).fire openBeforeZ

theorem id_reachable (o : Oracle) :
    Schedule.Steps (RefStep o) 1 idStart idMeet :=
  .cons (Move.step (m := ⟨1,0,.lam,.dupNeg⟩) o (by decide +kernel)) .nil

theorem open_reachable (o : Oracle) :
    Schedule.Steps (RefStep o) 5 openStart openMeet := by
  apply Schedule.Steps.cons (u := openRotated)
    (Move.step (m := ⟨1,0,.lapp,.nfrcNeg⟩) o (by decide +kernel))
  apply Schedule.Steps.cons (u := openOuterBeta)
    (Move.step (m := ⟨2,14,.lam,.app⟩) o (by decide +kernel))
  apply Schedule.Steps.cons (u := openBeforeY)
    (Move.step (m := ⟨9,8,.lam,.app⟩) o (by decide +kernel))
  apply Schedule.Steps.cons (u := openBeforeZ)
    (Move.step (m := ⟨7,6,.lam,.dupNeg⟩) o (by decide +kernel))
  exact .cons (Move.step (m := ⟨12,11,.lam,.dupNeg⟩) o (by decide +kernel)) .nil

theorem id_active : ActiveAt nativeSignature idMeet.net 4 5 .dupPos .dupNeg := by decide +kernel
theorem open_active : ActiveAt nativeSignature openMeet.net 18 23 .dupPos .dupNeg := by decide +kernel

def slot (b : Bool) : Nat := if b then 2 else 1
def index (b : Bool) : Nat := if b then 1 else 0
def idLeaf (b : Bool) : Endpoint := .pin (index b)
def uLeaf (b : Bool) : Endpoint := if b then .port 4 1 else .port 5 2
def xLeaf (b : Bool) : Endpoint := if b then .port 10 1 else .port 10 2

/-- A named auxiliary of the meeting fan is the retained slot of one particular
    LAM-copy event. The fork's original branch wires are checked at compilation,
    immediately before copying, immediately after copying, and at the meeting.
    The LAM bind/body row and the fork branch column in the native grid fix which
    copied LAM and which auxiliary of that LAM reach the specified meeting port. -/
structure CopiedPort (start before after meeting : RefState)
    (lambda fork lamSlot fan copy : Nat) (branch : Bool) (leaf : Endpoint) : Prop where
  sourceLam : (lambda, .lam) ∈ start.net.nodes
  sourceFork : (fork, .dupNeg) ∈ start.net.nodes
  sourceLeaf : start.net.HasWire (.port fork (slot branch)) leaf
  input : ActiveAt nativeSignature before.net lambda fork .lam .dupNeg
  inputLeaf : before.net.HasWire (.port fork (slot branch)) leaf
  transition : after = (Move.mk lambda fork .lam .dupNeg).fire before
  allocatedCopy : copy = before.net.nextId + index branch
  allocatedFront : fan = before.net.nextId + 2 + (lamSlot - 1)
  birthPrincipal : after.net.HasWire (.port copy 0) leaf
  birthGrid : after.net.HasWire (.port copy lamSlot) (.port fan (slot branch))
  retainsCopy : (copy, .lam) ∈ meeting.net.nodes
  retainsPrincipal : meeting.net.HasWire (.port copy 0) leaf
  retainsGrid : meeting.net.HasWire (.port copy lamSlot) (.port fan (slot branch))

theorem id_origins (b : Bool) :
    CopiedPort idStart idStart idMeet idMeet 1 0 1 4 (2 + index b) b (idLeaf b) ∧
    CopiedPort idStart idStart idMeet idMeet 1 0 2 5 (2 + index b) b (idLeaf b) := by
  cases b <;> constructor <;> constructor <;> first | rfl | decide +kernel

theorem open_origins (b : Bool) :
    CopiedPort openStart openBeforeY openBeforeZ openMeet 7 6 1 18 (16 + index b) b (uLeaf b) ∧
    CopiedPort openStart openBeforeZ openMeet openMeet 12 11 2 23 (20 + index b) b (xLeaf b) := by
  cases b <;> constructor <;> constructor <;> first | rfl | decide +kernel

/-- The original wire connects the very two lambda rows used by the two fronts. -/
theorem source_capture :
    openStart.net.HasWire (.port 7 1) (.port 12 2) ∧
    openBeforeY.net.HasWire (.port 7 1) (.port 12 2) ∧
    openBeforeZ.net.HasWire (.port 18 0) (.port 12 2) ∧
    openMeet.net.HasWire (.port 18 0) (.port 23 0) := by decide +kernel

theorem source_identity :
    idStart.net.HasWire (.port 1 1) (.port 1 2) ∧
    idMeet.net.HasWire (.port 4 0) (.port 5 0) := by decide +kernel

private def fanFreeB (g : Net Tag) : Bool :=
  g.nodes.all fun p => g.nodes.all fun n =>
    !(p.2 == .dupPos && n.2 == .dupNeg && decide (g.HasWire (.port p.1 0) (.port n.1 0)))

private theorem fanFree_sound {g : Net Tag} (h : fanFreeB g = true) (i j : Nat) :
    ¬ ActiveAt nativeSignature g i j .dupPos .dupNeg := by
  rintro ⟨_, pos, neg, _, _, wire⟩
  have row := List.all_eq_true.mp h (i,.dupPos) pos
  have entry := List.all_eq_true.mp row (j,.dupNeg) neg
  simp [wire] at entry

/-- All pre-states on the actual recorded prefix lack even an enabled fan/fan pair. -/
def NoEarlierFan (r : RefState) : Prop :=
  ∀ f ∈ r.past, ∀ i j, ¬ ActiveAt nativeSignature f.before i j .dupPos .dupNeg

private theorem noEarlier_of_check {r : RefState}
    (h : r.past.all (fun f => fanFreeB f.before) = true) : NoEarlierFan r :=
  fun f hf => fanFree_sound (List.all_eq_true.mp h f hf)

theorem id_no_earlier : NoEarlierFan idMeet := noEarlier_of_check (by decide +kernel)
theorem open_no_earlier : NoEarlierFan openMeet := noEarlier_of_check (by decide +kernel)

theorem id_wellFormed :
    idStart.net.WellFormed nativeSignature [.neg,.neg] ∧
    idMeet.net.WellFormed nativeSignature [.neg,.neg] := by decide +kernel

theorem open_wellFormed :
    openStart.net.WellFormed nativeSignature [.neg] ∧
    openMeet.net.WellFormed nativeSignature [.neg] := by decide +kernel

def runScript (r : RefState) : List Move → RefState
  | [] => r
  | m :: ms => runScript (m.fire r) ms

def scriptOK (r : RefState) : List Move → Bool
  | [] => true
  | m :: ms => decide (m.Legal r) && scriptOK (m.fire r) ms

theorem script_reachable (o : Oracle) (r : RefState) (ms : List Move)
    (ok : scriptOK r ms = true) :
    Schedule.Steps (RefStep o) ms.length r (runScript r ms) := by
  induction ms generalizing r with
  | nil => exact .nil
  | cons m ms ih =>
    simp only [scriptOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hm, ht⟩ := ok
    exact .cons (Move.step o hm) (ih _ ht)

/-- Contract the redex inside W first and copy λz immediately. The root
    demand and outer substitution then expose λy to its original request. -/
private def reversed : List Move :=
  [⟨9,8,.lam,.app⟩, ⟨12,11,.lam,.dupNeg⟩, ⟨1,0,.lapp,.nfrcNeg⟩,
   ⟨2,18,.lam,.app⟩, ⟨7,6,.lam,.dupNeg⟩]

/-- While the λy copy is postponed, erase the unused z binder front and
    normalize under the outer λh. Both additional interactions allocate cells. -/
private def detour : List Move :=
  [⟨9,8,.lam,.app⟩, ⟨12,11,.lam,.dupNeg⟩, ⟨16,13,.dupPos,.eraNeg⟩,
   ⟨1,0,.lapp,.nfrcNeg⟩, ⟨2,20,.lam,.app⟩, ⟨3,21,.lam,.nfrcNeg⟩,
   ⟨7,6,.lam,.dupNeg⟩]

def openAltMeet := runScript openStart reversed
def openDetourMeet := runScript openStart detour

theorem open_alt_reachable (o : Oracle) :
    Schedule.Steps (RefStep o) 5 openStart openAltMeet :=
  script_reachable o _ reversed (by decide +kernel)

theorem open_detour_reachable (o : Oracle) :
    Schedule.Steps (RefStep o) 7 openStart openDetourMeet :=
  script_reachable o _ detour (by decide +kernel)

theorem open_alt_active : ActiveAt nativeSignature openAltMeet.net 22 17 .dupPos .dupNeg := by
  decide +kernel

theorem open_detour_active : ActiveAt nativeSignature openDetourMeet.net 27 17 .dupPos .dupNeg := by
  decide +kernel

theorem open_alt_no_earlier : NoEarlierFan openAltMeet := noEarlier_of_check (by decide +kernel)
theorem open_detour_no_earlier : NoEarlierFan openDetourMeet := noEarlier_of_check (by decide +kernel)

theorem open_alt_wellFormed : openAltMeet.net.WellFormed nativeSignature [.neg] := by decide +kernel
theorem open_detour_wellFormed : openDetourMeet.net.WellFormed nativeSignature [.neg] := by decide +kernel

/-- Compare ordered frame IDs, not just the final pair or total step count. -/
theorem three_different_histories :
    openMeet.past.map (fun f => (f.positiveId, f.negativeId)) ≠
      openAltMeet.past.map (fun f => (f.positiveId, f.negativeId)) ∧
    openDetourMeet.past.length = 7 ∧ openAltMeet.past.length = 5 ∧ openMeet.past.length = 5 := by
  decide +kernel

end S8S10.PortOrigin.Trace
