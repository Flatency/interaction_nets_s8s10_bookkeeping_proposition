import S8S10.GeneralPortReference

namespace S8S10.PortOrigin.BilateralPortGeometry

open SocketCausality (Tree)
open ProducerBindingTransport (Key)
open FrozenSocketOrigins (locate)
open GroupedRequestOrigins (route)
open GroupedResidualPins (commPort)
open PortHistoryDecoder (window negatives)
open SourceReportSchedules (Selects)
open PositiveReportSupport (confirmed)

abbrev comm := actionOf .dupPos .dupNeg false
abbrev out (p n : Tree) (s : Nat) := Tree.output comm s p n

/-- Recover the selected positive arm from the principal wire of a negative
    COMM residual. Its slot is relative to the patch. -/
def row (a : Action) (slot : Nat) : Option Bool := do
  guard (a == comm)
  let rhs ← nativeRhs (a.pairing.getD false) a.positive a.negative
  guard (rhs.nodes.lookup slot == some .dupNeg)
  let .pin i ← Readback.mate rhs (.port slot 0) | none
  guard (i < 2)
  return i == 1

theorem row_iff : row a s = some i ↔ a = comm ∧ s = i.toNat := by
  constructor
  · intro hit
    by_cases h : a = comm
    · subst a
      rcases s with _ | (_ | (_ | (_ | s))) <;> cases i <;> first | exact ⟨rfl,rfl⟩ | contradiction
    · obtain ⟨_,off,_⟩ := Option.bind_eq_some_iff.mp hit
      simp [guard,h] at off
  · rintro ⟨rfl,rfl⟩; cases i <;> rfl

/-- Relative slot, old principal pin, and orientation of every auxiliary
    on both sides are calculated from the native rule. -/
theorem wiring (got : row a s = some i) :
    ∃ rhs, nativeRhs (a.pairing.getD false) a.positive a.negative = some rhs ∧
      rhs.nodes.lookup s = some .dupNeg ∧ Readback.mate rhs (.port s 0) = some (.pin i.toNat) ∧
      ∀ j : Bool, Readback.mate rhs (.port s (1+j.toNat)) = some (.port (2+j.toNat) (1+i.toNat)) ∧
        Readback.mate rhs (.port (2+j.toNat) (1+i.toNat)) = some (.port s (1+j.toNat)) := by
  obtain ⟨rfl,rfl⟩ := row_iff.mp got
  cases i <;> exact ⟨_,rfl,rfl,rfl,fun j => by cases j <;> exact ⟨rfl,rfl⟩⟩

/-- The frozen socket fold cannot identify a row as a travelling front.
    It can still identify a copied splitter, which other readers may use. -/
theorem not_front (got : row a s = some i) :
    locate g (.output a s p n) ≠ some (.front obj j q) := by
  intro h
  obtain ⟨_,_,_,bs,_,_,layout,_⟩ := GroupedResidualPins.front_parent h
  obtain ⟨rfl,rfl⟩ := row_iff.mp got
  cases i <;> contradiction

theorem no_window (got : row a s = some i) : window g (p,.output a s l n) = none := by
  let k : Key := (p,.output a s l n)
  have gate : GateOperandFront.decode g k = none := by
    cases hd : GateOperandFront.decode g k with
    | none => rfl
    | some tickets =>
      obtain ⟨d,geo,_⟩ := GateOperandFront.decode_iff.mp hd
      exact (not_front got (GateOperandFront.geometry_iff.mp geo).2.2).elim
  have body : GroupedLambdaSockets.front g k.2 1 = none := by
    cases hd : GroupedLambdaSockets.front g k.2 1 with
    | none => rfl
    | some ax =>
      obtain ⟨o,loc,tail⟩ := Option.bind_eq_some_iff.mp hd
      cases o with
      | object => contradiction
      | front obj j q => exact (not_front got loc).elim
  change window g k = none
  simp [PortHistoryDecoder.window,gate,GroupedLambdaSockets.fromKey,body]

theorem current_mem (p n : Tree) : n ∈ negatives p n := by
  cases p with
  | input => simp [negatives]
  | output a s l r => simp only [negatives]; split <;> simp

/-- A negative COMM residual anywhere in the positive producer history
    prevents every plan. The positive producer may itself have crossed
    arbitrarily many COMM columns. -/
theorem no_plan {k : Key} (mem : Tree.output a s l n ∈ negatives k.1 k.2) (got : row a s = some i) :
    PortHistoryDecoder.decode g k = none := by
  cases dec : PortHistoryDecoder.decode g k with
  | none => rfl
  | some q =>
    have yes := PortHistoryDecoder.domain.mp (Option.isSome_iff_exists.mpr ⟨_,dec⟩) _ mem
    simp [no_window got] at yes

theorem current_no_plan (got : row a s = some i) : PortHistoryDecoder.decode g (p,.output a s l n) = none :=
  no_plan (current_mem p _) got

theorem raw_absent (mem : Tree.output a s l n ∈ negatives k.1 k.2) (got : row a s = some i) :
    ¬ GeneralPortReference.extra t g k xs w :=
  PortHistorySelection.no_decode (no_plan mem got)

/-- On these inputs the union can make exactly the older confirmed choices. -/
theorem combined (mem : Tree.output a s l n ∈ negatives k.1 k.2) (got : row a s = some i) :
    Selects GeneralPortReference.meaning t g k b ↔ Selects SparseReferenceSchedules.meaning t g k b :=
  GeneralPortReference.silent (no_plan mem got)

end S8S10.PortOrigin.BilateralPortGeometry

