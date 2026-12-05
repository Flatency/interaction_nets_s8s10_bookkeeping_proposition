import S8S10.NativeKeyedBetaLeaf
import S8S10.NativeRetainedFanKeyStability
import S8S10.ContractWellFormed
import S8S10.PassiveReadNormal

namespace S8S10.PortOrigin.NativeKeyedExteriorRead
open NativeBalancedFanRead (rawMove rawRead)
open NativeReadCorridorTransfer (Children)
open NativeKeyedBetaLeaf (ReadSafe)

/-- Inspect only old wire targets and old stack-sensitive reader moves.
Neither retired node is consulted anywhere in this finite read tree.
No condition mentions the installed net, its keys, or its read result. -/
def Uninspected [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat) :
    Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_ => True
  | k+1,ctx,e =>
    (∀ n s, Readback.mate g e = some (.port n s) → n ≠ i ∧ n ≠ j) ∧
    let (v,next) := rawMove g key e ctx
    match v with
    | .abstraction n => Uninspected g key i j k next (.port n 2)
    | .application f a => Uninspected g key i j k next f ∧ Uninspected g key i j k next a
    | .follow q => Uninspected g key i j k next q
    | _ => True

private theorem children_away [DecidableEq K] {key : Nat → Tag → K}
    (head : ∀ n s, Readback.mate g e = some (.port n s) → n ≠ i ∧ n ≠ j) :
    Children (fun q => q.away i j) (rawMove g key e ctx).1 := by
  cases mate : Readback.mate g e with
  | none => simp [rawMove,mate,Children]
  | some ep => cases ep with
    | pin => simp [rawMove,mate,Children]
    | port n s =>
      have away := head n s mate
      cases lab : Readback.label g n with
      | none => simp [rawMove,mate,lab,NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify,Children]
      | some tag =>
        cases tag <;> rcases s with _|_|_|s <;>
          simp only [rawMove,mate,lab,Option.map_some,NativeBalancedFanRead.action,
            NativeOrdinaryComponentRead.classify,Children] <;>
          first | exact away | exact ⟨away,away⟩ | trivial | skip
        cases ctx (key n .dupPos) with
        | nil => trivial
        | cons b tail => cases b <;> exact away

/-- The exterior clauses of the existing beta support predicate follow
from old node exclusion; they are not additional root-domain assumptions. -/
theorem safe_of_uninspected [DecidableEq K] {key : Nat → Tag → K}
    (safe : Uninspected g key i j fuel ctx e) : ReadSafe g key i j fuel ctx e := by
  induction fuel generalizing ctx e with
  | zero => trivial
  | succ k ih =>
    have children := children_away (key := key) (ctx := ctx) safe.1
    refine ⟨safe.1,?_⟩
    obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [mv,Children] at children ⊢ <;>
      simp only [Uninspected,mv] at safe
    case abstraction => exact ⟨children,ih safe.2⟩
    case application => exact ⟨⟨children.1,ih safe.2.1⟩,⟨children.2,ih safe.2.2⟩⟩
    case follow => exact ⟨children,ih safe.2⟩

private theorem seen [DecidableEq K] {key : Nat → Tag → K}
    (hit : rawRead g key (k+1) env ctx e = some t) :
    ∃ n s tag, Readback.mate g e = some (.port n s) ∧ Readback.label g n = some tag := by
  have used : (rawMove g key e ctx).1 ≠ .stuck := by
    intro h
    obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    rw [mv] at h
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,mv,h] at hit
    contradiction
  cases mate : Readback.mate g e with
  | none => exact (used (by simp [rawMove,mate])).elim
  | some ep => cases ep with
    | pin => exact (used (by simp [rawMove,mate])).elim
    | port n s => cases lab : Readback.label g n with
      | some tag => exact ⟨n,s,tag,rfl,lab⟩
      | none => exact (used (by simp [rawMove,mate,lab,NativeBalancedFanRead.action,
          NativeOrdinaryComponentRead.classify])).elim

/-- Generalize exterior operand transport to any actual valid RHS.
Each post wire is an actual retained wire of contract; every inspected
resident keeps its label and supplied key. No target-read premise is used. -/
theorem contract_forward [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j a b)
    (valid : ValidRHS nativeSignature a b rhs)
    (keys : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (safe : ReadSafe g key i j fuel ctx e) (away : e.away i j)
    (hit : rawRead g key fuel env ctx e = some t) :
    rawRead (contract nativeSignature g i j a b rhs) nextKey fuel env ctx e = some t := by
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (contract_wellFormed wf live valid)
  induction fuel generalizing env ctx e t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨n,s,tag,mate,label⟩ := seen hit
    have outside := safe.1 n s mate
    have node := PassiveReadNormal.label_live label
    have wire := PassiveReadNormal.mate_wire mate
    have retained : (contract nativeSignature g i j a b rhs).HasWire e (.port n s) :=
      wire.elim (fun w => .inl (contract_retains_wire w away outside))
        (fun w => .inr (contract_retains_wire w outside away))
    have newMate := ReadbackSockets.mate_of_wire rh retained
    have newLabel := ReadbackSockets.label_of_mem rh (contract_retains_node node outside.1 outside.2)
    have same : rawMove (contract nativeSignature g i j a b rhs) nextKey e ctx = rawMove g key e ctx := by
      simp only [rawMove,newMate,newLabel,mate,label,Option.map_some,← keys n tag node outside.1 outside.2]
    obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [rawRead,NativeBalancedFanRead.decode.eq_2,same,mv] at hit ⊢ <;>
      simp only [ReadSafe,mv] at safe
    case stuck => contradiction
    case binder => exact hit
    case abstraction =>
      obtain ⟨b,old,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp only [ih safe.2.2 safe.2.1 old,Option.map_some]
    case application =>
      obtain ⟨f,fn,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨a,arg,rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [ih safe.2.1.2 safe.2.1.1 fn,ih safe.2.2.2 safe.2.2.1 arg,Option.bind_some,Option.map_some]
    case follow => exact ih safe.2.2 safe.2.1 hit

/-- Any actual native firing, hence ANN and COMM of either front shape,
preserves an old root read which never inspects either retired node.
Retained keys are derived from the real history, without a fan Gate. -/
theorem fire_forward (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f u)
    (safe : Uninspected r.net (NativeRetainedFanNames.labelKey r)
      f.positiveId f.negativeId fuel ctx (.pin 0))
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) :
    rawRead u.net (NativeRetainedFanNames.labelKey u) fuel [] ctx (.pin 0) = some t := by
  have keys := NativeRetainedFanNames.retained_labelKeys fire
  have support := safe_of_uninspected safe
  cases fire with
  | @fire i j a b rhs active rule =>
    exact contract_forward wf active (nativeRhs_valid _ _ _ _ rule) keys support (by trivial) hit
end S8S10.PortOrigin.NativeKeyedExteriorRead
