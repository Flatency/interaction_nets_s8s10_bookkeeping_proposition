import S8S10.NativeKeyedObservedKeys

namespace S8S10.PortOrigin.NativeKeyedObservedKeys
open NativeBalancedFanRead (rawMove rawRead)
open NativeKeyedBetaBody (Compatible)

/-- An ordinary visible layer cannot be a positive-principal stack test.
The actual keyed move has exactly that layer, whatever its incoming stack. -/
theorem ordinary_layer [DecidableEq K] {key : Nat → Tag → K}
    (visible : DemandTransparentRead.view g e ≠ .stuck) :
    headKeys g key e = [] ∧ (rawMove g key e ctx).1 = DemandTransparentRead.view g e := by
  cases mate : Readback.mate g e with
  | none => exact (visible (by simp [DemandTransparentRead.view,Readback.view,mate])).elim
  | some ep => cases ep with
    | pin => exact (visible (by simp [DemandTransparentRead.view,Readback.view,mate])).elim
    | port n s =>
      cases label : Readback.label g n with
      | none =>
        rcases s with _|_|_|s <;> exact (visible (by simp only [DemandTransparentRead.view,Readback.view,mate,label]; rfl)).elim
      | some tag =>
        cases tag <;> rcases s with _|_|_|s <;>
          first
          | exact (visible (by simp only [DemandTransparentRead.view,Readback.view,mate,label]; rfl)).elim
          | (constructor <;> simp only [headKeys,rawMove,mate,label,Option.map_some,
              NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify,
              DemandTransparentRead.view,Readback.view] <;> rfl)

/-- Any successful ordinary local operand read has empty dynamic key
footprint for every incoming keyed stack. The whole net/root need not be
ordinarily readable. Only the old local read is used. -/
theorem ordinary_unobserved [DecidableEq K] {key : Nat → Tag → K}
    (hit : DemandTransparentRead.readAt g fuel env e = some t) :
    observed g key fuel ctx e = [] := by
  induction fuel generalizing env e t ctx with
  | zero => contradiction
  | succ k ih =>
    have visible : DemandTransparentRead.view g e ≠ .stuck := by
      intro no
      simp only [DemandTransparentRead.readAt,no] at hit
      contradiction
    have pair := ordinary_layer (key := key) (ctx := ctx) visible
    obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    have layer : DemandTransparentRead.view g e = v := by simpa only [step] using pair.2.symm
    cases v <;> simp only [DemandTransparentRead.readAt,layer] at hit
    all_goals simp only [observed,step,pair.1,List.nil_append]
    case abstraction =>
      obtain ⟨b,read,_⟩ := Option.map_eq_some_iff.mp hit
      exact ih read
    case application =>
      obtain ⟨f,rf,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨a,ra,_⟩ := Option.map_eq_some_iff.mp rest
      simp only [ih rf,ih ra,List.nil_append]
    case follow => exact ih hit

theorem compatible_of_ordinary [DecidableEq K] {key : Nat → Tag → K}
    (hit : DemandTransparentRead.readAt g fuel env e = some t) :
    Compatible (rawMove g key) fuel left right e :=
  compatible_empty (ordinary_unobserved hit)

/-- The compiler's existing lexical-edge certificate supplies this support
condition in any containing well-formed graph, including one with positive
fans elsewhere. No guessed producer-key disequality is needed. -/
theorem syntax_compatible [DecidableEq K] (key : Nat → Tag → K)
    (wf : g.WellFormed nativeSignature bd) (tree : Compiler.SyntaxAt g env e t) :
    ∃ fuel, DemandTransparentRead.readAt g fuel env e = some t ∧
      ∀ left right, Compatible (rawMove g key) fuel left right e := by
  obtain ⟨fuel,read⟩ := tree.read (.of_wellFormed wf)
  have old := DemandTransparentRead.of_ordinary read
  exact ⟨fuel,old,fun _ _ => compatible_of_ordinary old⟩

/-- In particular, arbitrary closed source compilation and APP/LAPP
placement supply cross-stack compatibility at the native root. -/
theorem compiled_compatible [DecidableEq K] (key : Nat → Tag → K)
    (A : Placement) (closed : t.Closed) :
    Compatible (rawMove (compileRoot A t) key) (Readback.fuelBound (compileRoot A t) + 1)
      left right (.pin 0) :=
  compatible_of_ordinary (DemandTransparentRead.compile_at_bound A closed)

end S8S10.PortOrigin.NativeKeyedObservedKeys
