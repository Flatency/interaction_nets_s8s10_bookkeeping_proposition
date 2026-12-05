import S8S10.NativeKeyedBetaFrontier

namespace S8S10.PortOrigin.NativeKeyedErasure

open NativeBalancedFanRead (rawMove rawRead positions)
open FanNativeWires (Regular)
open NativeReadCorridorTransfer (Children)

private theorem move_of_wire [DecidableEq K] {key : Nat → Tag → K}
    (rg : Regular g) (w : g.HasWire e (.port n slot)) (node : (n,tag) ∈ g.nodes) :
    rawMove g key e ctx = NativeBalancedFanRead.action (some (tag,key n tag)) n slot ctx := by
  simp only [rawMove,ReadbackSockets.mate_of_wire rg w,ReadbackSockets.label_of_mem rg node,Option.map_some]

private theorem era_dead [DecidableEq K] {key : Nat → Tag → K}
    (rg : Regular g) (w : g.HasWire e (.port n slot)) (node : (n,tag) ∈ g.nodes)
    (era : tag = .eraPos ∨ tag = .eraNeg) :
    rawRead g key fuel env ctx e = none := by
  cases fuel with
  | zero => rfl
  | succ k =>
    rw [show rawRead g key k.succ env ctx e = NativeBalancedFanRead.decode (rawMove g key) k.succ env ctx e from rfl,
      NativeBalancedFanRead.decode.eq_2, move_of_wire rg w node]
    rcases era with rfl|rfl <;> rcases slot with _|_|_|s <;> rfl

private theorem not_principal (rg : Regular g) (live : ActiveAt nativeSignature g i j a b)
    (away : e.away i j) :
    ¬ g.HasWire e (.port i 0) ∧ ¬ g.HasWire e (.port j 0) := by
  constructor
  · intro w
    have eq := unique_mate rg.unique w.symm live.2.2.2.2.2
    cases eq
    exact away.2 rfl
  · intro w
    have eq := unique_mate rg.unique w.symm live.2.2.2.2.2.symm
    cases eq
    exact away.1 rfl

private theorem position_absent (absent : i ∉ env) : positions env i = [] := by
  by_cases hs : positions env i = []
  · exact hs
  exfalso
  unfold positions at hs
  obtain ⟨j,yes⟩ := List.exists_mem_of_ne_nil _ hs
  obtain ⟨⟨n,s⟩,old,some_⟩ := List.mem_filterMap.mp yes
  change (if n = i then some s else none) = some j at some_
  split at some_ <;> try contradiction
  subst n
  have atSlot := List.mk_mem_zipIdx_iff_getElem?.mp old
  exact absent (List.mem_iff_getElem?.mpr ⟨s,atSlot⟩)

/-- No successful old traversal through the positive retired owner.
The erased λ binder is not in the untouched lexical environment,
and the shared principal wire is inaccessible from an outside endpoint. -/
private theorem positive_dead [DecidableEq K] {key : Nat → Tag → K}
    (rg : Regular g) (live : ActiveAt nativeSignature g i j a b)
    (era : a = .eraPos ∨ b = .eraNeg) (away : e.away i j) (outsideEnv : i ∉ env)
    (w : g.HasWire e (.port i slot)) :
    rawRead g key fuel env ctx e = none := by
  rcases era with left | rfl
  · exact era_dead rg w live.2.1 (.inl left)
  have spec : a.principal = .pos := live.2.2.2.1
  have skip : ∀ (k : Nat) (env' : List Nat) (ctx' : FanContext.Context K),
      rawRead g key k env' ctx' (.port i 0) = none :=
    fun _ _ _ => era_dead rg live.2.2.2.2.2 live.2.2.1 (.inr rfl)
  have no := (not_principal rg live away).1
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [show rawRead g key fuel.succ env ctx e = NativeBalancedFanRead.decode (rawMove g key) fuel.succ env ctx e from rfl,
      NativeBalancedFanRead.decode.eq_2,move_of_wire rg w live.2.1]
    rcases slot with _|_|_|slot
    · exact (no w).elim
    all_goals cases a <;>
      simp only [Tag.principal] at spec <;> try contradiction
    all_goals first
      | rfl
      | change (match positions env i with | [idx] => some (Term.var idx) | _ => none) = none
        rw [position_absent outsideEnv]
      | exact skip _ _ _

/-- No successful old traversal through the negative retired owner.
If the other side is an eraser, a syntax application has a dead function,
and a demand or negative fan follows to the same dead principal. -/
private theorem negative_dead [DecidableEq K] {key : Nat → Tag → K}
    (rg : Regular g) (live : ActiveAt nativeSignature g i j a b)
    (era : a = .eraPos ∨ b = .eraNeg) (away : e.away i j)
    (w : g.HasWire e (.port j slot)) :
    rawRead g key fuel env ctx e = none := by
  rcases era with rfl | right
  · have spec : b.principal = .neg := live.2.2.2.2.1
    have skip : ∀ (k : Nat) (env' : List Nat) (ctx' : FanContext.Context K),
        rawRead g key k env' ctx' (.port j 0) = none :=
      fun _ _ _ => era_dead rg live.2.2.2.2.2.symm live.2.1 (.inl rfl)
    have no := (not_principal rg live away).2
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rw [show rawRead g key fuel.succ env ctx e = NativeBalancedFanRead.decode (rawMove g key) fuel.succ env ctx e from rfl,
        NativeBalancedFanRead.decode.eq_2,move_of_wire rg w live.2.2.1]
      rcases slot with _|_|_|s
      · exact (no w).elim
      all_goals cases b <;>
        simp only [Tag.principal] at spec <;> try contradiction
      all_goals first
        | rfl
        | exact skip _ _ _
        | change (rawRead g key fuel env ctx (.port j 0)).bind
              (fun f => (rawRead g key fuel env ctx (.port j 1)).map (Term.app f)) = none
          rw [skip]
          rfl
  · exact era_dead rg w live.2.2.1 (.inr right)

private theorem seen [DecidableEq K] {key : Nat → Tag → K}
    (hit : rawRead g key (k+1) env ctx e = some t) :
    ∃ n slot tag, Readback.mate g e = some (.port n slot) ∧ Readback.label g n = some tag := by
  cases wire : Readback.mate g e with
  | none => simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,wire] at hit
  | some ep =>
    cases ep with
    | pin => simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,wire] at hit
    | port n slot =>
      cases label : Readback.label g n with
      | some tag => exact ⟨n,slot,tag,rfl,label⟩
      | none =>
        cases slot with
        | zero => simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,wire,label,
            NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
        | succ slot =>
          cases slot with
          | zero => simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,wire,label,
              NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
          | succ slot =>
            cases slot <;> simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,wire,label,
              NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit

private theorem keptHead (wire : Readback.mate g e = some (.port n slot))
    (label : Readback.label g n = some tag) (hn : n ≠ i ∧ n ≠ j) : NativeBetaBodySubstitution.headKept g i j e = true := by
  cases e <;> simp [NativeBetaBodySubstitution.headKept,wire,label,hn]

private theorem transport [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j a b)
    (valid : ValidRHS nativeSignature a b rhs)
    (stable : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (era : a = .eraPos ∨ b = .eraNeg) (away : e.away i j) (outsideEnv : i ∉ env)
    (hit : rawRead g key fuel env ctx e = some t) :
    rawRead (contract nativeSignature g i j a b rhs) nextKey fuel env ctx e = some t := by
  have rg := Regular.of_wellFormed wf
  have rh := Regular.of_wellFormed (contract_wellFormed wf live valid)
  induction fuel generalizing env ctx e t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨n,slot,tag,mate,label⟩ := seen hit
    have wire := PassiveReadNormal.mate_wire mate
    have resident := PassiveReadNormal.label_live label
    have ni : n ≠ i := by
      rintro rfl
      rw [positive_dead rg live era away outsideEnv wire] at hit
      contradiction
    have nj : n ≠ j := by
      rintro rfl
      rw [negative_dead rg live era away wire] at hit
      contradiction
    have retainedWire : (contract nativeSignature g i j a b rhs).HasWire e (.port n slot) :=
      wire.elim (fun v => .inl (contract_retains_wire v away ⟨ni,nj⟩))
        (fun v => .inr (contract_retains_wire v ⟨ni,nj⟩ away))
    have retainedNode := contract_retains_node (s := nativeSignature) (a := a) (b := b) (rhs := rhs) resident ni nj
    have move_eq : rawMove (contract nativeSignature g i j a b rhs) nextKey e ctx = rawMove g key e ctx := by
      rw [move_of_wire rh retainedWire retainedNode,move_of_wire rg wire resident,stable n tag resident ni nj]
    have children := NativeKeyedBetaBody.children_away (key := key) (ctx := ctx) (keptHead mate label ⟨ni,nj⟩)
    obtain ⟨view,next,old⟩ : ∃ view next, rawMove g key e ctx = (view,next) := ⟨_,_,rfl⟩
    rw [old] at move_eq
    cases view <;>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,move_eq,old] at hit ⊢ <;>
      simp only [old,Children] at children
    case stuck => contradiction
    case binder => exact hit
    case abstraction n' =>
      obtain ⟨body,sub,rfl⟩ := Option.map_eq_some_iff.mp hit
      have out : i ∉ n'::env := fun m => (List.mem_cons.mp m).elim
        (fun inj => children.1 inj.symm) outsideEnv
      exact Option.map_eq_some_iff.mpr ⟨body,ih children out sub,rfl⟩
    case application =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [ih children.1 outsideEnv left,ih children.2 outsideEnv right,Option.bind_some,Option.map_some]
    case follow =>
      exact ih children outsideEnv hit

/-- Every actual erasure, including erasure of an application, lambda or
fan, preserves a successful finite keyed root read at exactly its old fuel.
No separate disconnectedness, source, oracle or ordinary-read premise is
needed. The statement is forward and does not assert recovery of failures. -/
theorem fire_forward (wf : r.net.WellFormed nativeSignature [.neg])
    (edge : RefFire o r f s) (era : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg)
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) :
    rawRead s.net (NativeRetainedFanNames.labelKey s) fuel [] ctx (.pin 0) = some t := by
  have keep := NativeRetainedFanNames.retained_labelKeys edge
  cases edge with
  | @fire i j a b rhs active rule =>
    exact transport wf active (nativeRhs_valid _ _ _ _ rule) keep era (by trivial) (by simp) hit

end S8S10.PortOrigin.NativeKeyedErasure
