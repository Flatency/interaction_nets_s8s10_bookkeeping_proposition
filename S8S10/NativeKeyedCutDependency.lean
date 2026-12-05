import S8S10.NativeOrdinaryCutDemand

namespace S8S10.PortOrigin.NativeKeyedCutDependency
open NativeReadCorridorTransfer (Move)
open NativeBalancedFanRead (rawMove rawRead positions)
open NativeKeyedBetaBody (Compatible)

/-- A single finite dependency path, with its ACTUAL arriving and successor
stacks. Applications select one child, not a complete reading tree. No
lambda on this path rebinds the queried owner. -/
inductive Needs (m : Move K) (owner : Nat) : Nat → FanContext.Context K → Endpoint → Prop where
  | binder (step : m e ctx = (.binder owner,next)) : Needs m owner (k+1) ctx e
  | lam (step : m e ctx = (.abstraction n,next)) (different : n ≠ owner)
      (tail : Needs m owner k next (.port n 2)) : Needs m owner (k+1) ctx e
  | fn (step : m e ctx = (.application f a,next))
      (tail : Needs m owner k next f) : Needs m owner (k+1) ctx e
  | arg (step : m e ctx = (.application f a,next))
      (tail : Needs m owner k next a) : Needs m owner (k+1) ctx e
  | follow (step : m e ctx = (.follow q,next))
      (tail : Needs m owner k next q) : Needs m owner (k+1) ctx e

/-- Unlike the ordinary-path lemma, this forces membership only at the
path's own arriving stack. Reading fuel need not equal path fuel. -/
theorem Needs.mem (need : Needs m owner pathFuel ctx e)
    (hit : NativeBalancedFanRead.decode m fuel Γ ctx e = some t) : owner ∈ Γ := by
  induction need generalizing fuel Γ t with
  | binder step =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [NativeBalancedFanRead.decode.eq_2,step] at hit
      split at hit <;> try contradiction
      rename_i idx found
      exact List.mem_of_getElem? (NativeKeyedBetaBody.positions_at
        (show idx ∈ positions Γ owner by rw [found]; exact .head _))
  | lam step different tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [NativeBalancedFanRead.decode.eq_2,step] at hit
      obtain ⟨b,read,_⟩ := Option.map_eq_some_iff.mp hit
      exact (List.mem_cons.mp (ih read)).resolve_left (Ne.symm different)
  | fn step tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [NativeBalancedFanRead.decode.eq_2,step] at hit
      obtain ⟨f,read,_⟩ := Option.bind_eq_some_iff.mp hit
      exact ih read
  | arg step tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [NativeBalancedFanRead.decode.eq_2,step] at hit
      obtain ⟨f,_,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨a,read,_⟩ := Option.map_eq_some_iff.mp rest
      exact ih read
  | follow step tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [NativeBalancedFanRead.decode.eq_2,step] at hit
      exact ih hit

/-- Reuse existing finite observation compatibility. Only the selected
path is transported; no operand value or target reading is assumed. -/
theorem Needs.transfer (need : Needs m owner fuel ctx e)
    (same : Compatible m fuel ctx other e) : Needs m owner fuel other e := by
  induction need generalizing other with
  | binder step =>
    have head := same.1
    rw [step] at head
    exact .binder (next := (m _ other).2) (Prod.ext head.symm rfl)
  | lam step different tail ih =>
    have head := same.1
    rw [step] at head
    have child := same.2
    simp only [step] at child
    exact .lam (next := (m _ other).2) (Prod.ext head.symm rfl) different (ih child)
  | fn step tail ih =>
    have head := same.1
    rw [step] at head
    have child := same.2
    simp only [step] at child
    exact .fn (next := (m _ other).2) (Prod.ext head.symm rfl) (ih child.1)
  | arg step tail ih =>
    have head := same.1
    rw [step] at head
    have child := same.2
    simp only [step] at child
    exact .arg (next := (m _ other).2) (Prod.ext head.symm rfl) (ih child.2)
  | follow step tail ih =>
    have head := same.1
    rw [step] at head
    have child := same.2
    simp only [step] at child
    exact .follow (next := (m _ other).2) (Prod.ext head.symm rfl) (ih child)

/-- A dependency can exclude an internal-owner collision after its old
path is transported to the candidate operand's current stack. It cannot
be used at a different stack without that transport evidence. -/
theorem transported_exclusion (need : Needs m owner fuel ctx e)
    (same : Compatible m fuel ctx other e)
    (hit : NativeBalancedFanRead.decode m readFuel Γ other e = some t)
    (absent : owner ∉ Γ) : False := absent ((need.transfer same).mem hit)

end S8S10.PortOrigin.NativeKeyedCutDependency
