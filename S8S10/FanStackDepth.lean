import S8S10.FrontCopySoundnessTest

namespace S8S10.PortOrigin.FanStackDepth

open Readback (view mate label)
open LineageRootObservation (Cursor read visit)

/-- Forget key identities and allow either outgoing branch of a positive fan.
    A negative fan supplies one bit on this path, and a positive fan consumes
    one. Finite truncation accepts unknown continuations. -/
def feasible (g : Net Tag) : Nat → Nat → Endpoint → Bool
  | 0,_,_ => true
  | k+1,available,e =>
    match view g e with
    | .binder _ => true
    | .abstraction n => feasible g k available (.port n 2)
    | .application f x => feasible g k available f && feasible g k available x
    | .follow (.port n 0) => feasible g k (available+1) (.port n 0)
    | .follow _ => false
    | .stuck =>
      match mate g e,available with
      | some (.port n 0),m+1 =>
        label g n == some .dupPos && (feasible g k m (.port n 1) || feasible g k m (.port n 2))
      | _,_ => false

private def Inventory [DecidableEq K] (st : FanContext.Context K) (tokens : List K) : Prop :=
  ∀ q, (st q).length = tokens.count q

private theorem push [DecidableEq K] (h : Inventory st tokens) (q : K) (b : Bool) :
    Inventory (FanContext.push q b st) (q::tokens) := by
  intro j
  by_cases eq : j = q
  · subst j; simpa [FanContext.push] using h q
  · simpa [FanContext.push,eq,List.count_cons_of_ne (Ne.symm eq)] using h j

private theorem pop [DecidableEq K] {st : FanContext.Context K} (h : Inventory st tokens) (hit : st q = b::rest) :
    q ∈ tokens ∧ Inventory (fun j => if j = q then rest else st j) (tokens.erase q) := by
  have count := h q
  rw [hit,List.length_cons] at count
  refine ⟨List.count_pos_iff.mp (by omega),?_⟩
  intro j
  by_cases eq : j = q
  · subst j; simp [List.count_erase_self,← count]
  · simpa [eq,List.count_erase_of_ne eq] using h j

private theorem necessary [DecidableEq K] {keys : Nat → Option K}
    (seen : read g keys fuel c = some t) (inv : Inventory c.branches tokens) (depth : Nat) :
    feasible g depth tokens.length c.sink = true := by
  induction fuel generalizing c t tokens depth with
  | zero => contradiction
  | succ fuel ih =>
    cases depth with
    | zero => rfl
    | succ depth =>
      cases hv : view g c.sink <;> simp only [LineageRootObservation.read,visit,hv] at seen <;> simp only [feasible,hv]
      case abstraction n =>
        obtain ⟨x,h,_⟩ := Option.map_eq_some_iff.mp seen
        exact ih h inv depth
      case application f x =>
        obtain ⟨_,hf,rest⟩ := Option.bind_eq_some_iff.mp seen
        obtain ⟨_,hx,_⟩ := Option.map_eq_some_iff.mp rest
        exact Bool.and_eq_true_iff.mpr ⟨ih hf inv depth,ih hx inv depth⟩
      case follow out =>
        cases out with
        | pin => contradiction
        | port n s =>
          cases s with
          | succ => contradiction
          | zero =>
            cases key : keys n <;> simp [key] at seen
            next q =>
              cases wire : mate g c.sink with
              | none => simp [wire] at seen
              | some ep =>
                cases ep with
                | pin => simp [wire] at seen
                | port i s =>
                  simp [wire] at seen
                  exact ih seen (push inv q (s == 2)) depth
      case stuck =>
        cases wire : mate g c.sink with
        | none => simp [wire] at seen
        | some ep =>
          cases ep with
          | pin => simp [wire] at seen
          | port n s =>
            cases s with
            | succ => simp [wire] at seen
            | zero =>
              cases tag : label g n == some .dupPos <;> simp [wire,tag,guard,failure] at seen
              cases found : keys n <;> simp [found] at seen
              next q =>
                cases bits : c.branches q with
                | nil => simp [bits] at seen
                | cons b rest =>
                  simp [bits] at seen
                  obtain ⟨mem,budget⟩ := pop inv bits
                  have len : tokens.length = (tokens.erase q).length + 1 := by
                    have := List.length_erase_of_mem mem
                    have := List.length_pos_of_mem mem
                    omega
                  rw [len]
                  simp only [tag,Bool.true_and]
                  have possible := ih seen budget depth
                  cases b with
                  | false => exact Bool.or_eq_true_iff.mpr (.inl possible)
                  | true => exact Bool.or_eq_true_iff.mpr (.inr possible)

/-- A failed depth test rules out *every* static labelling of this graph by
    keys, even when the label function can inspect the entire terminal. -/
theorem no_keyed_read (blocked : feasible g depth 0 (.pin 0) = false)
    {K : Type} [DecidableEq K] (keys : Nat → Option K) (fuel : Nat) :
    read g keys fuel ⟨[],fun _ => [],.pin 0⟩ = none := by
  cases res : read g keys fuel ⟨[],fun _ => [],.pin 0⟩ with
  | none => rfl
  | some t =>
    have empty : Inventory (fun _ : K => []) [] := fun _ => rfl
    have ok := necessary res empty depth
    exact Bool.noConfusion (blocked.symm.trans ok)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem duplicated_four {K : Type} [DecidableEq K] (keys : Nat → Option K) (fuel : Nat) :
    read (GroupedRequestMachine.erase FrontCopySoundnessTest.terminalNet) keys fuel
      ⟨[],fun _ => [],.pin 0⟩ = none :=
  no_keyed_read (depth := 9) (by decide +kernel) keys fuel

end S8S10.PortOrigin.FanStackDepth
