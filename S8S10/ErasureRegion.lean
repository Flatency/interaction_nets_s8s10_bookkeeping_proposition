import S8S10.WireObservation
import S8S10.WireColor

namespace S8S10.ErasureRegion

open ContractWire
open ContractWirePath (ends_unique no_loop)
open FanNativeWires (end_of_wire)

def OnlyErasing (g : Net Tag) : Prop :=
  ∀ i j a b, ActiveAt nativeSignature g i j a b → a = .eraPos ∨ b = .eraNeg

private def plug : Wire → Bool
  | (.pin k,.port n s) => k == n && s == 0
  | _ => false

private def shape (rhs : Net Tag) : Bool :=
  rhs.nodes.all (fun x => x.2 == .eraPos || x.2 == .eraNeg) && rhs.wires.all plug

private theorem patch_shape (rule : nativeRhs bit a b = some rhs)
    (erase : a = .eraPos ∨ b = .eraNeg) : shape rhs = true := by
  have table : ∀ (bit : Bool) (a b : Tag), (a == .eraPos || b == .eraNeg) →
      (nativeRhs bit a b).all shape := by
    intro bit a b
    cases a <;> cases b <;> cases bit <;> decide +kernel
  have yes := table bit a b (by simpa using erase)
  simpa [rule] using yes

/-- Pins and addresses from before this step's allocation. -/
def Old (base : Nat) : Endpoint → Prop
  | .pin _ => True
  | .port n _ => n < base

private def source (i j width k : Nat) : Endpoint :=
  if k < width then .port i (k+1) else .port j (k-width+1)

private def project (i j width base : Nat) : Joint → Endpoint
  | .socket k => source i j width k
  | .outer (.pin k) => .pin k
  | .outer (.port n k) => if n < base then .port n k else source i j width (n-base)

private theorem project_old (old : Old base e) : project i j width base (.outer e) = e := by
  cases e with
  | pin => rfl
  | port n k => simp [project,show n < base from old]

private theorem project_frame (reg : FanNativeWires.Regular g)
    (live : ActiveAt nativeSignature g i j a b) (wire : g.HasWire e f)
    (hx : oldEnd i j a.aux.length e = some x) : project i j a.aux.length g.nextId x = e := by
  cases e with
  | pin k => cases hx; rfl
  | port n k =>
    by_cases hi : n = i
    · subst n
      have bound := FanNativeWires.slot_of_wire reg live.2.1 wire
      cases k with
      | zero => simp [oldEnd] at hx
      | succ k =>
        simp [oldEnd] at hx
        subst x
        simp [project,source,show k < a.aux.length by omega]
    · by_cases hj : n = j
      · subst n
        cases k with
        | zero => simp [oldEnd,hi] at hx
        | succ k =>
          simp [oldEnd,hi] at hx
          subst x
          simp [project,source,show ¬ a.aux.length+k < a.aux.length by omega]
      · simp [oldEnd,hi,hj] at hx
        subst x
        exact project_old (FanNativeWires.below_of_wire reg wire)

/-- An eraser step reflects every output wire between old addresses. Projecting
    each fresh eraser principal to its original socket also handles two auxiliary
    ports of the erased cell that were already connected to each other. -/
theorem reflect_wire (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g i j a b) (rule : nativeRhs bit a b = some rhs)
    (erase : a = .eraPos ∨ b = .eraNeg) (oldE : Old g.nextId e) (oldF : Old g.nextId f)
    (wire : (contract nativeSignature g i j a b rhs).HasWire e f) : g.HasWire e f := by
  have yes := patch_shape rule erase
  simp only [shape,Bool.and_eq_true,List.all_eq_true] at yes
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have afterWF := contract_wellFormed wf live (nativeRhs_valid _ _ _ _ rule)
  apply (WireObservation.wire_iff_colors (ends_unique wf) e f).mpr
  refine ⟨fun eq => no_loop (ends_unique afterWF) (eq ▸ wire),?_⟩
  intro color mono
  let proj := project i j a.aux.length g.nextId
  have painted := color_contract (s := nativeSignature) (g := g) (rhs := rhs)
    (i := i) (j := j) (a := a) (b := b) (color ∘ proj) (by
      intro u v edge x y hx hy
      dsimp [Function.comp,proj]
      rw [project_frame reg live (Or.inl edge) hx,project_frame reg live (Or.inr edge) hy]
      exact mono u v edge) (by
      intro u v edge
      have plugEdge := yes.2 (u,v) edge
      cases u <;> cases v <;> simp [plug] at plugEdge
      obtain ⟨rfl,rfl⟩ := plugEdge
      simp [Function.comp,proj,project,newEnd,show ∀ k, ¬ g.nextId+k < g.nextId by omega])
  have eq : color (proj (.outer e)) = color (proj (.outer f)) :=
    wire.elim (painted e f) (fun w => (painted f e w).symm)
  simpa only [proj,project_old oldE,project_old oldF] using eq

theorem old_wire_iff (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g i j a b) (rule : nativeRhs bit a b = some rhs)
    (erase : a = .eraPos ∨ b = .eraNeg) (oldE : Old g.nextId e) (oldF : Old g.nextId f)
    (he : e.away i j) (hf : f.away i j) :
    (contract nativeSignature g i j a b rhs).HasWire e f ↔ g.HasWire e f :=
  ⟨reflect_wire wf live rule erase oldE oldF,fun w =>
    w.elim (fun z => .inl (contract_retains_wire z he hf))
      (fun z => .inr (contract_retains_wire z hf he))⟩

theorem old_node (rule : nativeRhs bit a b = some rhs) (erase : a = .eraPos ∨ b = .eraNeg)
    (node : (n,t) ∈ (contract nativeSignature g i j a b rhs).nodes)
    (neP : t ≠ .eraPos) (neN : t ≠ .eraNeg) : (n,t) ∈ g.nodes := by
  rcases List.mem_append.mp node with old | fresh
  · exact (List.mem_filter.mp old).1
  · obtain ⟨⟨k,tag⟩,mem,eq⟩ := List.mem_map.mp fresh
    cases eq
    have yes := patch_shape rule erase
    simp only [shape,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at yes
    exact False.elim ((yes.1 _ mem).elim neP neN)

/-- Any non-erasing active pair observed after erasure was active beforehand
    at the same addresses with the same labels. -/
theorem reflect_pair (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g i j a b) (rule : nativeRhs bit a b = some rhs)
    (erase : a = .eraPos ∨ b = .eraNeg)
    (pair : ActiveAt nativeSignature (contract nativeSignature g i j a b rhs) x y p q)
    (hp : p ≠ .eraPos) (hq : q ≠ .eraNeg) : ActiveAt nativeSignature g x y p q := by
  obtain ⟨ne,hx,hy,pos,neg,w⟩ := pair
  have px := old_node rule erase hx hp (by rintro rfl; cases pos)
  have py := old_node rule erase hy (by rintro rfl; cases neg) hq
  exact ⟨ne,px,py,pos,neg,reflect_wire wf live rule erase
    (g.lt_nextId_of_mem px) (g.lt_nextId_of_mem py) w⟩

theorem contract_only (wf : g.WellFormed nativeSignature boundary) (only : OnlyErasing g)
    (live : ActiveAt nativeSignature g i j a b) (rule : nativeRhs bit a b = some rhs) :
    OnlyErasing (contract nativeSignature g i j a b rhs) := by
  intro x y p q pair
  by_cases hp : p = .eraPos
  · exact .inl hp
  by_cases hq : q = .eraNeg
  · exact .inr hq
  exact only x y p q (reflect_pair wf live rule (only _ _ _ _ live) pair hp hq)

theorem preserve (wf : r.net.WellFormed nativeSignature boundary) (only : OnlyErasing r.net)
    (step : RefFire o r f u) : OnlyErasing u.net := by
  cases step with
  | fire live rule => exact contract_only wf only live rule

end S8S10.ErasureRegion
