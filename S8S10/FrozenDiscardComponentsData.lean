import S8S10.FrozenGarbage
import S8S10.IdentityOperandEmission
import S8S10.IdentityOperandReduction
import S8S10.FrozenHeadBeta

namespace S8S10.PortOrigin.FrozenDiscardComponents

open Compiler
open Compiler.IdentityOperandEmission
open FrozenHeadBeta (base initial source afterBeta)
abbrev bodySeed : Builder := ⟨3,[(2,.lam),(1,.lapp),(0,.nfrcNeg)],
    [(.port 1 2,.port 2 0),(.port 0 0,.port 1 0),(.pin 0,.port 0 1)]⟩
abbrev bodyOut (b : Term) := emit allLAPP [.fn,.body] (.port 2 2) bodySeed b
def eraser (b : Term) := (bodyOut b).1.next
abbrev argSeed (b : Term) : Builder := ((bodyOut b).1.cell .eraNeg).link (.port 2 1) (.port (eraser b) 0)
abbrev argOut (b x : Term) := emit allLAPP [.arg] (.port 1 1) (argSeed b) x

theorem emptyUses (ct : t.Closed) :
    (emit A path sink s t).2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a mem
  exact Nat.not_lt_zero _ (((emit_scoped t 0 A path sink s).mpr ct) a mem)

theorem compiled (cb : b.Closed) (x : Term) :
    (initial b x).net = ⟨(argOut b x).1.nodes.reverse,(argOut b x).1.wires.reverse⟩ := by
  have empty := emptyUses (A := allLAPP) (path := [.fn,.body]) (sink := .port 2 2) (s := bodySeed) cb
  change (bodyOut b).2 = [] at empty
  change (let bound := bindTree (bodyOut b).1 (.port 2 1) (binderSinks (bodyOut b).2)
          let arg := emit allLAPP [.arg] (.port 1 1) bound x
          Net.mk arg.1.nodes.reverse arg.1.wires.reverse) = _
  rw [empty]
  rfl

def entry (sink : Endpoint) (off : Nat) : Endpoint → Endpoint
  | .pin i => .pin i
  | .port 0 _ => sink
  | .port (i+1) s => .port (i+1+off) s

theorem entry_pos (h : 0 < i) : entry sink off (.port i k) = .port (i+off) k := by cases i <;> first | rfl | omega

def fragment (seed : Builder) (t : Term) := emit allLAPP [] (.port 0 0) seed t
abbrev rootSeed := IdentityOperandReduction.rootBuilder

private theorem relocate (left right : Builder) (h : left.next = 1) (off : Nat) (r : right.next = 1+off) (sink : Endpoint) :
    Relocation left right (·+off) (entry sink off) where
  nodeAt k := by rw [h,r]; omega
  portAt k j := by rw [h,r,entry_pos (by omega)]; congr 1; omega

theorem body_fragment (b : Term) :
    Fragments rootSeed bodySeed (·+2) (entry (.port 2 2) 2) (.port 0 0) (fragment rootSeed b).1 (bodyOut b).1 :=
  (emit_relocate (relocate rootSeed bodySeed rfl 2 rfl (.port 2 2))
    (A := allLAPP) (B := allLAPP) (p := []) (q := [.fn,.body]) (fun _ => rfl) b (.port 0 0)).1

theorem arg_fragment (b x : Term) :
    Fragments FrozenGarbage.seed (argSeed b) (·+eraser b) (entry (.port 1 1) (eraser b)) (.port 0 0)
      (FrozenGarbage.fragment x).1 (argOut b x).1 := by
  have eq : (argSeed b).next = 1+eraser b := Nat.add_comm _ 1
  exact (emit_relocate (relocate FrozenGarbage.seed (argSeed b) rfl (eraser b) eq (.port 1 1))
    (A := allLAPP) (B := allLAPP) (p := []) (q := [.arg]) (fun _ => rfl) x (.port 0 0)).1

/-- Two fragments, each with just its own sink. Every internal body node
    was allocated before the eraser, every internal operand node after it. -/
structure Framing (b x : Term) where
  bn : List (Nat × Tag)
  bw : List Wire
  xn : List (Nat × Tag)
  xw : List Wire
  bodyNodes : (compileRoot allLAPP b).nodes = (bn ++ rootSeed.nodes).reverse
  bodyWires : (compileRoot allLAPP b).wires = (bw ++ rootSeed.wires).reverse
  argNodes : (FrozenGarbage.net x).nodes = (xn ++ FrozenGarbage.seed.nodes).reverse
  argWires : (FrozenGarbage.net x).wires = xw.reverse
  allNodes : (initial b x).net.nodes = ((xn.map (mapNode (·+eraser b))) ++ (eraser b,.eraNeg) ::
    (bn.map (mapNode (·+2)) ++ bodySeed.nodes)).reverse
  allWires : (initial b x).net.wires = (xw.map (mapWire (entry (.port 1 1) (eraser b))) ++
    (.port 2 1,.port (eraser b) 0) :: (bw.map (mapWire (entry (.port 2 2) 2)) ++ bodySeed.wires)).reverse
  bodyIds : ∀ a ∈ bn, 1 ≤ a.1 ∧ a.1+2 < eraser b
  argIds : ∀ a ∈ xn, 1 ≤ a.1 ∧ a.1+eraser b < base b x
  bodyEnds : ∀ w ∈ bw, InFragment (.port 0 0) 1 (eraser b-2) w.1 ∧ InFragment (.port 0 0) 1 (eraser b-2) w.2
  argEnds : ∀ w ∈ xw, InFragment (.port 0 0) 1 (FrozenGarbage.fragment x).1.next w.1 ∧
      InFragment (.port 0 0) 1 (FrozenGarbage.fragment x).1.next w.2

theorem framing (cb : b.Closed) (x : Term) : Nonempty (Framing b x) := by
  obtain ⟨k,bn,bw,bk,bk',bn1,bn2,bw1,bw2,bi,be⟩ := body_fragment b
  obtain ⟨j,xn,xw,xk,xk',xn1,xn2,xw1,xw2,xi,xe⟩ := arg_fragment b x
  have bn' : (bodyOut b).1.nodes = _ := bn2
  have bw' : (bodyOut b).1.wires = _ := bw2
  change (bodyOut b).1.next = 3+k at bk'
  change (fragment rootSeed b).1.next = 1+k at bk
  have es : eraser b = 3+k := bk'
  have ex {i a} (h : (i,a) ∈ xn) : (i+eraser b,a) ∈ (initial b x).net.nodes := by
    rw [compiled cb, List.mem_reverse,xn2]
    exact List.mem_append_left _ (List.mem_map_of_mem (f := mapNode (· + eraser b)) h)
  refine ⟨⟨bn,bw,xn,xw,congrArg List.reverse bn1,congrArg List.reverse bw1,congrArg List.reverse xn1,
    by change (FrozenGarbage.fragment x).1.wires.reverse = xw.reverse; rw [xw1]; simp [FrozenGarbage.seed],?_,?_,?_,?_,?_,xe⟩⟩
  · rw [compiled cb]; change (argOut b x).1.nodes.reverse = _
    rw [xn2]; change (List.reverse (_ ++ (eraser b,.eraNeg) :: (bodyOut b).1.nodes)) = _
    rw [bn']
  · rw [compiled cb]; change (argOut b x).1.wires.reverse = _
    rw [xw2]; change (List.reverse (_ ++ (.port 2 1,.port (eraser b) 0) :: (bodyOut b).1.wires)) = _
    rw [bw']
  · intro a h; obtain ⟨lo,hi⟩ := bi a h
    change 1 ≤ a.1 at lo
    exact ⟨lo,by omega⟩
  · rintro ⟨i,a⟩ h; exact ⟨(xi _ h).1,(initial b x).net.lt_nextId_of_mem (ex h)⟩
  · intro w h
    have eq : eraser b-2 = (fragment rootSeed b).1.next := by omega
    rw [eq]; exact be w h

end S8S10.PortOrigin.FrozenDiscardComponents
