import S8S10.FrozenDiscardComponentsHead

namespace S8S10.PortOrigin.FrozenDiscardComponents

open FrozenHeadBeta (base initial source rotated afterBeta)
open Compiler.IdentityOperandEmission
open ContractWire ContractWire.Connectivity ContractWirePath

def bodyName (b x : Term) (i : Nat) := if i = 0 then base b x+1 else i+2
def argName (b : Term) (i : Nat) := i+eraser b

private theorem fragments_wire {small : Net Tag} {src sink : Endpoint} {off root lim : Nat}
    (c : (source b x).Closed) (wf : small.WellFormed nativeSignature bd)
    (row : (u,v) ∈ small.wires)
    (ports : InFragment src 1 lim u ∧ InFragment src 1 lim v)
    (sourceSink : src = .port 0 0)
    (raw : (initial b x).net.HasWire (entry sink off u) (entry sink off v))
    (lo : 2 ≤ off) (name : Nat → Nat) (zero : name 0 = root)
    (shift : ∀ i, 0 < i → name i = i+off)
    (head : ∀ i s, off < i → i < base b x → (initial b x).net.HasWire sink (.port i s) →
      (afterBeta b x).net.HasWire (.port root 0) (.port i s)) :
    (afterBeta b x).net.HasWire (renameEndpoint name u) (renameEndpoint name v) := by
  subst src
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed allLAPP (source b x) c)
  have high {i s y} (w : (initial b x).net.HasWire (.port i s) y) : i < base b x := by
    obtain ⟨a,m,_⟩ := reg.declared (FanNativeWires.end_of_wire w)
    exact (initial b x).net.lt_nextId_of_mem m
  obtain ⟨l,r⟩ := ports
  rcases l with rfl | ⟨i,k,rfl,il,_⟩ <;> rcases r with rfl | ⟨j,s,rfl,jl,_⟩
  · exact (no_loop (ends_unique wf) (Or.inl row)).elim
  · rw [entry_pos jl] at raw
    change (initial b x).net.HasWire sink (.port (j+off) s) at raw
    simpa only [renameEndpoint,zero,shift j jl] using head _ _ (by omega) (high raw.symm) raw
  · rw [entry_pos il] at raw
    change (initial b x).net.HasWire (.port (i+off) k) sink at raw
    simpa only [renameEndpoint,zero,shift i il] using (head _ _ (by omega) (high raw) raw.symm).symm
  · rw [entry_pos il,entry_pos jl] at raw
    simpa only [renameEndpoint,shift i il,shift j jl] using
      internalWire raw (by omega) (high raw) (by omega) (high raw.symm)

theorem bodyWires (f : Framing b x) (cb : b.Closed) (cx : x.Closed) :
    (compileRoot allLAPP b).HasWire u v →
    (afterBeta b x).net.HasWire (renameEndpoint (bodyName b x) u) (renameEndpoint (bodyName b x) v) := by
  have c := closedSource cb cx
  have one {u v} (row : (u,v) ∈ (compileRoot allLAPP b).wires) :
      (afterBeta b x).net.HasWire (renameEndpoint (bodyName b x) u) (renameEndpoint (bodyName b x) v) := by
    have mem := row
    rw [f.bodyWires,List.mem_reverse,List.mem_append] at mem
    rcases mem with w | w
    · have raw : (initial b x).net.HasWire (entry (.port 2 2) 2 u) (entry (.port 2 2) 2 v) := by
        left; rw [f.allWires,List.mem_reverse]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem
          (f := mapWire (entry (.port 2 2) 2)) w)))
      exact fragments_wire c (compileRoot_wellFormed allLAPP b cb) row (f.bodyEnds _ w) rfl raw
        (by decide) _ rfl (fun i hi => by simp [bodyName,show i ≠ 0 by omega])
        (fun _ _ lo hi wire => bodyWire c wire (by omega) hi)
    · change (u,v) ∈ [(Endpoint.pin 0,Endpoint.port 0 1)] at w
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp w)
      exact rootWire f c
  intro w; exact w.elim one (fun m => (one m).symm)

theorem argWires (f : Framing b x) (cb : b.Closed) (cx : x.Closed) :
    (FrozenGarbage.net x).HasWire u v →
    (afterBeta b x).net.HasWire (renameEndpoint (argName b) u) (renameEndpoint (argName b) v) := by
  have c := closedSource cb cx
  have one {u v} (row : (u,v) ∈ (FrozenGarbage.net x).wires) :
      (afterBeta b x).net.HasWire (renameEndpoint (argName b) u) (renameEndpoint (argName b) v) := by
    have w := row
    rw [f.argWires,List.mem_reverse] at w
    have raw : (initial b x).net.HasWire (entry (.port 1 1) (eraser b) u) (entry (.port 1 1) (eraser b) v) := by
      left; rw [f.allWires,List.mem_reverse]
      exact List.mem_append_left _ (List.mem_map_of_mem (f := mapWire (entry (.port 1 1) (eraser b))) w)
    have el := (eraser_bounds f).1
    exact fragments_wire c (FrozenGarbage.wellFormed cx) row (f.argEnds _ w) rfl raw (by omega) _
      (Nat.zero_add _) (fun _ _ => rfl) (fun _ _ lo hi wire => argWire f c wire lo hi)
  intro w; exact w.elim one (fun m => (one m).symm)

private theorem afterNode (f : Framing b x) :
    (n,tag) ∈ (afterBeta b x).net.nodes ↔
    (n = base b x+1 ∧ tag = .nfrcNeg) ∨ (3 ≤ n ∧ (n,tag) ∈ (initial b x).net.nodes) := by
  let p := base b x
  have high := eraser_bounds f
  have big : 2 < p := by dsimp [p]; omega
  unfold afterBeta
  rw [FanExchangeGraph.contract_member]
  change ((_ ∧ n ≠ 2 ∧ n ≠ p) ∨ ∃ j, (j,tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
  simp only [List.not_mem_nil,false_and,exists_false,or_false]
  change ((n,tag) ∈ (rotated b x).net.nodes ∧ _ ∧ _) ↔ _
  unfold rotated
  rw [FanExchangeGraph.contract_member]
  change (((_ ∧ n ≠ 1 ∧ n ≠ 0) ∨ ∃ j, (j,tag) ∈ [(0,Tag.app),(1,Tag.nfrcNeg)] ∧ n = p+j) ∧ _ ∧ _) ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨(⟨nd,h1,h0⟩ | ⟨j,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),rfl⟩),h2,hb⟩
    · exact Or.inr ⟨by omega,nd⟩
    · contradiction
    · exact Or.inl ⟨rfl,rfl⟩
  · rintro (⟨rfl,rfl⟩ | ⟨lo,nd⟩)
    · exact ⟨Or.inr ⟨1,Or.inr ⟨rfl,rfl⟩,rfl⟩,by change p+1 ≠ 2; omega,by change p+1 ≠ p; omega⟩
    · have hi : n < p := (initial b x).net.lt_nextId_of_mem nd
      exact ⟨Or.inl ⟨nd,by omega,by omega⟩,by omega,by omega⟩

/-- Nodes are covered exactly by the images of the two smaller compiled nets. -/
theorem nodes (f : Framing b x) :
    (n,a) ∈ (afterBeta b x).net.nodes ↔
    (∃ i, (i,a) ∈ (compileRoot allLAPP b).nodes ∧ bodyName b x i = n) ∨
    (∃ i, (i,a) ∈ (FrozenGarbage.net x).nodes ∧ argName b i = n) := by
  rw [afterNode f, f.allNodes,List.mem_reverse,List.mem_append]
  simp only [List.mem_cons,List.mem_append]
  have little {i a} : (i,a) ∈ (compileRoot allLAPP b).nodes ↔ (i,a) ∈ f.bn ∨ i = 0 ∧ a = .nfrcNeg := by
    rw [f.bodyNodes,List.mem_reverse,List.mem_append]; simp [IdentityOperandReduction.rootBuilder]
  have trash {i a} : (i,a) ∈ (FrozenGarbage.net x).nodes ↔ (i,a) ∈ f.xn ∨ i = 0 ∧ a = .eraNeg := by
    rw [f.argNodes,List.mem_reverse,List.mem_append]; simp [FrozenGarbage.seed]
  have bname {i t} (m : (i,t) ∈ f.bn) : bodyName b x i = i+2 := by
    have h := (f.bodyIds _ m).1; simp [bodyName,show i ≠ 0 by change 1 ≤ i at h; omega]
  have el := (eraser_bounds f).1
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨lo,(arg | e | bod | rem)⟩)
    · exact .inl ⟨0,little.mpr (.inr ⟨rfl,rfl⟩),rfl⟩
    · obtain ⟨⟨i,t⟩,m,eq⟩ := List.mem_map.mp arg
      cases eq; exact .inr ⟨i,trash.mpr (.inl m),rfl⟩
    · cases e; exact .inr ⟨0,trash.mpr (.inr ⟨rfl,rfl⟩),Nat.zero_add _⟩
    · obtain ⟨⟨i,t⟩,m,eq⟩ := List.mem_map.mp bod
      cases eq; exact .inl ⟨i,little.mpr (.inl m),bname m⟩
    · simp at rem; rcases rem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · rintro (⟨i,old,rfl⟩ | ⟨i,old,rfl⟩)
    · rcases little.mp old with m | ⟨rfl,rfl⟩
      · rw [bname m]
        have lo : 1 ≤ i := (f.bodyIds _ m).1
        exact .inr ⟨by omega,.inr (.inr (.inl (List.mem_map_of_mem (f := mapNode (·+2)) m)))⟩
      · exact .inl ⟨rfl,rfl⟩
    · rcases trash.mp old with m | ⟨rfl,rfl⟩
      · exact .inr ⟨by dsimp [argName]; omega,.inl (List.mem_map_of_mem (f := mapNode (·+eraser b)) m)⟩
      · exact .inr ⟨by simpa only [argName,Nat.zero_add] using el,.inr (.inl (by simp [argName]))⟩

end S8S10.PortOrigin.FrozenDiscardComponents

