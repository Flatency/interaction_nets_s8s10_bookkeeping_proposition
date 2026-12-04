import S8S10.FanNativeWires

/-! The original FrozenCopyRead physical wire theorem, extracted verbatim
so keyed clients do not depend on the heavy public projection layer. -/
namespace S8S10.PortOrigin.FrozenCopyRead
open FanNativeWires (Regular Grid route)

def patch : Net Tag := (nativeRhs false .lapp .dupNeg).getD ⟨[],[]⟩
private def lamPatch : Net Tag := (nativeRhs false .lam .dupNeg).getD ⟨[],[]⟩

theorem native_patch (choice : Bool) : nativeRhs choice .lapp .dupNeg = some patch := by
  cases choice <;> rfl

abbrev output (g : Net Tag) (p n : Nat) := contract nativeSignature g p n .lapp .dupNeg patch
abbrev routed (g : Net Tag) (p n : Nat) := route .lapp p n g.nextId

/-- The old full-context wire calculation for lambda copying only needs the
    arities and the wire lists. Those are identical for frozen applications.
    The actual RHS labels are used separately when traversing the new cells. -/
theorem wires (reg : Regular g) (active : ActiveAt nativeSignature g p n .lapp .dupNeg) (u v : Endpoint) :
    (output g p n).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ routed g p n e = some u ∧ routed g p n d = some v) ∨ Grid g.nextId u v := by
  let mark : Tag → Tag := fun t => if t = .lapp then .lam else t
  have next : (g.mapLabels mark).nextId = g.nextId := by
    clear reg active
    obtain ⟨ns,ws⟩ := g
    induction ns with
    | nil => rfl
    | cons a ns ih => exact congrArg (max (a.1+1)) ih
  have node {i t} (h : (i,t) ∈ g.nodes) : (i,mark t) ∈ (g.mapLabels mark).nodes :=
    List.mem_map_of_mem (f := fun (j,k) => (j,mark k)) h
  have marked : Regular (g.mapLabels mark) := by
    refine ⟨by simpa only [Net.mapLabels,List.map_map,Function.comp_def] using reg.nodes,reg.unique,?_⟩
    intro i k hit
    obtain ⟨t,m,le⟩ := reg.declared hit
    exact ⟨mark t,node m,by cases t <;> exact le⟩
  have cut : ActiveAt nativeSignature (g.mapLabels mark) p n .lam .dupNeg :=
    ⟨active.1,node active.2.1,node active.2.2.1,rfl,rfl,active.2.2.2.2.2⟩
  have old := FanNativeWires.wire_iff marked cut (.inr rfl) (rhs := lamPatch) rfl u v
  have eq : (contract nativeSignature (g.mapLabels mark) p n .lam .dupNeg lamPatch).wires =
      (output g p n).wires := by simp only [output,contract,next]; rfl
  change (_ ∈ _ ∨ _ ∈ _) ↔ _ at old
  rw [eq,next] at old
  have paths : route .lam p n g.nextId = routed g p n := by funext e; cases e <;> rfl
  rw [paths] at old
  exact old

end S8S10.PortOrigin.FrozenCopyRead
