import S8S10.CompilerForkFeeder
import S8S10.CompilerForkPath
import S8S10.IdentitySyntaxLocations
import S8S10.CompilerWellFormed

namespace S8S10.PortOrigin.CompilerForkWire

open Compiler.CompiledForks (Origin rootLookup)
open Compiler.BinderForkIncoming (branch)
open CompilerForkPath (arm positions edge linked first)

/-- The selected compiler edge determines the exact subtree and the binder
    that owns it. Free variables elsewhere may leave sockets unconnected. -/
theorem subtree {p c : Origin} (parent : rootLookup A t n = some p)
    (child : rootLookup A t k = some c)
    (wire : (compileRoot A t).HasWire (.port n (if side then 2 else 1)) (.port k 0)) :
    p.owner = c.owner ∧ branch p.left p.right side = .fork k c.left c.right := by
  have built := rootFragment_partial A t
  have nd := List.Pairwise.of_map Prod.fst (fun _ _ ne eq => ne (congrArg Prod.fst eq)) built.ids
  have unique := (List.nodup_append.mp (built.partition.nodup_iff.mpr built.ports)).1
  have pin := (Compiler.CompiledForks.rootLookup_domain A t n).mp (Option.isSome_iff_exists.mpr ⟨_,parent⟩)
  have classify := Compiler.CompilerForkFeeder.feeding A t [] (.port 0 0)
    ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ nd child
  cases classify with
  | lam lid tag w _ =>
    have back : (compileRoot A t).HasWire (.port k 0) (.port lid 1) := .inr (List.mem_reverse.mpr w)
    have eq := (Endpoint.port.inj (unique_mate unique wire.symm back)).1
    subst lid
    have neg := IdentitySyntaxLocations.lookup_of_mem built.ids (List.mem_reverse.mp pin)
    have lam := IdentitySyntaxLocations.lookup_of_mem built.ids tag
    simp [neg] at lam
  | fork pid desc j h _ _ w owner tree =>
    have back : (compileRoot A t).HasWire (.port k 0) (.port pid (if j then 2 else 1)) := .inr (List.mem_reverse.mpr w)
    obtain ⟨rfl,ix⟩ := Endpoint.port.inj (unique_mate unique wire.symm back)
    have eq : side = j := by cases side <;> cases j <;> simp_all
    subst j
    obtain rfl := Option.some.inj (parent.symm.trans h)
    exact ⟨owner,tree⟩

/-- The two physical labels and an undirected wire imply every check in
    the original lexical edge predicate. -/
theorem edge_of_wire (parent : (n,.dupNeg) ∈ (compileRoot A t).nodes)
    (child : (k,.dupNeg) ∈ (compileRoot A t).nodes)
    (wire : (compileRoot A t).HasWire (.port n (if side then 2 else 1)) (.port k 0)) :
    edge (compileRoot A t) (rootLookup A t) n side k = true := by
  obtain ⟨p,hp,_⟩ := Compiler.CompiledForks.compileRoot_fork A t n parent
  obtain ⟨c,hc,_⟩ := Compiler.CompiledForks.compileRoot_fork A t k child
  obtain ⟨owner,shape⟩ := subtree hp hc wire
  have order : arm p side = positions c := by
    change (branch p.left p.right side).uses.map Prod.fst = _
    rw [shape]
    simp [positions,arm,Compiler.BinderUsePartition.Tree.uses]
  simpa [edge,hp,hc] using And.intro wire (And.intro owner order)

/-- A path in the input net specified entirely by its negative-fan tags
    and wires, listed from the outermost fork down to the last one. -/
def Wired (g : Net Tag) : List (Nat × Bool) → Nat → Prop
  | [], k => (k,.dupNeg) ∈ g.nodes
  | (n,b) :: xs, k => (n,.dupNeg) ∈ g.nodes ∧
      g.HasWire (.port n (if b then 2 else 1)) (.port (first xs k) 0) ∧ Wired g xs k

theorem linked_iff : linked (compileRoot A t) (rootLookup A t) xs k = true ↔ Wired (compileRoot A t) xs k := by
  induction xs with
  | nil => exact Compiler.CompiledForks.rootLookup_domain A t k
  | cons p rest ih =>
    obtain ⟨n,b⟩ := p
    change (_ && _) = true ↔ _ ∧ _ ∧ _
    rw [Bool.and_eq_true_iff,ih]; constructor
    · rintro ⟨e,tail⟩
      obtain ⟨_,_,hp,_,w,_,_⟩ := CompilerForkPath.edge_spec e
      exact ⟨(Compiler.CompiledForks.rootLookup_domain A t n).mp (Option.isSome_iff_exists.mpr ⟨_,hp⟩),w,tail⟩
    · rintro ⟨parent,w,tail⟩
      have child : (first rest k,.dupNeg) ∈ (compileRoot A t).nodes := by
        cases rest with
        | nil => exact tail
        | cons p xs => exact tail.1
      exact ⟨edge_of_wire parent child w,tail⟩

end S8S10.PortOrigin.CompilerForkWire
