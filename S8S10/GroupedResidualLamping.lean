import S8S10.GroupedResidualSource

namespace S8S10.PortOrigin.GroupedResidualLamping

open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (initial run)
open GroupedResidualSource (lambdaBody cells)
open LampingCheckpointWires (Wires seed after inputWire)
open LampingProjection (encode AccessBinds)
open FanJointWitness (Cells)
open VariablePortReference (owner)

/-- The graph supplies the binding test. The two source lambda marks
    supply the ports and the ordered list of variable leaves to test. -/
noncomputable def readCells (wire : Wires) (s : Marked) (pos neg : Bool → Mark) : Cells := by
  classical
  exact fun i j => do
    let _ ← lambdaBody s (pos i)
    let (_,body) ← lambdaBody s (neg j)
    return (AffineReturnPorts.leaves body).filterMap fun x =>
      if wire x (pos i) then some (x,pos i) else none

theorem entry (found : readCells wire s pos neg i j = some ws) :
    (x,b) ∈ ws ↔ b = pos i ∧ wire x b ∧
      ∃ a body, lambdaBody s (neg j) = some (a,body) ∧ VariableCopyBirth.Var body x := by
  classical
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨a,body⟩,located,last⟩ := Option.bind_eq_some_iff.mp h
  cases last
  constructor
  · intro mem
    obtain ⟨v,hv,eq⟩ := List.mem_filterMap.mp mem
    split at eq <;> try contradiction
    cases eq
    exact ⟨rfl,by assumption,a,body,located,AffineReturnPorts.leaf_iff.mp hv⟩
  · rintro ⟨rfl,bound,q,c,atQ,live⟩
    cases Option.some.inj (located.symm.trans atQ)
    exact List.mem_filterMap.mpr ⟨x,AffineReturnPorts.leaf_iff.mpr live,by simp [bound]⟩

/-- Agreement on bindings gives equality of the full four lists,
    preserving missing cells, empty cells, order and multiplicity. -/
theorem read_eq (known : ∀ x b, wire x b ↔ owner s x = some b) :
    readCells wire s pos neg = cells s pos neg := by
  classical
  funext i j
  simp [readCells,cells,known]

def GraphCells (t : Term) (ps : List Addr) (s : Marked) (pos neg : Bool → Mark) (w : Cells) : Prop :=
  w = readCells (after (inputWire t) (initial t) ps) s pos neg

theorem graph_iff (ct : t.Closed) (ran : run (initial t) ps = some s) :
    GraphCells t ps s positive negative w ↔ w = cells s positive negative := by
  rw [GraphCells,read_eq (fun _ _ => SocketRowLamping.binding ct ran)]

/-- One fixed graph checkpoint explains every later cell on every legal
    finite ordinary source reduction. No replay of whole sharing families
    is required of the continuation. -/
theorem projected (ct : t.Closed)
    (g : Lamping.AG.ActualNet (Lamping.AG.Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase))
    (trace : Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) g steps) :
    ∃ pre s, run (initial t) pre = some s ∧ ∀ qs u, run s qs = some u → ∀ positive negative,
      readCells (after (seed s (AccessBinds g.net (.inl ()))) s qs) u positive negative =
        cells u positive negative := by
  obtain ⟨_,_,s,_,_,ran,_,_,_,edges⟩ := LampingProjection.project ct g trace
  refine ⟨_,s,ran,fun qs u suffix_ _ _ => read_eq (fun _ _ => LampingCheckpointWires.after_iff ct ran suffix_ ?_)⟩
  intro x b
  simp only [seed,edges,VariablePortReference.owner_iff ran]

/-- A membership judgment in a projected source cell records a particular
    marked occurrence and its actual transported graph wire. The equivalence
    also excludes every pair absent from an observed cell. -/
theorem projected_entries (ct : t.Closed)
    (g : Lamping.AG.ActualNet (Lamping.AG.Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase))
    (trace : Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) g steps) :
    ∃ pre s, run (initial t) pre = some s ∧ ∀ qs u, run s qs = some u → ∀ positive negative i j ws,
      cells u positive negative i j = some ws → ∀ x b,
      (x,b) ∈ ws ↔ b = positive i ∧ after (seed s (AccessBinds g.net (.inl ()))) s qs x b ∧
        ∃ a body, lambdaBody u (negative j) = some (a,body) ∧ VariableCopyBirth.Var body x := by
  obtain ⟨pre,s,ran,all_⟩ := projected ct g trace
  refine ⟨pre,s,ran,fun qs u suffix_ p n i j ws seen _ _ => entry (wire := after (seed s _) s qs) ?_⟩
  rw [all_ qs u suffix_ p n]
  exact seen

end S8S10.PortOrigin.GroupedResidualLamping
