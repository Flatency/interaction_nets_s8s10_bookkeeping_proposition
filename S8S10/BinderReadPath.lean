import S8S10.BinderUsePartition

namespace S8S10.Compiler

/-- From a variable's consuming socket, follow wires backwards through
    negative fan auxiliaries to the source supplying the bound variable. -/
inductive BinderReadPath (g : Net Tag) : Endpoint → Endpoint → Prop where
  | direct (wire : g.HasWire sink source) : BinderReadPath g sink source
  | via {id slot : Nat} (wire : g.HasWire sink (.port id slot)) (aux : slot = 1 ∨ slot = 2)
      (fan : (id,.dupNeg) ∈ g.nodes) (rest : BinderReadPath g (.port id 0) source) :
      BinderReadPath g sink source

/-- If a child path reaches an auxiliary of its parent fork, continue
    from the parent's principal along the rest of the binder tree. -/
theorem BinderReadPath.through {id slot : Nat} (path : BinderReadPath g sink endPort)
    (atAux : endPort = .port id slot) (aux : slot = 1 ∨ slot = 2)
    (fan : (id,.dupNeg) ∈ g.nodes) (rest : BinderReadPath g (.port id 0) source) :
    BinderReadPath g sink source := by
  induction path with
  | direct wire => exact .via (atAux ▸ wire) aux fan rest
  | via wire ok member _ ih => exact .via wire ok member (ih atAux)

open BinderUsePartition (Tree)

private theorem tree_read_path (t : Tree α) (socket : α → Endpoint) (source : Endpoint)
    (nodes : ∀ n ∈ t.nodes, n ∈ g.nodes)
    (wires : ∀ w ∈ t.wires socket source, g.HasWire w.1 w.2)
    (use : x ∈ t.uses) : BinderReadPath g (socket x) source := by
  induction t generalizing source with
  | erase => cases use
  | leaf y =>
    obtain rfl := List.mem_singleton.mp use
    exact .direct (wires (source,socket x) (by simp [Tree.wires])).symm
  | fork id l r left right =>
    have fan := nodes (id,.dupNeg) (by simp [Tree.nodes])
    have root : BinderReadPath g (.port id 0) source :=
      .direct (wires (source,.port id 0) (by simp [Tree.wires])).symm
    rcases List.mem_append.mp use with inL | inR
    · have leg := left (.port id 1) (fun n hn => nodes n (by simp [Tree.nodes,hn]))
        (fun w hw => wires w (by simp [Tree.wires,hw])) inL
      exact leg.through rfl (.inl rfl) fan root
    · have leg := right (.port id 2) (fun n hn => nodes n (by simp [Tree.nodes,hn]))
        (fun w hw => wires w (by simp [Tree.wires,hw])) inR
      exact leg.through rfl (.inr rfl) fan root

/-- Each emitted use has a physical binder-read path in any net containing
    the output builder's nodes and wires, in either wire orientation. -/
theorem bindTree_read_path (s : Builder) (source : Endpoint) (uses : List Endpoint) {g : Net Tag}
    (nodes : ∀ n ∈ (bindTree s source uses).nodes, n ∈ g.nodes)
    (wires : ∀ w ∈ (bindTree s source uses).wires, g.HasWire w.1 w.2)
    {sink : Endpoint} (use : sink ∈ uses) : BinderReadPath g sink source := by
  let t := BinderUsePartition.layout s.next uses
  have layout := BinderUsePartition.build_layout id s source uses
  simp only [List.map_id] at layout
  apply tree_read_path t id source
  · intro n hn
    exact nodes n (layout.2.1 ▸ List.mem_append_left _ hn)
  · intro w hw
    exact wires w (layout.2.2 ▸ List.mem_append_left _ hw)
  · simpa only [t,(BinderUsePartition.layout_spec s.next uses).1] using use

end S8S10.Compiler
