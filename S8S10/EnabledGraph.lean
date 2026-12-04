import S8S10.Machine

namespace S8S10

/-- A live pair whose two cell labels satisfy a specified test. -/
def Net.HasActive (g : Net α) (sig : Signature α) (accept : α → α → Prop) : Prop :=
  ∃ i j a b, ActiveAt sig g i j a b ∧ accept a b

private theorem active_rename {g : Net α} {f : Nat → Nat} (inj : Function.Injective f)
    (pair : g.HasActive sig accept) : (g.renameNodes f).HasActive sig accept := by
  obtain ⟨i,j,a,b,⟨ne,ma,mb,pa,pb,wire⟩,ok⟩ := pair
  refine ⟨f i,f j,a,b,⟨fun e => ne (inj e),List.mem_map.mpr ⟨_,ma,rfl⟩,
    List.mem_map.mpr ⟨_,mb,rfl⟩,pa,pb,?_⟩,ok⟩
  rcases wire with w | w
  · exact .inl (List.mem_map.mpr ⟨_,w,rfl⟩)
  · exact .inr (List.mem_map.mpr ⟨_,w,rfl⟩)

private theorem undo_rename (g : Net α) (f inv : Nat → Nat) (undo : ∀ i, inv (f i) = i) :
    (g.renameNodes f).renameNodes inv = g := by
  have ends (e : Endpoint) : renameEndpoint inv (renameEndpoint f e) = e := by
    cases e <;> simp [renameEndpoint,undo]
  cases g
  simp [Net.renameNodes,List.map_map,Function.comp_def,undo,ends]

private theorem active_order {g h : Net α} (ns : g.nodes.Perm h.nodes) (ws : g.wires.Perm h.wires)
    (pair : g.HasActive sig accept) : h.HasActive sig accept := by
  obtain ⟨i,j,a,b,⟨ne,ma,mb,pa,pb,w⟩,ok⟩ := pair
  exact ⟨i,j,a,b,⟨ne,ns.mem_iff.mp ma,ns.mem_iff.mp mb,pa,pb,w.imp ws.mem_iff.mp ws.mem_iff.mp⟩,ok⟩

private theorem active_flip (ns : List (Nat × α)) (x y : Endpoint) (rest : List Wire) :
    (Net.mk ns ((x,y)::rest)).HasActive sig accept → (Net.mk ns ((y,x)::rest)).HasActive sig accept := by
  rintro ⟨i,j,a,b,⟨ne,ma,mb,pa,pb,w⟩,ok⟩
  refine ⟨i,j,a,b,⟨ne,ma,mb,pa,pb,?_⟩,ok⟩
  simp only [Net.HasWire,List.mem_cons,Prod.mk.injEq] at w ⊢
  grind

/-- Whether any principal pair passes a label test is invariant under all
    three changes of presentation, including fresh node names. -/
def GraphHasActive (sig : Signature α) (accept : α → α → Prop) : Graph α → Prop :=
  Quot.lift (fun g => g.HasActive sig accept) (by
    intro g h pres
    apply propext
    cases pres with
    | rename f inv l r =>
      refine ⟨active_rename (fun _ _ eq => by simpa only [l] using congrArg inv eq),fun p => ?_⟩
      have back := active_rename (f := inv) (fun _ _ eq => by simpa only [r] using congrArg f eq) p
      simpa only [undo_rename _ f inv l] using back
    | order ns ws => exact ⟨active_order ns ws,active_order ns.symm ws.symm⟩
    | flip x y rest eq =>
      cases g with
      | mk ns wires =>
        change wires = (x,y) :: rest at eq
        subst wires
        exact ⟨active_flip ns x y rest,active_flip ns y x rest⟩)

theorem phys_terminal_iff_no_rule (B : Machine R M) (g : Net (Cell R M)) :
    Schedule.Terminal (PhysStep B) (graphOf g) ↔
      ¬ g.HasActive (cellSignature R M) (fun a b => ∃ k, B.rule a b = some k) := by
  constructor
  · rintro done ⟨i,j,a,b,live,k,choice⟩
    exact done _ ⟨_,Fire.fire live choice⟩
  · intro stuck _ step
    have input {g h} {c} (edge : Fire B g c h) :
        GraphHasActive (cellSignature R M) (fun a b => ∃ k, B.rule a b = some k) g := by
      cases edge with
      | fire live choice => exact ⟨_,_,_,_,live,_,choice⟩
    exact stuck (input step.choose_spec)

end S8S10
