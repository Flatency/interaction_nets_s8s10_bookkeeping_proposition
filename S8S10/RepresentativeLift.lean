import S8S10.RepresentativeFire
import S8S10.ContractPresentation

namespace S8S10.RepresentativeLift

open RepresentativeFire

/-- Physical table application with the concrete allocator of the chosen representative. -/
inductive RawFire (B : Machine R M) : Net (Cell R M) → Charge → Net (Cell R M) → Prop where
  | fire {g i j a b patch} (enabled : ActiveAt (cellSignature R M) g i j a b)
      (choice : B.rule a b = some patch) :
      RawFire B g ⟨patch.commit,managerCount patch.rhs⟩ (contract (cellSignature R M) g i j a b patch.rhs)

theorem RawFire.graph {B : Machine R M} (raw : RawFire B g c h) :
    Fire B (graphOf g) c (graphOf h) := by
  cases raw with
  | fire ena sel => exact Fire.fire ena sel

theorem presentation_back {g h : Net α} (pres : Presentation g h) : Presentation h g := by
  cases pres with
  | rename f inv l r =>
    have restore : (g.renameNodes f).renameNodes inv = g := by
      have ep (e : Endpoint) : renameEndpoint inv (renameEndpoint f e) = e := by
        cases e <;> simp [renameEndpoint,l]
      cases g
      simp [Net.renameNodes,List.map_map,Function.comp_def,ep,l]
    simpa only [restore] using Presentation.rename (g.renameNodes f) inv f r l
  | order ns ws => exact .order ns.symm ws.symm
  | flip x y rest w =>
    obtain ⟨ns,ws⟩ := g
    change ws = _ at w
    subst ws
    exact .flip _ y x rest rfl

theorem declared_forward {g h : Net α} (pres : Presentation g h) (hg : PortsDeclared g) :
    PortsDeclared h := by
  cases pres with
  | rename f inv l r =>
    have ep (e : Endpoint) (decl : Declares g e) : Declares (g.renameNodes f) (renameEndpoint f e) := by
      cases e with
      | pin => trivial
      | port n k =>
        obtain ⟨a,ma⟩ := decl
        exact ⟨a,List.mem_map.mpr ⟨_,ma,rfl⟩⟩
    intro w mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact ⟨ep v.1 (hg v hv).1,ep v.2 (hg v hv).2⟩
  | order ns ws =>
    have ep (e : Endpoint) (decl : Declares g e) : Declares h e := by
      cases e with
      | pin => trivial
      | port n k =>
        obtain ⟨a,ma⟩ := decl
        exact ⟨a,ns.mem_iff.mp ma⟩
    intro w mem
    obtain ⟨a,b⟩ := hg w (ws.mem_iff.mpr mem)
    exact ⟨ep _ a,ep _ b⟩
  | flip x y rest eq =>
    obtain ⟨ns,ws⟩ := g
    change ws = _ at eq
    subst ws
    intro w mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨a,b⟩ := hg (x,y) (by simp)
      exact ⟨b,a⟩
    · exact hg w (List.mem_cons_of_mem _ mem)

theorem active_order {g h : Net α} (ns : g.nodes.Perm h.nodes) (ws : g.wires.Perm h.wires)
    (redex : ActiveAt sig g i j a b) : ActiveAt sig h i j a b := by
  obtain ⟨ne,ma,mb,sa,sb,w⟩ := redex
  exact ⟨ne,ns.mem_iff.mp ma,ns.mem_iff.mp mb,sa,sb,w.imp ws.mem_iff.mp ws.mem_iff.mp⟩

theorem active_flip {g : Net α} (eq : g.wires = (x,y) :: rest)
    (redex : ActiveAt sig g i j a b) :
    ActiveAt sig ⟨g.nodes,(y,x) :: rest⟩ i j a b := by
  obtain ⟨ne,ma,mb,sa,sb,w⟩ := redex
  refine ⟨ne,ma,mb,sa,sb,?_⟩
  simp only [Net.HasWire,eq,List.mem_cons,Prod.mk.injEq] at w ⊢
  grind

private def Target (B : Machine R M) (c : Charge) (t : Graph (Cell R M)) (g : Net (Cell R M)) :=
  ∃ u, RawFire B g c u ∧ graphOf u = t

private theorem transport {B : Machine R M} {g h : Net (Cell R M)} (pres : Presentation g h)
    (decl : PortsDeclared g) (target : Target B c t g) : Target B c t h := by
  obtain ⟨_,step,rfl⟩ := target
  cases step with
  | @fire i j a b p enabled choice =>
    cases pres with
    | rename f inv l r =>
      obtain ⟨ena,eq,_⟩ := fire_rename decl ⟨f,inv,l,r⟩ enabled choice
      exact ⟨_,.fire ena choice,eq⟩
    | order ns ws =>
      exact ⟨_,.fire (active_order ns ws enabled) choice,
        (ContractPresentation.contract_order _ _ _ _ _ _ ns ws).symm⟩
    | flip x y rest w =>
      exact ⟨_,.fire (active_flip w enabled) choice,
        (ContractPresentation.contract_flip _ _ _ _ _ _ _ x y rest w).symm⟩

/-- Lift one arbitrary graph firing to the specified raw representative. The
    original charge, including both commit and manager count, and the complete
    target graph are retained. Only the input wire declarations are required. -/
theorem lift_step {B : Machine R M} {g : Net (Cell R M)} (declared : PortsDeclared g)
    (step : Fire B (graphOf g) c h) : ∃ raw, RawFire B g c raw ∧ graphOf raw = h := by
  let predicate (c : Charge) (t : Graph (Cell R M)) : Graph (Cell R M) → Prop :=
    Quot.lift (fun r => PortsDeclared r → Target B c t r) (by
      intro r s pres
      have back := presentation_back pres
      exact propext ⟨fun proof d => transport pres (declared_forward back d)
        (proof (declared_forward back d)),
        fun proof d => transport back (declared_forward pres d)
          (proof (declared_forward pres d))⟩)
  have holds {q c t} (edge : Fire B q c t) : predicate c t q := by
    cases edge with
    | fire ena choice => exact fun _ => ⟨_,.fire ena choice,rfl⟩
  exact holds step declared

end S8S10.RepresentativeLift
