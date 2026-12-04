import S8S10.Problem

namespace S8S10

namespace Net

def AllLabels (P : α → Prop) (g : Net α) := ∀ n a, (n,a) ∈ g.nodes → P a

private theorem allLabels_presentation (P : α → Prop) (pres : Presentation g h) :
    AllLabels P g ↔ AllLabels P h := by
  cases pres with
  | rename f inv l r =>
    constructor
    · intro old n a mem
      obtain ⟨⟨m,b⟩,bm,eq⟩ := List.mem_map.mp mem
      cases eq
      exact old _ _ bm
    · intro new n a mem
      exact new (f n) a (List.mem_map.mpr ⟨(n,a),mem,rfl⟩)
  | order ns ws => exact ⟨fun old n a mem => old n a (ns.mem_iff.mpr mem),
                           fun new n a mem => new n a (ns.mem_iff.mp mem)⟩
  | flip => rfl

end Net

def Graph.AllLabels (P : α → Prop) : Graph α → Prop :=
  Quot.lift (Net.AllLabels P) (fun _ _ pres => propext (Net.allLabels_presentation P pres))

/-- Every firing preserves a predicate of individual node records if its
    local rule does so for every node of the selected patch. -/
theorem Fire.allLabels {B : Machine R M} {P : Cell R M → Prop}
    (birth : ∀ a b patch, P a → P b → B.rule a b = some patch → patch.rhs.AllLabels P)
    (edge : Fire B g c h) (before : g.AllLabels P) : h.AllLabels P := by
  cases edge with
  | @fire net i j a b patch active choice =>
    have inputs : net.AllLabels P := before
    have fresh := birth a b patch (inputs i a active.2.1) (inputs j b active.2.2.1) choice
    intro n t mem
    rcases List.mem_append.mp mem with resident | allocated
    · exact inputs n t (List.mem_filter.mp resident).1
    · obtain ⟨⟨slot,tag⟩,member,eq⟩ := List.mem_map.mp allocated
      cases eq
      exact fresh slot _ member

/-- Discharge the public rule-availability obligation from a local record
    invariant, for every reachable graph and every presentation of that graph. -/
theorem enabled_of_label_invariant {B : Implementation R M} (P : Cell R M → Prop)
    (seed : ∀ A t, t.Closed → (B.initial A t).AllLabels P)
    (birth : ∀ a b patch, P a → P b → B.rule a b = some patch → patch.rhs.AllLabels P)
    (available : ∀ a b, P a → P b → (cellSignature R M).principal a = .pos →
      (cellSignature R M).principal b = .neg → ∃ patch, B.rule a b = some patch) :
    EnabledTotal B := by
  have keep {s t k} (path : Schedule.Steps (PhysStep B.toMachine) k s t) :
      s.AllLabels P → t.AllLabels P := by
    induction path with
    | nil => exact id
    | cons edge _ ih =>
      obtain ⟨_,fire⟩ := edge
      exact fun old => ih (fire.allLabels birth old)
  intro live raw rep i j a b active
  obtain ⟨A,t,_,closed,path⟩ := live.property
  have present : (graphOf raw).AllLabels P := rep.symm ▸ keep path (seed A t closed)
  exact available a b (present _ _ active.2.1) (present _ _ active.2.2.1)
    active.2.2.2.1 active.2.2.2.2.1

end S8S10
