import S8S10.Interaction

namespace S8S10.ContractWire

/-- Every link carries one color at both ends, including socket endpoints
    that will disappear when the patch is glued into its context. -/
def Monochrome (paint : Joint → C) (links : List Link) : Prop :=
  ∀ u v, (u,v) ∈ links → paint u = paint v

private theorem remote_color (mono : Monochrome paint links)
    (hit : v ∈ links.filterMap (remote x)) : paint v = paint x := by
  obtain ⟨⟨a,b⟩,inside,atLink⟩ := List.mem_filterMap.mp hit
  have eq := mono a b inside
  simp only [remote] at atLink
  split at atLink
  · simp_all
  · split at atLink <;> simp_all

theorem color_suppress (mono : Monochrome paint links) (k : Nat) :
    Monochrome paint (suppress k links) := by
  intro u v inside
  have keep (mem : (u,v) ∈ links.filter (misses (.socket k))) : paint u = paint v :=
    mono u v (List.mem_filter.mp mem).1
  simp only [suppress] at inside
  split at inside
  next x y eq =>
    rcases List.mem_cons.mp inside with same | kept
    · cases same
      have hx : u ∈ links.filterMap (remote (.socket k)) := by simp [eq]
      have hy : v ∈ links.filterMap (remote (.socket k)) := by simp [eq]
      exact (remote_color mono hx).trans (remote_color mono hy).symm
    · exact keep kept
  next => exact keep inside

/-- Gluing only propagates equality through a common socket. This invariant
    does not depend on an incidence count or a socket enumeration order. -/
theorem color_glue (mono : Monochrome paint links) (holes : List Nat) :
    ∀ u v, (u,v) ∈ (holes.foldl (fun ws k => suppress k ws) links).filterMap leave →
      paint (.outer u) = paint (.outer v) := by
  induction holes generalizing links with
  | nil =>
    intro u v inside
    obtain ⟨⟨x,y⟩,edge,eq⟩ := List.mem_filterMap.mp inside
    cases x <;> cases y <;> simp_all [leave]
    apply mono _ _ edge
  | cons k rest ih => exact ih (color_suppress mono k)

/-- An old surviving wire and a fresh RHS wire may meet at a socket.
    Their common socket color then transports to the actual contractum. -/
theorem color_contract {s : Signature α} {g rhs : Net α} {a b : α} {i j : Nat}
    (paint : Joint → C)
    (old : ∀ u v, (u,v) ∈ g.wires → ∀ x y,
      oldEnd i j (s.aux a).length u = some x →
      oldEnd i j (s.aux a).length v = some y → paint x = paint y)
    (patch : ∀ u v, (u,v) ∈ rhs.wires → paint (newEnd g.nextId u) = paint (newEnd g.nextId v)) :
    ∀ u v, (u,v) ∈ (contract s g i j a b rhs).wires → paint (.outer u) = paint (.outer v) := by
  apply color_glue
  intro x y mem
  rcases List.mem_append.mp mem with frame | fresh
  · obtain ⟨⟨u,v⟩,edge,eq⟩ := List.mem_filterMap.mp frame
    cases left : oldEnd i j (s.aux a).length u <;>
      cases right : oldEnd i j (s.aux a).length v <;> simp [both,left,right] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact old u v edge _ _ left right
  · obtain ⟨⟨u,v⟩,edge,eq⟩ := List.mem_map.mp fresh
    cases eq
    exact patch u v edge

end S8S10.ContractWire
