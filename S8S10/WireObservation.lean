import S8S10.ContractWirePath
import S8S10.Persistence

namespace S8S10.WireObservation

open ContractWirePath (ends_unique no_loop)
open RepresentativeFire (Names)

def Monochrome (g : Net α) (c : Endpoint → Bool) : Prop :=
  ∀ u v, (u,v) ∈ g.wires → c u = c v

theorem Monochrome.across (mono : Monochrome g c) (edge : g.HasWire u v) : c u = c v :=
  edge.elim (mono u v) (fun h => (mono v u h).symm)

/-- Boolean assignments constant along each wire distinguish every pair
    of distinct disconnected endpoints in a linear matching. -/
theorem wire_iff_colors {g : Net α} (unique : (FanNativeWires.ends g.wires).Nodup) (u v : Endpoint) :
    g.HasWire u v ↔ u ≠ v ∧ ∀ c, Monochrome g c → c u = c v := by
  classical
  constructor
  · intro edge
    exact ⟨fun eq => no_loop unique (eq ▸ edge),fun _ mono => mono.across edge⟩
  · rintro ⟨ne,all⟩
    let marked (x : Endpoint) := x = u ∨ g.HasWire u x
    have cross {x y} (e : g.HasWire x y) : marked x → marked y := by
      rintro (rfl | a)
      · exact .inr e
      · exact .inl (unique_mate unique e a.symm)
    let c (x : Endpoint) := decide (marked x)
    have mono : Monochrome g c := by
      intro x y w
      apply Bool.eq_iff_iff.mpr
      simpa only [c,decide_eq_true_eq] using
        (show marked x ↔ marked y from ⟨cross (.inl w),cross (.inr w)⟩)
    have src : c u = true := decide_eq_true (show marked u from .inl rfl)
    have hit : marked v := of_decide_eq_true ((all c mono).symm.trans src)
    exact hit.resolve_left ne.symm

private theorem undo (f : Names) (e : Endpoint) :
    renameEndpoint f.undo (renameEndpoint f.name e) = e := by cases e <;> simp [renameEndpoint,f.left]

theorem graphOf_eq_of_colorings {g h : Net α} (f : Names)
    (left : g.WellFormed sig boundary) (right : h.WellFormed sig boundary)
    (nodes : (g.renameNodes f.name).nodes.Perm h.nodes)
    (same : ∀ c : Endpoint → Bool, Monochrome g (c ∘ renameEndpoint f.name) ↔ Monochrome h c) :
    graphOf g = graphOf h := by
  apply ContractWirePath.graphOf_eq_of_names f left right nodes
  intro u v
  have inj : Function.Injective (renameEndpoint f.name) :=
    fun _ _ h => by simpa only [undo] using congrArg (renameEndpoint f.undo) h
  rw [wire_iff_colors (ends_unique left),wire_iff_colors (ends_unique right)]
  constructor
  · rintro ⟨ne,bind⟩
    exact ⟨fun eq => ne (inj eq),fun c mono => bind _ ((same c).mpr mono)⟩
  · rintro ⟨ne,bind⟩
    refine ⟨fun eq => ne (congrArg _ eq),?_⟩
    intro c mono
    let back := c ∘ renameEndpoint f.undo
    have eq : back ∘ renameEndpoint f.name = c := by funext x; simp [back,Function.comp_def,undo]
    have colors := bind back ((same back).mp (eq.symm ▸ mono))
    simpa only [back,Function.comp_apply,undo] using colors

end S8S10.WireObservation
