import S8S10.LampingFanRoutes
import Lamping.Lamping.CorridorOccurrenceSeams
import Lamping.Lamping.CorridorReverse

namespace S8S10.PortOrigin.LampingRootFanSite

open Lamping Graph AG

variable {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
variable {g : Graph.Net signature N B W}

abbrev Fan (g : Graph.Net signature N B W) := {n : N // (g.label n).sort = .op .fan}

def Fan.port (f : Fan g) (k : Port (.op .fan)) : AG.Endpoint g :=
  .inl ⟨f.val,f.property.symm ▸ k⟩

structure Site (g : Graph.Net signature N B W) where
  left : Fan g
  right : Fan g
  corridor : TransparentCorridor g
  entry : Sum.inl corridor.first = left.port (.inl ())
  exitPort : Sum.inl corridor.last = right.port (.inl ())

def Site.flip (s : Site g) : Site g :=
  ⟨s.right,s.left,s.corridor.reverse,s.exitPort,s.entry⟩

/-- Consecutive departures entering the first auxiliary, crossing the
    principal wire, and exiting the second auxiliary, in the ambient graph. -/
def Site.segments (s : Site g) (x y : Bool) : List (AG.Endpoint g) :=
  g.wire (s.left.port (.inr x)) :: (s.corridor.edges ++ [s.right.port (.inr y)])

/-- Both orientations name cells in the original left/right order. -/
def Site.Visits (s : Site g) (x y : Bool) (edges : List (AG.Endpoint g)) : Prop :=
  s.segments x y <:+: edges ∨ s.flip.segments y x <:+: edges

private theorem uncast {k : Kind} (h : k = .op .fan) {p q : Port (.op .fan)}
    (rule : Traversal i k (h.symm ▸ p) (h.symm ▸ q) a b) :
    Traversal i (.op .fan) p q a b := by
  subst k
  exact rule

private theorem fan_turn {f : Fan g} {p q : Port (.op .fan)} {a b : Context}
    (turn : LabelledTurn g (f.port p) (f.port q) a b) :
    Traversal (g.label f.val).index (.op .fan) p q a b := by
  obtain ⟨v,he,rule⟩ := turn.from_node f.val (f.property.symm ▸ p) rfl
  have hv : (f.property.symm ▸ q : Port (g.label f.val).sort) = v := by
    injection he with eq
    exact eq_of_heq (Sigma.mk.inj eq).2
  subst v
  exact uncast f.property rule

/-- Extract this occurrence from a labelling of the whole path. Its two
    outside pieces retain their labels, including the actual seam contexts. -/
theorem Site.split (s : Site g) (x y : Bool) (pre post : List (AG.Endpoint g))
    (whole : Labelling g (pre ++ s.segments x y ++ post) a b) :
    ∃ c d, Labelling g (pre ++ [g.wire (s.left.port (.inr x))]) a c ∧
      LampingFanRoutes.Route (g.label s.left.val).index (g.label s.right.val).index x y c d ∧
      Labelling g (s.right.port (.inr y) :: post) d b := by
  let input := g.wire (s.left.port (.inr x))
  let output := s.right.port (.inr y)
  obtain ⟨middle,front,back⟩ := Labelling.corridor_seams s.corridor (pre ++ [input]) (output :: post)
    (by simpa [Site.segments,input,output,List.append_assoc] using whole)
  rw [s.entry,List.append_assoc] at front
  obtain ⟨c,before,first⟩ := Labelling.split_segment (pre := pre) front
  cases first with
  | cons enter unit =>
    cases unit
    cases back with
    | cons leave last =>
      change LabelledTurn g (g.wire (g.wire (s.left.port (.inr x)))) _ _ _ at enter
      rw [g.wire.involutive] at enter leave
      rw [s.exitPort] at leave
      exact ⟨c,_,before,⟨leftRoutePath .fan .fan _ _ x y _ _ _ (fan_turn enter) (fan_turn leave)⟩,last⟩

theorem Site.support (s : Site g) (proper : ProperPath g edges) (seen : s.Visits x y edges) :
    Patch.supports (decide ((g.label s.left.val).index = (g.label s.right.val).index)) x y = true := by
  obtain ⟨a,b,labels⟩ := proper
  apply (LampingFanRoutes.native_support ..).mpr
  rcases seen with ⟨pre,post,rfl⟩ | ⟨pre,post,rfl⟩
  · obtain ⟨c,d,_,path,_⟩ := s.split x y pre post labels
    exact ⟨c,d,path⟩
  · obtain ⟨c,d,_,path,_⟩ := s.flip.split y x pre post labels
    exact ⟨d,c,(LampingFanRoutes.route_iff ..).mpr ((LampingFanRoutes.route_iff ..).mp path).symm⟩

end S8S10.PortOrigin.LampingRootFanSite
