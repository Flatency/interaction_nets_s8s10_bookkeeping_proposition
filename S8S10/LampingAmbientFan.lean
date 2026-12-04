import S8S10.LampingRootFanSite
import S8S10.LampingContextCoverage
import Lamping.Lamping.InitialPathConstruction

namespace S8S10.PortOrigin.LampingAmbientFan

open Lamping Graph AG
open LampingRootFanSite (Site Fan)
open LampingContextCoverage (Domain Visible)
open LampingFanRoutes (Route)

variable {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
variable {g : Graph.Net signature N B W}

private theorem cast_turn {k : Kind} (eq : k = .op .fan) {p q : Port (.op .fan)}
    (rule : Traversal i (.op .fan) p q a b) : Traversal i k (eq.symm ▸ p) (eq.symm ▸ q) a b := by
  subst k; exact rule

private theorem write (f : Fan g) (branch : Bool) (a : Context) :
    LabelledTurn g (f.port (.inr branch)) (f.port (.inl ())) a
      (InitialOffsets.fanAt (g.label f.val).index branch a) :=
  .node f.val _ _ (cast_turn f.property (.direct (InitialOffsets.Event.apply_rel (.fan _ branch) a)))

private theorem through_corridor (r : TransparentCorridor g) (ctx : Context) :
    Labelling g r.edges ctx ctx := by
  have follow (e : AG.Endpoint g) (rest : List (AG.Endpoint g)) (trans : ∀ u v, (u,v) ∈ (e :: rest).zip rest →
      ∃ w d, g.wire u = .inr (.inr (w,d)) ∧ v = .inr (.inr (w,!d))) :
      Labelling g (e :: rest) ctx ctx := by
    induction rest generalizing e with
    | nil => exact .single _ _
    | cons f fs ih =>
      obtain ⟨w,d,i,j⟩ := trans e f (.head _)
      exact .cons (i ▸ j ▸ LabelledTurn.transparent w d ctx)
        (ih f (fun u v mem => trans u v (.tail _ mem)))
  obtain ⟨rest,shape⟩ := List.head?_eq_some_iff.mp r.start
  rw [shape]
  apply follow
  simpa [shape] using r.transparent

/-- The domain is obtained solely from the two outside pieces and their
    boundary contexts. Neither a local crossing nor a patch is tested. -/
def outside (s : Site g) (pre post : List (AG.Endpoint g)) (a b : Context) : Domain := fun x y c d =>
  Labelling g (pre ++ [g.wire (s.left.port (.inr x))]) a c ∧ Labelling g (s.right.port (.inr y) :: post) d b

/-- Reassemble a crossing, including every physical transparent turn,
    with precisely the supplied endpoint contexts on the outside pieces. -/
theorem plug (s : Site g) (parts : outside s pre post a b x y c d)
    (route : Route (g.label s.left.val).index (g.label s.right.val).index x y c d) :
    Labelling g (pre ++ s.segments x y ++ post) a b := by
  obtain ⟨front,back⟩ := parts
  have state := (LampingFanRoutes.route_iff ..).mp route
  let m := InitialOffsets.fanAt (g.label s.left.val).index x c
  have corridor := through_corridor s.corridor m
  have enter := front.append_seam corridor (by
    intro e f last first
    have le : e = g.wire (s.left.port (.inr x)) := by simpa using last.symm
    have he := Option.some.inj (first.symm.trans s.corridor.start)
    rw [le,Pairing.involutive,he,s.entry]
    exact write s.left x c)
  have leave := enter.append_seam back (by
    intro e f last first
    have le : g.wire (.inl s.corridor.last) = e := by
      rw [List.getLast?_append,s.corridor.finish] at last
      exact Option.some.inj last
    have he : s.right.port (.inr y) = f := Option.some.inj first
    rw [← le,Pairing.involutive,s.exitPort,← he]
    dsimp only [m]
    rw [state]
    exact (write s.right y d).reverse)
  simpa [LampingRootFanSite.Site.segments,List.append_assoc] using leave

theorem visible_iff (s : Site g) :
    Visible (outside s pre post a b) (g.label s.left.val).index (g.label s.right.val).index x y ↔
      Labelling g (pre ++ s.segments x y ++ post) a b := by
  constructor
  · rintro ⟨c,d,parts,path⟩
    exact plug s parts path
  · intro path
    obtain ⟨c,d,front,route,back⟩ := s.split x y pre post path
    exact ⟨c,d,⟨front,back⟩,route⟩

/-- Same observation after replacing the local crossing by its indexed
    Lamping RHS. The lower-index orientation is reversed when necessary. -/
def rhs (i j : Nat) (x y : Bool) (c d : Context) : Prop :=
  if i = j then x = y ∧ c = d
  else if i < j then Labelling (fanRight .fan i j)
    [.inr (.inl (.inl x)),.inl ⟨.inl x,.inr y⟩,.inl ⟨.inr y,.inl ()⟩] c d
  else Labelling (fanRight .fan j i)
    [.inr (.inl (.inl y)),.inl ⟨.inl y,.inr x⟩,.inl ⟨.inr x,.inl ()⟩] d c

theorem route_iff_rhs : Route i j x y c d ↔ rhs i j x y c d := by
  by_cases same : i = j
  · subst j; simpa [rhs] using LampingFanRoutes.ann_route i x y c d
  by_cases ord : i < j
  · simpa [rhs,same,ord] using LampingFanRoutes.comm_route ord x y c d
  have rev : Route i j x y c d ↔ Route j i y x d c :=
    (LampingFanRoutes.route_iff ..).trans (eq_comm.trans (LampingFanRoutes.route_iff ..).symm)
  simpa [rhs,same,ord] using rev.trans (LampingFanRoutes.comm_route (by omega : j < i) y x d c)

theorem replace_at (s : Site g) :
    Labelling g (pre ++ s.segments x y ++ post) a b ↔
      ∃ c d, outside s pre post a b x y c d ∧ rhs (g.label s.left.val).index (g.label s.right.val).index x y c d := by
  rw [← visible_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => route_iff_rhs

/-- Test a proposed replacement as a context relation. Only contexts
    supplied by these particular outside paths are observable. -/
def observes (domain : Domain) (localRule : Domain) (x y : Bool) : Prop :=
  ∃ c d, domain x y c d ∧ localRule x y c d

theorem replacement_of_agreement (s : Site g) {candidate : Domain}
    (agrees : ∀ c d, outside s pre post a b x y c d →
      (Route (g.label s.left.val).index (g.label s.right.val).index x y c d ↔ candidate x y c d)) :
    Labelling g (pre ++ s.segments x y ++ post) a b ↔ observes (outside s pre post a b) candidate x y := by
  rw [← visible_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right (agrees _ _)

theorem empty_outside {domain candidate : Domain} (absent : ∀ c d, ¬ domain x y c d) :
    ¬ observes domain candidate x y := fun ⟨c,d,available,_⟩ => absent c d available

end S8S10.PortOrigin.LampingAmbientFan
