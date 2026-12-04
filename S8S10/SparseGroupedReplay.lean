import S8S10.SparseGroupedSource
import S8S10.CompleteFamilyScript
import S8S10.GroupedCellAccess

namespace S8S10.PortOrigin.SparseGroupedReplay

open LampingProjection (encode)
open FiniteSourceHistory (initial run)
open SparseGroupedSource (wires GraphWire)
open GroupedSelfLive (src closed cut)
open GroupedConservativeGap (sockets)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

private theorem unscoped {sh : GroupedLambdaSockets.Shell}
    (hit : GroupedLambdaSockets.unique t s ticket region = some sh) :
    sh ∈ GroupedLambdaSockets.shells t s ticket [] := by
  rcases sh with ⟨a,m,b⟩
  have mem : (a,m,b) ∈ GroupedLambdaSockets.shells t s ticket region := by
    rw [GroupedSocketDomain.unique_iff.mp hit]
    exact .head _
  exact GroupedSocketDomain.shell_iff.mpr ⟨by cases a <;> rfl,(GroupedSocketDomain.shell_iff.mp mem).2⟩

/-- Any lexical edge accepted by the older scoped socket geometry survives
    the independent search for matching lambdas, even on a partial row. -/
theorem scoped_wire (ran : run (initial t) ps = some s)
    (hit : GroupedSocketDomain.Wire t s k i j h) :
    (h.varMark,h.binder) ∈ wires t s k i j := by
  obtain ⟨pt,pm,p,atP,nt,nm,n,atN,leaf,bind,owns⟩ := hit
  let c := GroupedCellAccess.candidate p n (h.path,h.varMark)
  have geom : GroupedCellAccess.Geometry t s k i j c :=
    ⟨pt,pm,p,atP,nt,nm,n,atN,_,(LambdaSocketGeometry.leaf_iff _).mpr leaf,rfl⟩
  have bound := (geom.binding ran).mpr (by simpa [c,GroupedCellAccess.candidate,bind] using owns)
  obtain ⟨q,idx,path,atV⟩ := leaf
  apply SparseGroupedSource.mem_wires.mpr
  refine ⟨pt,pm,nt,nm,p,unscoped atP,n,unscoped atN,bind,n.1 ++ h.path,?_,bound⟩
  exact (LambdaSocketGeometry.leaf_iff _).mpr ⟨q,idx,by simp [path,List.append_assoc],atV⟩

/-- At the end of a complete finite family development, Flatency's replay
    realizes the whole marked snapshot's erasure on a single physical graph. -/
theorem family_graph {t : Term} (ct : t.Closed) (family : RepresentativePortReplay.FamilyScript t ps)
    (ran : run (initial t) ps = some s) :
    ∃ G : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode t)),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (encode t)) G ∧
      Lamping.AG.Matches G.net (.inl ()) (encode s.erase) := by
  obtain ⟨v,h,complete,paths⟩ := family
  obtain ⟨u,go,erased⟩ := LampingProjection.replay_history h.derivation.valid
    (s := initial t) (by rw [FiniteSourceHistory.initial_erase])
  rw [paths,ran] at go
  cases Option.some.inj go
  have cl := (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨G,tr,_⟩ := LampingProducerPorts.replay cl complete
  obtain ⟨reach,matched⟩ := LampingMarkedWireCheck.replay_domain cl tr
  rw [← erased] at matched
  exact ⟨G,reach,matched⟩

/-- The graph can now be queried for every port and every cell. -/
theorem replay {t : Term} (ct : t.Closed) (family : RepresentativePortReplay.FamilyScript t ps)
    (ran : run (initial t) ps = some s) :
    ∃ G : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode t)),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (encode t)) G ∧
      ∀ k i j x b, (x,b) ∈ wires t s k i j ↔ GraphWire G.net (.inl ()) t s k i j x b := by
  obtain ⟨G,reach,matched⟩ := family_graph ct family ran
  exact ⟨G,reach,fun _ _ _ _ _ => SparseGroupedSource.graph_iff matched⟩

theorem frozen_family : RepresentativePortReplay.FamilyScript src SparseGroupedSource.script :=
  CompleteFamilyScript.sound (rounds := [[Source.innerRedex],[[]]]) (by decide +kernel)

theorem mixed_family : RepresentativePortReplay.FamilyScript src (GroupedSelfLive.script false) :=
  CompleteFamilyScript.sound (rounds := [[Source.innerRedex],[[]],
    [cut false false,cut true true,cut false true,cut true false]]) (by decide +kernel)

/-- The two contacts share a physical replay. The loop reads all traverse
    the same graph, with the two sets of original socket tickets kept distinct. -/
theorem frozen_graph : ∃ G : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode src)),
    Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (encode src)) G ∧ ∀ b i j,
      (∃ x m, GraphWire G.net (.inl ()) src SparseGroupedSource.snapshot (sockets b) i j x m) ↔ i = j := by
  obtain ⟨G,reach,same⟩ := replay closed frozen_family SparseGroupedSource.ran
  refine ⟨G,reach,fun b i j => ?_⟩
  constructor
  · rintro ⟨x,m,loop⟩
    exact (SparseGroupedSource.diagonal b i j).mp
      ⟨(x,m),_,_,SparseGroupedSource.ran,(same _ _ _ _ _).mpr loop⟩
  · rintro rfl
    have nonempty : (wires src SparseGroupedSource.snapshot (sockets b) i i).isEmpty = false := by
      cases b <;> cases i <;> decide +kernel
    obtain ⟨⟨x,m⟩,member⟩ := List.isEmpty_eq_false_iff_exists_mem.mp nonempty
    exact ⟨x,m,(same _ _ _ _ _).mp member⟩

/-- All four loops for the mixed COMM witness coexist in a second
    reachable graph after the complete development of the four gates. -/
theorem mixed_graph : ∃ G : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode src)),
    Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (encode src)) G ∧
      ∀ i j, ∃ x m, GraphWire G.net (.inl ()) src (SparseGroupedSource.mixedState false)
        GroupedSelfLive.tickets i j x m := by
  have ran : run (initial src) (GroupedSelfLive.script false) = some (SparseGroupedSource.mixedState false) :=
    (Option.some_get _).symm
  obtain ⟨G,reach,same⟩ := replay closed mixed_family ran
  refine ⟨G,reach,fun i j => ?_⟩
  have nonempty : (wires src (SparseGroupedSource.mixedState false) GroupedSelfLive.tickets i j).isEmpty = false := by
    cases i <;> cases j <;> decide +kernel
  obtain ⟨⟨x,m⟩,member⟩ := List.isEmpty_eq_false_iff_exists_mem.mp nonempty
  exact ⟨x,m,(same _ _ _ _ _).mp member⟩

end S8S10.PortOrigin.SparseGroupedReplay
