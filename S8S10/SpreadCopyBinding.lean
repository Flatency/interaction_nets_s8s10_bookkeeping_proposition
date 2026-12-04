import S8S10.SpreadCopyMeeting
import S8S10.ForkChainPhysical

namespace S8S10.PortOrigin.SpreadCopyMeeting

open Source (Addr)
open Schedule (Steps)
open GroupedRequestMachine (Node)
open GroupedRequestOrigins (Label)

/-- Read variable groups from the negative front and candidate binders
    from the positive front, in their actual socket order. -/
def portTable (resolve : List Lineage.Port → List Addr) (g : Net Node) (u : Development.Marked)
    (event owner inside : Addr) (p n : Nat) (i j : Bool) := do
  let some (.core .dupPos pos) := g.nodes.lookup p | none
  let some (.core .dupNeg neg) := g.nodes.lookup n | none
  let uses ← Label.ports neg i
  let binders ← Label.ports pos j
  SourceEventCells.probe u event owner inside (fun _ => resolve uses) (fun _ => resolve binders) i j

def readTable (g : Net Node) (u : Development.Marked) (sourceCut event owner inside : Addr) (p n : Nat) :=
  portTable (fun ps => ps.map fun pin => pin.request.origin.drop (sourceCut.length+2)) g u event owner inside p n

theorem port_table (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (resolve : List Addr → List Addr) (u : Development.Marked) (event owner inside : Addr) :
    portTable (fun ps => resolve (ps.map (fun pin => pin.request.origin))) (FrontCopyReplay.decode r) u event owner inside p n =
      SourceEventCells.probe u event owner inside (fun b => resolve (GroupedRequestMachine.absoluteUses m.fork b))
        (fun b => resolve (GroupedRequestMachine.absoluteUses m.fork b)) := by
  obtain ⟨_,_,_,live,_⟩ := located ct pre hit
  funext i j
  unfold portTable
  rw [ForkChainPhysical.lookup_node ct pre live.2.1,ForkChainPhysical.lookup_node ct pre live.2.2.1]
  dsimp only
  rw [(port_groups ct pre hit i).2,(port_groups ct pre hit j).1]
  simp [SourceEventCells.probe,List.map_map,Function.comp_def]

theorem physical_table (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (u : Development.Marked) (event : Addr) :
    readTable (FrontCopyReplay.decode r) u m.cut event m.owner m.inside p n =
      SourceEventCells.probe u event m.owner m.inside (CompilerForkPath.arm m.fork) (CompilerForkPath.arm m.fork) := by
  obtain ⟨_,_,_,live,h⟩ := located ct pre hit
  funext i j
  unfold readTable portTable
  rw [ForkChainPhysical.lookup_node ct pre live.2.1,ForkChainPhysical.lookup_node ct pre live.2.2.1]
  dsimp only
  rw [(port_groups ct pre hit i).2,(port_groups ct pre hit j).1]
  simp [SourceEventCells.probe,ForkChainLabels.absolute_arm,List.map_map,Function.comp_def,h.fn]

/-- A legal source development may relocate the selected redex and change
    its surroundings. Contract its intact marked subtree at its current
    address and use the physical ports to read the resulting whole term. -/
theorem developed (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial t) moves = some late)
    (intact : RepeatedLocalHistory.subtree late event = RepeatedLocalHistory.subtree (FiniteSourceHistory.initial t) m.cut) :
    ∃ u, FiniteSourceHistory.run (FiniteSourceHistory.initial t) (moves ++ [event]) = some u ∧
      (∀ i j, readTable (FrontCopyReplay.decode r) u m.cut event m.owner m.inside p n i j =
        some ((CompilerForkPath.arm m.fork i).filter (CompilerForkPath.arm m.fork j).contains)) ∧
      BindingChoice.select (readTable (FrontCopyReplay.decode r) u m.cut event m.owner m.inside p n) = some true := by
  obtain ⟨_,_,fork,_,h⟩ := located ct pre hit
  have marked := intact.trans ((CompiledForkBeta.initial_subtree t m.cut).trans (congrArg _ h.redex))
  let b := CompiledForkBeta.stamp ((m.cut ++ [Branch.fn]) ++ [Branch.body]) m.fork.body
  let arg := CompiledForkBeta.stamp (m.cut ++ [Branch.arg]) m.argument
  change RepeatedLocalHistory.subtree late event = some (.app ⟨m.cut,[]⟩ (.lam ⟨m.cut ++ [.fn],[]⟩ b) arg) at marked
  obtain ⟨u,fire⟩ := CompiledForkBeta.step_here marked
  have owns : CopiedSourceBinder.Owns arg.erase m.owner m.inside := by
    rw [CompiledForkBeta.stamp_erase]; exact ⟨_,h.binder,h.use⟩
  have bound (i v) (hv : v ∈ CompilerForkPath.arm m.fork i) :
      Source.subtermAt b.erase v = some (.var (v.count .body)) := by
    rw [CompiledForkBeta.stamp_erase]; exact CompiledForkCells.valid_arm (CompiledForkCells.valid_lookup fork) i v hv
  have eq := SourceEventCells.intersection fire marked owns bound bound
  obtain ⟨early,_,cells,ann⟩ := source_cells ct pre hit
  refine ⟨u,(CompiledIdentityBinding.after_script legal).trans fire,?_⟩
  rw [physical_table ct pre hit]
  have same := funext fun i => funext fun j => (eq i j).trans (cells i j).symm
  exact ⟨eq,same.symm ▸ ann⟩

/-- The source cut and the branch word identify this meeting across
    schedules. The two source cells use their own object addresses. -/
theorem across (ct : t.Closed) (a : Steps (RefStep o₁) k₁ (refInit A t) r)
    (b : Steps (RefStep o₂) k₂ (refInit A t) s)
    (left : locate r p n = some x) (right : locate s v w = some y)
    (cut : x.cut = y.cut) (path : x.pos.path.map Prod.snd = y.pos.path.map Prod.snd)
    (owner : x.owner = y.owner) (inside : x.inside = y.inside) (u : Development.Marked) :
    readTable (FrontCopyReplay.decode r) u x.cut x.cut x.owner x.inside p n =
      readTable (FrontCopyReplay.decode s) u y.cut y.cut y.owner y.inside v w := by
  obtain ⟨_,_,dx,_,hx⟩ := located ct a left
  obtain ⟨_,_,dy,_,hy⟩ := located ct b right
  have same : x.fork.owner = y.fork.owner := hx.fn.trans ((congrArg (· ++ [Branch.fn]) cut).trans hy.fn.symm)
  have root := Option.some.inj (((same ▸ hx.leftRoot) : ForkChainMeeting.rootFork _ _ y.fork.owner = _).symm.trans hy.leftRoot)
  have ids := (ForkChainSchedule.path_unique (compileRoot_wellFormed A t ct) hx.left hy.left root path).2
  have fork := Option.some.inj ((ids ▸ dx).symm.trans dy)
  rw [physical_table ct a left,physical_table ct b right]
  simp only [cut,owner,inside,fork]

end S8S10.PortOrigin.SpreadCopyMeeting
