import S8S10.DisjointNativeReduction
import S8S10.FrozenResidualTransfer
import S8S10.FrozenGarbageCost
import S8S10.SourceBranchMerge

namespace S8S10.DisjointNativeReduction

open Schedule (Trace)
open RepresentativeFire (PortsDeclared)

/-- The second component is kept literally fixed. The first may change its node names
    when allocations from the two components occupy the same address in isolation. -/
def Framed (fixed : Net Tag) (moving whole : Graph Tag) : Prop :=
  ∃ g, Separate g fixed ∧ PortsDeclared g ∧ graphOf g = moving ∧ graphOf (beside g fixed) = whole

private theorem off_fan {a b : Tag} (plain : (actionOf a b bit).pairing = none) :
    ¬ (a = .dupPos ∧ b = .dupNeg) := by
  rintro ⟨rfl,rfl⟩
  simp [actionOf] at plain

private theorem rechoose {a b : Tag} (plain : ¬ (a = .dupPos ∧ b = .dupNeg)) (p q : Bool) :
    nativeRhs p a b = nativeRhs q a b := by
  cases p <;> cases q <;> first | rfl | exact oracle_irrelevant_off_fans _ _ plain | exact (oracle_irrelevant_off_fans _ _ plain).symm

private theorem ordinary {a b : Tag} (plain : ¬ (a = .dupPos ∧ b = .dupNeg)) (p q : Bool) :
    actionOf a b p = actionOf a b q := by simp [actionOf,plain]

private theorem step_beside (o : Oracle) (edge : RefFire original x f y)
    (plain : f.action.pairing = none) (fixedDecl : PortsDeclared fixed)
    (wf : r.net.WellFormed nativeSignature boundary) (fr : Framed fixed (graphOf x.net) (graphOf r.net)) :
    ∃ e z, RefFire o r e z ∧ e.action = f.action ∧ Framed fixed (graphOf y.net) (graphOf z.net) := by
  obtain ⟨g,apart,gd,agrees,shared⟩ := fr
  cases edge with
  | @fire i j a b rhs active rule =>
    have typed : PortsDeclared rhs := .of_wellFormed (nativeRhs_valid _ _ _ _ rule)
    obtain ⟨ip,jp,localSite,_,localNext⟩ := FrozenResidualTransfer.relocate agrees.symm gd typed active
    obtain ⟨u,separated,du,part,total⟩ := contract_beside apart gd fixedDecl localSite typed
    have host := (active_beside apart gd fixedDecl).mpr (.inl localSite)
    obtain ⟨p,n,globalSite,_,globalNext⟩ := FrozenResidualTransfer.relocate shared (.of_wellFormed wf) typed host
    have off := off_fan plain
    have nextRule := (rechoose off (o r p n) _).trans rule
    refine ⟨_,_,RefFire.fire globalSite nextRule,ordinary off _ _,u,separated,du,
      part.trans localNext,(globalNext.trans total).symm⟩

/-- Replay any finite reference trace with no fan/fan decision on one component.
    The ambient oracle and its prior history are unrestricted. Every action and the
    entire disjoint second component are preserved at the end of every prefix. -/
theorem replay (o : Oracle) (path : Trace (RefFire original) fs x y)
    (ordinarySteps : ∀ f ∈ fs, f.action.pairing = none) (fixedDecl : PortsDeclared fixed)
    (wf : r.net.WellFormed nativeSignature boundary) (first : Framed fixed (graphOf x.net) (graphOf r.net)) :
    ∃ es z, Trace (RefFire o) es r z ∧ es.map Frame.action = fs.map Frame.action ∧
      Framed fixed (graphOf y.net) (graphOf z.net) := by
  induction path generalizing r with
  | nil => exact ⟨[],r,.nil,rfl,first⟩
  | cons edge tail ih =>
    obtain ⟨e,v,head,one,fr⟩ := step_beside o edge (ordinarySteps _ (.head _)) fixedDecl wf first
    obtain ⟨es,z,rest,same,last⟩ := ih (fun f m => ordinarySteps f (.tail _ m)) (head.wellFormed wf) fr
    exact ⟨_ :: _,z,.cons head rest,by simp only [List.map_cons,one,same],last⟩

private def sizes : Graph α → Nat × Nat :=
  Quot.lift (fun g => (g.nodes.length,g.wires.length)) (by
    intro g h ch
    cases ch with
    | rename => simp [Net.renameNodes]
    | order ns ws => exact Prod.ext ns.length_eq ws.length_eq
    | flip x y rest hw => simp [hw])

private theorem empty_of_graph {g : Net α} (zero : graphOf g = graphOf ⟨[],[]⟩) : g = ⟨[],[]⟩ := by
  have sz := congrArg sizes zero
  change (g.nodes.length,g.wires.length) = (0,0) at sz
  obtain ⟨ns,ws⟩ := Prod.mk.inj sz
  exact (Net.mk.injEq ..).mpr ⟨List.length_eq_zero_iff.mp ns,List.length_eq_zero_iff.mp ws⟩

/-- A clean-up trace ending at the empty graph lifts to an actual native run ending
    at the untouched rooted body, with the same ordered list of structural actions. -/
theorem clear_trace (o : Oracle) (path : Trace (RefFire original) fs x y)
    (ordinarySteps : ∀ f ∈ fs, f.action.pairing = none) (done : y.net = ⟨[],[]⟩)
    (fixedDecl : PortsDeclared live) (wf : r.net.WellFormed nativeSignature boundary)
    (first : Framed live (graphOf x.net) (graphOf r.net)) :
    ∃ es z, Trace (RefFire o) es r z ∧ graphOf z.net = graphOf live ∧
      es.map Frame.action = fs.map Frame.action := by
  obtain ⟨es,z,tr,same,g,_,_,last,whole⟩ := replay o path ordinarySteps fixedDecl wf first
  rw [done] at last
  obtain rfl := empty_of_graph last
  exact ⟨es,z,tr,by simpa [beside] using whole.symm,same⟩

private theorem erased_no_pairing (tr : Trace (RefFire o) fs x y)
    (only : ∀ f ∈ fs, f.action.positive = .eraPos ∨ f.action.negative = .eraNeg) :
    ∀ f ∈ fs, f.action.pairing = none := by
  induction tr with
  | nil => simp
  | cons head _ ih =>
    intro f m
    rcases List.mem_cons.mp m with rfl|later
    · have erase := only _ (.head _)
      cases head with
      | @fire i j a b rhs live rule =>
        change a = .eraPos ∨ b = .eraNeg at erase
        rcases erase with rfl|rfl <;> simp [frameOf,actionOf]
    · exact ih (fun e m => only e (.tail _ m)) _ later

/-- Erase the entire detached frozen compilation of any closed source, inside an
    arbitrary rooted body. The exact count counts each native cleanup interaction. -/
theorem clear (o : Oracle) (wf : r.net.WellFormed nativeSignature [.neg])
    (whole : graphOf r.net = graphOf (beside dead live)) (apart : Separate dead live)
    (deadDecl : PortsDeclared dead) (liveDecl : PortsDeclared live)
    (garbage : graphOf dead = graphOf (FrozenGarbage.net x)) (closed : x.Closed) :
    ∃ fs z, Trace (RefFire o) fs r z ∧ graphOf z.net = graphOf live ∧
      (∀ f ∈ fs, f.action.pairing = none) ∧ fs.length = (FrozenGarbage.net x).wires.length := by
  obtain ⟨⟨u,found⟩,allRuns⟩ := FrozenGarbage.cleanup closed o
  obtain ⟨⟨k,_,path⟩,normal⟩ := ReferenceDriver.sound found
  obtain ⟨v,fs,_,empty,tr,erasers⟩ := allRuns _ (.finite path normal)
  have off := erased_no_pairing tr erasers
  obtain ⟨es,z,run,endEq,actions⟩ := clear_trace o tr off empty liveDecl wf
    ⟨dead,apart,deadDecl,garbage,whole.symm⟩
  have balance := ErasureRegion.wire_balance (FrozenGarbage.wellFormed closed)
    (r := FrozenGarbage.startErase x) (fun _ _ _ _ live => .inr (FrozenGarbage.active_eraser closed live).2) tr.steps
  have sameLen : es.length = fs.length := by simpa using congrArg List.length actions
  refine ⟨es,z,run,endEq,?_,sameLen.trans (by simpa [empty,FrozenGarbage.startErase] using balance)⟩
  intro f m
  obtain ⟨e,mem,eq⟩ := List.mem_map.mp (actions ▸ List.mem_map_of_mem (f := Frame.action) m)
  exact eq ▸ off e mem

/-- Native rules on a component graph. The action records the actual pairing bit
    precisely at a fan/fan interaction, enabling projection of history-dependent runs. -/
inductive ComponentStep : Graph Tag → Action → Graph Tag → Prop where
  | fire {g i j a b bit rhs} (live : ActiveAt nativeSignature g i j a b)
      (rule : nativeRhs bit a b = some rhs) :
      ComponentStep (graphOf g) (actionOf a b bit) (graphOf (contract nativeSignature g i j a b rhs))

/-- A presentation of the two components at the same moment in an ambient run. -/
def Components (left right whole : Graph Tag) : Prop :=
  ∃ g h, Separate g h ∧ PortsDeclared g ∧ PortsDeclared h ∧ graphOf g = left ∧
    graphOf h = right ∧ graphOf (beside g h) = whole

private theorem project_step (first : Components left right (graphOf x.net)) (edge : RefFire o x f y) :
    (∃ l, ComponentStep left f.action l ∧ Components l right (graphOf y.net)) ∨
    (∃ r, ComponentStep right f.action r ∧ Components left r (graphOf y.net)) := by
  obtain ⟨g,h,sep,dg,dh,rfl,rfl,same⟩ := first
  cases edge with
  | @fire i j a b rhs live rule =>
    have typed : PortsDeclared rhs := .of_wellFormed (nativeRhs_valid _ _ _ _ rule)
    have decl := beside_declared dg dh
    obtain ⟨p,n,host,_,target⟩ := FrozenResidualTransfer.relocate same.symm decl typed live
    rcases (active_beside sep dg dh).mp host with l|r
    · obtain ⟨u,part,declared,here,total⟩ := contract_beside sep dg dh l typed
      exact .inl ⟨_,.fire l rule,u,h,part,declared,dh,here,rfl,total.symm.trans target⟩
    · obtain ⟨u,part,declared,here,total⟩ := contract_beside sep.symm dh dg r typed
      have swap := ContractPresentation.contract_order nativeSignature rhs p n a b
        (g := beside h g) (h := beside g h) List.perm_append_comm List.perm_append_comm
      exact .inr ⟨_,.fire r rule,g,u,part.symm,dg,declared,rfl,here,
        (beside_swap g u).trans (total.symm.trans (swap.trans target))⟩

/-- Project an arbitrary ambient schedule, allowing both components to run and allowing
    fan/fan decisions. Its actions are a shuffle of two actual native reduction traces.
    The projected fan steps inherit the observed decisions of the ambient oracle. -/
theorem project (first : Components left right (graphOf x.net)) (path : Trace (RefFire o) fs x y) :
    ∃ ls rs l r, Trace ComponentStep ls left l ∧ Trace ComponentStep rs right r ∧
      PortOrigin.SourceBranchMerge.Interleave ls rs (fs.map Frame.action) ∧
      Components l r (graphOf y.net) := by
  induction path generalizing left right with
  | nil => exact ⟨[],[],left,right,.nil,.nil,.nil,first⟩
  | cons head _ ih =>
    rcases project_step first head with ⟨l,step,next⟩|⟨r,step,next⟩
    · obtain ⟨ls,rs,a,b,later,other,order,done⟩ := ih next
      exact ⟨_::_,_,a,b,.cons step later,other,.left _ order,done⟩
    · obtain ⟨ls,rs,a,b,other,later,order,done⟩ := ih next
      exact ⟨_,_::_,a,b,other,.cons step later,.right _ order,done⟩

end S8S10.DisjointNativeReduction
