import S8S10.LampingBindingCursorExamples

namespace S8S10.PortOrigin.LampingBindingExperiment

open Lamping AG Readback ExposureScheduling
open LampingProjection (encode direction)

/-- Keep the actual trace as evidence for an executable graph. The
    driver accepts a finite list of redex addresses in successive readbacks. -/
structure State (t : Lambda.Term) where
  graph : ExecutableNet (Boundary t)
  reachable : AG.GraphReachable (ActualNet.initial t) graph.graph

def State.domain (s : State t) (ct : Lambda.Closed t) : ReadbackDomain s.graph.graph.net (.inl ()) := by
  obtain ⟨_,tr⟩ := s.reachable
  exact LampingBindingCursor.trace_domain ct tr

private theorem input (s : State t) (ct : Lambda.Closed t) :
    let u := s.graph.readback (.inl ()) (s.domain ct)
    Lambda.Closed u ∧ AuxExposureDomain s.graph.graph (.inl ()) u initialBoundaryPolarity := by
  obtain ⟨_,tr⟩ := s.reachable
  obtain ⟨v,red,inputs,matching⟩ := initial_trace_soundness _ ct _ _ tr
  rw [ExecutableNet.readback_eq_of_matches _ _ _ matching]
  obtain ⟨flow⟩ := encode_flowBalance t 0
  obtain ⟨bal⟩ := encode_indexed_balance t 0
  exact ⟨red.scoped ct,inputs,matching,(s.domain ct).2.1,tr.flowBalance flow,rfl,_,rfl,tr.indexed_balance bal⟩

private theorem labelled (u : Lambda.Term) (ct : Lambda.Closed u) (r : Lambda.RedexOcc u) :
    LabelledExposureOccurrence u r := by
  generalize h : Lambda.Labelled.initLabels u = l
  have eq : l.erase = u := h ▸ Lambda.Labelled.erase_initLabels u
  subst u
  exact labelledExposureOccurrence_of_redex l ct r

def State.step (s : State t) (ct : Lambda.Closed t) (p : Lambda.Path) : Option (State t) :=
  let u := s.graph.readback (.inl ()) (s.domain ct)
  (Lambda.selectedRedexes u [p]).head?.map fun r =>
  let exposed := finiteAuxExposure (term := u) r (labelled u (input s ct).1 r) s.graph (input s ct).2
  let beta := exposed.betaRecipe
  ⟨beta.target,by
    obtain ⟨_,tr⟩ := s.reachable
    exact ⟨_,(tr.trans exposed.trace).trans (.single beta.actual_step)⟩⟩

def run (t : Term) (ct : t.Closed) (ps : List Source.Addr) : Option (State (encode t)) :=
  ps.foldlM (fun s p => s.step ((LampingProjection.index_scoped t 0).mpr ct) (p.map direction))
    ⟨ExecutableNet.initial _,⟨_,.refl _⟩⟩

private def atFan {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    (g : Graph.Net signature N B W) : AG.Endpoint g → Bool
  | .inl ⟨n,_⟩ => decide ((g.label n).sort = .op .fan)
  | _ => false

/-- Count physical departures at fan nodes along a recovered binding loop.
    The same node visited twice contributes twice. -/
def fanDepartures {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    (g : Graph.Net signature N B W) (es : List (AG.Endpoint g)) := es.countP (atFan g)

private theorem segment_bound {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    {g : Graph.Net signature N B W} (s : LampingRootFanSite.Site g) (x y : Bool) :
    2 ≤ fanDepartures g (s.segments x y) := by
  have start := s.corridor.start
  rw [s.entry] at start
  obtain ⟨rest,h⟩ := List.head?_eq_some_iff.mp start
  have counted (f : LampingRootFanSite.Fan g) (q : Port (.op .fan)) : atFan g (f.port q) = true := by
    simp [atFan,LampingRootFanSite.Fan.port,f.property]
  simp [fanDepartures,LampingRootFanSite.Site.segments,h,List.countP_cons,counted]
  omega

theorem two_fans_of_visit {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    {g : Graph.Net signature N B W} {edges : List (AG.Endpoint g)} (s : LampingRootFanSite.Site g)
    (seen : s.Visits x y edges) :
    2 ≤ fanDepartures g edges := by
  rcases seen with ⟨pre,post,rfl⟩ | ⟨pre,post,rfl⟩
  · have bound := segment_bound s x y
    simp only [fanDepartures,List.countP_append] at *
    omega
  · have bound := segment_bound s.flip y x
    simp only [fanDepartures,List.countP_append] at *
    omega

/-- A successful short count simultaneously certifies a genuine lexical
    binding and excludes every fan/fan corridor in that binding loop. -/
theorem excludes_corridor {B : Type} [Graph.FiniteNames B] [DecidableEq B] {root : B}
    (target : ExecutableNet B) (domain : ReadbackDomain target.graph.net root)
    (matching : Matches target.graph.net root (encode t))
    (observed : (LampingRootFanBindings.lookup target root domain v owner).map
      (fanDepartures target.graph.net) = some n) (few : n < 2) :
    Source.binderAt t v = some owner ∧ ∀ (s : LampingRootFanSite.Site target.graph.net) x y,
      ¬ LampingRootFanBindings.Witness s root x y v owner := by
  letI := target.nodeEquality
  letI := target.wireEquality
  obtain ⟨edges,found,count⟩ := Option.map_eq_some_iff.mp observed
  have loop := (LampingRootFanBindings.readLoop_iff domain matching).mp found
  refine ⟨(LampingBindingCursor.binding_iff matching).mpr ⟨_,loop⟩,?_⟩
  rintro s x y ⟨other,another,hit⟩
  cases LampingBindingCursor.loop_unique matching loop another
  have lower := two_fans_of_visit s hit
  omega

def counts (t : Term) (ct : t.Closed) (steps : List Source.Addr) (bindings : List (Source.Addr × Source.Addr)) :=
  (run t ct steps).map fun s => bindings.map fun (v,b) =>
    (LampingRootFanBindings.lookup s.graph (.inl ()) (s.domain ((LampingProjection.index_scoped _ 0).mpr ct)) v b).map
      (fun (edges : List (AG.Endpoint s.graph.graph.net)) => (edges.length,fanDepartures s.graph.graph.net edges))

def openBindings := [false,true].flatMap fun i => [false,true].map fun j =>
  (Source.openOccurrence i j,Source.copyY i)

def repeatedBindings := [false,true].flatMap fun i => [false,true].map fun j =>
  (RepeatedLocalHistory.underLambda i ++ RepeatedLocalHistory.occurrence j,
   RepeatedLocalHistory.underLambda i ++ RepeatedLocalHistory.binder j)

def openSteps : List Source.Addr := [[],Source.copyY false ++ [.body]]
def repeatedSteps : List Source.Addr := [[],RepeatedLocalHistory.underLambda false]

private def fanPort {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    (g : Graph.Net signature N B W) (e : AG.Endpoint g) : Option (Nat × Option Bool) := do
  let .inl ⟨n,p⟩ := e | none
  match (g.label n).sort,p with
  | .op .fan,.inl () => some ((g.label n).index,none)
  | .op .fan,.inr branch => some ((g.label n).index,some branch)
  | _,_ => none

inductive FanTurn where
  | write (level : Nat) (branch : Bool)
  | read (level : Nat) (branch : Bool)
  deriving BEq, Repr, DecidableEq

/-- Record the level and branch at actual turns. Reading a fan leaves
    on its chosen auxiliary. Writing a fan leaves on its principal. -/
def turns {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    (g : Graph.Net signature N B W) (edges : List (AG.Endpoint g)) :=
  (edges.zip edges.tail).filterMap fun (input,output) => do
    let (level,first) ← fanPort g (g.wire input)
    let (_,last) ← fanPort g output
    match first,last with
    | some x,none => return FanTurn.write level x
    | none,some y => return FanTurn.read level y
    | _,_ => none

section
variable {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
variable {g : Graph.Net signature N B W} {root : B}
variable [DecidableEq N] [DecidableEq B] [DecidableEq W]

def profile (tree : OccurrenceData.Tree g) (v owner : Source.Addr) := do
  let pre ← LampingBindingCursor.pathAt tree owner
  let loop ← LampingRootFanBindings.readLoop tree v owner
  return (turns g pre,turns g loop)

theorem profile_iff (domain : ReadbackDomain g root) (matching : Matches g root (encode t)) :
    profile (OccurrenceData.readbackTree domain) v owner = some (prefixTurns,loopTurns) ↔
      ∃ parent : RootAccess g root, ∃ edges, accessWord g parent.val = owner.map direction ∧
        LampingBindingCursor.LexicalLoop g root v owner edges ∧
        turns g parent.val = prefixTurns ∧ turns g edges = loopTurns := by
  constructor
  · intro found
    obtain ⟨pre,hpre,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨edges,hit,out⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨parent,word,rfl⟩ := (LampingBindingCursor.path_iff domain matching).mp hpre
    cases out
    exact ⟨parent,edges,word,(LampingRootFanBindings.readLoop_iff domain matching).mp hit,rfl,rfl⟩
  · rintro ⟨parent,edges,word,loop,rfl,rfl⟩
    have pre := (LampingBindingCursor.path_iff domain matching).mpr ⟨parent,word,rfl⟩
    simp [profile,pre,(LampingRootFanBindings.readLoop_iff domain matching).mpr loop]
end

private def portionsAt (s : State t) (ct : Lambda.Closed t) (pairs : List (Source.Addr × Source.Addr)) :
    List (Option (List FanTurn × List FanTurn)) := by
  letI : DecidableEq s.graph.graph.Node := s.graph.nodeEquality
  letI : DecidableEq s.graph.graph.Wire := s.graph.wireEquality
  let tree := OccurrenceData.readbackTree (s.domain ct)
  exact pairs.map fun (v,b) => profile tree v b

def portions (t : Term) (ct : t.Closed) (steps : List Source.Addr) (pairs : List (Source.Addr × Source.Addr)) :=
  (run t ct steps).map fun s => portionsAt s ((LampingProjection.index_scoped _ 0).mpr ct) pairs

-- Executable checks of the two concrete traces, separate from the theorems above.
#guard counts Source.openSource OpenPlacementResult.closed openSteps openBindings ==
  some [some (21,1),some (22,1),some (21,1),some (22,1)]
#guard counts RepeatedSource.source RepeatedCoverageFrontier.closed repeatedSteps repeatedBindings ==
  some (List.replicate 4 (some (4,0)))

private def branches := [false,true].flatMap fun i => [false,true].map fun j => (i,j)

#guard portions Source.openSource OpenPlacementResult.closed openSteps openBindings ==
  some (branches.map fun (i,j) => some ([.write 0 i],[.write 1 j]))
#guard portions RepeatedSource.source RepeatedCoverageFrontier.closed repeatedSteps repeatedBindings ==
  some (branches.map fun (i,j) => some ([.write 0 i,.write 1 j],[]))

/-- Contrast the endpoint-node test with the actual scoped binding query
    for an independently proposed owner. Neither test receives the expected
    answer or a node name chosen by the experiment. -/
private def compareAt (s : State t) (ct : Lambda.Closed t) (pairs : List (Source.Addr × Source.Addr)) :
    List (Option (Bool × Bool)) := by
  letI : DecidableEq s.graph.graph.Node := s.graph.nodeEquality
  letI : DecidableEq s.graph.graph.Wire := s.graph.wireEquality
  let tree := OccurrenceData.readbackTree (s.domain ct)
  exact pairs.map fun (v,b) => do
    let use ← LampingBindingCursor.endNode tree v
    let owner ← LampingBindingCursor.endNode tree b
    return (decide (use = owner),(LampingRootFanBindings.readLoop tree v b).isSome)

def compareOwners (t : Term) (ct : t.Closed) (steps : List Source.Addr) (pairs : List (Source.Addr × Source.Addr)) :=
  (run t ct steps).map fun s => compareAt s ((LampingProjection.index_scoped _ 0).mpr ct) pairs

#guard compareOwners Source.openSource OpenPlacementResult.closed openSteps (branches.map fun (i,j) =>
  (Source.openOccurrence i j,Source.copyY (!i))) == some (List.replicate 4 (some (true,false)))

#guard compareOwners RepeatedSource.source RepeatedCoverageFrontier.closed repeatedSteps (branches.map fun (i,j) =>
  (RepeatedLocalHistory.underLambda i ++ RepeatedLocalHistory.occurrence j,
   RepeatedLocalHistory.underLambda (!i) ++ RepeatedLocalHistory.binder j)) ==
  some (List.replicate 4 (some (true,false)))

end S8S10.PortOrigin.LampingBindingExperiment
