import S8S10.EagerCopyPortConstruction

namespace S8S10.PortOrigin.ReferenceReadbackVerdict

open Lamping
open LampingPublicCriterion (TerminalGraph retained)
open LampingReadbackConstruction (retainedRead translate)

/-- A diagnostic from Flatency's own traversal on the retained graph. -/
def failure? (g : TerminalGraph) (fuel : Nat) : Option AG.Readback.MachineFailure :=
  match translate g with
  | none => none
  | some net =>
    match net.runFuel () fuel with
    | .failed reason => some reason
    | _ => none

private theorem failed_excludes_done {N B W : Type} [Lamping.Graph.FiniteNames N]
    [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    [DecidableEq N] [DecidableEq B] [DecidableEq W]
    {g : Lamping.Graph.Net AG.signature N B W} {s : AG.Readback.MachineState g}
    (bad : AG.Readback.machineFuel g k s = .failed reason) :
    ∀ j v, AG.Readback.machineFuel g j s ≠ .done v := by
  induction k generalizing s with
  | zero => cases bad
  | succ k ih =>
    intro j v good
    cases j with
    | zero => cases good
    | succ j =>
      cases step : AG.Readback.machineStep g s with
      | next s' =>
        exact ih (by simpa only [AG.Readback.machineFuel,step] using bad) j v
          (by simpa only [AG.Readback.machineFuel,step] using good)
      | failed why => simp [AG.Readback.machineFuel,step] at good
      | done result => simp [AG.Readback.machineFuel,step] at bad

/-- Once a finite run returns an explicit machine failure, every read fuel
    gives no term, including budgets shorter than the failing run. -/
theorem all_fuel_of_failure (bad : failure? g k = some why) (j : Nat) :
    retainedRead g j = none := by
  cases trans : translate g with
  | none => simp [failure?,trans] at bad
  | some net =>
    cases ran : net.runFuel () k with
    | done v | exhausted s => simp [failure?,trans,ran] at bad
    | failed reason =>
      letI := net.nodeEquality
      letI := net.wireEquality
      change (match translate g with
        | none => none
        | some x => match x.runFuel () j with | .done term => some term | _ => none) = none
      rw [trans]
      change (match net.runFuel () j with | .done term => some term | _ => none) = none
      cases other : net.runFuel () j with
      | done v => exact (failed_excludes_done ran j v other).elim
      | failed | exhausted => rfl

open Term (lam app var)

/-- Under the outer binder h, the argument is λz. h (λw. w z). -/
def argument : Term := lam (app (var 1) (lam (app (var 0) (var 1))))

def source : Term := lam (app (lam (app (var 0) (var 0))) argument)
def eager : Placement := fun _ => true

/-- λh. h (λw. w (λz. h (λw. w z))). -/
def value : Term :=
  lam (app (var 0) (lam (app (var 0) (lam (app (var 2) (lam (app (var 0) (var 1))))))))

theorem closed : source.Closed := by simp [source,argument,Term.Closed,Term.Scoped]

theorem normalizes : source.NormalFormOf value :=
  Term.normalizeFor_sound (fuel := 2) (by decide)

private abbrev proposal : Oracle := fun _ _ _ => false
private def finished := ReferenceDriver.finish? proposal 14 (refInit eager source)
private theorem finished_some : finished.isSome := by decide +kernel
def endpoint : RefState := finished.get finished_some

private theorem ran : ReferenceDriver.finish? proposal 14 (refInit eager source) = some endpoint :=
  (Option.some_get finished_some).symm

theorem schedule :
    endpoint.past.length = 14 ∧ endpoint.past.reverse.all (fun f => f.action.pairing.isNone) = true := by
  decide +kernel

/-- All fourteen steps are ordinary interactions. Any report relation admits
    this run, and the native driver tested the entire final net for pairs. -/
theorem halt (D : CompleteKeyReference.Reports) :
    CompleteKeySpecification.Halt D eager source endpoint.past.reverse endpoint := by
  obtain ⟨⟨_,_,steps⟩,stop⟩ := ReferenceDriver.sound ran
  obtain ⟨fs,path,_⟩ := steps.labels
  have hist : endpoint.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace path
  have tr : Schedule.Trace (RefFire proposal) endpoint.past.reverse (refInit eager source) endpoint := by
    rwa [hist,List.reverse_reverse]
  exact ⟨FrozenExpansionTransfer.report_trace tr
    (fun f mem => Option.isNone_iff_eq_none.mp ((List.all_eq_true.mp schedule.2) f mem)),
    (ref_terminal_iff proposal endpoint).mp stop⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ambiguous : failure? (retained endpoint) 15 = some .ambiguousBinder := by decide +kernel

theorem unreadable (fuel : Nat) : retainedRead (retained endpoint) fuel = none :=
  all_fuel_of_failure ambiguous fuel

structure BinderCandidate where
  dbIndex : Nat
  nodeOrdinal : Nat
  owner : Source.Addr
  width : Nat
  seam : AG.Readback.ContextData
  deriving DecidableEq, Repr

structure VariableVisit where
  leaf : Source.Addr
  nodeOrdinal : Nat
  context : AG.Readback.ContextData
  candidates : List BinderCandidate
  deriving DecidableEq, Repr

/-- Inspect the pending variable task after the given number of machine steps.
    All addresses are Flatency access words on the translated physical graph. -/
def variableVisit (graph : TerminalGraph) (fuel : Nat) : Option VariableVisit :=
  match translate graph with
  | none => none
  | some net => by
    letI := net.nodeEquality
    letI := net.wireEquality
    exact Id.run do
      let .exhausted state := net.runFuel () fuel | return none
      let .read departure ctx stem frames :: _ := state.pending | return none
      let g := net.graph.net
      let .terminal arrival .var output := AG.Readback.scanOne g departure ctx | return none
      let path := stem ++ [departure]
      let indices := AG.Readback.binderCandidates g frames arrival.1 path output
      let names := (Lamping.Graph.FiniteNames.all : List net.graph.Node)
      let word := fun p => LampingProjection.address (AG.accessWord g p)
      let found := indices.filterMap fun i => frames[i]?.map fun f =>
        BinderCandidate.mk i (names.idxOf f.node) (word f.stem) f.index f.seam
      return some ⟨word path,names.idxOf arrival.1,output,found⟩

def outerBinder : Source.Addr := [.body,.arg]
def innerBinder : Source.Addr := outerBinder ++ [.body,.arg,.body,.arg]
def failingLeaf : Source.Addr := innerBinder ++ [.body,.fn]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Both lexical frames point to node ordinal 3. They differ at fan level 2.
    Each stored shell has width zero, so Flatency lists both indices. The
    independently reduced source locates the binder at the inner occurrence. -/
theorem candidate_frames :
    let inner : AG.Readback.ContextData := [.empty,.empty,.star .empty]
    let outer : AG.Readback.ContextData := [.empty,.empty,.o .empty]
    variableVisit (retained endpoint) 14 =
      some ⟨failingLeaf,3,inner,[⟨0,3,innerBinder,0,inner⟩,⟨2,3,outerBinder,0,outer⟩]⟩ ∧
      Source.subtermAt value failingLeaf = some (.var 0) ∧
      Source.binderAt value failingLeaf = some innerBinder := by decide +kernel

/-- The closed-input whole-net terminal readback claim fails even when its
    source happens to have a beta-normal form and no fan meeting was needed. -/
theorem not_terminal_readback (D : CompleteKeyReference.Reports) :
    ¬ (∀ {A t fs z}, t.Closed → CompleteKeySpecification.Halt D A t fs z →
      ∃ fuel v, retainedRead (retained z) fuel = some (LampingProjection.encode v) ∧
        t.NormalFormOf v) := by
  intro sound
  obtain ⟨fuel,_,read,_⟩ := sound closed (halt D)
  rw [unreadable fuel] at read
  contradiction

end S8S10.PortOrigin.ReferenceReadbackVerdict
