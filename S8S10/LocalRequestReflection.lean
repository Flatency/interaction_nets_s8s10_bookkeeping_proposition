import S8S10.LocalRequestSimulation
import S8S10.EnabledGraph

namespace S8S10.PortOrigin.LocalRequestReflection

open LocalRequestMachine (Record Node machine decorate)

def tag : Node → Tag
  | .core a _ => a
  | .manager _ m => nomatch m

def erase (g : Net Node) : Net Tag := g.mapLabels tag

@[simp] theorem erase_decorate (g : Net Tag) (records : Nat → Tag → Record) :
    erase (decorate g records) = g := by
  cases g
  simp [erase,Net.mapLabels,decorate,List.map_map,Function.comp_def,tag]

private theorem erase_next (g : Net Node) : (erase g).nextId = g.nextId := by
  obtain ⟨nodes,wires⟩ := g
  induction nodes with
  | nil => rfl
  | cons head tail ih =>
    change max (head.1+1) ((erase ⟨tail,wires⟩).nextId) = max (head.1+1) (Net.nextId ⟨tail,wires⟩)
    rw [ih]

private theorem erase_contract (g rhs : Net Node) (i j : Nat) (a b : Tag) (p n : Record) :
    erase (contract (cellSignature Record Empty) g i j (.core a p) (.core b n) rhs) =
      contract nativeSignature (erase g) i j a b (erase rhs) := by
  unfold contract
  rw [erase_next]
  unfold erase Net.mapLabels
  simp only [Net.mk.injEq,List.map_append,List.map_map,List.filter_map]
  constructor
  · congr 1
  · rfl

private theorem erase_presentation {g h : Net Node} (pres : Presentation g h) :
    graphOf (erase g) = graphOf (erase h) := by
  cases pres with
  | rename f inv l r =>
    refine (graphOf_rename _ f inv l r).trans ?_
    congr 1
    simp [erase,Net.mapLabels,Net.renameNodes,List.map_map,Function.comp_def]
  | order nodes wires =>
    exact Quot.sound (.order (nodes.map _) wires)
  | flip x y rest eq =>
    exact Quot.sound (.flip (erase g) x y rest eq)

/-- Forget local records on the actual presentation quotient. -/
def eraseGraph : Graph Node → Graph Tag :=
  Quot.lift (fun raw => graphOf (erase raw)) (fun _ _ rel => erase_presentation rel)

@[simp] theorem erase_shadow (I : Lineage.Input) (r : RefState) :
    eraseGraph (graphOf (LocalRequestSimulation.shadow I r)) = graphOf r.net := by
  change graphOf (erase (decorate r.net _)) = _
  rw [erase_decorate]

private theorem erase_active {g : Net Node}
    (pair : ActiveAt (cellSignature Record Empty) g i j (.core a p) (.core b n)) :
    ActiveAt nativeSignature (erase g) i j a b :=
  ⟨pair.1,List.mem_map.mpr ⟨_,pair.2.1,rfl⟩,List.mem_map.mpr ⟨_,pair.2.2.1,rfl⟩,pair.2.2.2⟩

private theorem native_choice
    (select : machine.rule (.core a p) (.core b n) = some k) :
    ∃ bit rhs, nativeRhs bit a b = some rhs ∧ erase k.rhs = rhs ∧
      k.commit = some (actionOf a b bit) := by
  obtain ⟨bit,_,rest⟩ := Option.bind_eq_some_iff.mp select
  obtain ⟨rhs,h,e⟩ := Option.bind_eq_some_iff.mp rest
  cases e
  exact ⟨bit,rhs,h,erase_decorate ..,rfl⟩

/-- A physical step with its raw representative and the two principal addresses
    retained. The action comes from the selected physical patch. -/
inductive NamedFire : Net Node → Frame → Net Node → Prop where
  | fire {g i j a b p n k action}
      (active : ActiveAt (cellSignature Record Empty) g i j (.core a p) (.core b n))
      (rule : machine.rule (.core a p) (.core b n) = some k) (commit : k.commit = some action) :
      NamedFire g ⟨erase g,i,j,action⟩
        (contract (cellSignature Record Empty) g i j (.core a p) (.core b n) k.rhs)

theorem NamedFire.physical (step : NamedFire g f h) :
    Fire machine (graphOf g) ⟨some f.action,0⟩ (graphOf h) := by
  cases step with
  | fire active rule commit => simpa only [commit,noManagers] using Fire.fire active rule

theorem physical_named (step : Fire machine g c h) :
    ∃ raw f next, graphOf raw = g ∧ graphOf next = h ∧ NamedFire raw f next ∧ c = ⟨some f.action,0⟩ := by
  cases step with
  | @fire raw i j a b k active rule =>
    cases a with
    | manager _ m => exact nomatch m
    | core a p =>
      cases b with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨bit,_,_,_,commit⟩ := native_choice rule
        exact ⟨raw,_,_,rfl,rfl,.fire active rule commit,by simp [commit,noManagers]⟩

/-- Only answers for executed fan/fan events are compared. -/
def AnswersFrame (o : Oracle) (past : List Frame) (f : Frame) : Prop :=
  ∀ bit, f.action.pairing = some bit → o ⟨f.before,past⟩ f.positiveId f.negativeId = bit

theorem NamedFire.reflect (step : NamedFire g f h) (matchOracle : AnswersFrame o past f) :
    RefFire o ⟨erase g,past⟩ f ⟨erase h,f :: past⟩ := by
  cases step with
  | @fire i j a b p n k action active rule commit =>
    obtain ⟨bit,rhs,native,eraseK,chosen⟩ := native_choice rule
    obtain rfl : action = actionOf a b bit := Option.some.inj (commit.symm.trans chosen)
    let r : RefState := ⟨erase g,past⟩
    by_cases fans : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fans
      have bitEq : o r i j = bit := matchOracle bit rfl
      have real := RefFire.fire (oracle := o) (r := r) (erase_active active) (bitEq ▸ native)
      simpa only [frameOf,bitEq,erase_contract,eraseK,r] using real
    · have use : nativeRhs (o r i j) a b = some rhs := by
        cases o r i j <;> cases bit <;> simpa only [oracle_irrelevant_off_fans _ _ fans] using native
      have act : actionOf a b (o r i j) = actionOf a b bit := by simp [actionOf,fans]
      have real := RefFire.fire (oracle := o) (r := r) (erase_active active) use
      simpa only [frameOf,act,erase_contract,eraseK,r] using real

/-- The exact list of chronological frames determines the past at each query. -/
def AnswersTrace (o : Oracle) (past : List Frame) : List Frame → Prop
  | [] => True
  | f :: fs => AnswersFrame o past f ∧ AnswersTrace o (f :: past) fs

theorem reflect_trace (run : Schedule.Trace NamedFire fs g h) (ok : AnswersTrace o past fs) :
    Schedule.Trace (RefFire o) fs ⟨erase g,past⟩ ⟨erase h,fs.reverse ++ past⟩ := by
  induction run generalizing past with
  | nil => exact .nil
  | cons step _ ih =>
    simpa using Schedule.Trace.cons (step.reflect ok.1) (ih ok.2)

private theorem answers_executed (run : Schedule.Trace (RefFire o) fs r t) :
    AnswersTrace o r.past fs := by
  induction run with
  | nil => trivial
  | cons step _ ih =>
    cases step with
    | @fire i j a b rhs pair selected =>
      refine ⟨?_,ih⟩
      intro bit q
      change (if a == .dupPos && b == .dupNeg then some (o _ i j) else none) = some bit at q
      split at q
      · exact Option.some.inj q
      · contradiction

/-- Agreement is necessary as well as sufficient when the native events retain
    their physical site, action and pre-state. -/
theorem reflect_trace_iff (run : Schedule.Trace NamedFire fs g h) :
    Schedule.Trace (RefFire o) fs ⟨erase g,past⟩ ⟨erase h,fs.reverse ++ past⟩ ↔ AnswersTrace o past fs :=
  ⟨answers_executed,reflect_trace run⟩

theorem physical_trace (run : Schedule.Trace NamedFire fs g h) :
    Schedule.Trace (Fire machine) (fs.map (fun f => ⟨some f.action,0⟩)) (graphOf g) (graphOf h) := by
  induction run with
  | nil => exact .nil
  | cons step _ ih => exact .cons step.physical ih

/-- On quotiented states, each edge carries its own actual native representative. -/
def GraphCommit (g : Graph Tag) (c : Charge) (h : Graph Tag) : Prop :=
  ∃ bit r f t, graphOf r.net = g ∧ RefFire (fun _ _ _ => bit) r f t ∧
    c = ⟨some f.action,0⟩ ∧ graphOf t.net = h

theorem reflect_graph (step : Fire machine g c h) : GraphCommit (eraseGraph g) c (eraseGraph h) := by
  obtain ⟨raw,f,next,rfl,rfl,named,rfl⟩ := physical_named step
  let bit := f.action.pairing.getD false
  have ok : AnswersFrame (fun _ _ _ => bit) [] f := fun d eq => by simp [bit,eq]
  exact ⟨bit,_,_,_,rfl,named.reflect ok,rfl,rfl⟩

theorem reflect_graph_trace (run : Schedule.Trace (Fire machine) cs g h) :
    Schedule.Trace GraphCommit cs (eraseGraph g) (eraseGraph h) := by
  induction run with
  | nil => exact .nil
  | cons step _ ih => exact .cons (reflect_graph step) ih

/-- Totality is needed only at fan/fan pairs actually present in this state,
    including pairs disconnected from the root. -/
def Available (I : Lineage.Input) (r : RefState) : Prop :=
  ∀ i j, ActiveAt nativeSignature r.net i j .dupPos .dupNeg →
    (LocalRequestChoice.choose ((Lineage.history I r.past).lookup i)
      ((Lineage.history I r.past).lookup j)).isSome = true

theorem terminal_iff (o : Oracle) (available : Available I r) :
    Schedule.Terminal (PhysStep machine) (graphOf (LocalRequestSimulation.shadow I r)) ↔
      Schedule.Terminal (RefStep o) r := by
  constructor
  · intro halt
    apply (ref_terminal_iff o r).mpr
    intro i j a b active
    let recAt := fun (k : Nat) => (Lineage.history I r.past).lookup k
    have ruleBit : (LocalRequestMachine.decision a b (recAt i) (recAt j)).isSome = true := by
      by_cases fans : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := fans
        exact available i j active
      · simp [LocalRequestMachine.decision,fans]
    obtain ⟨bit,decided⟩ := Option.isSome_iff_exists.mp ruleBit
    obtain ⟨rhs,native⟩ := Option.isSome_iff_exists.mp
      (nativeRhs_total a b active.2.2.2.1 active.2.2.2.2.1 bit)
    have select : ∃ patch, machine.rule (.core a (recAt i)) (.core b (recAt j)) = some patch := by
      simp [machine,LocalRequestMachine.rule,decided,native]
    obtain ⟨_,select⟩ := select
    have physical : ActiveAt (cellSignature Record Empty) (LocalRequestSimulation.shadow I r)
        i j (.core a (recAt i)) (.core b (recAt j)) :=
      ⟨active.1,List.mem_map.mpr ⟨_,active.2.1,rfl⟩,List.mem_map.mpr ⟨_,active.2.2.1,rfl⟩,active.2.2.2⟩
    exact halt _ ⟨_,Fire.fire physical select⟩
  · intro halt _ ⟨_,fire⟩
    obtain ⟨_,raw,_,_,rep,step,_,_⟩ := reflect_graph fire
    have pair : raw.net.HasActive nativeSignature (fun _ _ => True) := by
      cases step with | fire active _ => exact ⟨_,_,_,_,active,trivial⟩
    have eq := congrArg (GraphHasActive nativeSignature fun _ _ => True) (rep.trans (erase_shadow I r))
    obtain ⟨i,j,a,b,active,_⟩ := (eq.mp pair : r.net.HasActive nativeSignature (fun _ _ => True))
    exact (ref_terminal_iff o r).mp halt i j a b active

end S8S10.PortOrigin.LocalRequestReflection
