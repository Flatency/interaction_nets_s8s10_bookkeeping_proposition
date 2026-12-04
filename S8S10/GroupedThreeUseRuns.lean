import S8S10.GroupedReferenceProjection
import S8S10.GroupedPhysicalObservation
import S8S10.ThreeUseResidualBindings
import S8S10.PassiveGraph

namespace S8S10.PortOrigin.GroupedThreeUseRuns

open GroupedRequestMachine (Node Record machine implementation init erase)
open ThreeUseLocalDomain (source)

def initial := init allLAPP source
def nf : Term := .lam (.var 0)

export GroupedReferenceProjection (Site RawFire Framed trace_physical)
namespace Site
export GroupedReferenceProjection.Site (mk i j a b fire)
end Site
namespace RawFire
export GroupedReferenceProjection.RawFire (fire physical)
end RawFire
namespace Framed
export GroupedReferenceProjection.Framed (fire)
end Framed

private def dirs : Wire → List (Nat × Nat)
  | (.port i 0,.port j 0) => [(i,j),(j,i)]
  | _ => []

private theorem dirs_spec (w : Wire) (i j : Nat) :
    (i,j) ∈ dirs w ↔ w = (.port i 0,.port j 0) ∨ w = (.port j 0,.port i 0) := by
  obtain ⟨a,b⟩ := w
  cases a with
  | pin => simp [dirs]
  | port x k => cases b with
    | pin => cases k <;> simp [dirs]
    | port y l => cases k <;> cases l <;> simp [dirs,Prod.ext_iff,eq_comm,and_comm]

private def labels (g : Net Node) (id : Nat) (p : Polarity) := g.nodes.filterMap fun (i,a) =>
  if i == id && (cellSignature Record Empty).principal a == p then some a else none

private theorem labels_spec :
    a ∈ labels g i p ↔ (i,a) ∈ g.nodes ∧ (cellSignature Record Empty).principal a = p := by
  simp only [labels,List.mem_filterMap]
  constructor
  · rintro ⟨⟨k,b⟩,mem,h⟩
    split at h <;> simp_all
  · rintro ⟨mem,sgn⟩
    exact ⟨(i,a),mem,by simp [sgn]⟩

/-- Enumerate both orientations of all principal wires, including garbage, and
    every matching pair of labels on the actual nodes. -/
def sites (g : Net Node) : List Site :=
  (g.wires.flatMap dirs).flatMap fun (i,j) =>
    if i == j then [] else
      (labels g i .pos).flatMap fun a => (labels g j .neg).map fun b => ⟨i,j,a,b⟩

theorem sites_spec (g : Net Node) (s : Site) :
    s ∈ sites g ↔ ActiveAt (cellSignature Record Empty) g s.i s.j s.a s.b := by
  obtain ⟨i,j,a,b⟩ := s
  simp only [sites,List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,y⟩,⟨w,hw,dir⟩,acts⟩
    split at acts
    · contradiction
    next ne =>
      obtain ⟨u,hu,row⟩ := List.mem_flatMap.mp acts
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp row
      cases eq
      obtain ⟨hu,su⟩ := labels_spec.mp hu
      obtain ⟨hv,sv⟩ := labels_spec.mp hv
      refine ⟨by simpa using ne,hu,hv,su,sv,?_⟩
      rcases (dirs_spec ..).mp dir with rfl | rfl
      · exact .inl hw
      · exact .inr hw
  · rintro ⟨ne,ha,hb,sa,sb,wire⟩
    refine ⟨(i,j),?_,?_⟩
    · rcases wire with hw | hw
      · exact ⟨_,hw,(dirs_spec ..).mpr (.inl rfl)⟩
      · exact ⟨_,hw,(dirs_spec ..).mpr (.inr rfl)⟩
    · simp only [beq_iff_eq,ne,↓reduceIte,List.mem_flatMap,List.mem_map]
      exact ⟨a,labels_spec.mpr ⟨ha,sa⟩,b,labels_spec.mpr ⟨hb,sb⟩,rfl⟩

def fireAt (g : Net Node) (i j : Nat) : Option (Charge × Net Node) := do
  let s ← (sites g).find? fun s => s.i == i && s.j == j
  s.fire g

private theorem fireAt_sound (h : fireAt g i j = some (c,next)) : RawFire g c next := by
  obtain ⟨s,found,fired⟩ := Option.bind_eq_some_iff.mp h
  exact .fire ((sites_spec ..).mp (List.mem_of_find?_eq_some found)) fired

def replay (g : Net Node) : List (Nat × Nat) → Option (List Charge × Net Node)
  | [] => some ([],g)
  | (i,j) :: tail => do
    let (c,u) ← fireAt g i j
    let (cs,v) ← replay u tail
    return (c::cs,v)

theorem replay_trace (run : replay g script = some (cs,t)) :
    Schedule.Trace RawFire cs g t ∧ cs.length = script.length := by
  induction script generalizing g cs with
  | nil => cases run; exact ⟨.nil,rfl⟩
  | cons site rest ih =>
    obtain ⟨⟨c,u⟩,edge,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨ls,v⟩,next,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨post,len⟩ := ih next
    exact ⟨.cons (fireAt_sound edge) post,by simp [len]⟩

def formerPrefix := ThreeUseLocalDomain.script ++ ThreeUseLocalDomain.remaining

def finishScript : List (Nat × Nat) := [(12,13),(20,21),(18,17),(19,15),(21,22)]

private def atScript (script : List (Nat × Nat)) : Net Node :=
  ((replay initial script).map Prod.snd).getD initial

def afterThree := atScript ThreeUseLocalDomain.script
def afterSeven := atScript formerPrefix
def afterUpper := atScript (formerPrefix ++ [(12,13)])

def finalCheck (g : Net Node) :=
  g.wires.all PassiveGraph.passive && decide (g.nodes.map Prod.fst).Nodup &&
    Readback.readAt (erase g) ((erase g).nodes.length+2) [] (.pin 0) == some nf

/-- Count exactly those schedules whose every leaf is passive and reads I at
    the required depth. Reject the whole tree at a missing rule, an early
    or late halt, a non-structural charge, or a failed readback. -/
def count : Nat → Net Node → Option Nat
  | 0,g => if finalCheck g then some 1 else none
  | k+1,g => do
    let pairs := sites g
    guard (!pairs.isEmpty)
    let sizes ← pairs.mapM fun s => do
      let (c,u) ← s.fire g
      guard (c.commit.isSome && c.managers == 0)
      count k u
    return sizes.sum

private theorem all_present {xs : List α} {f : α → Option β} (h : xs.mapM f = some ys) (inside : x ∈ xs) :
    ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => cases inside
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v,ha,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨values,tail,_⟩ := Option.bind_eq_some_iff.mp rest
    rcases List.mem_cons.mp inside with rfl | mem
    · exact ⟨v,ha⟩
    · exact ih tail mem

private theorem final_of_count (ok : count 0 g = some size) : finalCheck g = true := by
  cases h : finalCheck g <;> simp_all [count]

private theorem final_observation (ok : finalCheck g = true) :
    Schedule.Terminal (PhysStep machine) (graphOf g) ∧ readsDecorated (graphOf g) nf := by
  unfold finalCheck at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  exact ⟨PassiveGraph.terminal_of_passive machine g ok.1.1,
    ⟨g,erase g,rfl,GroupedRequestMachine.core_erase ok.1.2,_,ok.2⟩⟩

private theorem next_checked (ok : count (n+1) g = some size) :
    sites g ≠ [] ∧ ∀ s ∈ sites g, ∃ c u k, s.fire g = some (c,u) ∧
      c.commit.isSome = true ∧ c.managers = 0 ∧ count n u = some k := by
  unfold count at ok
  obtain ⟨_,nonempty,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sizes,all,_⟩ := Option.bind_eq_some_iff.mp rest
  constructor
  · intro eq; simp [eq,guard] at nonempty
  · intro s inside
    obtain ⟨k,h⟩ := all_present all inside
    obtain ⟨⟨c,u⟩,hit,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hc,countOk⟩ := Option.bind_eq_some_iff.mp rest
    have vis : c.commit.isSome && c.managers == 0 := by
      by_cases good : (c.commit.isSome && c.managers == 0) = true
      · exact good
      · simp [guard,good] at hc
    exact ⟨c,u,k,hit,(Bool.and_eq_true_iff.mp vis).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp vis).2,countOk⟩

abbrev RawStep := Schedule.Unlabelled RawFire

private theorem zero_stops (ok : count 0 g = some size) : Schedule.Terminal RawStep g := by
  intro h step
  obtain ⟨c,actual⟩ := step
  exact (final_observation (final_of_count ok)).1 _ ⟨c,actual.physical⟩

private theorem checked_edge (ok : count (n+1) g = some size) (edge : RawFire g c h) :
    c.commit.isSome ∧ c.managers = 0 ∧ ∃ k, count n h = some k := by
  cases edge with
  | @fire site pair hit =>
    obtain ⟨_,_,k,hv,visible,zero,child⟩ := (next_checked ok).2 site ((sites_spec ..).mpr pair)
    cases Option.some.inj (hit.symm.trans hv)
    exact ⟨visible,zero,k,child⟩

private theorem prefix_count (ok : count n g = some size) (path : Schedule.Steps RawStep k g h) :
    ∃ d cnt, n = k+d ∧ count d h = some cnt := by
  induction path generalizing n size with
  | nil => exact ⟨n,size,by simp,ok⟩
  | cons first _ ih =>
    cases n with
    | zero => exact False.elim (zero_stops ok _ first)
    | succ n =>
      obtain ⟨_,edge⟩ := first
      obtain ⟨k,child⟩ := (checked_edge ok edge).2.2
      obtain ⟨d,cnt,len,next⟩ := ih child
      exact ⟨d,cnt,by omega,next⟩

private theorem terminal_check (ok : count n g = some size) (halt : Schedule.Terminal RawStep g) :
    n = 0 ∧ finalCheck g := by
  cases n with
  | zero => exact ⟨rfl,final_of_count ok⟩
  | succ n =>
    obtain ⟨ne,all⟩ := next_checked ok
    obtain ⟨s,mem⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨c,u,_,hit,_⟩ := all s mem
    exact False.elim (halt u ⟨c,RawFire.fire ((sites_spec ..).mp mem) hit⟩)

private theorem bounded (ok : count n g = some size) : ¬ Schedule.InfiniteRun RawStep g := by
  induction n generalizing g size with
  | zero => rintro ⟨f,start,step⟩; exact zero_stops ok _ (start ▸ step 0)
  | succ n ih =>
    rintro ⟨f,start,first⟩
    obtain ⟨c,edge⟩ : RawStep g (f 1) := start ▸ first 0
    obtain ⟨k,next⟩ := (checked_edge ok edge).2.2
    exact ih next ⟨fun j => f (j+1),rfl,fun j => first (j+1)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem counted : count 12 initial = some 106 := by decide +kernel

theorem prefix_le_twelve (path : Schedule.Steps RawStep k initial g) : k ≤ 12 := by
  obtain ⟨_,_,len,_⟩ := prefix_count counted path
  omega

theorem active_fires (path : Schedule.Steps RawStep k initial g) {s : Site}
    (live : ActiveAt (cellSignature Record Empty) g s.i s.j s.a s.b) :
    ∃ c u, s.fire g = some (c,u) := by
  obtain ⟨d,cnt,_,ok⟩ := prefix_count counted path
  cases d with
  | zero =>
    have final := final_of_count ok
    simp only [finalCheck,Bool.and_eq_true] at final
    have all := List.all_eq_true.mp final.1.1
    rcases live.2.2.2.2.2 with w | w <;> exact Bool.noConfusion (all _ w)
  | succ =>
    obtain ⟨c,u,_,hit,_⟩ := (next_checked ok).2 s ((sites_spec ..).mpr live)
    exact ⟨c,u,hit⟩

theorem terminal_read (path : Schedule.Steps RawStep k initial g) (halt : Schedule.Terminal RawStep g) :
    k = 12 ∧ ReadsRoot (erase g) nf := by
  obtain ⟨d,cnt,len,ok⟩ := prefix_count counted path
  obtain ⟨rfl,fin⟩ := terminal_check ok halt
  simp only [finalCheck,Bool.and_eq_true,beq_iff_eq] at fin
  exact ⟨by omega,_,fin.2⟩

/-- All maximal schedules on the executable raw net terminate after twelve
    interactions. Each terminal remains terminal after quotienting and reads I. -/
theorem every_raw_schedule (run : Schedule.MaximalRun RawStep initial outcome) :
    ∃ h, outcome = some (12,h) ∧ Schedule.Terminal (PhysStep machine) (graphOf h) ∧
      readsDecorated (graphOf h) nf := by
  cases run with
  | finite path halt =>
    obtain ⟨d,size,len,last⟩ := prefix_count counted path
    obtain ⟨rfl,done⟩ := terminal_check last halt
    simp at len
    exact ⟨_,by simp [len],final_observation done⟩
  | infinite chain => exact False.elim (bounded counted chain)

set_option linter.unusedVariables false in
theorem every_raw_charge (prefixPath : Schedule.Steps RawStep k initial g) (edge : RawFire g c h) :
    c.commit.isSome ∧ c.managers = 0 := GroupedReferenceProjection.raw_visible edge

private theorem atScript_trace (ok : (replay initial script).isSome) :
    ∃ cs, replay initial script = some (cs,atScript script) ∧
      Schedule.Trace (Fire machine) cs (graphOf initial) (graphOf (atScript script)) ∧
      Cost.work (managerCount initial) cs = script.length := by
  obtain ⟨⟨cs,g⟩,played⟩ := Option.isSome_iff_exists.mp ok
  have here : atScript script = g := by simp [atScript,played]
  obtain ⟨run,size⟩ := replay_trace played
  rw [here]
  exact ⟨cs,played,trace_physical run,(zeroManager_trace_cost initial (trace_physical run)).trans size⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

theorem first_checkpoint :
    ∃ cs, replay initial ThreeUseLocalDomain.script = some (cs,afterThree) ∧
      Schedule.Trace (Fire machine) cs (graphOf initial) (graphOf afterThree) ∧
      Cost.work (managerCount initial) cs = 3 :=
  atScript_trace (script := ThreeUseLocalDomain.script) (by decide +kernel)

theorem old_stall_checkpoint :
    ∃ cs, replay initial formerPrefix = some (cs,afterSeven) ∧
      Schedule.Trace (Fire machine) cs (graphOf initial) (graphOf afterSeven) ∧
      Cost.work (managerCount initial) cs = 7 :=
  atScript_trace (script := formerPrefix) (by decide +kernel)

theorem lower_checkpoint :
    ∃ cs, replay initial (formerPrefix ++ [(12,13)]) = some (cs,afterUpper) ∧
      Schedule.Trace (Fire machine) cs (graphOf initial) (graphOf afterUpper) ∧
      Cost.work (managerCount initial) cs = 8 :=
  atScript_trace (script := formerPrefix ++ [(12,13)]) (by decide +kernel)

def afterTwelve := atScript (formerPrefix ++ finishScript)

/-- Keep the seven choices of the execution which failed on the old machine.
    The new machine actually commits both source-selected fan interactions
    and returns the ordinary source normal form. -/
theorem repaired_run :
    ∃ cs, replay initial (formerPrefix ++ finishScript) = some (cs,afterTwelve) ∧
      Schedule.Trace (Fire machine) cs (graphOf initial) (graphOf afterTwelve) ∧
      Cost.work (managerCount initial) cs = 12 ∧
      Schedule.Terminal (PhysStep machine) (graphOf afterTwelve) ∧
      readsDecorated (graphOf afterTwelve) nf ∧ source.NormalFormOf nf := by
  obtain ⟨cs,played,run,work⟩ :=
    atScript_trace (script := formerPrefix ++ finishScript) (by decide +kernel)
  have done : finalCheck afterTwelve = true := by decide +kernel
  exact ⟨cs,played,run,work,(final_observation done).1,(final_observation done).2,ThreeUseLocalDomain.normalizes⟩

def selectedAt (g : Net Node) (i j : Nat) : Option Bool := do
  let (c,_) ← fireAt g i j
  (← c.commit).pairing

theorem checkpoint_choices :
    selectedAt afterThree 12 13 = BindingChoice.select ThreeUseBindings.table ∧
    selectedAt afterSeven 12 13 = BindingChoice.select ThreeUseBindings.table ∧
    selectedAt afterUpper 20 21 = BindingChoice.select ThreeUseResidualBindings.lower_table := by
  rw [ThreeUseBindings.selects_ann,ThreeUseResidualBindings.lower_selects_ann]
  decide +kernel

abbrev saved := ThreeUseBindings.contractum.toList

private def anchor (child : Bool) : Net Node := if child then afterUpper else afterThree
private def pos (child : Bool) : Nat := if child then 20 else 12
private def neg (child : Bool) : Nat := if child then 21 else 13

private theorem anchor_read (child : Bool) :
    GroupedPhysicalObservation.table (anchor child) source saved (pos child) (neg child) =
      if child then ThreeUseResidualBindings.lower_table else ThreeUseBindings.table := by
  funext i j
  cases child <;> cases i <;> cases j <;> decide +kernel

private def fan (a : Action) : Bool := a.positive == .dupPos && a.negative == .dupNeg

/-- Classify the producing frame independently of the records at the current pair.
    Compare both actual complete node records with the independently validated
    records for that source fork. Missing recognition fails the audit. -/
private def inspectFan (past : List Frame) (g : Net Node) (i j : Nat) (a : Action) : Bool :=
  if fan a then
    match ThreeUseResidualBindings.classifyEncounter past i j with
    | none => false
    | some child =>
      decide (g.nodes.lookup i = (anchor child).nodes.lookup (pos child)) &&
      decide (g.nodes.lookup j = (anchor child).nodes.lookup (neg child)) &&
      (a.pairing == some true)
  else true

private theorem inspectFan_sound (hf : fan a) (passed : inspectFan past g i j a) :
    ∃ child, ThreeUseResidualBindings.classifyEncounter past i j = some child ∧
      GroupedPhysicalObservation.table g source saved i j =
        ThreeUseResidualBindings.readAtEncounter past i j ∧
      ∃ d, BindingChoice.select (ThreeUseResidualBindings.readAtEncounter past i j) = some d ∧
        a.pairing = some d := by
  unfold inspectFan at passed
  rw [if_pos hf] at passed
  cases found : ThreeUseResidualBindings.classifyEncounter past i j with
  | none => simp [found] at passed
  | some child =>
    simp only [found,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at passed
    have same : GroupedPhysicalObservation.table g source saved i j =
        GroupedPhysicalObservation.table (anchor child) source saved (pos child) (neg child) := by
      funext x y
      simp only [GroupedPhysicalObservation.table,passed.1.1,passed.1.2]
    exact ⟨child,rfl,same.trans ((anchor_read _).trans (ThreeUseResidualBindings.reads_classified found).symm),
      true,ThreeUseResidualBindings.selected_classified found,passed.2⟩

private def audit : Nat → List Frame → Net Node → Bool
  | 0,_,g => finalCheck g
  | k+1,past,g => (sites g).all fun s =>
    match s.fire g with
    | some (c,u) =>
      match c.commit with
      | some a => inspectFan past g s.i s.j a &&
          audit k (⟨erase g,s.i,s.j,a⟩ :: past) u
      | none => false
    | none => false

set_option linter.unusedVariables false in
theorem histories_cover (path : Schedule.Steps RawStep k initial g) (step : RawFire g c u) :
    ∃ f, Framed g f u ∧ c.commit = some f.action := by
  obtain ⟨f,framed,rfl⟩ := GroupedReferenceProjection.raw_frame step
  exact ⟨f,framed,rfl⟩

set_option linter.unusedVariables false in
theorem trace_frames (pre : Schedule.Steps RawStep k initial g)
    (run : Schedule.Trace RawFire cs g h) :
    ∃ fs, Schedule.Trace Framed fs g h ∧ cs.map Charge.commit = fs.map (fun f => some f.action) := by
  obtain ⟨fs,path,rfl⟩ := GroupedReferenceProjection.charge_frames run
  exact ⟨fs,path,by simp [List.map_map,Function.comp_def,GroupedReferenceProjection.charge]⟩

private theorem audit_next (ok : audit n past g) (step : Framed g f u) :
    inspectFan past g f.positiveId f.negativeId f.action ∧
      ∃ k, audit k (f::past) u := by
  cases step with
  | @fire c u a s live hit commit =>
    cases n with
    | zero =>
      exact False.elim ((final_observation ok).1 _ ⟨c,(RawFire.fire live hit).physical⟩)
    | succ k =>
      have good := List.all_eq_true.mp ok s ((sites_spec ..).mpr live)
      simp only [hit,commit,Bool.and_eq_true] at good
      exact ⟨good.1,k,good.2⟩

private theorem audit_prefix (ok : audit n past g) (path : Schedule.Trace Framed fs g h) :
    ∃ k, audit k (fs.reverse ++ past) h := by
  induction path generalizing n past with
  | nil => exact ⟨n,ok⟩
  | cons first _ ih =>
    obtain ⟨k,next⟩ := (audit_next ok first).2
    simpa using ih next

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem audited : audit 12 [] initial := by decide +kernel

/-- Every actual framed prefix of this input, at either source fork and
    regardless of allocation order, gives literally the same four lists of
    lexical witnesses from the local records and from the independent birth
    reconstruction. The actual machine commits the defined source decision. -/
theorem every_fan_read (run : Schedule.Trace Framed fs initial g) (step : Framed g f u)
    (positive : f.action.positive = .dupPos) (negative : f.action.negative = .dupNeg) :
    ∃ child, ThreeUseResidualBindings.classifyEncounter fs.reverse f.positiveId f.negativeId = some child ∧
      GroupedPhysicalObservation.table g source saved f.positiveId f.negativeId =
        ThreeUseResidualBindings.readAtEncounter fs.reverse f.positiveId f.negativeId ∧
      ∃ d, BindingChoice.select (ThreeUseResidualBindings.readAtEncounter fs.reverse f.positiveId f.negativeId) = some d ∧
        f.action.pairing = some d := by
  obtain ⟨k,ok⟩ := audit_prefix audited run
  simp only [List.append_nil] at ok
  exact inspectFan_sound (by simp [fan,positive,negative]) (audit_next ok step).1

end S8S10.PortOrigin.GroupedThreeUseRuns
