import S8S10.LampingNormalEndpoint
import S8S10.MixedFanRead
import S8S10.TwoCommReadbackExample
import Lamping.Lamping.ExecutableReadback
import Lamping.Lamping.ReadbackUnboundedCursorInterface

namespace S8S10.PortOrigin.LampingReadbackConstruction

open Lamping

/-! A port-for-port interpretation of the native root component. Fan levels
come from equality of retained keys. The resulting graph is input to
Flatency's own readback machine. -/

structure Row (K : Type) where
  label : Option (Tag × K)
  mates : List (Option Endpoint)

structure Component (K : Type) where
  rootMate : Option Endpoint
  rows : List (Row K)

abbrev Wiring := Endpoint → Option Endpoint

def nodeOf : Endpoint → Option Nat
  | .port n _ => some n
  | .pin _ => none

/-- First unseen neighbour in physical slot order. Each new node is
numbered by its discovery from pin zero, independently of its native ID. -/
def nextNode (wire : Wiring) (seen : List Nat) : Option Nat :=
  seen.findSome? fun n => [0,1,2].findSome? fun slot => do
    let other ← (wire (.port n slot)).bind nodeOf
    if other ∈ seen then none else some other

def discover (wire : Wiring) : Nat → List Nat → List Nat
  | 0,seen => seen
  | k+1,seen => match nextNode wire seen with
    | some n => discover wire k (seen ++ [n])
    | none => seen

def number (seen : List Nat) : Endpoint → Option Endpoint
  | .pin 0 => some (.pin 0)
  | .pin (_+1) => none
  | .port n s => (seen.idxOf? n).map (.port · s)

def component (label : Nat → Option (Tag × K)) (wire : Wiring) (size : Nat) : Component K :=
  let root := wire (.pin 0)
  let seen := discover wire size ((root.bind nodeOf).toList)
  let atPort := fun e => (wire e).bind (number seen)
  ⟨root.bind (number seen),seen.map fun n => ⟨label n,[0,1,2].map fun s => atPort (.port n s)⟩⟩

private def only : List α → Option α
  | [a] => some a
  | _ => none

private theorem only_some (xs : List α) (a : α) : only xs = some a ↔ xs = [a] := by
  cases xs with
  | nil => simp [only]
  | cons x xs => cases xs <;> simp [only]

private theorem only_perm {xs ys : List α} (p : xs.Perm ys) : only xs = only ys := by
  apply Option.ext
  intro a
  rw [only_some,only_some]
  exact ⟨fun eq => (eq ▸ p).symm.eq_singleton,fun eq => (eq ▸ p).eq_singleton⟩

def nodeLabel (g : Net α) (n : Nat) : Option α :=
  only (g.nodes.filterMap (fun (i,x) => if i = n then some x else none))

private def wires (g : Net α) : Wiring := Readback.mate ⟨[],g.wires⟩

private def extract (g : Net (Tag × K)) : Component K := component (nodeLabel g) (wires g) g.nodes.length

private theorem nodeOf_rename (f : Nat → Nat) (e : Endpoint) :
    nodeOf (renameEndpoint f e) = (nodeOf e).map f := by cases e <;> rfl

private theorem next_map {w z : Wiring} (f : Nat → Nat) (inj : Function.Injective f)
    (wire : ∀ e, z (renameEndpoint f e) = (w e).map (renameEndpoint f)) (seen : List Nat) :
    nextNode z (seen.map f) = (nextNode w seen).map f := by
  simp only [nextNode,List.findSome?_map,List.map_findSome?]
  congr 1
  funext n
  simp only [Function.comp_apply,List.map_findSome?]
  congr 1
  funext slot
  simp only [Function.comp_apply]
  have h := wire (.port n slot)
  simp only [renameEndpoint] at h
  rw [h]
  cases w (.port n slot) with
  | none => rfl
  | some e =>
    simp only [Option.map_some,Option.bind_some,nodeOf_rename]
    cases nodeOf e with
    | none => rfl
    | some m =>
      change (if f m ∈ seen.map f then none else some (f m)) =
        (if m ∈ seen then none else some m).map f
      have same : f m ∈ seen.map f ↔ m ∈ seen :=
        ⟨fun h => by obtain ⟨x,hx,eq⟩ := List.mem_map.mp h; exact inj eq ▸ hx,
          fun h => List.mem_map_of_mem h⟩
      by_cases inside : m ∈ seen
      · rw [if_pos (same.mpr inside),if_pos inside]; rfl
      · rw [if_neg (fun hit => inside (same.mp hit)),if_neg inside]; rfl

private theorem discover_map {w z : Wiring} (f : Nat → Nat) (inj : Function.Injective f)
    (wire : ∀ e, z (renameEndpoint f e) = (w e).map (renameEndpoint f)) (k : Nat) (seen : List Nat) :
    discover z k (seen.map f) = (discover w k seen).map f := by
  induction k generalizing seen with
  | zero => rfl
  | succ k ih =>
    simp only [discover,next_map f inj wire]
    cases nextNode w seen with
    | none => rfl
    | some n => simpa only [Option.map_some,List.map_append,List.map_cons,List.map_nil] using ih (seen ++ [n])

private theorem number_map (f : Nat → Nat) (inj : Function.Injective f) (seen : List Nat) (e : Endpoint) :
    number (seen.map f) (renameEndpoint f e) = number seen e := by
  cases e with
  | pin i => cases i <;> rfl
  | port n s => simp only [renameEndpoint,number,Readback.idx_rename (fun h => inj h)]

private theorem component_map {w z : Wiring} {l m : Nat → Option (Tag × K)} (f : Nat → Nat)
    (inj : Function.Injective f) (wire : ∀ e, z (renameEndpoint f e) = (w e).map (renameEndpoint f))
    (lab : ∀ i, m (f i) = l i) (size : Nat) : component m z size = component l w size := by
  let seed := ((w (.pin 0)).bind nodeOf).toList
  have root := wire (.pin 0)
  change z (.pin 0) = _ at root
  have seedEq : ((z (.pin 0)).bind nodeOf).toList = seed.map f := by
    rw [root]
    cases h : w (.pin 0) with
    | none => simp [seed,h]
    | some e => cases e <;> simp [seed,h,nodeOf,renameEndpoint]
  let seen := discover w size seed
  have mate (e : Endpoint) : (z (renameEndpoint f e)).bind (number (seen.map f)) = (w e).bind (number seen) := by
    rw [wire]
    cases w e with
    | none => rfl
    | some ep => exact number_map f inj seen ep
  simp only [component,seedEq,discover_map f inj wire]
  change Component.mk _ ((seen.map f).map _) = Component.mk _ (seen.map _)
  congr 1
  · exact mate (.pin 0)
  · simp only [List.map_map]
    congr 1
    funext n
    simp only [Function.comp_apply,lab]
    congr 1
    exact congrArg (fun k => [0,1,2].map k) (funext fun s => mate (.port n s))

private theorem presentation {g h : Net (Tag × K)} (p : Presentation g h) : extract g = extract h := by
  symm
  cases p with
  | rename f inv left _ =>
    have inj : Function.Injective f := fun _ _ eq => by simpa only [left] using congrArg inv eq
    simp only [extract,Net.renameNodes,List.length_map]
    apply component_map f inj
    · exact Readback.mate_rename ⟨[],g.wires⟩ (fun e => inj e)
    · intro n
      simp only [nodeLabel,List.filterMap_map]
      congr 2
      funext ⟨i,x⟩
      simp [inj.eq_iff]
  | order ns ws =>
    have eqW : wires h = wires g := funext fun _ => Readback.unique_perm (ws.symm.filterMap _)
    have eqL : nodeLabel h = nodeLabel g := funext fun _ => only_perm (ns.symm.filterMap _)
    simp only [extract,eqW,eqL,ns.length_eq]
  | flip x y rest eq =>
    have eqW : wires (⟨g.nodes,(y,x)::rest⟩ : Net _) = wires g := by
      funext e
      by_cases hx : x = e <;> by_cases hy : y = e <;> simp_all [wires,Readback.mate]
    simp only [extract,eqW]
    rfl

/-- Canonically numbered component visible at the output pin. Disconnected
garbage has no representation here. All port numbers remain physical. -/
def rooted (g : Graph (Tag × K)) : Component K := Quot.lift extract (fun _ _ => presentation) g

namespace Component

def tag (r : Row K) : Tag := (r.label.map Prod.fst).getD .eraNeg

def demand : Tag → Bool
  | .frc | .nfrcPos | .nfrcNeg => true
  | _ => false

def kind : Tag → AG.Kind
  | .lam => .op .lam
  | .app | .lapp => .op .app
  | .dupPos | .dupNeg => .op .fan
  | _ => .garbage

abbrev Node (c : Component K) := {i : Fin c.rows.length // demand (tag c.rows[i]) = false}
abbrev Vertex (c : Component K) := {i : Fin c.rows.length // demand (tag c.rows[i]) = true}

/-- The dense fan level is the first position carrying this key in root
discovery order. Equal keys select the same context level on both polarities. -/
private def label [DecidableEq K] (c : Component K) (n : Node c) : Lamping.Graph.Label AG.signature :=
  let row := c.rows[n.val]
  let k := kind (tag row)
  let level := if k = .op .fan then
    (c.rows.map (fun r => r.label.map Prod.snd)).idxOf (row.label.map Prod.snd) else 0
  ⟨k,level⟩

abbrev End [DecidableEq K] (c : Component K) :=
  Lamping.Graph.End AG.signature (Node c) Unit (Vertex c) (label c)

/-- Map the AG named port to the native slot. Both application encodings
use physical slot one for their argument; their context and function swap. -/
def slot : (t : Tag) → AG.Port (kind t) → Nat
  | .app,.inl () => 0
  | .app,.inr false => 2
  | .app,.inr true => 1
  | .lapp,.inl () => 2
  | .lapp,.inr false => 0
  | .lapp,.inr true => 1
  | .lam,p | .dupPos,p | .dupNeg,p => AG.Readback.portNumber _ p
  | .frc,_ | .nfrcNeg,_ | .nfrcPos,_ | .eraPos,_ | .eraNeg,_ => 0

/-- Physical coordinates of a typed AG end. Demand vertices retain both
physical wire ends, so the AG scanner crosses them transparently. -/
def physical [DecidableEq K] (c : Component K) : End c → Endpoint
  | .inl ⟨n,p⟩ => .port n.val.val (slot (tag c.rows[n.val]) p)
  | .inr (.inl ()) => .pin 0
  | .inr (.inr (w,d)) => .port w.val.val (if d then 1 else 0)

def neighbor (c : Component K) : Endpoint → Option Endpoint
  | .pin 0 => c.rootMate
  | .pin (_+1) => none
  | .port n s => do
    let row ← c.rows[n]?
    (← row.mates[s]?)

def actualMate? [DecidableEq K] (c : Component K) (e : End c) : Option (End c) := do
  let target ← c.neighbor (c.physical e)
  (Lamping.Graph.FiniteNames.all : List (End c)).find? (fun p => c.physical p == target)

private instance portEq (k : AG.Kind) : DecidableEq (AG.Port k) := by
  cases k with
  | op op => cases op <;> exact inferInstanceAs (DecidableEq (_ ⊕ _))
  | garbage => exact inferInstanceAs (DecidableEq Unit)

private instance endEq [DecidableEq K] (c : Component K) : DecidableEq (End c) := by
  letI : DecidableEq (Lamping.Graph.NodePort AG.signature (Node c) (label c)) := by
    rintro ⟨n,p⟩ ⟨m,q⟩
    if h : n = m then
      subst m
      exact match portEq (label c n).sort p q with
        | .isTrue eq => .isTrue (eq ▸ rfl)
        | .isFalse ne => .isFalse (fun eq => ne (eq_of_heq (Sigma.mk.inj eq).2))
    else exact .isFalse (fun eq => h (congrArg Sigma.fst eq))
  exact inferInstanceAs (DecidableEq (_ ⊕ (_ ⊕ _)))

def mate [DecidableEq K] (c : Component K) (e : End c) : End c := (actualMate? c e).getD e

def checked [DecidableEq K] (c : Component K) : Bool :=
  c.rows.all (fun r => r.label.isSome) && (Lamping.Graph.FiniteNames.all : List (End c)).all fun e =>
    decide (mate c (mate c e) = e ∧ mate c e ≠ e)

private theorem pair [DecidableEq K] {c : Component K} (yes : checked c = true) (e : End c) :
    mate c (mate c e) = e ∧ mate c e ≠ e := by
  have all := (Bool.and_eq_true_iff.mp yes).2
  exact of_decide_eq_true ((List.all_eq_true.mp all) e (Lamping.Graph.FiniteNames.complete _))

def asNet [DecidableEq K] (c : Component K) (yes : checked c = true) :
    Lamping.Graph.Net AG.signature (Node c) Unit (Vertex c) where
  label := label c
  wire := ⟨mate c,fun e => (pair yes e).1,fun e => (pair yes e).2⟩

/-- Every segment in the generated AG net is a segment present at these
physical ports of the terminal component. No replacement wiring is inferred. -/
theorem physical_wire [DecidableEq K] (c : Component K) (yes : checked c = true) (e : End c) :
    c.neighbor (c.physical e) = some (c.physical ((asNet c yes).wire e)) := by
  have apart := (pair yes e).2
  change _ = some (physical c (mate c e))
  cases pick : actualMate? c e with
  | none => exact (apart (by simp [mate,pick])).elim
  | some p =>
    obtain ⟨target,wire,find⟩ := Option.bind_eq_some_iff.mp pick
    have endAt : c.physical p = target :=
      beq_iff_eq.mp (List.find?_some (p := fun a => c.physical a == target) find)
    simpa only [mate,pick,Option.getD_some,endAt] using wire

def translate [DecidableEq K] (c : Component K) : Option (AG.Readback.ExecutableNet Unit) :=
  if yes : checked c = true then some (AG.Readback.ExecutableNet.ofNet (asNet c yes)) else none

end Component

structure Observation where
  shape : AG.AccessShape
  segments : List Wire
  deriving DecidableEq, Repr

namespace Component

open AG.Readback.OccurrenceData (Tree)

private def segment [DecidableEq K] (c : Component K) (ok : c.checked = true) (e : End c) : Wire :=
  (c.physical e,c.physical ((c.asNet ok).wire e))

private def observed [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (sub : Tree (c.asNet ok)) : Observation :=
  ⟨AG.syntaxShape sub.erase,sub.cursor.2.path.map (segment c ok)⟩

/-- Return the physical segments actually traversed for the address, including
control turns and transparent wire vertices. -/
def probe [DecidableEq K] (c : Component K) (ok : c.checked = true) (fuel : Nat) (p : Lambda.Path) :
    Option Observation :=
  let net := c.asNet ok
  match AG.Readback.OccurrenceData.fuel net fuel (AG.Readback.OccurrenceData.initial net ()) with
  | .done tree => (tree.nodeAt p).map (observed c ok)
  | _ => none

theorem probe_access [DecidableEq K] {c : Component K} {ok : c.checked = true}
    (hit : c.probe ok k p = some obs) :
    (∃ access : AG.RootAccess (c.asNet ok) (), AG.accessWord (c.asNet ok) access.val = p ∧
      obs.segments = access.val.map (segment c ok)) ∧
    ∀ x y, (x,y) ∈ obs.segments → c.neighbor x = some y := by
  let net := c.asNet ok
  change (match AG.Readback.OccurrenceData.fuel net k (AG.Readback.OccurrenceData.initial net ()) with
    | .done tree => (tree.nodeAt p).map (observed c ok) | _ => none) = some obs at hit
  cases finished : AG.Readback.OccurrenceData.fuel net k (AG.Readback.OccurrenceData.initial net ()) with
  | exhausted _ | failed _ => rw [finished] at hit; contradiction
  | done tree =>
    rw [finished] at hit
    obtain ⟨sub,atP,rfl⟩ := Option.map_eq_some_iff.mp hit
    have located : tree.cursorAt p = some sub.cursor := by simp [AG.Readback.OccurrenceData.Tree.cursorAt,atP]
    obtain ⟨_,steps⟩ := AG.Readback.OccurrenceData.Unbounded.fuel_done_steps finished
    let access := AG.Readback.OccurrenceData.Physical.initial_cursor_access steps located
    refine ⟨⟨access,AG.Readback.OccurrenceData.WordStack.initial_terminal_cursor_word steps located,rfl⟩,?_⟩
    intro x y mem
    obtain ⟨e,_,eq⟩ := List.mem_map.mp mem
    cases eq
    exact physical_wire c ok e

private theorem probe_shape [DecidableEq K] (c : Component K) (ok : c.checked = true) (fuel : Nat) (p : Lambda.Path) :
    (c.probe ok fuel p).map Observation.shape =
      (match AG.Readback.readbackFuel (c.asNet ok) () fuel with
       | .done t => (Lambda.subtermAt t p).map AG.syntaxShape | _ => none) := by
  let net := c.asNet ok
  have compat := AG.Readback.OccurrenceData.fuel_erase net fuel (AG.Readback.OccurrenceData.initial net ())
  change _ = AG.Readback.readbackFuel net () fuel at compat
  rw [← compat]
  change (match AG.Readback.OccurrenceData.fuel net fuel (AG.Readback.OccurrenceData.initial net ()) with
    | .done tree => (tree.nodeAt p).map (observed c ok) | _ => none).map Observation.shape = _
  cases AG.Readback.OccurrenceData.fuel net fuel (AG.Readback.OccurrenceData.initial net ()) with
  | exhausted _ | failed _ => rfl
  | done tree =>
    change ((tree.nodeAt p).map (observed c ok)).map Observation.shape = (Lambda.subtermAt tree.erase p).map AG.syntaxShape
    rw [← tree.nodeAt_erase p]
    simp only [Option.map_map]
    rfl

end Component

/-- The algorithm consumes the retained port graph and a machine-step
budget. The called machine performs AG control traversal and binder selection. -/
private def run (candidate : Option (AG.Readback.ExecutableNet Unit)) (fuel : Nat) : Option Lambda.Term :=
  match candidate with
  | none => none
  | some net => match net.runFuel () fuel with
    | .done term => some term
    | _ => none

def read [DecidableEq K] (graph : Graph (Tag × K)) (fuel : Nat) : Option Lambda.Term :=
  run (rooted graph).translate fuel

def plain (graph : Graph Tag) := Graph.mapLabels (fun tag => (tag,())) graph

def nativeFan (a : Tag) : Bool := a == .dupPos || a == .dupNeg

open CompiledSiteNames (Name)
open TotalProducerHistory (Tree)
open LampingPublicCriterion (TerminalGraph retained)

inductive ForkKey where
  | input (name : Name)
  | copy (outer : ForkKey) (branch : Bool) (inner : ForkKey)
  deriving DecidableEq, Repr

/-- Interpret the two parent records of a fan. A sole moving fan keeps its
key. A COMM uses its actual RHS slot to distinguish copied objects from
propagated fronts. The front flag follows the native residual request rule. -/
def fork : Tree Name → Option (ForkKey × Bool)
  | .input (.site addr (.fork route)) => some (.input (.site addr (.fork route)),false)
  | .input _ => none
  | .output action slot pos neg =>
    match action.pairing with
    | some true => none
    | some false => do
      let (outer,_) ← fork pos
      let (inner,front) ← fork neg
      match slot with
      | 0 | 1 => return (if front then inner else .copy outer (slot == 1) inner,front)
      | 2 | 3 => return (outer,true)
      | _ => none
    | none =>
      if action.positive = .dupPos then (fork pos).map (fun p => (p.1,true))
      else if action.negative = .dupNeg then (fork neg).map (fun n => (n.1,true))
      else none

private def named : TotalProducerPolicy.Node Name → Tag × Option ForkKey
  | .core tag tree => (tag,if nativeFan tag then (tree.bind fork).map Prod.fst else none)
  | .manager _ m => nomatch m

/-- Translate the publicly retained graph. Every visible fan level comes
from its compiler fork and the COMM slots in its two-parent ancestry. -/
def componentOf (g : TerminalGraph) := rooted (Graph.mapLabels named g)

def namedFans (c : Component (Option ForkKey)) :=
  c.rows.all (fun row => row.label.any (fun (tag,name) => !nativeFan tag || name.isSome))

def translate (g : TerminalGraph) : Option (AG.Readback.ExecutableNet Unit) :=
  let c := componentOf g
  if namedFans c then c.translate else none

def retainedRead (g : TerminalGraph) (fuel : Nat) : Option Lambda.Term := run (translate g) fuel

/-- Mere termination of this graph's own machine. The unbounded entry point
takes this erased proof and computes the returned syntax by `runCertified`. -/
def Readable (g : TerminalGraph) := ∃ k term, retainedRead g k = some term

private theorem done_of_run {net : AG.Readback.ExecutableNet Unit} (h : run (some net) k = some term) :
    net.runFuel () k = .done term := by
  change (match net.runFuel () k with | .done t => some t | _ => none) = some term at h
  cases result : net.runFuel () k with
  | exhausted _ | failed _ => rw [result] at h; contradiction
  | done t => rw [result] at h; cases h; rfl

private def successOf (g : TerminalGraph) (net : AG.Readback.ExecutableNet Unit)
    (got : translate g = some net) (ok : Readable g) : ∃ k term, net.runFuel () k = .done term := by
  obtain ⟨k,term,seen⟩ := ok
  exact ⟨k,term,done_of_run (by simpa only [retainedRead,got] using seen)⟩

def unbounded (g : TerminalGraph) (ok : Readable g) : Lambda.Term :=
  match got : translate g with
  | none => False.elim (by
    obtain ⟨_,_,seen⟩ := ok
    simp [retainedRead,got,run] at seen)
  | some net => by
    letI := net.nodeEquality
    letI := net.wireEquality
    exact AG.Readback.runCertified net.graph.net (AG.Readback.initialState net.graph.net ()) (successOf g net got ok)

theorem unbounded_eq (ok : Readable g) (seen : retainedRead g k = some term) : unbounded g ok = term := by
  unfold unbounded
  split
  next got => simp [retainedRead,got,run] at seen
  next net got =>
    letI := net.nodeEquality
    letI := net.wireEquality
    exact AG.Readback.runCertified_of_fuel net.graph.net (successOf g net got ok)
      (done_of_run (by simpa only [retainedRead,got] using seen))

def inspect (g : TerminalGraph) (fuel : Nat) (p : Lambda.Path) : Option Observation :=
  let c := componentOf g
  if namedFans c then
    if ok : c.checked = true then c.probe ok fuel p else none
  else none

def atAddress (term : Option Lambda.Term) : AddressReadback.Query := fun p =>
  term.bind (fun t => (Lambda.subtermAt t p).map AG.syntaxShape)

def query (g : TerminalGraph) (fuel : Nat) := atAddress (retainedRead g fuel)

theorem inspect_shape (g : TerminalGraph) (fuel : Nat) (p : Lambda.Path) :
    (inspect g fuel p).map Observation.shape = query g fuel p := by
  by_cases named : namedFans (componentOf g) = true
  · by_cases ok : (componentOf g).checked = true
    · simp only [inspect,named,if_true,dif_pos ok,Component.probe_shape,query,atAddress,retainedRead,translate,
        Component.translate,run]
      let result := AG.Readback.readbackFuel ((componentOf g).asNet ok) () fuel
      have same : (AG.Readback.ExecutableNet.ofNet ((componentOf g).asNet ok)).runFuel () fuel = result := by
        rfl
      rw [same]
      cases eq : AG.Readback.readbackFuel ((componentOf g).asNet ok) () fuel <;> simp only [result,eq] <;> rfl
    · simp [inspect,named,ok,query,atAddress,retainedRead,translate,Component.translate,run]
  · simp [inspect,named,query,atAddress,retainedRead,translate,run]

theorem inspect_physical (hit : inspect g k p = some obs) :
    ∃ ok : (componentOf g).checked = true,
      (∃ access : AG.RootAccess ((componentOf g).asNet ok) (),
        AG.accessWord ((componentOf g).asNet ok) access.val = p ∧
        obs.segments = access.val.map (Component.segment (componentOf g) ok)) ∧
      ∀ x y, (x,y) ∈ obs.segments → (componentOf g).neighbor x = some y := by
  by_cases named : namedFans (componentOf g) = true
  · by_cases ok : (componentOf g).checked = true
    · exact ⟨ok,Component.probe_access (by simpa only [inspect,named,if_true,dif_pos ok] using hit)⟩
    · simp [inspect,named,ok] at hit
  · simp [inspect,named] at hit

theorem query_of_read (seen : retainedRead g fuel = some (LampingProjection.encode v)) :
    query g fuel = RetainedAddressCriterion.rootQuery (some v) := by
  funext p
  simp [query,atAddress,seen,RetainedAddressCriterion.rootQuery,Option.map_eq_bind,Function.comp_def]

theorem certificate (ct : t.Closed) (nf : t.NormalFormOf v)
    (seen : retainedRead g fuel = some (LampingProjection.encode v)) :
    AddressLampingPaths.Certificate t (query g fuel) := by
  rw [query_of_read seen]
  exact (AddressLampingPaths.certificate_iff ct).mpr ⟨v,RetainedAddressCriterion.root_fits v,nf⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open MixedUnreadable (finish eagerFinish normalForm)

theorem mixed_read (eager : Bool) :
    read (plain (graphOf (if eager then eagerFinish else finish).net)) 40 =
    some (LampingProjection.encode normalForm) := by cases eager <;> decide +kernel

theorem mixed_retained (eager : Bool) :
    retainedRead (retained (if eager then eagerFinish else finish)) 40 =
    some (LampingProjection.encode normalForm) := by cases eager <;> decide +kernel

/-- The source's two whole-net halts reject every ordinary native syntax
read. The same retained-graph decoder certifies both normal forms. -/
theorem mixed_certificate (eager : Bool) (o : Oracle) :
    let r := if eager then eagerFinish else finish
    Schedule.Terminal (RefStep o) r ∧ (∀ v, ¬ ReadsRoot r.net v) ∧
      AddressLampingPaths.Certificate MixedUnreadable.source (query (retained r) 40) := by
  have cert := certificate MixedUnreadable.closed MixedUnreadable.source_nf (mixed_retained eager)
  cases eager
  · exact ⟨(MixedUnreadable.complete o).terminal,(MixedUnreadable.complete o).noRead,cert⟩
  · exact ⟨(MixedUnreadable.eager_complete o).terminal,(MixedUnreadable.eager_complete o).noRead,cert⟩

open InterleavedErasureCollision (rowsEnd columnsEnd rowsNF columnsNF)

theorem collision_read (side : Bool) :
    retainedRead (retained (if side then columnsEnd else rowsEnd)) 80 =
      some (LampingProjection.encode (if side then columnsNF else rowsNF)) := by
  cases side <;> decide +kernel

theorem collision_certificate (side : Bool) :
    AddressLampingPaths.Certificate (if side then InterleavedErasureCollision.columns else InterleavedErasureCollision.rows)
      (query (retained (if side then columnsEnd else rowsEnd)) 80) := by
  cases side
  · exact certificate InterleavedErasureCollision.sources.1 InterleavedErasureCollision.sources.2.2.1 (collision_read false)
  · exact certificate InterleavedErasureCollision.sources.2.1 InterleavedErasureCollision.sources.2.2.2 (collision_read true)

private theorem three_read :
    retainedRead (retained MultiUseReadbackExample.finish) 80 = some (LampingProjection.encode MultiUseReadbackExample.nf) := by
  decide +kernel

/-- Every report-admitted schedule of the three-use source gives the same
AG readback despite the two different fork routes below one source binder. -/
theorem three_use (D : CompleteKeyReference.Reports)
    (halt : CompleteKeySpecification.Halt D MultiUseReadbackExample.eager MultiUseReadbackExample.source fs z) :
    retainedRead (retained z) 80 = some (LampingProjection.encode MultiUseReadbackExample.nf) ∧
    AddressLampingPaths.Certificate MultiUseReadbackExample.source (query (retained z) 80) := by
  have one := CompleteObservationLimits.halt D
  have same := (OneTraceReference.from_one OneTraceReference.bare_stable MultiUseReadbackExample.closed one
    (CompleteObservationLimits.unambiguous D) halt).2.1
  have eq := (LampingPublicCriterion.retained_on_prefix MultiUseReadbackExample.closed halt.1).trans
    (same.trans (LampingPublicCriterion.retained_on_prefix MultiUseReadbackExample.closed one.1).symm)
  rw [eq]
  exact ⟨three_read,certificate MultiUseReadbackExample.closed MultiUseReadbackExample.normalizes three_read⟩

theorem two_comm_read :
    retainedRead (retained TwoCommReadbackExample.reference) 160 =
      some (LampingProjection.encode (TwoCommReadbackExample.numeral 9)) := by decide +kernel

theorem two_comm_certificate :
    AddressLampingPaths.Certificate TwoCommReadbackExample.source (query (retained TwoCommReadbackExample.reference) 160) :=
  certificate TwoCommReadbackExample.closed TwoCommReadbackExample.normalizes two_comm_read

end S8S10.PortOrigin.LampingReadbackConstruction
