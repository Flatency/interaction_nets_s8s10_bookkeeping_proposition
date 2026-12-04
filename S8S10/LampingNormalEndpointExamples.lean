import Lamping.Lamping.PathSitePrincipalRoutes
import Lamping.Lamping.CorridorTransport
import Lamping.Lamping.ExecutableCorridorPresentation
import Lamping.Lamping.ExecutableRewritePrograms
import S8S10.LampingNormalEndpoint

namespace S8S10.PortOrigin.LampingNormalEndpointExamples

open Lamping

private def principal : (k : AG.Kind) → AG.Port k
  | .op _ => .inl ()
  | .garbage => ()

private def isPrincipal : (k : AG.Kind) → AG.Port k → Bool
  | .op _, .inl _ => true
  | _, _ => false

private def canInteract (left right : Graph.Label AG.signature) : Bool :=
  match left.sort, right.sort with
  | .op .app, .op .lam => left.index == right.index
  | .op .fan, .op op => left.index < right.index || (op == .fan && left.index == right.index)
  | .op .cro, .op op => left.index < right.index || (op == .cro && left.index == right.index)
  | .op .bra, .op op => left.index < right.index || (op == .bra && left.index == right.index)
  | _, _ => false

private theorem schema_interacts (s : AG.Schema) :
    canInteract (AG.label s.active s.low) (AG.label s.passive s.high) = true := by
  cases s <;> simp_all [canInteract,AG.Schema.active,AG.Schema.passive,AG.Schema.low,AG.Schema.high,AG.label]

section Scan
variable {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
  (g : Graph.Net AG.signature N B W)

/-- Follow a principal wire through subdivisions. Running out of fuel leaves the inspection inconclusive. -/
private def clearWire (left : Graph.Label AG.signature) : Nat → AG.Endpoint g → Bool
  | 0, _ => false
  | fuel+1, edge => match g.wire edge with
    | .inr (.inr (wire,d)) => clearWire left fuel (.inr (.inr (wire,!d)))
    | .inr (.inl _) => true
    | .inl ⟨node,port⟩ => !(isPrincipal (g.label node).sort port && canInteract left (g.label node))

private def clear (fuel : Nat) := (Graph.FiniteNames.all : List N).all fun node =>
  clearWire g (g.label node) fuel (.inl ⟨node,principal (g.label node).sort⟩)

private theorem blocked_wire (last : Graph.NodePort AG.signature N g.label)
    (ends : isPrincipal (g.label last.1).sort last.2 = true)
    (pair : canInteract left (g.label last.1) = true)
    (fuel : Nat) (e : AG.Endpoint g) (es : List (AG.Endpoint g))
    (finish : (e :: es).getLast? = some (g.wire (.inl last)))
    (turns : ∀ a b, (a,b) ∈ (e :: es).zip es →
      ∃ w d, g.wire a = .inr (.inr (w,d)) ∧ b = .inr (.inr (w,!d))) :
    clearWire g left fuel e = false := by
  induction fuel generalizing e es with
  | zero => rfl
  | succ fuel ih =>
    cases es with
    | nil =>
      have hit : e = g.wire (.inl last) := Option.some.inj finish
      have arrive : g.wire e = .inl last := (congrArg g.wire.mate hit).trans (g.wire.involutive _)
      simp [clearWire,arrive,ends,pair]
    | cons f fs =>
      obtain ⟨w,d,arrive,rfl⟩ := turns e f (by simp)
      rw [clearWire,arrive]
      apply ih _ fs finish
      intro a b mem
      exact turns a b (List.mem_cons_of_mem _ mem)

private theorem role {kind : AG.Kind} {op : AG.Op} {p : AG.Port kind}
    (sort : kind = .op op) (h : HEq p (Sum.inl () : AG.Port (.op op))) :
    principal kind = p ∧ isPrincipal kind p = true := by
  subst kind
  cases eq_of_heq h
  exact ⟨rfl,rfl⟩

/-- A successful whole-graph scan excludes even sites presented up to renaming and with subdivided wires. -/
private theorem normal_of_clear (checked : clear g fuel = true) : AG.GraphNormal (AG.ActualNet.ofNet g) := by
  intro s target step
  cases step with
  | atSite kept site before _ =>
    obtain ⟨es,start,finish,turns⟩ := site.principal_route
    let l : Graph.NodePort AG.signature _ site.net.label := ⟨.inr (.inl ()),.inl ()⟩
    let r : Graph.NodePort AG.signature _ site.net.label := ⟨.inr (.inr ()),.inl ()⟩
    let route := (show AG.TransparentCorridor site.net from ⟨l,r,es,start,finish,turns⟩).map before.symm
    have left : g.label route.first.1 = AG.label s.active s.low :=
      (congrArg g.label (before.symm.port_node l)).trans (before.symm.labels _)
    have right : g.label route.last.1 = AG.label s.passive s.high :=
      (congrArg g.label (before.symm.port_node r)).trans (before.symm.labels _)
    have first := role (congrArg Graph.Label.sort left) (before.symm.port_role l)
    have last := role (congrArg Graph.Label.sort right) (before.symm.port_role r)
    have zero := blocked_wire g route.last last.2 (left ▸ right ▸ schema_interacts s)
    obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp route.start
    have scan := (List.all_eq_true.mp checked) route.first.1 (Graph.FiniteNames.complete _)
    rw [first.1] at scan
    exact Bool.noConfusion (scan.symm.trans (zero fuel (.inl route.first) tail
      (eq ▸ route.finish) (by simpa only [eq,List.tail_cons] using route.transparent)))
end Scan

section Recipe
variable {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
  (g : Graph.Net AG.signature N B W)

def follow : Nat → AG.Endpoint g → List (AG.Endpoint g)
  | 0,e => [e]
  | n+1,e => e :: match g.wire e with
    | .inr (.inr (w,d)) => follow n (.inr (.inr (w,!d)))
    | _ => []

theorem follow_head (n : Nat) (e : AG.Endpoint g) : (follow g n e).head? = some e := by
  cases n <;> rfl

theorem follow_turns (n : Nat) (e : AG.Endpoint g) :
    ∀ a b, (a,b) ∈ (follow g n e).zip (follow g n e).tail →
      ∃ w d, g.wire a = .inr (.inr (w,d)) ∧ b = .inr (.inr (w,!d)) := by
  induction n generalizing e with
  | zero => simp [follow]
  | succ n ih =>
    cases h : g.wire e with
    | inl p => simp [follow,h]
    | inr arrival =>
      cases arrival with
      | inl boundary => simp [follow,h]
      | inr wd =>
        obtain ⟨w,d⟩ := wd
        let f : AG.Endpoint g := .inr (.inr (w,!d))
        obtain ⟨tail,shape⟩ := List.head?_eq_some_iff.mp (follow_head g n f)
        intro a b member
        change (a,b) ∈ ((follow g (n+1) e).zip (follow g (n+1) e).tail) at member
        simp only [follow,h,show Sum.inr (.inr (w,!d)) = f from rfl,shape,List.tail_cons,
          List.zip_cons_cons,List.mem_cons] at member
        rcases member with eq | mem
        · cases eq
          exact ⟨w,d,h,rfl⟩
        · apply ih f a b
          simpa only [shape,List.tail_cons] using mem

private theorem principal_heq {k : AG.Kind} {op : AG.Op} (h : k = .op op) :
    HEq (principal k) (Sum.inl () : AG.Port (.op op)) := by subst k; rfl

private theorem received_heq {k : AG.Kind} {op : AG.Op} {p : AG.Port k}
    (h : k = .op op) (yes : isPrincipal k p = true) : HEq p (Sum.inl () : AG.Port (.op op)) := by
  subst k
  cases p with
  | inl u => cases u; rfl
  | inr _ => contradiction

private theorem label_eq (tag : Graph.Label AG.signature)
    (kind : tag.sort = .op op) (level : tag.index = n) : tag = AG.label op n := by
  cases tag; cases kind; cases level; rfl

/-- Accept a requested rewrite only after checking both labels, levels and principal ports on the actual route. -/
def recipeAt? (src : AG.Readback.ExecutableNet B) (schema : AG.Schema) (fuel : Nat)
    (node : src.graph.Node) : Option (AG.Readback.ExplicitRewriteRecipe src schema) := by
  letI := src.nodeEquality
  letI := src.wireEquality
  let g := src.graph.net
  let first : Graph.NodePort AG.signature _ g.label := ⟨node,principal (g.label node).sort⟩
  let es := follow g fuel (.inl first)
  match last : es.getLast? with
  | none => exact none
  | some e =>
    match hit : g.wire e with
    | .inr _ => exact none
    | .inl port =>
      if enabled : (g.label node).sort = .op schema.active ∧ (g.label node).index = schema.low ∧
          (g.label port.1).sort = .op schema.passive ∧ (g.label port.1).index = schema.high ∧
          isPrincipal (g.label port.1).sort port.2 = true ∧ node ≠ port.1 then
        obtain ⟨lkind,llevel,rkind,rlevel,right,distinct⟩ := enabled
        have toLast : e = g.wire (.inl port) :=
          (g.wire.involutive e).symm.trans (congrArg g.wire.mate hit)
        let route : AG.TransparentCorridor g := ⟨first,port,es,follow_head ..,
          last.trans (congrArg some toLast),follow_turns g fuel (.inl first)⟩
        let presentation := AG.PhysicalCorridorPresentation.executableOfCorridor g schema route node port.1
          distinct (label_eq _ lkind llevel) (label_eq _ rkind rlevel) first.2 port.2
          (principal_heq lkind) (received_heq rkind right) rfl rfl
        exact some (AG.Readback.explicitRecipeOfPresentation presentation)
      else exact none

def program (fuel : Nat) (src : AG.Readback.ExecutableNet B) :
    List AG.Schema → AG.Readback.ExecutableProgram src
  | [] => .stop src
  | s :: ss => match (Graph.FiniteNames.all : List src.graph.Node).findSome? (recipeAt? src s fuel) with
    | none => .stop src
    | some r => .rewrite r (program fuel r.target ss)
end Recipe

abbrev identity : Term := .lam (.var 0)

theorem initial_identity_normal : AG.GraphNormal (LampingReferenceFactor.initial identity) :=
  normal_of_clear _ (fuel := 8) (by decide +kernel)

abbrev selfApply : Term := .lam (.app (.var 0) (.var 0))

/-- The initial AG encoding of λx.x x contains a fan. -/
theorem self_application_fan : ∃ n, ((LampingReferenceFactor.initial selfApply).net.label n).sort = .op .fan := by
  let g := LampingReferenceFactor.initial selfApply
  have contains : (Graph.FiniteNames.all : List g.Node).any (fun n => (g.net.label n).sort == .op .fan) = true := by
    decide +kernel
  obtain ⟨n,_,label⟩ := List.any_eq_true.mp contains
  exact ⟨n,beq_iff_eq.mp label⟩

theorem initial_self_application_normal : AG.GraphNormal (LampingReferenceFactor.initial selfApply) :=
  normal_of_clear _ (fuel := 8) (by decide +kernel)

abbrev application : Term := .app identity identity

/-- The last three interactions act solely on the structural control nodes around the surviving identity. -/
private def script : List AG.Schema :=
  [.beta 0, .croAction .lam 0 1 (by decide), .croAction .cro 0 1 (by decide), .croCancel 0]

private def identityProgram := program 24 (AG.Readback.ExecutableNet.initial (LampingReferenceFactor.input application)) script

def applicationEndpoint : LampingReferenceFactor.GraphFor application := identityProgram.result.graph

set_option maxRecDepth 60000 in
theorem application_trace : AG.GraphTrace (LampingReferenceFactor.initial application) applicationEndpoint
    [.beta 0, .croAction .lam 0 1 (by decide), .croAction .cro 0 1 (by decide), .croCancel 0] := by
  have steps : identityProgram.schemas = script := by rfl
  change AG.GraphTrace _ _ script
  rw [← steps]
  exact identityProgram.actual_trace

set_option maxRecDepth 60000 in
theorem application_stopped : AG.GraphNormal applicationEndpoint :=
  normal_of_clear _ (fuel := 24) (by decide +kernel)

private theorem application_closed : application.Closed := ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩

set_option maxRecDepth 60000 in
private theorem application_matches : AG.Matches applicationEndpoint.net (.inl ()) (LampingProjection.encode identity) := by
  let src := LampingReferenceFactor.input application
  have closed : Lambda.Closed src := ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
  have seen : identityProgram.runFuel (.inl ()) 48 = .done (LampingProjection.encode identity) := by rfl
  exact AG.Readback.readbackProgram_eq_of_fuel src closed identityProgram seen ▸
    (AG.Readback.readbackProgram_sound src closed identityProgram).2

abbrev nativeOracle := FixedReference.oracle false

def nativeEndpoint : RefState :=
  (ReferenceDriver.finish? nativeOracle 4 (refInit allLAPP application)).get (by decide +kernel)

def nativeQuery := KeyedRootPaths.probe nativeEndpoint.net (fun _ => some ()) 4 (LampingTerminalPaths.rootCursor Unit)

theorem native_halt :
    (∃ n ≤ 4, Schedule.Steps (RefStep nativeOracle) n (refInit allLAPP application) nativeEndpoint) ∧
    Schedule.Terminal (RefStep nativeOracle) nativeEndpoint :=
  ReferenceDriver.sound (Option.some_get _).symm

private theorem covered_of_read {K B : Type} [DecidableEq K] [Graph.FiniteNames B] {g : AG.ActualNet B} {root : B}
    {keys : Nat → Option K} {c : LineageRootObservation.Cursor K}
    (matching : AG.Matches g.net root (LampingProjection.encode v))
    (read : LineageRootObservation.read net keys fuel c = some v) :
    AddressLampingPaths.Covered (KeyedRootPaths.probe net keys fuel c) g root := by
  apply (AddressLampingPaths.covered_iff matching).mpr
  exact (AddressReadback.fits_iff v []).mpr (fun p sub found => by simp [KeyedRootPaths.probe_of_read read,found])

/-- The native halt and the four-rule AG endpoint compute the same answer at every root address. -/
theorem application_paths : AddressLampingPaths.Covered nativeQuery applicationEndpoint (.inl ()) ∧
    AddressLampingPaths.Certificate application nativeQuery := by
  have read : LineageRootObservation.read nativeEndpoint.net (fun _ => some ()) 4
      (LampingTerminalPaths.rootCursor Unit) = some identity := by decide +kernel
  have cover := covered_of_read application_matches read
  exact ⟨cover,(LampingNormalEndpoint.certificate_iff_covered application_closed ⟨_,application_trace⟩
    application_stopped).mpr cover⟩

theorem application_binding (v b : Source.Addr) : AddressLampingPaths.Binds nativeQuery v b ↔
    ∃ edges, LampingBindingCursor.LexicalLoop applicationEndpoint.net (.inl ()) v b edges :=
  (LampingNormalEndpoint.of_graphNormal application_closed ⟨_,application_trace⟩ application_stopped).binding_iff
    application_closed application_paths.2

/-- Every placement and oracle has a native terminal read covering all AG observations of the shared binder. -/
theorem self_application_read (A : Placement) (o : Oracle) :
    ∃ n r fuel, Schedule.Steps (RefStep o) n (refInit A selfApply) r ∧ Schedule.Terminal (RefStep o) r ∧
      let ask := KeyedRootPaths.probe r.net (fun _ => some ()) fuel (LampingTerminalPaths.rootCursor Unit)
      AddressLampingPaths.Covered ask (LampingReferenceFactor.initial selfApply) (.inl ()) ∧
      AddressLampingPaths.Certificate selfApply ask := by
  have ct : selfApply.Closed := ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
  obtain ⟨r,done_⟩ := ConservativeCopyBound.normal_finish ct (by rfl) A o
  obtain ⟨⟨n,_,steps⟩,halt⟩ := ReferenceDriver.sound done_
  have matching := AG.encode_closed_matches (LampingProjection.encode selfApply)
    ((LampingProjection.index_scoped _ 0).mpr ct) 0
  have paths := LampingTerminalPaths.normal_input (fun _ => some ()) ct rfl steps halt (by simp)
  obtain ⟨fuel,read⟩ := (LampingTerminalPaths.covers_iff_read matching).mp paths
  have cover := covered_of_read (g := LampingReferenceFactor.initial selfApply) matching read
  exact ⟨n,r,fuel,steps,halt,cover,(LampingNormalEndpoint.certificate_iff_covered ct (.refl _) initial_self_application_normal).mpr cover⟩

end S8S10.PortOrigin.LampingNormalEndpointExamples
