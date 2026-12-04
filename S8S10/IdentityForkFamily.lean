import S8S10.IdentityForkRun
import S8S10.IdentityForkRecognition
import S8S10.IdentityForkSourceTable
import S8S10.IdentityBetaContext
import S8S10.FanResidualOrigins

namespace S8S10.PortOrigin.IdentityForkFamily

open IdentityForkRun (placement)
open Compiler.CompiledForks (Origin rootLookup)
open Compiler (Builder emit)
open ContractWire ContractWire.Connectivity ContractWirePath

/-- The entire right operand is left to the caller, including its reduction behaviour. -/
def source (y : Term) := Term.app IdentityForkRun.source y
theorem closed (hy : y.Closed) : (source y).Closed := ⟨IdentityForkRun.closed,hy⟩
def initial (y : Term) := refInit placement (source y)
def beforeCopy (y : Term) := (⟨3,2,.lam,.app⟩ : Trace.Move).fire (initial y)
def meeting (y : Term) := (⟨8,6,.lam,.dupNeg⟩ : Trace.Move).fire (beforeCopy y)
def base (y : Term) := (beforeCopy y).net.nextId
def betaFrame (y : Term) : Frame := ⟨(initial y).net,3,2,actionOf .lam .app false⟩
def copyFrame (y : Term) : Frame := ⟨(beforeCopy y).net,8,6,actionOf .lam .dupNeg false⟩

private def leftBuilder : Builder :=
  let seed : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
  let start := (seed.cell .app).link (.port 0 0) (.port 1 2)
  (emit placement [.fn] (.port 1 0) start IdentityForkRun.source).1

private theorem node (y : Term) {n : Nat × Tag} (mem : n ∈ leftBuilder.nodes) :
    n ∈ (initial y).net.nodes :=
  List.mem_reverse.mpr ((Compiler.CompiledForks.emit_extends placement [.arg] (.port 1 1) leftBuilder y).nodes mem)

private theorem wire (y : Term) {w : Wire} (mem : w ∈ leftBuilder.wires) :
    w ∈ (initial y).net.wires :=
  List.mem_reverse.mpr ((Compiler.CompiledForks.emit_extends placement [.arg] (.port 1 1) leftBuilder y).wires mem)

def origin : Origin := (rootLookup placement (source (.var 0)) 6).get (by rfl)
theorem fork (y : Term) : rootLookup placement (source y) 6 = some origin := rfl

theorem beta_active (y : Term) : ActiveAt nativeSignature (initial y).net 3 2 .lam .app :=
  ⟨by decide,node y (by decide),node y (by decide),rfl,rfl,.inr (wire y (by decide))⟩

private theorem wf (hy : y.Closed) : (initial y).net.WellFormed nativeSignature [.neg] :=
  compileRoot_wellFormed placement _ (closed hy)

theorem beta_fire (o : Oracle) (y : Term) : RefFire o (initial y) (betaFrame y) (beforeCopy y) := by
  apply RefFire.fire (rhs := IdentityBetaContext.patch) (beta_active y)
  exact IdentityBetaContext.native_patch _

/-- The beta patch joins socket 2 (argument) to socket 0 (binder). The right
    operand may have contributed arbitrarily many other edges to this net. -/
theorem copy_active (hy : y.Closed) : ActiveAt nativeSignature (beforeCopy y).net 8 6 .lam .dupNeg := by
  let g := (initial y).net
  let patch := IdentityBetaContext.patch
  let links := staged nativeSignature g 3 2 .lam patch
  have arg : Walk links (.socket 2) (.outer (.port 8 0)) := .edge (List.mem_append_left _
    (List.mem_filterMap.mpr ⟨(.port 2 1,.port 8 0),wire y (by decide),rfl⟩))
  have binder : Walk links (.socket 0) (.outer (.port 6 0)) := .edge (List.mem_append_left _
    (List.mem_filterMap.mpr ⟨(.port 3 1,.port 6 0),wire y (by decide),rfl⟩))
  have bridge : Walk links (.socket 0) (.socket 2) := .edge (List.mem_append_right _ (.head _))
  refine ⟨by decide,contract_retains_node (node y (by decide)) (by decide) (by decide),
    contract_retains_node (node y (by decide)) (by decide) (by decide),rfl,rfl,?_⟩
  exact (hasWire_iff (wf hy) (beta_active y)
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)) _ _).mpr
    ⟨by decide,arg.symm.trans (bridge.symm.trans binder)⟩

theorem self_wire (y : Term) : (beforeCopy y).net.HasWire (.port 8 1) (.port 8 2) :=
  .inl (contract_retains_wire (wire y (by decide)) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩)

theorem copy_fire (o : Oracle) (hy : y.Closed) : RefFire o (beforeCopy y) (copyFrame y) (meeting y) := by
  apply RefFire.fire (rhs := IdentityNativeMeeting.nativePatch) (copy_active hy)
  exact IdentityNativeMeeting.native_patch _

theorem trace (o : Oracle) (hy : y.Closed) :
    Schedule.Trace (RefFire o) [betaFrame y,copyFrame y] (initial y) (meeting y) :=
  .cons (beta_fire o y) (.cons (copy_fire o hy) .nil)

theorem active (hy : y.Closed) :
    ActiveAt nativeSignature (meeting y).net (base y+2) (base y+3) .dupPos .dupNeg :=
  IdentityNativeMeeting.native_active
    (.of_wellFormed ((beta_fire (FixedReference.oracle false) y).wellFormed (wf hy)))
    (copy_active hy) (self_wire y)

private theorem syntax_location (hy : y.Closed) :
    (syntaxLocations (initial y).net [] (.port 0 0) (source y)).lookup (.lambda 8) = some [.fn,.arg] := by
  let g := (initial y).net
  have reg := FanNativeWires.Regular.of_wellFormed (wf hy)
  have tag (i t) (mem : (i,t) ∈ leftBuilder.nodes) : g.nodes.lookup i = some t :=
    FanResidualReplay.lookup_of_unique (fun a b => reg.tag_eq a b) (node y mem)
  have edge (i k j s : Nat) (mem : (Endpoint.port i k,.port j s) ∈ leftBuilder.wires) :
      Readback.mate g (.port i k) = some (.port j s) := ReadbackSockets.mate_of_wire reg (.inl (wire y mem))
  change (syntaxLocations g [] (.port 0 0) (source y)).lookup _ = _
  simp [source,IdentityForkRun.source,IdentityForkRun.body,syntaxLocations,
    edge 0 0 1 2 (by decide),edge 1 0 2 2 (by decide),edge 2 0 3 0 (by decide),
    edge 3 2 4 2 (by decide),edge 4 0 5 2 (by decide),edge 2 1 8 0 (by decide),
    tag 1 .app (by decide),tag 2 .app (by decide),tag 3 .lam (by decide),
    tag 4 .app (by decide),tag 5 .app (by decide),tag 8 .lam (by decide),List.lookup_cons]
  rfl

theorem recognized (hy : y.Closed) :
    IdentityForkRecognition.locate (meeting y) (base y+2) (base y+3) = some ([.fn],origin) := by
  have pre : Schedule.Trace (RefFire (FixedReference.oracle false)) [betaFrame y] (initial y) (beforeCopy y) :=
    .cons (beta_fire _ y) .nil
  apply IdentityForkRecognition.at_birth (cut := [.fn]) (closed hy) pre (copy_fire _ hy) rfl rfl _ (self_wire y)
    (syntax_location hy) (fork y) rfl rfl
  intro f mem
  obtain rfl := List.mem_singleton.mp mem
  change DisjointPair 3 2 8 6
  decide

/-- Every member starts outside both compiled inputs of the seven-site oracle. -/
theorem outside (hy : y.Closed) (p n : Nat) : HistoryOracle.locate (meeting y) p n = none := by
  cases result : HistoryOracle.locate (meeting y) p n with
  | none => rfl
  | some s =>
    obtain ⟨⟨_,_,pre⟩,_⟩ := (HistoryOracle.locate_iff ((trace (FixedReference.oracle false) hy).steps)).mp result
    have fresh : (2,Tag.app) ∈ (meeting y).initialNet.nodes := node y (by decide)
    have same := RefState.initialNet_steps pre
    rw [same] at fresh
    have repeated : (2,Tag.app) ∉ RepeatedTrace.initial.net.nodes := by decide +kernel
    have opened : (2,Tag.app) ∉ Trace.openStart.net.nodes := by decide +kernel
    have absent : (2,Tag.app) ∉ s.start.initialNet.nodes := by
      cases s with
      | openCut => exact opened
      | repeated | useGrid | binderCross | outerIdentity => exact repeated
    exact (absent fresh).elim

theorem different_inputs (hx : x.Closed) (hy : y.Closed) (eq : meeting x = meeting y) : x = y := by
  have raw : compileRoot placement (source x) = compileRoot placement (source y) := congrArg RefState.initialNet eq
  have same := compileRoot_injective_source (closed hx) (closed hy) (congrArg graphOf raw)
  exact (Term.app.inj same).2

/-- A sequence of pairwise distinct closed operands witnesses infinitude even
    when the two native firing addresses are kept fixed. -/
def operand : Nat → Term
  | 0 => .lam (.var 0)
  | k+1 => .app (operand k) (.lam (.var 0))

theorem operand_closed (k : Nat) : (operand k).Closed := by
  induction k with
  | zero => simp [operand,Term.Closed,Term.Scoped]
  | succ k ih => exact ⟨ih,by simp [Term.Scoped]⟩

theorem infinite_meetings : Function.Injective (fun k => meeting (operand k)) := by
  have injective : Function.Injective operand := by
    intro i j
    induction i generalizing j with
    | zero => cases j <;> intro eq <;> cases eq <;> rfl
    | succ i ih =>
      cases j with
      | zero => intro eq; cases eq
      | succ j => exact fun eq => congrArg Nat.succ (ih (Term.app.inj eq).1)
  exact fun {i j} eq => injective (different_inputs (operand_closed i) (operand_closed j) eq)

end S8S10.PortOrigin.IdentityForkFamily
