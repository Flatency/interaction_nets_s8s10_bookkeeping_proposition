import S8S10.IdentityBetaContext
import S8S10.CompiledInput
import S8S10.DemandTransparentRead
import S8S10.ContractWellFormed
import S8S10.DemandSkeletonTransport
import S8S10.DemandTransparentTerminal

namespace S8S10.IdentityBetaRead

open Compiler (SyntaxAt BinderReadPath)
open IdentityBetaContext (after patch)

/-- Root demand waits on an active identity application. -/
structure Window (g : Net Tag) (i j d : Nat) : Prop where
  live : ActiveAt nativeSignature g i j .lam .app
  body : g.HasWire (.port i 1) (.port i 2)
  demand : (d,.nfrcNeg) ∈ g.nodes
  result : g.HasWire (.port j 2) (.port d 0)

private inductive Cursor (i j d : Nat) : Endpoint → Endpoint → Prop where
  | argument : Cursor i j d (.port j 1) (.port d 0)
  | inside (hi : n ≠ i) (hj : n ≠ j) (hd : n ≠ d) (k) : Cursor i j d (.port n k) (.port n k)

private inductive Entry : Tag → Nat → Prop where
  | lam : Entry .lam 0
  | bound : Entry .lam 1
  | app : Entry .app 2
  | lapp : Entry .lapp 0
  | fan (k) : Entry .dupNeg k

private theorem ids (wf : g.WellFormed nativeSignature boundary) (win : Window g i j d)
    (cursor : Cursor i j d s s') (wire : g.HasWire s (.port n k)) (node : (n,t) ∈ g.nodes)
    (entry : Entry t k) : n ≠ i ∧ n ≠ j ∧ n ≠ d := by
  let reg := FanNativeWires.Regular.of_wellFormed wf
  have dj : d ≠ j := by rintro rfl; cases reg.tag_eq win.demand win.live.2.2.1
  have fn : s ≠ .port j 0 := by cases cursor <;> simp_all
  have body : s ≠ .port i 2 := by cases cursor <;> simp_all
  have out : s ≠ .port d 0 := by cases cursor <;> simp_all
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    obtain rfl := reg.tag_eq win.live.2.1 node
    cases entry with
    | lam => exact fn (unique_mate reg.unique wire.symm win.live.2.2.2.2.2)
    | bound => exact body (unique_mate reg.unique wire.symm win.body)
  · rintro rfl
    obtain rfl := reg.tag_eq win.live.2.2.1 node
    cases entry
    exact out (unique_mate reg.unique wire.symm win.result)
  · rintro rfl
    obtain rfl := reg.tag_eq win.demand node
    cases entry

private theorem move_wire (wf : g.WellFormed nativeSignature boundary) (win : Window g i j d)
    (cursor : Cursor i j d s s') (wire : g.HasWire s (.port n k)) (hi : n ≠ i) (hj : n ≠ j) :
    (after g i j).HasWire s' (.port n k) := by
  cases cursor with
  | argument =>
    have reg := FanNativeWires.Regular.of_wellFormed wf
    have di : d ≠ i := by rintro rfl; cases reg.tag_eq win.demand win.live.2.1
    have dj : d ≠ j := by rintro rfl; cases reg.tag_eq win.demand win.live.2.2.1
    exact (IdentityBetaContext.splice wf win.live win.body wire win.result ⟨hi,hj⟩ ⟨di,dj⟩).symm
  | inside a b _ =>
    exact wire.elim (fun w => .inl (contract_retains_wire w ⟨a,b⟩ ⟨hi,hj⟩))
      (fun w => .inr (contract_retains_wire w ⟨hi,hj⟩ ⟨a,b⟩))

private theorem move_binder (wf : g.WellFormed nativeSignature boundary) (win : Window g i j d)
    (path : BinderReadPath g s endPort) (owner : (n,.lam) ∈ g.nodes) (eq : endPort = .port n 1)
    (cursor : Cursor i j d s s') :
    (n,Tag.lam) ∈ (after g i j).nodes ∧ BinderReadPath (after g i j) s' endPort := by
  induction path generalizing s' with
  | direct wire =>
    cases eq
    obtain ⟨a,b,_⟩ := ids wf win cursor wire owner .bound
    exact ⟨contract_retains_node owner a b,.direct (move_wire wf win cursor wire a b)⟩
  | via wire slot fan _ ih =>
    obtain ⟨a,b,c⟩ := ids wf win cursor wire fan (.fan _)
    obtain ⟨owner',path'⟩ := ih eq (.inside a b c 0)
    exact ⟨owner',.via (move_wire wf win cursor wire a b) slot (contract_retains_node fan a b) path'⟩

private theorem transport (wf : g.WellFormed nativeSignature boundary) (win : Window g i j d)
    (term : SyntaxAt g env s t) (cursor : Cursor i j d s s') : SyntaxAt (after g i j) env s' t := by
  induction term generalizing s' with
  | var nd lookup node path =>
    obtain ⟨kept,moved⟩ := move_binder wf win path node rfl cursor
    exact .var nd lookup kept moved
  | lam node wire _ body =>
    obtain ⟨a,b,c⟩ := ids wf win cursor wire node .lam
    exact .lam (contract_retains_node node a b) (move_wire wf win cursor wire a b) (body (.inside a b c _))
  | app node wire _ _ fn arg =>
    obtain ⟨a,b,c⟩ := ids wf win cursor wire node .app
    exact .app (contract_retains_node node a b) (move_wire wf win cursor wire a b)
      (fn (.inside a b c _)) (arg (.inside a b c _))
  | lapp node wire _ _ fn arg =>
    obtain ⟨a,b,c⟩ := ids wf win cursor wire node .lapp
    exact .lapp (contract_retains_node node a b) (move_wire wf win cursor wire a b)
      (fn (.inside a b c _)) (arg (.inside a b c _))

/-- Identity beta retains the lexical variable indices of the whole
    argument, including paths that traverse a tree of negative fans. -/
theorem argument (wf : g.WellFormed nativeSignature boundary) (win : Window g i j d)
    (term : SyntaxAt g env (.port j 1) t) : SyntaxAt (after g i j) env (.port d 0) t :=
  transport wf win term .argument

def header : Compiler.Builder :=
  ⟨3,[(2,.lam),(1,.app),(0,.nfrcNeg)],
    [(.port 2 1,.port 2 2),(.port 1 0,.port 2 0),(.port 0 0,.port 1 2),(.pin 0,.port 0 1)]⟩

def source (t : Term) := Term.app (.lam (.var 0)) t

theorem layout (eager : A [] = true) (t : Term) :
    let arg := Compiler.emit A [.arg] (.port 1 1) header t
    compileRoot A (source t) = ⟨arg.1.nodes.reverse,arg.1.wires.reverse⟩ := by
  simp only [compileRoot,rootFragment,source,Compiler.emit,eager,if_true]
  rfl

/-- A single real beta step at an eager root gives the original argument
    under root demand, for every placement inside that argument. -/
theorem compiled_at (o : Oracle) (eager : A [] = true) (closed : t.Closed) :
    ∃ f r, RefFire o (refInit A (source t)) f r ∧ f.action = actionOf .lam .app false ∧
      r.net = after (compileRoot A (source t)) 2 1 ∧
      ∀ v, DemandTransparentRead.ReadsRoot r.net v ↔ t = v := by
  let g := compileRoot A (source t)
  let arg := Compiler.emit A [.arg] (.port 1 1) header t
  have eq : g = ⟨arg.1.nodes.reverse,arg.1.wires.reverse⟩ := layout eager t
  have inside : Compiler.ContainsBuilder g arg.1 := by
    constructor
    · intro n m; rw [eq]; exact List.mem_reverse.mpr m
    · intro w m; rw [eq]; exact .inl (List.mem_reverse.mpr m)
  have ext := Compiler.CompiledForks.emit_extends A [.arg] (.port 1 1) header t
  have ns {x} (h : x ∈ header.nodes) := inside.nodes x (ext.nodes h)
  have ws {w} (h : w ∈ header.wires) := inside.wires w (ext.wires h)
  have win : Window g 2 1 0 :=
    ⟨⟨by decide,ns (by decide),ns (by decide),rfl,rfl,(ws (w := (.port 1 0,.port 2 0)) (by decide)).symm⟩,
      ws (w := (.port 2 1,.port 2 2)) (by decide),ns (by decide),
      (ws (w := (.port 0 0,.port 1 2)) (by decide)).symm⟩
  have wf := compileRoot_wellFormed A (source t) (show (source t).Closed from ⟨Nat.zero_lt_succ _,closed⟩)
  have argSyntax : SyntaxAt g [] (.port 1 1) t := by
    apply Compiler.emit_syntax t A [.arg] _ header _ [] (by simp) (by simp) inside
    intro i sink pending
    exact False.elim (Nat.not_lt_zero i (((Compiler.emit_scoped t 0 ..).mpr closed) _ pending))
  let rule := IdentityBetaContext.native_patch (o (refInit A (source t)) 2 1)
  have step := RefFire.fire (oracle := o) (r := refInit A (source t)) win.live rule
  have reg : FanNativeWires.Regular (after g 2 1) := FanNativeWires.Regular.of_wellFormed (step.wellFormed wf)
  obtain ⟨k,read⟩ := (argument wf win argSyntax).read reg
  have demand : (0,Tag.nfrcNeg) ∈ (after g 2 1).nodes := contract_retains_node win.demand (by decide) (by decide)
  have pin : (after g 2 1).HasWire (.pin 0) (.port 0 1) :=
    (ws (w := (.pin 0,.port 0 1)) (by decide)).elim
      (fun m => .inl (contract_retains_wire m (by trivial) ⟨by decide,by decide⟩))
      (fun m => .inr (contract_retains_wire m ⟨by decide,by decide⟩ (by trivial)))
  have input : Readback.readInput (after g 2 1) k = some t := by
    simpa [Readback.readInput,ReadbackSockets.mate_of_wire reg pin,ReadbackSockets.label_of_mem reg demand,guard] using read
  have root : DemandTransparentRead.ReadsRoot (after g 2 1) t :=
    ⟨_,DemandTransparentRead.root_of_input input⟩
  exact ⟨_,_,step,rfl,rfl,fun _ => ⟨root.unique,fun hit => hit ▸ root⟩⟩

theorem compiled (o : Oracle) (eager : A [] = true) (closed : t.Closed) :
    ∃ f r, RefFire o (refInit A (source t)) f r ∧ f.action = actionOf .lam .app false ∧
      ∀ v, DemandTransparentRead.ReadsRoot r.net v ↔ t = v := by
  obtain ⟨f,r,step,beta,_,reads⟩ := compiled_at o eager closed
  exact ⟨f,r,step,beta,reads⟩

/-- The root's actual beta step can be followed by any finite schedule of
    projection-preserving actions. A terminal endpoint has ordinary readback. -/
theorem compiled_prefix (o : Oracle) (eager : A [] = true) (closed : t.Closed) :
    ∃ f r, RefFire o (refInit A (source t)) f r ∧ f.action = actionOf .lam .app false ∧
      ∀ {fs u}, Schedule.Trace (RefFire o) fs r u →
        (∀ frame ∈ fs, AffineAdminPatch.shapePreserving frame.action.positive frame.action.negative = true) →
        (∀ v, DemandTransparentRead.ReadsRoot u.net v ↔ t = v) ∧
        (Schedule.Terminal (RefStep o) u → ∀ v, ReadsRoot u.net v ↔ t = v) := by
  obtain ⟨f,r,step,beta,reads⟩ := compiled o eager closed
  have ct : (source t).Closed := ⟨Nat.zero_lt_succ _,closed⟩
  have wf := step.wellFormed (compileRoot_wellFormed A _ ct)
  refine ⟨f,r,step,beta,?_⟩
  intro fs u path shapes
  have all (v) := (DemandSkeletonTransport.read_iff (v := v) path wf shapes).symm.trans (reads v)
  exact ⟨all,fun stop v =>
    (DemandTransparentTerminal.terminal_iff ct (Schedule.Trace.cons step path).steps stop).symm.trans (all v)⟩

end S8S10.IdentityBetaRead
