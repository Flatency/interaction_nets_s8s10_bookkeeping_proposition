import S8S10.NativeKeyedBetaDemandGate
import S8S10.NativeKeyedInputFanHistory
import S8S10.NativeKeyedCopiedOperandSafe

/-! A compiler syntax certificate at the actual lexical environment
supports both context-independent body reentry and the lexical part of
a selected substitution. Descending a binder corridor does not erase
the distinctness certificate at its variable source. -/
namespace S8S10.PortOrigin.NativeKeyedSyntaxCut
open NativeBalancedFanRead (rawMove rawRead action)
open NativeKeyedBetaBody (Compatible isCut)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedBetaScopeDemand (queried)
open FanNativeWires (Regular)
open Compiler (SyntaxAt BinderReadPath)

theorem compatible_mono (hit : Compatible m n x y e) (le : k ≤ n) :
    Compatible m k x y e := by
  induction k generalizing n e x y with
  | zero => trivial
  | succ l ih =>
    cases n with
    | zero => omega
    | succ n =>
      have smaller : l ≤ n := Nat.le_of_succ_le_succ le
      have h := hit.1
      have children := hit.2
      refine ⟨h,?_⟩
      cases view : (m e x).1 <;> simp only [view] at children ⊢
      case abstraction z => exact ih children smaller
      case application f a => exact ⟨ih children.1 smaller,ih children.2 smaller⟩
      case follow q => exact ih children smaller

/-- A syntax certificate for the old body implies stack-compatibility
at every budget, even if this budget is below its successful read. -/
theorem syntax_compatible_all [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (tree : SyntaxAt g env e t) :
    Compatible (rawMove g key) k x y e := by
  obtain ⟨n,read,_⟩ := NativeKeyedObservedKeys.syntax_compatible key wf tree
  have read' := DemandTransparentRead.readAt_mono read (Nat.le_max_left n k)
  exact compatible_mono (NativeKeyedObservedKeys.compatible_of_ordinary read') (Nat.le_max_right n k)

private def Scoped (g : Net Tag) (env : List Nat) (e : Endpoint) : Prop :=
  (∃ t, SyntaxAt g env e t) ∨
    (env.Nodup ∧ ∃ owner, (owner,.lam) ∈ g.nodes ∧ BinderReadPath g e (.port owner 1))

private def Next (g : Net Tag) (env : List Nat) (v : Readback.View) : Prop :=
  match v with
  | .abstraction n => Scoped g (n::env) (.port n 2)
  | .application f a => Scoped g env f ∧ Scoped g env a
  | .follow q => Scoped g env q
  | .binder _ => env.Nodup
  | .stuck => False

private theorem at_wire [DecidableEq K] (key : Nat → Tag → K)
    (reg : Regular g) (wire : g.HasWire e (.port n slot)) (node : (n,tag) ∈ g.nodes) :
    rawMove g key e ctx = action (some (tag,key n tag)) n slot ctx := by
  simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,
    ReadbackSockets.label_of_mem reg node,Option.map_some]

private theorem binder_next [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (distinct : env.Nodup) (tag : (o,.lam) ∈ g.nodes)
    (path : BinderReadPath g e (.port o 1)) :
    Next g env (rawMove g key e ctx).1 := by
  cases path with
  | direct wire =>
    rw [at_wire key reg wire tag]
    exact distinct
  | via wire aux fan rest =>
    rcases aux with rfl|rfl <;> rw [at_wire key reg wire fan] <;>
      exact .inr ⟨distinct,_,tag,rest⟩

private theorem next_scoped [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (atPoint : Scoped g env e) :
    Next g env (rawMove g key e ctx).1 := by
  rcases atPoint with ⟨t,tree⟩|⟨distinct,o,tag,path⟩
  · cases tree with
    | var distinct _ tag path => exact binder_next reg distinct tag path
    | lam tag wire body =>
      rw [at_wire key reg wire tag]
      exact .inl ⟨_,body⟩
    | app tag wire fn arg =>
      rw [at_wire key reg wire tag]
      exact ⟨.inl ⟨_,fn⟩,.inl ⟨_,arg⟩⟩
    | lapp tag wire fn arg =>
      rw [at_wire key reg wire tag]
      exact ⟨.inl ⟨_,fn⟩,.inl ⟨_,arg⟩⟩
  · exact binder_next reg distinct tag path

private theorem next_scoped_step [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (atPoint : Scoped g env e)
    (step : rawMove g key e ctx = (v,next)) : Next g env v := by
  have h := next_scoped (key := key) (ctx := ctx) reg atPoint
  rw [step] at h
  exact h

private theorem scoped_along [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (atPoint : Scoped g env e)
    (path : Descends (rawMove g key) env ctx e targetEnv targetCtx target) :
    Scoped g targetEnv target := by
  induction path with
  | here => exact atPoint
  | lam step rest ih =>
    have h := next_scoped_step reg atPoint step
    exact ih h
  | fn step rest ih =>
    have h := next_scoped_step reg atPoint step
    exact ih h.1
  | arg step rest ih =>
    have h := next_scoped_step reg atPoint step
    exact ih h.2
  | follow step rest ih =>
    have h := next_scoped_step reg atPoint step
    exact ih h

/-- At a selected old variable use the original syntax proof certifies
the distinctness of the actual whole lexical stack. Intermediate
negative fan steps preserve that lexical stack and its certificate. -/
theorem cut_nodup [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (tree : SyntaxAt g (i::Γ) body t)
    (path : Descends (rawMove g key) (i::Γ) ctx body (locals ++ i::Γ) other e)
    (cut : isCut g key i Γ locals other e = true) :
    (locals ++ i::Γ).Nodup := by
  have atPoint := scoped_along reg (.inl ⟨_,tree⟩) path
  have layer := next_scoped (key := key) (ctx := other) reg atPoint
  unfold isCut at cut
  cases view : (rawMove g key e other).1 <;> simp only [view] at cut layer
  all_goals try contradiction
  exact layer

theorem absent_in_locals (nd : (locals ++ i::Γ).Nodup) (outer : owner ∈ Γ) :
    owner ∉ locals := by
  have disjoint := List.nodup_append.mp nd
  exact fun hit => disjoint.2.2 _ hit _ (.tail _ outer) rfl

/-- A physically copied-binder operand, when read successfully, queries
only an existing outer binding owner; it introduces no abstractions. -/
theorem copied_queries_outer [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (use : g.HasWire e (.port p 1))
    (entry : FanNativeWires.route .lam p n g.nextId e = some z)
    (old : rawRead (NativeKeyedCopiedOperand.output g p n) key fuel Γ ctx z = some a)
    (asked : owner ∈ queried (rawMove (NativeKeyedCopiedOperand.output g p n) key) fuel ctx z) :
    owner ∈ Γ := by
  obtain ⟨front,binder⟩ := NativeKeyedCopiedOperand.layers (key := key) wf copy use entry ctx
  cases fuel with
  | zero => contradiction
  | succ k =>
    cases head : ctx (key (g.nextId+2) .dupPos) with
    | nil =>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,front,action,head] at old
      contradiction
    | cons b tail =>
      cases k with
      | zero => simp only [queried,front,action,head] at asked; contradiction
      | succ k =>
        simp only [queried,front,action,head,binder,List.mem_singleton] at asked
        subst owner
        have read := NativeKeyedCopiedOperand.read_copied_use (key := key) wf copy use entry k Γ ctx
        rw [head] at read
        change rawRead (NativeKeyedCopiedOperand.output g p n) key (k+2) Γ ctx z =
          (match NativeBalancedFanRead.positions Γ (g.nextId+b.toNat) with
           | [i] => some (.var i)
           | _ => none) at read
        rw [old] at read
        split at read <;> try contradiction
        rename_i idx found
        have index : idx ∈ NativeBalancedFanRead.positions Γ (g.nextId+b.toNat) := by
          rw [found]; exact .head _
        exact List.mem_of_getElem? (NativeKeyedBetaBody.positions_at index)

open NativeKeyedCopiedOperand (output)
open NativeKeyedUseSurvival (Core)

/-- A whole selected beta body in the copied-binder class. The geometry,
the real lexical syntax certificate and the protected producer barrier
derive every body reentry, cut wire, stack and owner check. No cut-by-cut
premise or stack-reset test is supplied. -/
theorem copied_operand_core [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (live : ActiveAt nativeSignature (output g p n) i j .lam .app)
    (use : g.HasWire e (.port p 1))
    (entry : FanNativeWires.route .lam p n g.nextId e = some (.port j 1))
    (barrier : NativeKeyedSyntaxStack.AppFronts (output g p n) key (key (g.nextId+2) .dupPos))
    (tree : SyntaxAt (output g p n) (i::Γ) (.port i 2) t)
    (body : rawRead (output g p n) key bodyFuel (i::Γ) ctx (.port i 2) = some b)
    (operand : rawRead (output g p n) key argFuel Γ ctx (.port j 1) = some a) :
    Core (output g p n) key i j Γ argFuel ctx bodyFuel [] ctx (.port i 2) := by
  have after := contract_wellFormed wf copy
    (nativeRhs_valid _ _ false _ (NativeKeyedCopiedOperand.native_patch false))
  apply NativeKeyedBetaDemandGate.core_of_sites after live body
  · intro _ _ _ _ _
    exact syntax_compatible_all after tree
  · intro locals other q path cut
    have comp := NativeKeyedSyntaxStack.copied_body_compatible wf copy use entry barrier tree operand path
    have old := NativeKeyedBetaBody.compatible_read comp operand
    have nd := cut_nodup (.of_wellFormed after) tree path cut
    have fresh : i ∉ Γ := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    refine ⟨comp,NativeKeyedCopiedOperandSafe.read_safe wf copy live use entry fresh old,?_⟩
    intro owner asked
    exact absent_in_locals nd
      (copied_queries_outer wf copy use entry old asked)


open NativeRetainedFanNames (labelKey)

/-- The lexical Core uses the concrete post-copy barrier at the
protected producer. How that barrier was established is independent. -/
theorem core_of_barrier (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some name)
    (barrier : NativeKeyedSyntaxStack.AppFronts s.net (labelKey s) (some name))
    (use : r.net.HasWire (.port j 1) (.port f.positiveId 1))
    (away : (Endpoint.port j 1).away f.positiveId f.negativeId)
    (live : ActiveAt nativeSignature s.net i j .lam .app)
    (tree : SyntaxAt s.net (i::Γ) (.port i 2) t)
    (body : rawRead s.net (labelKey s) bodyFuel (i::Γ) ctx (.port i 2) = some b)
    (operand : rawRead s.net (labelKey s) argFuel Γ ctx (.port j 1) = some a) :
    Core s.net (labelKey s) i j Γ argFuel ctx bodyFuel [] ctx (.port i 2) := by
  have wf := reference_compiled_wellFormed closed pre.steps
  have front := (NativeKeyedInputFanHistory.front_keys step rule
    (NativeKeyedFanControl.compiled_recorded closed pre.steps) false).trans request
  cases step with
  | @fire p n pos neg rhs pair selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [NativeKeyedCopiedOperand.native_patch] at selected
    cases selected
    have apart : j ≠ p ∧ j ≠ n := away
    have entry : FanNativeWires.route .lam p n r.net.nextId (.port j 1) = some (.port j 1) := by
      simp [FanNativeWires.route,apart.1,apart.2]
    exact copied_operand_core wf pair live use entry (by simpa only [←front] using barrier) tree body operand

/-- The full selected-body proof uses the negative producer invariant
at the pre-copy state, not the names of all the rules leading to it. -/
theorem core_of_inputs (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (inputs : NativeKeyedInputFanHistory.InputFans r)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some name)
    (app : (appId,.app) ∈ r.net.nodes)
    (outerBody : r.net.HasWire (.port f.positiveId 2) (.port appId 2))
    (use : r.net.HasWire (.port j 1) (.port f.positiveId 1))
    (away : (Endpoint.port j 1).away f.positiveId f.negativeId)
    (live : ActiveAt nativeSignature s.net i j .lam .app)
    (tree : SyntaxAt s.net (i::Γ) (.port i 2) t)
    (body : rawRead s.net (labelKey s) bodyFuel (i::Γ) ctx (.port i 2) = some b)
    (operand : rawRead s.net (labelKey s) argFuel Γ ctx (.port j 1) = some a) :
    Core s.net (labelKey s) i j Γ argFuel ctx bodyFuel [] ctx (.port i 2) :=
  core_of_barrier closed pre step rule request
    (NativeKeyedInputFanHistory.app_fronts_of_inputs closed pre inputs step rule request app outerBody)
    use away live tree body operand

/-- On an actual beta-only prefix followed by one lambda copy, the
compiler/producer history supplies the protected barrier. A syntax
certificate at the real lexical environment then discharges the whole
selected β body, not just operand stack-compatibility. -/
theorem compiled_core (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (onlyBeta : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some name)
    (app : (appId,.app) ∈ r.net.nodes)
    (outerBody : r.net.HasWire (.port f.positiveId 2) (.port appId 2))
    (use : r.net.HasWire (.port j 1) (.port f.positiveId 1))
    (away : (Endpoint.port j 1).away f.positiveId f.negativeId)
    (live : ActiveAt nativeSignature s.net i j .lam .app)
    (tree : SyntaxAt s.net (i::Γ) (.port i 2) t)
    (body : rawRead s.net (labelKey s) bodyFuel (i::Γ) ctx (.port i 2) = some b)
    (operand : rawRead s.net (labelKey s) argFuel Γ ctx (.port j 1) = some a) :
    Core s.net (labelKey s) i j Γ argFuel ctx bodyFuel [] ctx (.port i 2) :=
  core_of_inputs closed pre (NativeKeyedInputFanHistory.compiled closed pre onlyBeta)
    step rule request app outerBody use away live tree body operand

end S8S10.PortOrigin.NativeKeyedSyntaxCut
