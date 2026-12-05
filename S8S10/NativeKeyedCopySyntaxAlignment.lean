import S8S10.NativeKeyedOwnerTransport
import S8S10.NativeKeyedOldSyntaxCopy
import S8S10.NativeNormalSyntaxPrefix

namespace S8S10.PortOrigin.NativeKeyedCopySyntaxAlignment
open Compiler (SyntaxAt BinderReadPath)
open FanNativeWires (Regular route)
open NativeKeyedCopiedOperand (output native_patch)
open NativeBalancedFanRead (rawMove action)
open NativeKeyedOwnerTransport (Aligned)

/-- Exchange the two actual allocated lexical owners; all old owners stay fixed. -/
def exchange (base : Nat) (b : Bool) (v : Nat) :=
  if b then if v = base then base+1 else if v = base+1 then base else v else v

theorem exchange_old (low : v < base) : exchange base b v = v := by
  cases b <;> simp [exchange,show v ≠ base by omega,show v ≠ base+1 by omega]

theorem exchange_left (base : Nat) (b : Bool) : exchange base b base = base+b.toNat := by
  cases b <;> simp [exchange]

theorem exchange_injective (base : Nat) (b : Bool) : Function.Injective (exchange base b) := by
  have twice (v : Nat) : exchange base b (exchange base b v) = v := by
    cases b
    · rfl
    · by_cases h : v = base
      · subst v; simp [exchange]
      · by_cases h' : v = base+1
        · subst v; simp [exchange]
        · simp [exchange,h,h']
  intro x y eq
  have both := congrArg (exchange base b) eq
  simpa only [twice] using both

private theorem route_kept (away : e.away p n) : route .lam p n base e = some e := by
  cases e with
  | pin => rfl
  | port v slot => simp [route,away.1,away.2]

private theorem wire_kept (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (wire : g.HasWire e d) (left : e.away p n) (right : d.away p n) :
    (output g p n).HasWire e d :=
  (FanNativeWires.wire_iff reg live (.inr rfl) (native_patch false) _ _).mpr
    (.inl ⟨e,d,wire,route_kept left,route_kept right⟩)

private theorem layer [DecidableEq K] (key : Nat → Tag → K)
    (reg : Regular g) (wire : g.HasWire e (.port v slot)) (node : (v,tag) ∈ g.nodes) :
    rawMove g key e ctx = action (some (tag,key v tag)) v slot ctx := by
  simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,
    ReadbackSockets.label_of_mem reg node,Option.map_some]

private theorem retained_layer [DecidableEq K] (key : Nat → Tag → K)
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (wire : g.HasWire e (.port v slot)) (node : (v,tag) ∈ g.nodes)
    (entry : e.away p n) (keep : v ≠ p ∧ v ≠ n) (ctx : FanContext.Context K) :
    rawMove (output g p n) key e ctx = action (some (tag,key v tag)) v slot ctx :=
  layer key (.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (native_patch false))))
    (wire_kept (.of_wellFormed wf) live wire entry keep)
    (contract_retains_node node keep.1 keep.2)

private theorem lam_away (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (tag : (v,.lam) ∈ g.nodes) (wire : g.HasWire e (.port v 0)) (entry : e.away p n) :
    v ≠ p ∧ v ≠ n := by
  constructor
  · intro eq
    subst v
    have same : e = .port n 0 := Option.some.inj
      ((ReadbackSockets.mate_of_wire reg wire.symm).symm.trans
        (ReadbackSockets.mate_of_wire reg live.2.2.2.2.2))
    rw [same] at entry
    exact entry.2 rfl
  · intro eq; subst v; cases reg.tag_eq tag live.2.2.1

private theorem tag_away (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (node : (v,tag) ∈ g.nodes) (pos : tag ≠ .lam) (neg : tag ≠ .dupNeg) : v ≠ p ∧ v ≠ n := by
  constructor
  · intro eq; subst v; exact pos (reg.tag_eq node live.2.1)
  · intro eq; subst v; exact neg (reg.tag_eq node live.2.2.1)

/-- The key separation is only for surviving OLD negative fans. The
compiled adapter below derives it from the real producer records. -/
def Separated (g : Net Tag) (n : Nat) (key : Nat → Tag → K) : Prop :=
  ∀ v, (v,.dupNeg) ∈ g.nodes → v ≠ n → key v .dupNeg ≠ key (g.nextId+2) .dupPos

private theorem binder_aligned [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (separate : Separated g n key) (path : BinderReadPath g e (.port owner 1))
    (node : (owner,.lam) ∈ g.nodes) (entry : e.away p n)
    (left : ctx (key (g.nextId+2) .dupPos) = false :: xs)
    (right : other (key (g.nextId+2) .dupPos) = b :: ys) (fuel : Nat) :
    Aligned (rawMove (output g p n) key) (rawMove (output g p n) key)
      (exchange g.nextId b) fuel ctx other e e := by
  have reg := Regular.of_wellFormed wf
  generalize finish : Endpoint.port owner 1 = target at path
  induction path generalizing fuel ctx other with
  | direct wire =>
    rw [←finish] at wire
    by_cases eq : owner = p
    · subst owner
      obtain ⟨first,second⟩ := NativeKeyedCopiedOperand.layers (key := key) wf live wire (route_kept entry) ctx
      have first' := (NativeKeyedCopiedOperand.layers (key := key) wf live wire (route_kept entry) other).1
      cases fuel with
      | zero => trivial
      | succ fuel =>
        simp only [Aligned,first,first',action,left,right]
        cases fuel with
        | zero => trivial
        | succ fuel =>
          simp only [Aligned,second]
          simpa only [Bool.toNat_false,Nat.add_zero] using (exchange_left g.nextId b).symm
    · have keep : owner ≠ p ∧ owner ≠ n := ⟨eq,by intro h; subst owner; cases reg.tag_eq node live.2.2.1⟩
      cases fuel with
      | zero => trivial
      | succ fuel =>
        rw [Aligned,retained_layer key wf live wire node entry keep ctx,
          retained_layer key wf live wire node entry keep other]
        exact (exchange_old (b := b) (g.lt_nextId_of_mem node)).symm
  | @via sink src id slot wire aux fan rest ih =>
    have hp : id ≠ p := by intro eq; subst id; cases reg.tag_eq fan live.2.1
    have hn : id ≠ n := by
      intro eq
      subst id
      exact NativeKeyedOldSyntaxCopy.binder_not_principal reg (finish.symm ▸ rest) live.2.2.2.2.2.symm
    have diff := separate id fan hn
    cases fuel with
    | zero => trivial
    | succ fuel =>
      rw [Aligned,retained_layer key wf live wire fan entry ⟨hp,hn⟩ ctx,
        retained_layer key wf live wire fan entry ⟨hp,hn⟩ other]
      rcases aux with rfl | rfl
      all_goals
        apply ih ⟨hp,hn⟩ _ _ fuel finish
        · simpa only [FanContext.push,if_neg (Ne.symm diff)] using left
        · simpa only [FanContext.push,if_neg (Ne.symm diff)] using right

/-- All fuels, including truncated reads: the actual installer transports
an arbitrary old syntax subtree under paired copied frames. Other stacks
and both tails are arbitrary. No comparison of old readbacks is assumed. -/
theorem syntax_aligned [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (separate : Separated g n key) (tree : SyntaxAt g env e t) (entry : e.away p n)
    (left : ctx (key (g.nextId+2) .dupPos) = false :: xs)
    (right : other (key (g.nextId+2) .dupPos) = b :: ys) (fuel : Nat) :
    Aligned (rawMove (output g p n) key) (rawMove (output g p n) key)
      (exchange g.nextId b) fuel ctx other e e := by
  have reg := Regular.of_wellFormed wf
  induction tree generalizing fuel ctx other with
  | var nd lookup tag bound => exact binder_aligned wf live separate bound tag entry left right fuel
  | lam tag wire body ih =>
    have keep := lam_away reg live tag wire entry
    cases fuel with
    | zero => trivial
    | succ fuel =>
      rw [Aligned,retained_layer key wf live wire tag entry keep ctx,
        retained_layer key wf live wire tag entry keep other]
      exact ⟨(exchange_old (g.lt_nextId_of_mem tag)).symm,ih keep left right fuel⟩
  | app tag wire fn arg ihf iha =>
    have keep := tag_away reg live tag (by decide) (by decide)
    cases fuel with
    | zero => trivial
    | succ fuel =>
      rw [Aligned,retained_layer key wf live wire tag entry keep ctx,
        retained_layer key wf live wire tag entry keep other]
      exact ⟨ihf keep left right fuel,iha keep left right fuel⟩
  | lapp tag wire fn arg ihf iha =>
    have keep := tag_away reg live tag (by decide) (by decide)
    cases fuel with
    | zero => trivial
    | succ fuel =>
      rw [Aligned,retained_layer key wf live wire tag entry keep ctx,
        retained_layer key wf live wire tag entry keep other]
      exact ⟨ihf keep left right fuel,iha keep left right fuel⟩

/-- The actual beta-only producer history discharges separation; no key
of a newly allocated fan is supplied by the caller. -/
theorem compiled_alignment (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (onlyBeta : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : NativeRetainedFanNames.labelKey r f.negativeId .dupNeg = some name)
    (tree : SyntaxAt r.net syntaxEnv e t) (entry : e.away f.positiveId f.negativeId)
    (left : ctx (some name) = false :: xs) (right : other (some name) = b :: ys)
    (fuel : Nat) :
    Aligned (rawMove s.net (NativeRetainedFanNames.labelKey s))
      (rawMove s.net (NativeRetainedFanNames.labelKey s))
      (exchange f.before.nextId b) fuel ctx other e e := by
  have wf := reference_compiled_wellFormed closed pre.steps
  have inputs := NativeKeyedInputFanHistory.compiled closed pre onlyBeta
  have front := (NativeKeyedInputFanHistory.front_keys step rule
    (NativeKeyedFanControl.compiled_recorded closed pre.steps) false).trans request
  cases step with
  | @fire p n a tag rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [native_patch] at selected
    cases selected
    change NativeRetainedFanNames.labelKey
      ⟨output r.net p n,frameOf o r p n .lam .dupNeg :: r.past⟩
      (r.net.nextId+2) .dupPos = some name at front
    have separate : Separated r.net n (NativeRetainedFanNames.labelKey
      ⟨output r.net p n,frameOf o r p n .lam .dupNeg :: r.past⟩) := by
      intro v node hn eq
      have hp : v ≠ p := by intro same; subst v; cases (Regular.of_wellFormed wf).tag_eq node live.2.1
      have back := NativeRetainedFanNames.labelKey_survives (o := o)
        (RefFire.fire live (native_patch _)) node hp hn
      have named : NativeRetainedFanNames.labelKey r v .dupNeg = some name :=
        back.symm.trans (eq.trans front)
      exact hn (NativeKeyedInputFanHistory.unique closed pre.steps inputs node live.2.2.1 named request)
    exact syntax_aligned wf live separate tree entry
      (by simpa only [front] using left) (by simpa only [front] using right) fuel

/-- Indexed reads are a consequence of the physical, all-fuel alignment.
The lexical environment may contain repeated owners; only successful strict
lookup and the injective owner exchange are used. -/
theorem compiled_read (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (onlyBeta : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : NativeRetainedFanNames.labelKey r f.negativeId .dupNeg = some name)
    (tree : SyntaxAt r.net syntaxEnv e shape) (entry : e.away f.positiveId f.negativeId)
    (left : ctx (some name) = false :: xs) (right : other (some name) = b :: ys)
    (old : NativeBalancedFanRead.rawRead s.net (NativeRetainedFanNames.labelKey s) fuel env ctx e = some t) :
    NativeBalancedFanRead.rawRead s.net (NativeRetainedFanNames.labelKey s) fuel
      (env.map (exchange f.before.nextId b)) other e = some t :=
  NativeKeyedOwnerTransport.read_transfer (exchange_injective _ _)
    (compiled_alignment closed pre onlyBeta step rule request tree entry left right fuel) old

/-- A useful source-original class removes the pre-copy syntax premise:
a normal compiler subtree survives an arbitrary beta-only prefix whose
consumed lexical owner is outside its original scope and incoming socket. -/
theorem compiled_normal_alignment (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (initial : SyntaxAt (compileRoot A source) syntaxEnv e t) (normal : t.normal = true)
    (external : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩ ∧
      e.away f.positiveId f.negativeId ∧ f.positiveId ∉ syntaxEnv)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : NativeRetainedFanNames.labelKey r f.negativeId .dupNeg = some name)
    (entry : e.away f.positiveId f.negativeId)
    (left : ctx (some name) = false :: xs) (right : other (some name) = b :: ys)
    (fuel : Nat) :
    Aligned (rawMove s.net (NativeRetainedFanNames.labelKey s))
      (rawMove s.net (NativeRetainedFanNames.labelKey s))
      (exchange f.before.nextId b) fuel ctx other e e :=
  compiled_alignment closed pre (fun f h => (external f h).1) step rule request
    (NativeNormalSyntaxPrefix.compiled closed pre initial normal external) entry left right fuel

end S8S10.PortOrigin.NativeKeyedCopySyntaxAlignment
