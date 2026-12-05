import S8S10.NativeKeyedCutHeadExact

/-! On a compiler variable path, the observed top bit is determined by
the last matching negative fork, if there is one. No earlier edit or
arriving stack tail can change that write. -/
namespace S8S10.PortOrigin.NativeKeyedBinderLastWrite
open NativeBalancedFanRead (rawMove action)
open NativeKeyedBodyHeads (Descends)
open FanNativeWires (Regular)
open Compiler (BinderReadPath)

private def lastWrite [DecidableEq K] (key : Nat → Tag → K) (name : K)
    (n : Nat) (b : Bool) (later : Option Bool) : Option Bool :=
  later.or (if key n .dupNeg = name then some b else none)

/-- It is an old physical binder corridor, with no positive fan pops.
Only the last same-name negative auxiliary write is kept. -/
inductive Corridor [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (name : K) (owner : Nat) :
    Endpoint → Option Bool → Prop where
  | direct (wire : g.HasWire e (.port owner 1)) : Corridor g key name owner e none
  | via (wire : g.HasWire e (.port n (b.toNat+1))) (node : (n,.dupNeg) ∈ g.nodes)
      (tail : Corridor g key name owner (.port n 0) later) :
      Corridor g key name owner e (lastWrite key name n b later)

theorem of_binder_path [DecidableEq K] {key : Nat → Tag → K} (name : K)
    (path : BinderReadPath g e (.port owner 1)) :
    ∃ w, Corridor g key name owner e w := by
  have aux {e z} (path : BinderReadPath g e z) (owner : Nat)
      (atOwner : z = .port owner 1) : ∃ w, Corridor g key name owner e w := by
    induction path with
    | direct wire => exact ⟨none,.direct (atOwner ▸ wire)⟩
    | via wire slot node rest ih =>
      obtain ⟨last,tail⟩ := ih atOwner
      rcases slot with rfl | rfl
      · exact ⟨_,.via (b := false) wire node tail⟩
      · exact ⟨_,.via (b := true) wire node tail⟩
  exact aux path _ rfl

private theorem layer [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (wire : g.HasWire e (.port n slot)) (node : (n,tag) ∈ g.nodes) :
    rawMove g key e ctx = action (some (tag,key n tag)) n slot ctx := by
  simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,
    ReadbackSockets.label_of_mem reg node,Option.map_some]

/-- The same reported write works over every arriving stack. It is a
fact about actual ordered-port descent, not a simulated target read.
There is no environment change along the binder corridor. -/
theorem actual [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (ownerNode : (owner,.lam) ∈ g.nodes)
    (path : Corridor g key name owner e last) (ctx : FanContext.Context K) (env : List Nat) :
    ∃ next q, Descends (rawMove g key) env ctx e env next q ∧
      (rawMove g key q next).1 = .binder owner ∧
      (next name).head? = last.or (ctx name).head? := by
  induction path generalizing ctx with
  | @direct p wire =>
    exact ⟨ctx,p,.here,by rw [layer reg wire ownerNode]; rfl,rfl⟩
  | @via e n later b wire node tail ih =>
    let push := FanContext.push (key n .dupNeg) b ctx
    have step : rawMove g key e ctx = (.follow (.port n 0),push) := by
      rw [layer reg wire node]
      cases b <;> rfl
    obtain ⟨next,q,read,hit,head⟩ := ih push
    refine ⟨next,q,.follow step read,hit,?_⟩
    rw [head]
    unfold lastWrite push FanContext.push
    by_cases same : key n .dupNeg = name
    · rw [same]
      cases later <;> simp
    · have sym := Ne.symm same
      cases later <;> simp [same,sym]

/-- The local comparison used by the copied-operand Core may be checked
by the exact last-writing fan, not an equality of stacks. -/
theorem head_iff (old next : List Bool) (reported : Option Bool)
    (execution : next.head? = reported.or old.head?) :
    old.head? = next.head? ↔ ∀ b, reported = some b → old.head? = some b := by
  rw [execution]
  cases reported <;> simp


/-- Comparison with any actual descent ending at a binder. The old
corridor is deterministic, so the already given path has the same
reported last write and the same binding owner. -/
theorem determines [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (ownerNode : (owner,.lam) ∈ g.nodes)
    (corridor : Corridor g key name owner e last)
    (path : Descends (rawMove g key) env ctx e targetEnv targetCtx target)
    (binder : (rawMove g key target targetCtx).1 = .binder wanted) :
    wanted = owner ∧ targetEnv = env ∧ (targetCtx name).head? = last.or (ctx name).head? := by
  induction corridor generalizing ctx with
  | @direct p wire =>
    have actual : rawMove g key p ctx = (.binder owner,ctx) := by rw [layer reg wire ownerNode]; rfl
    cases path with
    | here =>
      rw [actual] at binder
      exact ⟨(Readback.View.binder.inj binder).symm,rfl,rfl⟩
    | lam step _ => rw [actual] at step; cases step
    | fn step _ => rw [actual] at step; cases step
    | arg step _ => rw [actual] at step; cases step
    | follow step _ => rw [actual] at step; cases step
  | @via e n later b wire node tail ih =>
    let push := FanContext.push (key n .dupNeg) b ctx
    have actual : rawMove g key e ctx = (.follow (.port n 0),push) := by
      rw [layer reg wire node]
      cases b <;> rfl
    cases path with
    | here => rw [actual] at binder; cases binder
    | lam step _ => rw [actual] at step; cases step
    | fn step _ => rw [actual] at step; cases step
    | arg step _ => rw [actual] at step; cases step
    | follow step rest =>
      rw [actual] at step
      obtain ⟨h,next⟩ := Prod.mk.inj step
      have endpoint := Readback.View.follow.inj h
      subst_vars
      obtain ⟨who,envEq,head⟩ := ih rest
      refine ⟨who,envEq,?_⟩
      rw [head]
      unfold lastWrite push FanContext.push
      by_cases same : key n .dupNeg = name
      · rw [same]
        cases later <;> simp
      · have sym := Ne.symm same
        cases later <;> simp [same,sym]


open Compiler (SyntaxAt)

/-- Any actual old reader path from certified syntax to a binder has a
syntax-only prefix and one terminal variable corridor. Syntax constructors
do not change stacks; precisely the last matching fan on that one
corridor fixes the head observed by this cut. -/
theorem syntax_factor [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (tree : SyntaxAt g env e t)
    (path : Descends (rawMove g key) env ctx e targetEnv targetCtx target)
    (binder : (rawMove g key target targetCtx).1 = .binder wanted) :
    ∃ varIdx entry written, SyntaxAt g targetEnv entry (.var varIdx) ∧
      Corridor g key name wanted entry written ∧
      Descends (rawMove g key) targetEnv ctx entry targetEnv targetCtx target ∧
      (targetCtx name).head? = written.or (ctx name).head? := by
  induction tree generalizing ctx with
  | @var env idx p owner distinct atIdx node bound =>
    obtain ⟨written,physical⟩ := of_binder_path (key := key) name bound
    obtain ⟨rfl,rfl,head⟩ := determines reg node physical path binder
    exact ⟨_,p,written,.var distinct atIdx node bound,physical,path,head⟩
  | @lam p env b id node wire body ih =>
    have lam : rawMove g key p ctx = (.abstraction id,ctx) := by rw [layer reg wire node]; rfl
    cases path with
    | here => rw [lam] at binder; cases binder
    | lam step rest =>
      rw [lam] at step
      obtain ⟨h,nxt⟩ := Prod.mk.inj step
      have eq := Readback.View.abstraction.inj h
      subst_vars
      exact ih rest
    | fn step _ => rw [lam] at step; cases step
    | arg step _ => rw [lam] at step; cases step
    | follow step _ => rw [lam] at step; cases step
  | @app p env fn arg id node wire f a ihf iha =>
    have app : rawMove g key p ctx = (.application (.port id 0) (.port id 1),ctx) := by
      rw [layer reg wire node]; rfl
    cases path with
    | here => rw [app] at binder; cases binder
    | lam step _ => rw [app] at step; cases step
    | fn step rest =>
      rw [app] at step
      obtain ⟨h,nxt⟩ := Prod.mk.inj step
      obtain ⟨ef,ea⟩ := Readback.View.application.inj h
      subst_vars
      exact ihf rest
    | arg step rest =>
      rw [app] at step
      obtain ⟨h,nxt⟩ := Prod.mk.inj step
      obtain ⟨ef,ea⟩ := Readback.View.application.inj h
      subst_vars
      exact iha rest
    | follow step _ => rw [app] at step; cases step
  | @lapp p env fn arg id node wire f a ihf iha =>
    have app : rawMove g key p ctx = (.application (.port id 2) (.port id 1),ctx) := by
      rw [layer reg wire node]; rfl
    cases path with
    | here => rw [app] at binder; cases binder
    | lam step _ => rw [app] at step; cases step
    | fn step rest =>
      rw [app] at step
      obtain ⟨h,nxt⟩ := Prod.mk.inj step
      obtain ⟨ef,ea⟩ := Readback.View.application.inj h
      subst_vars
      exact ihf rest
    | arg step rest =>
      rw [app] at step
      obtain ⟨h,nxt⟩ := Prod.mk.inj step
      obtain ⟨ef,ea⟩ := Readback.View.application.inj h
      subst_vars
      exact iha rest
    | follow step _ => rw [app] at step; cases step


open NativeKeyedCopiedOperand (output)
open NativeKeyedBetaBody (isCut)
open NativeKeyedUseSurvival (Core)

private theorem binder_of_cut [DecidableEq K] {key : Nat → Tag → K}
    (cut : isCut g key i Γ locals ctx e = true) : (rawMove g key e ctx).1 = .binder i := by
  unfold isCut at cut
  cases h : (rawMove g key e ctx).1 <;> simp only [h] at cut
  all_goals try contradiction
  rename_i owner
  have found : NativeBalancedFanRead.positions (locals ++ i::Γ) owner = [locals.length] := by
    simpa using cut
  obtain rfl := NativeKeyedBetaBody.cut_owner found
  rfl

/-- Exact cut condition using only the final writer at the copied operand's
inspected producer. If the cut's terminal corridor has no write to that
producer, it has nothing to check. No arbitrary contexts or globally
unique distribution of the key are required. -/
theorem core_iff_last_write [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (live : ActiveAt nativeSignature (output g p n) i j .lam .app)
    (use : g.HasWire e (.port p 1))
    (entry : FanNativeWires.route .lam p n g.nextId e = some (.port j 1))
    (tree : SyntaxAt (output g p n) (i::Γ) (.port i 2) t)
    (body : NativeBalancedFanRead.rawRead (output g p n) key bodyFuel (i::Γ) ctx (.port i 2) = some b)
    (operand : NativeBalancedFanRead.rawRead (output g p n) key argFuel Γ ctx (.port j 1) = some a) :
    Core (output g p n) key i j Γ argFuel ctx bodyFuel [] ctx (.port i 2) ↔
      ∀ {locals other q source added},
        Descends (rawMove (output g p n) key) (i::Γ) ctx (.port i 2) (locals ++ i::Γ) other q →
        isCut (output g p n) key i Γ locals other q = true →
        Corridor (output g p n) key (key (g.nextId+2) .dupPos) i source (some added) →
        Descends (rawMove (output g p n) key) (locals ++ i::Γ) ctx source (locals ++ i::Γ) other q →
        (ctx (key (g.nextId+2) .dupPos)).head? = some added := by
  let name := key (g.nextId+2) .dupPos
  have after := contract_wellFormed wf copy
    (nativeRhs_valid _ _ false _ (NativeKeyedCopiedOperand.native_patch false))
  have reg := Regular.of_wellFormed after
  have exact := NativeKeyedCutHeadExact.core_iff_cut_heads wf copy live use entry tree body operand
  constructor
  · intro core locals other q source added path cut corr tail
    have head : (ctx name).head? = (other name).head? := exact.mp core path cut
    obtain ⟨_,_,effect⟩ := determines reg live.2.1 corr tail (binder_of_cut cut)
    exact (head_iff _ _ _ effect).mp head added rfl
  · intro okay
    apply exact.mpr
    intro locals other q path cut
    obtain ⟨idx,source,written,varProof,corr,tail,effect⟩ :=
      syntax_factor (name := name) reg tree path (binder_of_cut cut)
    apply (head_iff _ _ _ effect).mpr
    intro added h
    subst written
    exact okay path cut corr tail

end S8S10.PortOrigin.NativeKeyedBinderLastWrite
