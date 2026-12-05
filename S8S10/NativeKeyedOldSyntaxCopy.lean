import S8S10.NativeKeyedInputFanHistory

namespace S8S10.PortOrigin.NativeKeyedOldSyntaxCopy
open Compiler (SyntaxAt BinderReadPath)
open FanNativeWires (Regular route)
open NativeKeyedCopiedOperand (output native_patch)

private theorem route_kept (away : e.away p n) : route .lam p n base e = some e := by
  cases e with
  | pin => rfl
  | port v slot => simp [route,away.1,away.2]

private theorem wire_kept (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (wire : g.HasWire e d) (left : e.away p n) (right : d.away p n) :
    (output g p n).HasWire e d :=
  (FanNativeWires.wire_iff reg live (.inr rfl) (native_patch false) _ _).mpr
    (.inl ⟨e,d,wire,route_kept left,route_kept right⟩)

/-- Binder-use routes cannot start at a principal port, independently of
source reachability. Every first route endpoint is a binder or fan auxiliary. -/
theorem binder_not_principal (reg : Regular g) (path : BinderReadPath g e (.port owner 1))
    (wire : g.HasWire e (.port v 0)) : False := by
  cases path with
  | direct bound =>
    have eq := Option.some.inj ((ReadbackSockets.mate_of_wire reg wire).symm.trans
      (ReadbackSockets.mate_of_wire reg bound))
    cases eq
  | via bound aux fan rest =>
    have eq := Option.some.inj ((ReadbackSockets.mate_of_wire reg wire).symm.trans
      (ReadbackSockets.mate_of_wire reg bound))
    cases eq
    rcases aux with h|h <;> cases h

/-- A retained compiler variable route ending at a retained owner stays
intact. The consumed request fan is excluded by its real active wire to
the copied lambda principal, not by a supplied fan-avoidance predicate. -/
theorem binder_retained (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (path : BinderReadPath g e (.port owner 1)) (ownerAway : owner ≠ p ∧ owner ≠ n)
    (entry : e.away p n) : BinderReadPath (output g p n) e (.port owner 1) := by
  generalize finish : Endpoint.port owner 1 = source at path
  induction path with
  | direct wire =>
    rw [←finish] at wire ⊢
    exact .direct (wire_kept reg live wire entry ownerAway)
  | @via sink src id slot wire aux fan rest ih =>
    have hp : id ≠ p := by intro eq; subst eq; cases reg.tag_eq fan live.2.1
    have hn : id ≠ n := by
      intro eq
      subst eq
      exact binder_not_principal reg (finish.symm ▸ rest) live.2.2.2.2.2.symm
    exact .via (wire_kept reg live wire entry ⟨hp,hn⟩) aux
      (contract_retains_node fan hp hn) (ih ⟨hp,hn⟩ finish)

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
  · intro eq
    subst v
    cases reg.tag_eq tag live.2.2.1

private theorem tag_away (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (node : (v,tag) ∈ g.nodes) (pos : tag ≠ .lam) (neg : tag ≠ .dupNeg) : v ≠ p ∧ v ≠ n := by
  constructor
  · intro eq; subst v; exact pos (reg.tag_eq node live.2.1)
  · intro eq; subst v; exact neg (reg.tag_eq node live.2.2.1)

private theorem owner_away {env : List Nat} {idx owner : Nat} (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (lookup : env[idx]? = some owner) (tag : (owner,.lam) ∈ g.nodes) (scope : p ∉ env) :
    owner ≠ p ∧ owner ≠ n := by
  constructor
  · intro eq; exact scope (eq ▸ List.mem_of_getElem? lookup)
  · intro eq; subst owner; cases reg.tag_eq tag live.2.2.1

/-- The entire compiler syntax certificate is transported through the
real copy. Only its root survives explicitly; every inner syntax head,
wire and binder fan is proved retained. The copied owner is absent from
the old lexical environment, not assumed globally fresh. -/
theorem syntax_retained (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .dupNeg)
    (tree : SyntaxAt g env e t) (entry : e.away p n) (scope : p ∉ env) :
    SyntaxAt (output g p n) env e t := by
  induction tree with
  | var distinct lookup tag bound =>
    have keep := owner_away reg live lookup tag scope
    exact .var distinct lookup (contract_retains_node tag keep.1 keep.2)
      (binder_retained reg live bound keep entry)
  | lam tag wire body ih =>
    have keep := lam_away reg live tag wire entry
    exact .lam (contract_retains_node tag keep.1 keep.2)
      (wire_kept reg live wire entry keep)
      (ih keep (by simp only [List.mem_cons,not_or]; exact ⟨Ne.symm keep.1,scope⟩))
  | app tag wire fn arg left right =>
    have keep := tag_away reg live tag (by decide) (by decide)
    exact .app (contract_retains_node tag keep.1 keep.2)
      (wire_kept reg live wire entry keep) (left keep scope) (right keep scope)
  | lapp tag wire fn arg left right =>
    have keep := tag_away reg live tag (by decide) (by decide)
    exact .lapp (contract_retains_node tag keep.1 keep.2)
      (wire_kept reg live wire entry keep) (left keep scope) (right keep scope)

/-- Actual history adapter; no post-copy syntax certificate is a premise. -/
theorem fire_syntax (wf : r.net.WellFormed nativeSignature bd)
    (step : RefFire o r f s) (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (old : SyntaxAt r.net env e t) (entry : e.away f.positiveId f.negativeId)
    (scope : f.positiveId ∉ env) : SyntaxAt s.net env e t := by
  cases step with
  | @fire p n a b rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [native_patch] at selected
    cases selected
    exact syntax_retained (.of_wellFormed wf) live old entry scope

/-- Replace the previous class's post-copy SyntaxAt premise by an actual
old certificate and two local scope/entry facts. All body-path producer
separation and stack compatibility are still derived from real history. -/
theorem compiled_body_compatible (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (onlyBeta : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : NativeRetainedFanNames.labelKey r f.negativeId .dupNeg = some name)
    (app : (a,.app) ∈ r.net.nodes)
    (outerBody : r.net.HasWire (.port f.positiveId 2) (.port a 2))
    (use : r.net.HasWire e (.port f.positiveId 1))
    (away : e.away f.positiveId f.negativeId)
    (old : SyntaxAt r.net syntaxEnv body t)
    (bodyEntry : body.away f.positiveId f.negativeId) (scope : f.positiveId ∉ syntaxEnv)
    (hit : NativeBalancedFanRead.rawRead s.net (NativeRetainedFanNames.labelKey s) fuel argEnv ctx e = some argument)
    (path : NativeKeyedBodyHeads.Descends (NativeBalancedFanRead.rawMove s.net (NativeRetainedFanNames.labelKey s))
      env ctx body finalEnv finalCtx target) :
    NativeKeyedBetaBody.Compatible (NativeBalancedFanRead.rawMove s.net (NativeRetainedFanNames.labelKey s))
      fuel ctx finalCtx e :=
  NativeKeyedInputFanHistory.compiled_body_compatible closed pre onlyBeta step rule request app outerBody use away
    (fire_syntax (reference_compiled_wellFormed closed pre.steps) step rule old bodyEntry scope) hit path

/-- For a selected old beta body, the active-pair tags and its lexical
scope derive both retained-entry facts. The caller supplies no post-copy
syntax or node-by-node retention premise. -/
theorem compiled_beta_body_compatible (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (onlyBeta : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : NativeRetainedFanNames.labelKey r f.negativeId .dupNeg = some name)
    (selectedBeta : ActiveAt nativeSignature r.net i j .lam .app)
    (outerBody : r.net.HasWire (.port f.positiveId 2) (.port j 2))
    (use : r.net.HasWire (.port j 1) (.port f.positiveId 1))
    (old : SyntaxAt r.net (i :: syntaxTail) (.port i 2) t)
    (scope : f.positiveId ∉ i :: syntaxTail)
    (hit : NativeBalancedFanRead.rawRead s.net (NativeRetainedFanNames.labelKey s)
      fuel argEnv ctx (.port j 1) = some argument)
    (path : NativeKeyedBodyHeads.Descends (NativeBalancedFanRead.rawMove s.net (NativeRetainedFanNames.labelKey s))
      env ctx (.port i 2) finalEnv finalCtx target) :
    NativeKeyedBetaBody.Compatible (NativeBalancedFanRead.rawMove s.net (NativeRetainedFanNames.labelKey s))
      fuel ctx finalCtx (.port j 1) := by
  have wf := reference_compiled_wellFormed closed pre.steps
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .dupNeg := by
    cases step with
    | @fire p n a b rhs live selected =>
      obtain ⟨rfl,rfl⟩ := rule
      exact live
  have reg := Regular.of_wellFormed wf
  have argumentAway := tag_away reg live selectedBeta.2.2.1 (by decide) (by decide)
  have bodyAway := owner_away reg live (idx := 0) rfl selectedBeta.2.1 scope
  exact compiled_body_compatible closed pre onlyBeta step rule request selectedBeta.2.2.1 outerBody use
    argumentAway old bodyAway scope hit path

end S8S10.PortOrigin.NativeKeyedOldSyntaxCopy
