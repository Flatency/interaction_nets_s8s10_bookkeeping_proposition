import S8S10.NativeKeyedOldSyntaxCopy

namespace S8S10.PortOrigin.NativeNormalSyntaxPrefix
open Compiler (SyntaxAt BinderReadPath)
open FanNativeWires (Regular)
open IdentityBetaContext (after native_patch)

private theorem wire_kept (wire : g.HasWire e d) (left : e.away p n) (right : d.away p n) :
    (after g p n).HasWire e d :=
  wire.elim (fun h => .inl (contract_retains_wire h left right))
    (fun h => .inr (contract_retains_wire h right left))

/-- A non-lambda compiler term cannot enter a lambda principal. This uses
actual unique wiring, including arbitrarily long negative binder fans. -/
theorem nonlambda (reg : Regular g) (tree : SyntaxAt g env e t)
    (shape : t.isLam = false) (node : (v,.lam) ∈ g.nodes)
    (wire : g.HasWire e (.port v 0)) : False := by
  cases tree with
  | var _ _ _ path => exact NativeKeyedOldSyntaxCopy.binder_not_principal reg path wire
  | lam => cases shape
  | app tag link _ _ => cases unique_mate reg.unique wire link
  | lapp tag link _ _ =>
    have eq := unique_mate reg.unique wire link
    cases eq
    cases reg.tag_eq node tag

private theorem binder_retained (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .app)
    (path : BinderReadPath g e (.port owner 1)) (ownerAway : owner ≠ p ∧ owner ≠ n)
    (entry : e.away p n) : BinderReadPath (after g p n) e (.port owner 1) := by
  generalize finish : Endpoint.port owner 1 = source at path
  induction path with
  | direct wire =>
    rw [←finish] at wire ⊢
    exact .direct (wire_kept wire entry ownerAway)
  | @via sink src id slot wire aux fan rest ih =>
    have hp : id ≠ p := by intro eq; subst eq; cases reg.tag_eq fan live.2.1
    have hn : id ≠ n := by intro eq; subst eq; cases reg.tag_eq fan live.2.2.1
    exact .via (wire_kept wire entry ⟨hp,hn⟩) aux
      (contract_retains_node fan hp hn) (ih ⟨hp,hn⟩ finish)

private theorem lam_away (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .app)
    (tag : (v,.lam) ∈ g.nodes) (wire : g.HasWire e (.port v 0)) (entry : e.away p n) :
    v ≠ p ∧ v ≠ n := by
  constructor
  · intro eq; subst v
    have same := unique_mate reg.unique wire.symm live.2.2.2.2.2
    rw [same] at entry
    exact entry.2 rfl
  · intro eq; subst v; cases reg.tag_eq tag live.2.2.1

private theorem owner_away {env : List Nat} {idx owner : Nat} (reg : Regular g)
    (live : ActiveAt nativeSignature g p n .lam .app)
    (lookup : env[idx]? = some owner) (tag : (owner,.lam) ∈ g.nodes) (scope : p ∉ env) :
    owner ≠ p ∧ owner ≠ n := by
  constructor
  · intro eq; exact scope (eq ▸ List.mem_of_getElem? lookup)
  · intro eq; subst owner; cases reg.tag_eq tag live.2.2.1

private theorem app_away (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .app)
    (tag : (v,.app) ∈ g.nodes) (fn : SyntaxAt g env (.port v 0) f)
    (shape : f.isLam = false) : v ≠ p ∧ v ≠ n := by
  constructor
  · intro eq; subst v; cases reg.tag_eq tag live.2.1
  · intro eq; subst v
    exact nonlambda reg fn shape live.2.1 live.2.2.2.2.2.symm

private theorem lapp_away (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .app)
    (tag : (v,.lapp) ∈ g.nodes) : v ≠ p ∧ v ≠ n := by
  constructor
  · intro eq; subst v; cases reg.tag_eq tag live.2.1
  · intro eq; subst v; cases reg.tag_eq tag live.2.2.1

/-- A normal local compiler subtree is insensitive to any actual beta
whose consumed owner is outside its lexical environment and whose two
nodes do not own its incoming socket. No inner-head preservation or
post-step read/syntax certificate is supplied. -/
theorem retained (reg : Regular g) (live : ActiveAt nativeSignature g p n .lam .app)
    (tree : SyntaxAt g env e t) (normal : t.normal = true)
    (entry : e.away p n) (scope : p ∉ env) : SyntaxAt (after g p n) env e t := by
  induction tree with
  | var distinct lookup tag bound =>
    have keep := owner_away reg live lookup tag scope
    exact .var distinct lookup (contract_retains_node tag keep.1 keep.2)
      (binder_retained reg live bound keep entry)
  | lam tag wire body ih =>
    have keep := lam_away reg live tag wire entry
    exact .lam (contract_retains_node tag keep.1 keep.2) (wire_kept wire entry keep)
      (ih normal keep (by simp only [List.mem_cons,not_or]; exact ⟨Ne.symm keep.1,scope⟩))
  | app tag wire fn arg left right =>
    simp only [Term.normal,Bool.and_eq_true,Bool.not_eq_true'] at normal
    obtain ⟨⟨shape,nf⟩,na⟩ := normal
    have keep := app_away reg live tag fn shape
    exact .app (contract_retains_node tag keep.1 keep.2) (wire_kept wire entry keep)
      (left nf keep scope) (right na keep scope)
  | lapp tag wire fn arg left right =>
    simp only [Term.normal,Bool.and_eq_true,Bool.not_eq_true'] at normal
    obtain ⟨⟨_,nf⟩,na⟩ := normal
    have keep := lapp_away reg live tag
    exact .lapp (contract_retains_node tag keep.1 keep.2) (wire_kept wire entry keep)
      (left nf keep scope) (right na keep scope)

theorem fire (wf : r.net.WellFormed nativeSignature bd) (step : RefFire o r f s)
    (rule : f.action = ⟨.lam,.app,none⟩) (old : SyntaxAt r.net env e t)
    (normal : t.normal = true) (entry : e.away f.positiveId f.negativeId)
    (scope : f.positiveId ∉ env) : SyntaxAt s.net env e t := by
  cases step with
  | @fire p n a b rhs live selected =>
    obtain rfl := congrArg Action.positive rule
    obtain rfl := congrArg Action.negative rule
    rw [native_patch] at selected
    cases selected
    exact retained (.of_wellFormed wf) live old normal entry scope

/-- Arbitrarily long actual beta histories, with a source-original normal
region. The per-frame checks inspect only the fixed incoming socket and
lexical owners, not every node or cursor in its body. -/
theorem trace (wf : r.net.WellFormed nativeSignature bd)
    (run : Schedule.Trace (RefFire o) fs r s) (old : SyntaxAt r.net env e t)
    (normal : t.normal = true)
    (external : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩ ∧
      e.away f.positiveId f.negativeId ∧ f.positiveId ∉ env) :
    SyntaxAt s.net env e t := by
  induction run with
  | nil => exact old
  | cons one tail ih =>
    obtain ⟨rule,entry,scope⟩ := external _ (.head _)
    exact ih (one.wellFormed wf) (fire wf one rule old normal entry scope)
      (fun f h => external f (.tail _ h))

/-- The initial certificate is in the actual closed compiler graph. It
may be any original subtree, obtained from compileRoot_syntax/emit_syntax;
no local certificate at the end of the prefix is assumed. -/
theorem compiled (closed : source.Closed)
    (run : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (initial : SyntaxAt (compileRoot A source) env e t) (normal : t.normal = true)
    (external : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩ ∧
      e.away f.positiveId f.negativeId ∧ f.positiveId ∉ env) : SyntaxAt r.net env e t :=
  trace (compileRoot_wellFormed A source closed) run initial normal external

private theorem owner_after (wf : r.net.WellFormed nativeSignature bd)
    (step : RefFire o r f s) (rule : f.action = ⟨.lam,.app,none⟩)
    (owner : (i,.lam) ∈ r.net.nodes) (hp : i ≠ f.positiveId) :
    i ≠ f.negativeId ∧ (i,Tag.lam) ∈ s.net.nodes := by
  cases step with
  | @fire p n a b rhs live selected =>
    obtain rfl := congrArg Action.positive rule
    obtain rfl := congrArg Action.negative rule
    have hn : i ≠ n := by
      intro eq; subst i
      cases (Regular.of_wellFormed wf).tag_eq owner live.2.2.1
    exact ⟨hn,contract_retains_node owner hp hn⟩

/-- For an actual lambda body, no separate incoming-socket preservation
check is needed. Its old lambda owner survives by lexical exclusion;
the negative endpoint is an APP, hence cannot be that owner. -/
theorem body_trace (wf : r.net.WellFormed nativeSignature bd)
    (run : Schedule.Trace (RefFire o) fs r s) (owner : (i,.lam) ∈ r.net.nodes)
    (old : SyntaxAt r.net (i::env) (.port i 2) t) (normal : t.normal = true)
    (external : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩ ∧ f.positiveId ∉ i::env) :
    (i,Tag.lam) ∈ s.net.nodes ∧ SyntaxAt s.net (i::env) (.port i 2) t := by
  induction run with
  | nil => exact ⟨owner,old⟩
  | @cons r f u fs s one tail ih =>
    obtain ⟨rule,scope⟩ := external _ (.head _)
    have hp : i ≠ f.positiveId := by intro eq; exact scope (eq ▸ List.mem_cons_self)
    obtain ⟨hn,kept⟩ := owner_after wf one rule owner hp
    exact ih (one.wellFormed wf) kept (fire wf one rule old normal ⟨hp,hn⟩ scope)
      (fun f h => external f (.tail _ h))

/-- A closed-source, beta-only prefix automatically supplies the pre-copy
local syntax of each original normal body whose enclosing lexical owners
are not substituted. Only positive endpoint membership is checked per
frame; internal heads, binder fans and all used wires are derived. -/
theorem compiled_body (closed : source.Closed)
    (run : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (owner : (i,.lam) ∈ (compileRoot A source).nodes)
    (initial : SyntaxAt (compileRoot A source) (i::env) (.port i 2) t)
    (normal : t.normal = true)
    (external : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩ ∧ f.positiveId ∉ i::env) :
    (i,Tag.lam) ∈ r.net.nodes ∧ SyntaxAt r.net (i::env) (.port i 2) t :=
  body_trace (compileRoot_wellFormed A source closed) run owner initial normal external

/-- Remove unqueried outer frames, preserving both physical owners and
indices. The scoped prefix condition is checked on the original source
subterm; negative fan routes are unchanged. No owner freshness premise. -/
theorem drop_unused (tree : SyntaxAt g (pre ++ extra ++ tail) e t)
    (closedOver : t.Scoped pre.length) : SyntaxAt g (pre ++ tail) e t := by
  induction t generalizing pre e with
  | var idx =>
    cases tree with
    | var nd lookup tag bound =>
      rename_i owner
      have lt : idx < pre.length := closedOver
      have sub : List.Sublist (pre ++ tail) (pre ++ extra ++ tail) := by
        simpa only [List.append_assoc] using (List.sublist_append_right extra tail).append_left pre
      have found : (pre ++ tail)[idx]? = some owner := by
        simpa only [List.append_assoc,List.getElem?_append_left lt] using lookup
      exact .var (List.Nodup.sublist sub nd) found tag bound
  | lam b ih =>
    cases tree with
    | lam tag wire body =>
      rename_i id
      exact .lam tag wire (ih (pre := id :: pre) body (by simpa only [List.length_cons] using closedOver))
  | app fn arg left right =>
    rcases closedOver with ⟨sf,sa⟩
    cases tree with
    | app tag wire f a => exact .app tag wire (left f sf) (right a sa)
    | lapp tag wire f a => exact .lapp tag wire (left f sf) (right a sa)

end S8S10.PortOrigin.NativeNormalSyntaxPrefix
