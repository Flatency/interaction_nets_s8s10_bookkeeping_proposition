import S8S10.NativeNormalSyntaxPrefix
import S8S10.NativeKeyedStackEffects

namespace S8S10.PortOrigin.NativeSemanticLexical
open DemandTransparentRead (view readAt)
open NativeBalancedFanRead (rawMove)
open NativeKeyedBodyHeads (Descends)

/-- A finite ordinary semantic tree with the actual lexical environment.
Unlike SyntaxAt, transparent seams may precede any subtree. Distinctness
is retained at reached variable leaves, not assumed for the whole graph. -/
inductive Tree (g : Net Tag) : List Nat → Endpoint → Term → Prop where
  | var (layer : view g e = .binder owner) (distinct : env.Nodup)
      (lookup : env[idx]? = some owner) : Tree g env e (.var idx)
  | lam (layer : view g e = .abstraction owner)
      (body : Tree g (owner::env) (.port owner 2) t) : Tree g env e (.lam t)
  | app (layer : view g e = .application fn arg)
      (left : Tree g env fn f) (right : Tree g env arg a) : Tree g env e (.app f a)
  | follow (layer : view g e = .follow q) (tail : Tree g env q t) : Tree g env e t

private theorem first_index {owner : Nat} {env : List Nat} (distinct : env.Nodup)
    (found : env[idx]? = some owner) :
    ∃ k : Fin env.length, k.val = idx ∧ env.finIdxOf? owner = some k := by
  obtain ⟨bound,value⟩ := List.getElem?_eq_some_iff.mp found
  refine ⟨⟨idx,bound⟩,rfl,List.finIdxOf?_eq_some_iff.mpr ⟨value,?_⟩⟩
  intro j earlier same
  have eq : j.val = idx := List.getElem?_inj j.isLt distinct (by
    rw [List.getElem?_eq_getElem j.isLt,found]
    exact congrArg some same)
  exact (Nat.ne_of_lt earlier) eq

theorem Tree.read (tree : Tree g env e t) : ∃ fuel, readAt g fuel env e = some t := by
  induction tree with
  | var layer distinct lookup =>
    obtain ⟨k,rfl,found⟩ := first_index distinct lookup
    exact ⟨1,by simp [readAt,layer,found]⟩
  | lam layer _ ih =>
    obtain ⟨k,hit⟩ := ih
    exact ⟨k+1,by simp [readAt,layer,hit]⟩
  | app layer _ _ left right =>
    obtain ⟨k,left⟩ := left
    obtain ⟨l,right⟩ := right
    exact ⟨max k l+1,by simp [readAt,layer,
      DemandTransparentRead.readAt_mono left (Nat.le_max_left k l),
      DemandTransparentRead.readAt_mono right (Nat.le_max_right k l)]⟩
  | follow layer _ ih =>
    obtain ⟨k,hit⟩ := ih
    exact ⟨k+1,by simp [readAt,layer,hit]⟩

theorem Tree.visible (tree : Tree g env e t) : view g e ≠ .stuck := by
  cases tree <;> simp_all

private def Next (g : Net Tag) (env : List Nat) : Readback.View → Prop
  | .binder _ => env.Nodup
  | .abstraction n => ∃ t, Tree g (n::env) (.port n 2) t
  | .application f a => (∃ t, Tree g env f t) ∧ (∃ t, Tree g env a t)
  | .follow q => ∃ t, Tree g env q t
  | .stuck => False

private theorem next (tree : Tree g env e t) : Next g env (view g e) := by
  cases tree with
  | var layer nd _ => simpa only [layer,Next] using nd
  | lam layer body => simp only [layer,Next]; exact ⟨_,body⟩
  | app layer left right => simp only [layer,Next]; exact ⟨⟨_,left⟩,⟨_,right⟩⟩
  | follow layer tail => simp only [layer,Next]; exact ⟨_,tail⟩

private theorem move_next [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g env e t) (step : rawMove g key e ctx = (v,nxt)) : Next g env v := by
  have eq := (NativeKeyedObservedKeys.ordinary_layer (key := key) (ctx := ctx) tree.visible).2
  rw [step] at eq
  simpa only [←eq] using next tree

/-- Semantic descent retains the actual environment, including through
transparent fan/demand seams before non-variable syntax. -/
theorem descendant [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g env e t)
    (path : Descends (rawMove g key) env ctx e targetEnv targetCtx q) :
    ∃ u, Tree g targetEnv q u := by
  induction path generalizing t with
  | here => exact ⟨_,tree⟩
  | lam step _ ih | follow step _ ih =>
    obtain ⟨u,child⟩ := move_next tree step
    exact ih child
  | fn step _ ih =>
    obtain ⟨⟨u,child⟩,_⟩ := move_next tree step
    exact ih child
  | arg step _ ih =>
    obtain ⟨_,⟨u,child⟩⟩ := move_next tree step
    exact ih child

theorem binder_nodup [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g env e t)
    (path : Descends (rawMove g key) env ctx e targetEnv targetCtx q)
    (binder : (rawMove g key q targetCtx).1 = .binder owner) : targetEnv.Nodup := by
  obtain ⟨u,child⟩ := descendant tree path
  have fact := next child
  have eq := (NativeKeyedObservedKeys.ordinary_layer (key := key) (ctx := targetCtx) child.visible).2
  rw [binder] at eq
  simpa only [←eq,Next] using fact

/-- Exact lexical exclusion required for insertion of the copied operand:
any outer owner (hence every queried operand owner) is absent from locals. -/
theorem cut_outer_absent [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g (i::Γ) e t)
    (path : Descends (rawMove g key) (i::Γ) ctx e (locals ++ i::Γ) other q)
    (binder : (rawMove g key q other).1 = .binder i) (outer : owner ∈ Γ) :
    i ∉ Γ ∧ owner ∉ locals := by
  have nd := binder_nodup tree path binder
  have split := List.nodup_append.mp nd
  exact ⟨(List.nodup_cons.mp split.2.1).1,
    fun hit => split.2.2 _ hit _ (.tail _ outer) rfl⟩

private theorem compatible_mono (hit : NativeKeyedBetaBody.Compatible m n x y e) (le : k ≤ n) :
    NativeKeyedBetaBody.Compatible m k x y e := by
  induction k generalizing n e x y with
  | zero => trivial
  | succ l ih =>
    cases n with
    | zero => omega
    | succ n =>
      have smaller : l ≤ n := Nat.le_of_succ_le_succ le
      refine ⟨hit.1,?_⟩
      have children := hit.2
      cases v : (m e x).1 <;> simp only [v] at children ⊢
      case abstraction z => exact ih children smaller
      case application f a => exact ⟨ih children.1 smaller,ih children.2 smaller⟩
      case follow q => exact ih children smaller

theorem compatible_all [DecidableEq K] {key : Nat → Tag → K} (tree : Tree g env e t) :
    NativeKeyedBetaBody.Compatible (rawMove g key) fuel left right e := by
  obtain ⟨n,read⟩ := tree.read
  have long := DemandTransparentRead.readAt_mono read (Nat.le_max_left n fuel)
  exact compatible_mono (NativeKeyedObservedKeys.compatible_of_ordinary long) (Nat.le_max_right n fuel)

private theorem positions_single (nd : env.Nodup) (hit : env[idx]? = some owner) :
    NativeBalancedFanRead.positions env owner = [idx] := by
  have sub : (NativeBalancedFanRead.positions env owner).Sublist (env.zipIdx.map Prod.snd) := by
    unfold NativeBalancedFanRead.positions
    generalize env.zipIdx = pairs
    induction pairs with
    | nil => exact .slnil
    | cons p ps ih =>
      obtain ⟨x,j⟩ := p
      by_cases eq : x = owner
      · simpa only [List.filterMap_cons,eq,if_pos rfl,List.map_cons] using List.Sublist.cons₂ j ih
      · simpa only [List.filterMap_cons,if_neg eq,List.map_cons] using List.Sublist.cons j ih
  have unique : (NativeBalancedFanRead.positions env owner).Nodup :=
    List.Nodup.sublist sub (by simp [List.zipIdx_map_snd,List.nodup_range'])
  have mem : idx ∈ NativeBalancedFanRead.positions env owner :=
    List.mem_filterMap.mpr ⟨(owner,idx),List.mk_mem_zipIdx_iff_getElem?.mpr hit,by simp⟩
  cases h : NativeBalancedFanRead.positions env owner with
  | nil => simp [h] at mem
  | cons j js =>
    have atJ := NativeKeyedBetaBody.positions_at (show j ∈ NativeBalancedFanRead.positions env owner by simp [h])
    have eq := List.getElem?_inj (List.getElem?_eq_some_iff.mp hit).1 nd (hit.trans atJ.symm)
    subst j
    cases js with
    | nil => rfl
    | cons k ks =>
      have atK := NativeKeyedBetaBody.positions_at (show k ∈ NativeBalancedFanRead.positions env owner by simp [h])
      have eq := List.getElem?_inj (List.getElem?_eq_some_iff.mp hit).1 nd (hit.trans atK.symm)
      subst k
      simp [h] at unique

private theorem combine {x y : Option Term} {f a : Term} (left : x = some f) (right : y = some a) :
    (x.bind fun u => y.map (Term.app u)) = some (Term.app f a) := by
  rw [left,right]; rfl

/-- The certificate also constructs the strict indexed keyed read at
one uniform fuel for every arriving stack. It does not merely certify
an ordinary first-index read while ignoring duplicate owners. -/
theorem Tree.keyed [DecidableEq K] (key : Nat → Tag → K) (tree : Tree g env e t) :
    ∃ fuel, ∀ ctx, NativeBalancedFanRead.rawRead g key fuel env ctx e = some t := by
  have layer {E T P} (tr : Tree g E P T) (ctx : FanContext.Context K) :
      rawMove g key P ctx = (view g P,(rawMove g key P ctx).2) :=
    Prod.ext (NativeKeyedObservedKeys.ordinary_layer (key := key) (ctx := ctx) tr.visible).2 rfl
  induction tree with
  | var seen nd lookup =>
    refine ⟨1,fun ctx => ?_⟩
    have step := layer (.var seen nd lookup) ctx
    rw [NativeBalancedFanRead.rawRead,NativeBalancedFanRead.decode.eq_2,step,seen]
    dsimp only
    simp only [positions_single nd lookup]
  | lam seen child ih =>
    obtain ⟨k,hit⟩ := ih
    refine ⟨k+1,fun ctx => ?_⟩
    have step := layer (.lam seen child) ctx
    rw [NativeBalancedFanRead.rawRead,NativeBalancedFanRead.decode.eq_2,step,seen]
    dsimp only
    exact congrArg (Option.map Term.lam) (hit _)
  | app seen left right ihf iha =>
    obtain ⟨k,lh⟩ := ihf
    obtain ⟨l,rh⟩ := iha
    refine ⟨max k l+1,fun ctx => ?_⟩
    have step := layer (.app seen left right) ctx
    rw [NativeBalancedFanRead.rawRead,NativeBalancedFanRead.decode.eq_2,step,seen]
    dsimp only
    exact combine
      (NativeReadCorridorTransfer.mono (lh _) (Nat.le_max_left k l))
      (NativeReadCorridorTransfer.mono (rh _) (Nat.le_max_right k l))
  | follow seen child ih =>
    obtain ⟨k,hit⟩ := ih
    refine ⟨k+1,fun ctx => ?_⟩
    have step := layer (.follow seen child) ctx
    rw [NativeBalancedFanRead.rawRead,NativeBalancedFanRead.decode.eq_2,step,seen]
    dsimp only
    exact hit _

/-- A lexical-list obstruction only, not a claimed reachable graph:
uniqueness of the selected cut owner alone does not protect the operand's
other outer owners from insertion beneath duplicated local frames. -/
theorem singleton_cut_not_outer_safe :
    ¬ (∀ (locals Γ : List Nat) (i : Nat),
      NativeBalancedFanRead.positions (locals ++ i::Γ) i = [locals.length] →
      ∀ owner ∈ Γ, owner ∉ locals) := by
  intro all
  exact all [2] [2] 1 rfl 2 (by simp) (by simp)

/-- A physical local layer correspondence. It supplies no target read and
must account for every actual child, including transparent seams. -/
inductive Layer (R : Endpoint → Endpoint → Prop) : Readback.View → Readback.View → Prop where
  | binder : Layer R (.binder owner) (.binder owner)
  | lam (body : R (.port owner 2) (.port owner 2)) : Layer R (.abstraction owner) (.abstraction owner)
  | app (fn : R f f') (arg : R a a') : Layer R (.application f a) (.application f' a')
  | follow (tail : R q q') : Layer R (.follow q) (.follow q')

theorem transport (tree : Tree g env e t)
    (layers : ∀ a b, R a b → Layer R (view g a) (view h b)) (related : R e e') :
    Tree h env e' t := by
  induction tree generalizing e' with
  | var layer distinct lookup =>
    have same := layers _ _ related
    rw [layer] at same
    generalize eq : view h e' = v at same
    cases same with | binder => exact .var eq distinct lookup
  | lam layer body ih =>
    have same := layers _ _ related
    rw [layer] at same
    generalize eq : view h e' = v at same
    cases same with | lam next => exact .lam eq (ih next)
  | app layer left right ihf iha =>
    have same := layers _ _ related
    rw [layer] at same
    generalize eq : view h e' = v at same
    cases same with | app fn arg => exact .app eq (ihf fn) (iha arg)
  | follow layer tail ih =>
    have same := layers _ _ related
    rw [layer] at same
    generalize eq : view h e' = v at same
    cases same with | follow next => exact .follow eq (ih next)

private theorem binder_tree (reg : FanNativeWires.Regular g)
    (path : Compiler.BinderReadPath g e (.port owner 1)) (node : (owner,.lam) ∈ g.nodes)
    (distinct : env.Nodup) (lookup : env[idx]? = some owner) : Tree g env e (.var idx) := by
  generalize finish : Endpoint.port owner 1 = source at path
  induction path with
  | direct wire =>
    rw [←finish] at wire
    exact .var (by simp [view,Readback.view,ReadbackSockets.mate_of_wire reg wire,
      ReadbackSockets.label_of_mem reg node] <;> rfl) distinct lookup
  | via wire aux fan rest ih =>
    apply Tree.follow (q := _)
    · rcases aux with rfl|rfl <;> simp [view,Readback.view,
        ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg fan] <;> rfl
    · exact ih finish

/-- Reuse actual compiler syntax, rather than reconstructing a semantic
read tree at the target. The extra follow constructor is the only new
shape needed for negative-fan-to-nonvariable beta seams. -/
theorem of_syntax (reg : FanNativeWires.Regular g) (tree : Compiler.SyntaxAt g env e t) :
    Tree g env e t := by
  induction tree with
  | var nd lookup tag path => exact binder_tree reg path tag nd lookup
  | lam tag wire body ih =>
    exact .lam (by simp [view,Readback.view,ReadbackSockets.mate_of_wire reg wire,
      ReadbackSockets.label_of_mem reg tag] <;> rfl) ih
  | app tag wire fn arg ihf iha =>
    exact .app (by simp [view,Readback.view,ReadbackSockets.mate_of_wire reg wire,
      ReadbackSockets.label_of_mem reg tag] <;> rfl) ihf iha
  | lapp tag wire fn arg ihf iha =>
    exact .app (by simp [view,Readback.view,ReadbackSockets.mate_of_wire reg wire,
      ReadbackSockets.label_of_mem reg tag] <;> rfl) ihf iha

end S8S10.PortOrigin.NativeSemanticLexical
