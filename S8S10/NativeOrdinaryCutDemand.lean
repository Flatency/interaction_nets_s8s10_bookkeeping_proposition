import S8S10.NativeOrdinaryOpenArgument

namespace S8S10.PortOrigin.NativeOrdinaryCutDemand
open DemandTransparentRead (view)
open NativeSemanticLexical (Tree)
open NativeBalancedFanRead (rawMove rawRead positions)
open NativeKeyedBodyHeads (Descends)

/-- A concrete old ordinary path to owner i, without rebinding i.
This records a dependency of a physical body, not a target read or checker. -/
inductive Needs (g : Net Tag) (i : Nat) : Endpoint → Prop where
  | binder (seen : view g e = .binder i) : Needs g i e
  | lam (seen : view g e = .abstraction n) (different : n ≠ i)
      (tail : Needs g i (.port n 2)) : Needs g i e
  | fn (seen : view g e = .application f a) (tail : Needs g i f) : Needs g i e
  | arg (seen : view g e = .application f a) (tail : Needs g i a) : Needs g i e
  | follow (seen : view g e = .follow q) (tail : Needs g i q) : Needs g i e

private theorem move_layer [DecidableEq K] {key : Nat → Tag → K}
    (seen : view g e = v) (visible : v ≠ .stuck) :
    rawMove g key e ctx = (v,(rawMove g key e ctx).2) := by
  exact Prod.ext ((NativeKeyedObservedKeys.ordinary_layer (key := key) (ctx := ctx)
    (by simpa only [seen] using visible)).2.trans seen) rfl

/-- The old dependency forces the owner into every successful keyed
read's lexical scope, at any actual stack and any sufficient fuel. -/
theorem Needs.mem [DecidableEq K] {key : Nat → Tag → K}
    (need : Needs g i e) (hit : rawRead g key fuel Γ ctx e = some t) : i ∈ Γ := by
  induction need generalizing fuel Γ ctx t with
  | binder seen =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      have step := move_layer (key := key) (ctx := ctx) seen (by intro h; cases h)
      rw [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
      dsimp only at hit
      split at hit <;> try contradiction
      rename_i idx found
      exact List.mem_of_getElem? (NativeKeyedBetaBody.positions_at (by rw [found]; exact .head _))
  | lam seen different tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      have step := move_layer (key := key) (ctx := ctx) seen (by intro h; cases h)
      rw [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
      dsimp only at hit
      obtain ⟨b,read,_⟩ := Option.map_eq_some_iff.mp hit
      exact (List.mem_cons.mp (ih read)).resolve_left (Ne.symm different)
  | fn seen tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      have step := move_layer (key := key) (ctx := ctx) seen (by intro h; cases h)
      rw [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
      dsimp only at hit
      obtain ⟨f,read,_⟩ := Option.bind_eq_some_iff.mp hit
      exact ih read
  | arg seen tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      have step := move_layer (key := key) (ctx := ctx) seen (by intro h; cases h)
      rw [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
      dsimp only at hit
      obtain ⟨f,_,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨a,read,_⟩ := Option.map_eq_some_iff.mp rest
      exact ih read
  | follow seen tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      have step := move_layer (key := key) (ctx := ctx) seen (by intro h; cases h)
      rw [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
      dsimp only at hit
      exact ih hit

private theorem env_sublist (path : Descends m env ctx e targetEnv targetCtx q) :
    env.Sublist targetEnv := by
  induction path with
  | here => exact .refl _
  | lam step tail ih => exact (List.Sublist.cons _ (.refl _)).trans ih
  | fn step tail ih | arg step tail ih | follow step tail ih => exact ih

private theorem ordinary_step [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g env e t) (step : rawMove g key e ctx = (v,next)) : view g e = v := by
  have eq := (NativeKeyedObservedKeys.ordinary_layer (key := key) (ctx := ctx) tree.visible).2
  simpa only [step] using eq.symm

/-- All genuinely added ancestor frames on a selected cut path have bodies
that demand the selected owner. No global owner freshness is assumed. -/
theorem path_demands [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g env e t)
    (path : Descends (rawMove g key) env ctx e targetEnv targetCtx q)
    (binder : (rawMove g key q targetCtx).1 = .binder i) (outer : i ∈ env) :
    Needs g i e ∧ ∀ n ∈ targetEnv, n ∉ env → Needs g i (.port n 2) := by
  induction path generalizing t with
  | @here env0 ctx0 e0 =>
    have seen : (rawMove g key e0 ctx0).1 = view g e0 := (NativeKeyedObservedKeys.ordinary_layer (key := key) (ctx := ctx0) tree.visible).2
    refine ⟨.binder (seen.symm.trans binder),?_⟩
    intro n mem absent
    exact (absent mem).elim
  | @lam env ctx e n next targetEnv targetCtx q step tail ih =>
    obtain ⟨b,child⟩ := NativeSemanticLexical.descendant tree (.lam step .here)
    have nd := NativeSemanticLexical.binder_nodup child tail binder
    have fresh := (List.nodup_cons.mp (nd.sublist (env_sublist tail))).1
    have different : n ≠ i := fun eq => fresh (eq ▸ outer)
    obtain ⟨need,added⟩ := ih child binder (.tail _ outer)
    refine ⟨.lam (ordinary_step tree step) different need,?_⟩
    intro owner mem absent
    by_cases same : owner = n
    · simpa only [same] using need
    · exact added owner mem (by simpa only [List.mem_cons,not_or] using And.intro same absent)
  | fn step tail ih =>
    obtain ⟨b,child⟩ := NativeSemanticLexical.descendant tree (.fn step .here)
    obtain ⟨need,added⟩ := ih child binder outer
    exact ⟨.fn (ordinary_step tree step) need,added⟩
  | arg step tail ih =>
    obtain ⟨b,child⟩ := NativeSemanticLexical.descendant tree (.arg step .here)
    obtain ⟨need,added⟩ := ih child binder outer
    exact ⟨.arg (ordinary_step tree step) need,added⟩
  | follow step tail ih =>
    obtain ⟨b,child⟩ := NativeSemanticLexical.descendant tree (.follow step .here)
    obtain ⟨need,added⟩ := ih child binder outer
    exact ⟨.follow (ordinary_step tree step) need,added⟩

/-- Each inserted body frame depends on the selected cut owner along its
actual old lexical route. Distinctness is obtained at the visited cut. -/
theorem cut_demands [DecidableEq K] {key : Nat → Tag → K}
    (tree : Tree g (i::Γ) e t)
    (path : Descends (rawMove g key) (i::Γ) ctx e (locals ++ i::Γ) other q)
    (binder : (rawMove g key q other).1 = .binder i) :
    ∀ n ∈ locals, Needs g i (.port n 2) := by
  have nd := List.nodup_append.mp (NativeSemanticLexical.binder_nodup tree path binder)
  have demands := (path_demands tree path binder (.head _)).2
  intro n member
  exact demands n (List.mem_append_left _ member)
    (fun outer => nd.2.2 n member n outer rfl)

/-- Separate internal and free queries. Free owners are excluded by the
actual outer scope; an internal lambda colliding with an inserted frame
would read a body that demands absent i. ReadSafe derives absence of i
under every internal lambda from actual consumed-head geometry. -/
theorem queries_avoid [DecidableEq K] {key : Nat → Tag → K} {locals : List Nat}
    (safe : NativeKeyedBetaLeaf.ReadSafe g key i j fuel ctx e)
    (hit : rawRead g key fuel Γ ctx e = some t) (fresh : i ∉ Γ)
    (outer : ∀ n ∈ Γ, n ∉ locals)
    (demands : ∀ n ∈ locals, Needs g i (.port n 2)) :
    ∀ n ∈ NativeKeyedBetaScopeDemand.queried (rawMove g key) fuel ctx e, n ∉ locals := by
  induction fuel generalizing Γ ctx e t with
  | zero => intro n asked; cases asked
  | succ k ih =>
    obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    have child := safe.2
    cases v <;> simp only [step] at child <;>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit <;>
      simp only [NativeKeyedBetaScopeDemand.queried,step]
    case stuck => contradiction
    case binder owner =>
      split at hit <;> try contradiction
      rename_i idx found
      have member := List.mem_of_getElem? (NativeKeyedBetaBody.positions_at
        (show idx ∈ positions Γ owner by rw [found]; exact .head _))
      intro n asked
      have eq : n = owner := List.mem_singleton.mp asked
      exact eq ▸ outer owner member
    case abstraction owner =>
      obtain ⟨b,read,_⟩ := Option.map_eq_some_iff.mp hit
      have fresh' : i ∉ owner::Γ := by
        intro mem
        rcases List.mem_cons.mp mem with eq|mem
        · exact child.1.1 eq.symm
        · exact fresh mem
      have absent : owner ∉ locals := fun mem => fresh' ((demands owner mem).mem read)
      exact ih child.2 read fresh' (fun n mem => (List.mem_cons.mp mem).elim
        (fun eq => eq ▸ absent) (outer n))
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,_⟩ := Option.map_eq_some_iff.mp rest
      intro n asked
      rcases List.mem_append.mp asked with leftAsk|rightAsk
      · exact ih child.1.2 left fresh outer n leftAsk
      · exact ih child.2.2 right fresh outer n rightAsk
    case follow q => exact ih child.2 hit fresh outer

end S8S10.PortOrigin.NativeOrdinaryCutDemand
