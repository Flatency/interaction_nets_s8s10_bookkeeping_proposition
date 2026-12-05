import S8S10.NativeKeyedBetaEmptySupport

namespace S8S10.PortOrigin.NativeKeyedBetaScopeDemand

open NativeReadCorridorTransfer (Move)
open NativeBalancedFanRead (rawMove rawRead positions)
open NativeKeyedBetaLeaf (RenameSafe)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedBetaBody (isCut)

/-- Binding-owner queries of the actual old finite view tree, followed with
its real keyed successor contexts. No graph-wide freshness is demanded. -/
def queried (m : Move K) : Nat → FanContext.Context K → Endpoint → List Nat
  | 0,_,_ => []
  | k+1,ctx,e =>
    let (view,next) := m e ctx
    match view with
    | .binder n => [n]
    | .abstraction n => queried m k next (.port n 2)
    | .application f a => queried m k next f ++ queried m k next a
    | .follow p => queried m k next p
    | .stuck => []

private def shift (depth extra : Nat) (idx : Nat) : Nat :=
  if idx < depth then idx else extra + idx

private theorem lift_shift (depth extra : Nat) :
    Term.liftRename (shift depth extra) = shift (depth+1) extra := by
  funext i
  cases i with
  | zero => simp [Term.liftRename,shift]
  | succ i =>
    by_cases h : i < depth
    · simp [Term.liftRename,shift,h,show i+1<depth+1 by omega]
    · simp [Term.liftRename,shift,h,show ¬ i+1<depth+1 by omega] <;> omega

private theorem positions_cons (n x : Nat) (env : List Nat) :
    positions (x :: env) n = (if x = n then [0] else []) ++ (positions env n).map Nat.succ := by
  unfold positions
  rw [List.zipIdx_cons,List.zipIdx_succ,List.filterMap_cons,List.filterMap_map,List.map_filterMap]
  by_cases eq : x = n <;> simp [eq,Function.comp_def]

private theorem after_prefix (absent : n ∉ add) :
    positions (add ++ env) n = (positions env n).map (add.length + ·) := by
  induction add with
  | nil => simp
  | cons x xs ih =>
    have ne : x ≠ n := fun eq => absent (List.mem_cons.mpr (.inl eq.symm))
    have rest : n ∉ xs := fun h => absent (.tail _ h)
    simp only [List.cons_append,positions_cons,if_neg ne,List.nil_append,ih rest,
      List.length_cons,List.map_map]
    apply congrArg (fun f => (positions env n).map f)
    funext i
    change (xs.length + i).succ = xs.length + 1 + i
    omega

private theorem positions_insert (pre add env : List Nat) (absent : n ∉ add) :
    positions (pre ++ add ++ env) n =
      (positions (pre ++ env) n).map (shift pre.length add.length) := by
  induction pre with
  | nil => simpa [shift] using after_prefix (env := env) absent
  | cons x xs ih =>
    simp only [List.cons_append,positions_cons,ih,List.length_cons,List.map_append,List.map_map]
    have composed : Nat.succ ∘ shift xs.length add.length =
        shift (xs.length+1) add.length ∘ Nat.succ := by
      funext idx
      have f := congrFun (lift_shift xs.length add.length).symm (idx+1)
      exact f.symm
    rw [composed]
    by_cases eq : x = n <;> simp [eq,shift]

/-- Preserving lexical indices requires that the inserted frames do not
add an occurrence of any owner actually queried by this operand. Other
old owners and unused added frames need not be unique. -/
theorem safe_insert (unused : ∀ n ∈ queried m fuel ctx e, n ∉ add) :
    RenameSafe m fuel (shift pre.length add.length) (pre ++ env) (pre ++ add ++ env) ctx e := by
  induction fuel generalizing pre env ctx e with
  | zero => trivial
  | succ k ih =>
    obtain ⟨view,next,step⟩ : ∃ view next, m e ctx = (view,next) := ⟨_,_,rfl⟩
    cases view <;> simp only [queried,RenameSafe,step] at unused ⊢
    case binder n =>
      intro idx found
      rw [positions_insert _ _ _ (unused n (.head _)),found]
      rfl
    case abstraction n =>
      rw [lift_shift]
      exact ih (pre := n :: pre) unused
    case application f a =>
      exact ⟨ih (fun n h => unused n (List.mem_append_left _ h)),
        ih (fun n h => unused n (List.mem_append_right _ h))⟩
    case follow q => exact ih unused

/-- Only the binding owners actually queried by the operand are protected
against newly inserted body frames at a substitution site. -/
theorem rename_safe (unused : ∀ n ∈ queried m fuel ctx e, n ∉ add) :
    RenameSafe m fuel (fun n => add.length + n) env (add ++ env) ctx e := by
  simpa [shift] using safe_insert (env := env) (pre := []) unused

/-- On the old physical beta graph, empty-stack readability of body and
argument handles context and head support. The remaining condition is
explicit absence of inserted-frame owners among actual operand queries
at each cut along the old body tree. -/
theorem body_core [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (bodyEmpty : rawRead g key rootFuel bodyEnv (fun _ => []) (.port i 2) = some bodyTerm)
    (oldBody : rawRead g key rootFuel (i::Γ) bodyCtx (.port i 2) = some root)
    (argEmpty : rawRead g key argFuel argEnv (fun _ => []) (.port j 1) = some argTerm)
    (oldArg : rawRead g key argFuel Γ argCtx (.port j 1) = some arg) (fresh : i ∉ Γ)
    (noCollision : ∀ {locals ctx e},
      Descends (rawMove g key) (i::Γ) bodyCtx (.port i 2) (locals ++ i::Γ) ctx e →
      isCut g key i Γ locals ctx e = true →
      ∀ n ∈ queried (rawMove g key) argFuel ctx (.port j 1), n ∉ locals) :
    NativeKeyedUseSurvival.Core g key i j Γ argFuel argCtx rootFuel [] bodyCtx (.port i 2) :=
  NativeKeyedBetaEmptySupport.core_of_empty wf live bodyEmpty oldBody argEmpty oldArg fresh
    (fun path cut => rename_safe (noCollision path cut))


/-- The scope/zero-context conditions construct the read at the actual
installed β seam. No putative new read or expected post state is supplied. -/
theorem firing_body (wf : r.net.WellFormed nativeSignature bd) (edge : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (oldBody : rawRead r.net (NativeRetainedFanNames.labelKey r) rootFuel (f.positiveId::Γ)
        bodyCtx (.port f.positiveId 2) = some root)
    (bodyEmpty : rawRead r.net (NativeRetainedFanNames.labelKey r) rootFuel bodyEnv
        (fun _ => []) (.port f.positiveId 2) = some bodyTerm)
    (oldArg : rawRead r.net (NativeRetainedFanNames.labelKey r) argFuel Γ argCtx
        (.port f.negativeId 1) = some arg)
    (argEmpty : rawRead r.net (NativeRetainedFanNames.labelKey r) argFuel argEnv
        (fun _ => []) (.port f.negativeId 1) = some argTerm)
    (fresh : f.positiveId ∉ Γ)
    (avoid : ∀ {locals ctx e},
      Descends (rawMove r.net (NativeRetainedFanNames.labelKey r))
        (f.positiveId::Γ) bodyCtx (.port f.positiveId 2) (locals ++ f.positiveId::Γ) ctx e →
      isCut r.net (NativeRetainedFanNames.labelKey r) f.positiveId Γ locals ctx e = true →
      ∀ n ∈ queried (rawMove r.net (NativeRetainedFanNames.labelKey r)) argFuel ctx (.port f.negativeId 1), n ∉ locals)
    (result : r.net.HasWire (.port f.negativeId 2) out) (away : out.away f.positiveId f.negativeId) :
    ∃ outFuel, rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel Γ bodyCtx out =
      some (root.instantiate arg) := by
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app := by
    cases edge with
    | @fire i j p n rhs h rule =>
      obtain rfl := congrArg Action.positive beta
      obtain rfl := congrArg Action.negative beta
      exact h
  exact NativeKeyedUseSurvival.firing_body wf edge beta nonidentity oldArg fresh
    (body_core wf live bodyEmpty oldBody argEmpty oldArg fresh avoid) oldBody result away


private theorem positions_length_append (a b : List Nat) (n : Nat) :
    (positions (a ++ b) n).length = (positions a n).length + (positions b n).length := by
  induction a with
  | nil => simp [positions]
  | cons x xs ih =>
    simp only [List.cons_append,positions_cons,List.length_append,List.length_map,ih]
    omega

private theorem positions_nonempty (member : n ∈ env) : 0 < (positions env n).length := by
  induction env with
  | nil => contradiction
  | cons x xs ih =>
    rw [positions_cons,List.length_append,List.length_map]
    rcases List.mem_cons.mp member with same|tail
    · simp [same] <;> omega
    · have h := ih tail
      omega

private theorem no_inserted_occurrence
    (old : positions (pre ++ env) n = [idx])
    (new : positions (pre ++ add ++ env) n = [j]) : n ∉ add := by
  intro hit
  have positive := positions_nonempty hit
  have lenOld := congrArg List.length old
  have lenNew := congrArg List.length new
  simp only [positions_length_append,List.length_cons,List.length_nil] at lenOld lenNew
  omega

/-- For a successful old operand, the existing lexical support is exactly
avoidance of its actual binder queries by inserted frames. A collision
would give a second physical occurrence of the same queried owner and
destroy singleton decoding. -/
theorem safe_insert_iff (old : NativeBalancedFanRead.decode m fuel (pre ++ env) ctx e = some t) :
    RenameSafe m fuel (shift pre.length add.length) (pre ++ env) (pre ++ add ++ env) ctx e ↔
      ∀ n ∈ queried m fuel ctx e, n ∉ add := by
  refine ⟨?_,safe_insert⟩
  induction fuel generalizing pre env ctx e t with
  | zero => contradiction
  | succ k ih =>
    intro safe n member
    obtain ⟨view,next,step⟩ : ∃ view next, m e ctx = (view,next) := ⟨_,_,rfl⟩
    cases view <;> simp only [queried,RenameSafe,step] at member safe <;>
      simp only [NativeBalancedFanRead.decode.eq_2,step] at old
    case stuck => contradiction
    case binder owner =>
      obtain rfl := List.mem_singleton.mp member
      split at old <;> try contradiction
      rename_i idx found
      exact no_inserted_occurrence found (safe idx found)
    case abstraction owner =>
      obtain ⟨b,yes,_⟩ := Option.map_eq_some_iff.mp old
      rw [lift_shift] at safe
      exact ih (pre := owner::pre) yes safe n member
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp old
      obtain ⟨arg,right,_⟩ := Option.map_eq_some_iff.mp rest
      rcases List.mem_append.mp member with l|r
      · exact ih left safe.1 n l
      · exact ih right safe.2 n r
    case follow q =>
      exact ih old safe n member

theorem rename_safe_iff (old : NativeBalancedFanRead.decode m fuel env ctx e = some t) :
    RenameSafe m fuel (fun n => add.length+n) env (add ++ env) ctx e ↔
      ∀ n ∈ queried m fuel ctx e, n ∉ add := by
  simpa [shift] using safe_insert_iff (pre := []) (add := add) old


private theorem avoid_of_both_reads
    (old : NativeBalancedFanRead.decode m fuel (pre ++ env) ctx e = some t)
    (new : NativeBalancedFanRead.decode m fuel (pre ++ add ++ env) ctx e = some u) :
    ∀ n ∈ queried m fuel ctx e, n ∉ add := by
  induction fuel generalizing pre env ctx e t u with
  | zero => contradiction
  | succ k ih =>
    intro n member
    obtain ⟨view,next,step⟩ : ∃ view next, m e ctx = (view,next) := ⟨_,_,rfl⟩
    cases view <;> simp only [queried,step] at member <;>
      simp only [NativeBalancedFanRead.decode.eq_2,step] at old new
    case stuck => contradiction
    case binder owner =>
      obtain rfl := List.mem_singleton.mp member
      split at old <;> try contradiction
      rename_i idx found
      split at new <;> try contradiction
      rename_i j other
      exact no_inserted_occurrence found other
    case abstraction owner =>
      obtain ⟨a,left,_⟩ := Option.map_eq_some_iff.mp old
      obtain ⟨b,right,_⟩ := Option.map_eq_some_iff.mp new
      exact ih (pre := owner::pre) left right n member
    case application f a =>
      obtain ⟨lf,leftFn,rest⟩ := Option.bind_eq_some_iff.mp old
      obtain ⟨la,leftArg,_⟩ := Option.map_eq_some_iff.mp rest
      obtain ⟨rf,rightFn,rest⟩ := Option.bind_eq_some_iff.mp new
      obtain ⟨ra,rightArg,_⟩ := Option.map_eq_some_iff.mp rest
      rcases List.mem_append.mp member with l|r
      · exact ih leftFn rightFn n l
      · exact ih leftArg rightArg n r
    case follow q => exact ih old new n member

/-- Exact lexical failure boundary for the old finite view tree. After
adding frames, the read succeeds at the same fuel iff no queried owner
is added. In the successful case the result is precisely the usual lift.
This concerns a fixed graph and context, not a guarantee about actual
cross-rewrite equality of contexts or ownership. -/
theorem rename_read_iff (old : NativeBalancedFanRead.decode m fuel env ctx e = some t) :
    NativeBalancedFanRead.decode m fuel (add ++ env) ctx e =
      some (t.rename (fun k => add.length+k)) ↔
      ∀ n ∈ queried m fuel ctx e, n ∉ add := by
  constructor
  · intro hit
    exact avoid_of_both_reads (pre := []) old hit
  · intro avoid
    exact NativeKeyedBetaLeaf.rename_read (rename_safe avoid) old

theorem rename_read_blocked (old : NativeBalancedFanRead.decode m fuel env ctx e = some t)
    (collision : ∃ n ∈ queried m fuel ctx e, n ∈ add) :
    NativeBalancedFanRead.decode m fuel (add ++ env) ctx e = none := by
  cases hit : NativeBalancedFanRead.decode m fuel (add ++ env) ctx e with
  | none => rfl
  | some u =>
    obtain ⟨n,query,mem⟩ := collision
    have avoid := avoid_of_both_reads (pre := []) old hit
    exact (avoid n query mem).elim


theorem queried_mono (le : fuel ≤ more) :
    queried m fuel ctx e ⊆ queried m more ctx e := by
  induction fuel generalizing more ctx e with
  | zero => exact List.nil_subset _
  | succ k ih =>
    cases more with
    | zero => omega
    | succ l =>
      have smaller : k ≤ l := Nat.le_of_succ_le_succ le
      obtain ⟨view,next,step⟩ : ∃ view next, m e ctx = (view,next) := ⟨_,_,rfl⟩
      cases view <;> simp only [queried,step] <;> first | exact List.Subset.refl _ | skip
      case abstraction n => exact ih smaller
      case application f a =>
        intro n member
        rcases List.mem_append.mp member with left|right
        · exact List.mem_append_left _ (ih smaller left)
        · exact List.mem_append_right _ (ih smaller right)
      case follow q => exact ih smaller

/-- An inserted queried owner blocks every new fuel, not just the fuel of
the supplied old successful read. -/
theorem rename_read_blocked_all (old : NativeBalancedFanRead.decode m fuel env ctx e = some t)
    (collision : ∃ n ∈ queried m fuel ctx e, n ∈ add) (more : Nat) :
    NativeBalancedFanRead.decode m more (add ++ env) ctx e = none := by
  cases hit : NativeBalancedFanRead.decode m more (add ++ env) ctx e with
  | none => rfl
  | some u =>
    obtain ⟨n,query,mem⟩ := collision
    have reach := queried_mono (Nat.le_max_left fuel more) query
    have old' := NativeReadCorridorTransfer.mono old (Nat.le_max_left fuel more)
    have new' := NativeReadCorridorTransfer.mono hit (Nat.le_max_right fuel more)
    exact ((avoid_of_both_reads (pre := []) old' new') n reach mem).elim

end S8S10.PortOrigin.NativeKeyedBetaScopeDemand
