import S8S10.NativeKeyedBodyHeads

/-! A bounded two-occurrence composition. Only old reads and local physical
wires/layers are inputs; no expected post-read is assumed. -/
namespace S8S10.PortOrigin.NativeKeyedNestedBeta
open NativeBalancedFanRead (rawRead rawMove positions)
open NativeReadCorridorTransfer (Skip)
open NativeBetaBodySubstitution (headKept)

private theorem lookup_prefix (found : positions (pre ++ tail) n = [idx]) (small : idx < pre.length) :
    positions pre n = [idx] := by
  have atHit := NativeKeyedBetaBody.positions_at (by rw [found]; simp : idx ∈ positions (pre ++ tail) n)
  have old : pre[idx]? = some n := by simpa [List.getElem?_append,small] using atHit
  have mem : idx ∈ positions pre n := by
    apply List.mem_filterMap.mpr
    exact ⟨(n,idx),List.mem_zipIdx_iff_getElem?.mpr old,by simp⟩
  have joined : positions pre n ++ ((tail.zipIdx pre.length).filterMap fun (x,k) => if x = n then some k else none) = [idx] := by
    simpa only [positions,List.zipIdx_append,Nat.zero_add,List.filterMap_append] using found
  cases h : positions pre n with
  | nil => simp [h] at mem
  | cons x xs =>
    simp only [h,List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at joined
    obtain ⟨rfl,rfl,_⟩ := joined
    rfl

/-- A successful closed local read is independent of deleting its ambient
lexical suffix. Singleton lookup, not physical owner freshness, proves this. -/
theorem drop_scope (hit : NativeBalancedFanRead.decode m fuel (pre ++ tail) ctx e = some t)
    (bound : t.Scoped pre.length) : NativeBalancedFanRead.decode m fuel pre ctx e = some t := by
  induction fuel generalizing pre ctx e t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨v,next,step⟩ : ∃ v next, m e ctx = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [NativeBalancedFanRead.decode.eq_2,step] at hit ⊢
    case stuck => contradiction
    case binder n =>
      split at hit <;> try contradiction
      rename_i idx found
      cases Option.some.inj hit
      simp only [lookup_prefix found bound]
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      have next := ih (pre := n :: pre) read bound
      simp only [next,Option.map_some]
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [ih left bound.1,ih right bound.2,Option.bind_some,Option.map_some]
    case follow q => exact ih hit bound

private theorem duplicate_lookup (found : positions (pre ++ [i,i]) n = [idx]) : idx < pre.length := by
  have ni : n ≠ i := by
    intro eq
    subst n
    have first := NativeKeyedBodyHeads.own_binder_cut (locals := pre) (Γ := [i]) found
    have second := NativeKeyedBodyHeads.own_binder_cut (locals := pre ++ [i]) (Γ := [])
      (by simpa [List.append_assoc] using found)
    simp only [List.length_append,List.length_singleton] at second
    omega
  have reduced : positions pre n = [idx] := by
    simpa [positions,List.zipIdx_append,List.filterMap_append,Ne.symm ni] using found
  have atHit := NativeKeyedBetaBody.positions_at (by rw [reduced]; simp : idx ∈ positions pre n)
  exact (List.getElem?_eq_some_iff.mp atHit).1

/-- In the closed-root nested case, repeated physical binder i cannot be
selected at either ambient frame. Closure of the inner body is automatic. -/
theorem duplicate_scope (hit : NativeBalancedFanRead.decode m fuel (pre ++ [i,i]) ctx e = some t) :
    t.Scoped pre.length := by
  induction fuel generalizing pre ctx e t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨v,next,step⟩ : ∃ v next, m e ctx = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [NativeBalancedFanRead.decode.eq_2,step] at hit
    case stuck => contradiction
    case binder n =>
      split at hit <;> try contradiction
      rename_i idx found
      cases Option.some.inj hit
      exact duplicate_lookup found
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ih (pre := n :: pre) read
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact ⟨ih left,ih right⟩
    case follow q => exact ih hit

private theorem scoped_substitute_eq {t : Term} {d : Nat} {σ : Nat → Term} (bound : t.Scoped d) (fixed : ∀ k, k < d → σ k = .var k) :
    t.substitute σ = t := by
  induction t generalizing d σ with
  | var k => exact fixed k bound
  | app f a hf ha => simp only [Term.substitute,hf bound.1 fixed,ha bound.2 fixed]
  | lam b ih =>
    simp only [Term.substitute]
    congr 1
    apply ih bound
    intro k small
    cases k with
    | zero => rfl
    | succ k => simp only [Term.liftSubst,fixed k (by omega),Term.rename]

theorem closed_instantiate {b a : Term} (closed : b.Closed) : b.instantiate a = b :=
  scoped_substitute_eq closed (by intro k impossible; omega)

/-- A transparent hop cannot consult the consumed LAM/APP heads. Its
retention follows from actual reader dispatch, not a supplied guard. -/
theorem follow_kept [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (step : rawMove g key e ctx = (.follow q,next)) : headKept g i j e = true := by
  cases mate : Readback.mate g e with
  | none => simp [rawMove,mate] at step
  | some ep => cases ep with
    | pin => simp [rawMove,mate] at step
    | port n slot =>
      cases lab : Readback.label g n with
      | none => simp [rawMove,mate,lab,NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at step
      | some tag =>
        have ni : n ≠ i := by
          intro eq
          subst n
          have lam := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.1
          rw [lam] at lab
          cases lab
          rcases slot with _|_|slot <;>
            simp [rawMove,mate,lam,NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at step
        have nj : n ≠ j := by
          intro eq
          subst n
          have app := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.2.1
          rw [app] at lab
          cases lab
          rcases slot with _|_|_|slot <;>
            simp [rawMove,mate,app,NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at step
        simp [headKept,mate,lab,ni,nj]

private theorem kept_wire (wf : g.WellFormed nativeSignature bd) (kept : headKept g i j e = true)
    (wire : g.HasWire e (.port n s)) : n ≠ i ∧ n ≠ j := by
  unfold headKept at kept
  split at kept <;> try contradiction
  rename_i m k mate
  split at kept <;> try contradiction
  have same := ReadbackSockets.mate_of_wire (.of_wellFormed wf) wire
  rw [mate] at same
  obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj same)
  simpa using kept

/-- Every old transparent corridor at a surviving entry remains a corridor
of the actual beta contractum, with exactly its original stack transitions. -/
theorem skip_survives [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (keys : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (path : Skip (rawMove g key) n p q) (away : p.1.away i j) :
    Skip (rawMove (IdentityBetaContext.after g i j) nextKey) n p q := by
  induction path with
  | nil => exact .nil
  | @next p r n q step tail ih =>
    have kept := follow_kept wf live step
    have child := NativeKeyedBetaBody.children_away (key := key) (ctx := p.2) kept
    have childAway : r.1.away i j := by simpa only [step,NativeReadCorridorTransfer.Children] using child
    have moved := NativeKeyedBetaBody.retained_move (ctx := p.2) wf live keys kept (e' := p.1) (by
      intro m s wire
      have na := kept_wire wf kept wire
      exact wire.elim (fun h => .inl (contract_retains_wire h away na))
        (fun h => .inr (contract_retains_wire h na away)))
    exact .next (moved.trans step) (ih childAway)

/-- Install the first body hop using the real result seam, then preserve
all later transparent hops. The old corridor must be nonempty. -/
theorem skip_installed [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (keys : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (path : Skip (rawMove g key) (n+1) (.port i 2,ctx) q)
    (result : g.HasWire (.port j 2) out) (away : out.away i j) :
    Skip (rawMove (IdentityBetaContext.after g i j) nextKey) (n+1) (out,ctx) q := by
  cases path with
  | @next p r n q step tail =>
    have kept := follow_kept wf live step
    have notCut : NativeKeyedBetaBody.isCut g key i [] [] ctx (.port i 2) = false := by
      simp only [NativeKeyedBetaBody.isCut,step]
    have link := NativeKeyedBetaBody.body_link wf live kept notCut result away
    simp only [NativeKeyedBetaBody.RootLink,notCut,Bool.false_eq_true,if_false] at link
    have moved := NativeKeyedBetaBody.retained_move (ctx := ctx) wf live keys kept link
    have child := NativeKeyedBetaBody.children_away (key := key) (ctx := ctx) kept
    have childAway : r.1.away i j := by simpa only [step,NativeReadCorridorTransfer.Children] using child
    exact .next (moved.trans step) (skip_survives wf live keys tail childAway)

theorem skip_end_away [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (path : Skip (rawMove g key) n p q) (away : p.1.away i j) : q.1.away i j := by
  induction path with
  | nil => exact away
  | @next p r n q step tail ih =>
    have child := NativeKeyedBetaBody.children_away (key := key) (ctx := p.2) (follow_kept wf live step)
    apply ih
    simpa only [step,NativeReadCorridorTransfer.Children] using child

/-- One physical beta with a nonempty transparent return to its own APP.
The inner body has no further consumed-head dependency (ReadSafe). The old
root is closed at this entrance. Its repeated i frames force the inner body
to be closed; two nested logical contractions then match the actual seam.
Neither the new read nor its output term is supplied as a premise. -/
theorem nested_two [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (keys : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (outer : g.HasWire out (.port j 2)) (away : out.away i j)
    (path : Skip (rawMove g key) (n+1) (.port i 2,ctx) (inner,innerCtx))
    (returnWire : g.HasWire inner (.port j 2))
    (old : rawRead g key (k+2+(n+1)+2) [] ctx out = some t)
    (safe : NativeKeyedBetaLeaf.ReadSafe g key i j k innerCtx (.port i 2)) :
    ∃ u fuel, Schedule.Steps Term.Beta 2 t u ∧ u.treeSize < t.treeSize ∧
      rawRead (IdentityBetaContext.after g i j) nextKey fuel [] ctx out = some u := by
  obtain ⟨b,a0,body,_,rfl,_⟩ := NativeKeyedBetaLeaf.beta_decompose wf live outer old
  have innerOld : rawRead g key (k+2) [i] innerCtx inner = some b := by
    exact (path.add (k+2) [i]).symm.trans body
  obtain ⟨c,a1,innerBody,_,rfl,_⟩ := NativeKeyedBetaLeaf.beta_decompose wf live returnWire innerOld
  have closed : c.Closed := duplicate_scope (pre := []) innerBody
  have plain : rawRead g key k [] innerCtx (.port i 2) = some c :=
    drop_scope (pre := []) innerBody closed
  have kept : headKept g i j (.port i 2) = true := by
    cases path with
    | next step tail => exact follow_kept wf live step
  have innerAway : inner.away i j := by
    cases path with
    | @next p r n q step tail =>
      have child := NativeKeyedBetaBody.children_away (key := key) (ctx := ctx) kept
      have childAway : r.1.away i j := by simpa only [step,NativeReadCorridorTransfer.Children] using child
      exact skip_end_away wf live tail childAway
  have installed : rawRead (IdentityBetaContext.after g i j) nextKey k [] innerCtx inner = some c := by
    apply NativeKeyedBetaLeaf.read_transfer wf live keys safe plain
    intro m slot wire
    exact (NativeResidualBetaNonDirect.seam wf live 2 (.inr rfl) wire returnWire.symm
      (kept_wire wf kept wire) innerAway).symm
  have corridor := skip_installed wf live keys path outer.symm away
  refine ⟨c,k+(n+1),?_,?_,?_⟩
  · have first : Term.Beta (.app (.lam (.app (.lam c) a1)) a0) (.app (.lam c) a0) := by
      simpa only [closed_instantiate closed] using
        Term.Beta.fn (a := a0) (Term.Beta.body (Term.Beta.contract c a1))
    have second : Term.Beta (.app (.lam c) a0) c := by
      simpa only [closed_instantiate closed] using Term.Beta.contract c a0
    exact .cons first (.cons second .nil)
  · simp only [Term.treeSize]
    omega
  · exact (corridor.add k []).trans installed

/-- Actual RefFire and retained producer keys; the same proof also applies
inside a larger schedule whenever these local old-path premises are met. -/
theorem firing_nested_two
    (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (outer : r.net.HasWire out (.port f.negativeId 2)) (away : out.away f.positiveId f.negativeId)
    (path : Skip (rawMove r.net (NativeRetainedFanNames.labelKey r)) (n+1)
      (.port f.positiveId 2,ctx) (inner,innerCtx))
    (returnWire : r.net.HasWire inner (.port f.negativeId 2))
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) (k+2+(n+1)+2) [] ctx out = some t)
    (safe : NativeKeyedBetaLeaf.ReadSafe r.net (NativeRetainedFanNames.labelKey r)
      f.positiveId f.negativeId k innerCtx (.port f.positiveId 2)) :
    ∃ u fuel, Schedule.Steps Term.Beta 2 t u ∧ u.treeSize < t.treeSize ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) fuel [] ctx out = some u := by
  have keys := NativeRetainedFanNames.retained_labelKeys fire
  cases fire with
  | @fire i j p n rhs live rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    exact nested_two wf live keys outer away path returnWire old safe

end S8S10.PortOrigin.NativeKeyedNestedBeta
