import S8S10.NativeKeyedUseSurvival
import S8S10.NativeKeyedLexicalFootprint
import S8S10.NativeKeyedReadCursorObstruction

/-! Consumed-head visits force a smaller body read at the current dynamic
stack. Actual observation agreement rules this out. No new support checker. -/
namespace S8S10.PortOrigin.NativeKeyedBodyHeads
open NativeBalancedFanRead (rawRead rawMove positions)
open NativeBetaBodySubstitution (headKept)
open NativeKeyedBetaBody (isCut Compatible)

private theorem read_seen [DecidableEq K] {key : Nat → Tag → K}
    (hit : rawRead g key (k+1) env ctx e = some t) :
    ∃ n slot tag, Readback.mate g e = some (.port n slot) ∧ Readback.label g n = some tag := by
  have used : (rawMove g key e ctx).1 ≠ .stuck := by
    intro h
    obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    rw [step] at h
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step,h] at hit
    contradiction
  cases mate : Readback.mate g e with
  | none => exact (used (by simp [rawMove,mate])).elim
  | some ep => cases ep with
    | pin => exact (used (by simp [rawMove,mate])).elim
    | port n slot =>
      cases lab : Readback.label g n with
      | some tag => exact ⟨n,slot,tag,rfl,lab⟩
      | none => exact (used (by simp [rawMove,mate,lab,NativeBalancedFanRead.action,
          NativeOrdinaryComponentRead.classify])).elim

/-- Singleton indexed lookup selects the known cut frame even if other
physical owners repeat. If i repeated, successful singleton lookup rules it out. -/
theorem own_binder_cut (found : positions (locals ++ i :: Γ) i = [idx]) : idx = locals.length := by
  have mem : locals.length ∈ positions (locals ++ i :: Γ) i := by
    unfold positions
    apply List.mem_filterMap.mpr
    refine ⟨(i,locals.length),?_,?_⟩
    · apply List.mem_zipIdx_iff_getElem?.mpr
      simp
    · simp
  have eq : locals.length = idx := by simpa only [found,List.mem_singleton] using mem
  exact eq.symm

/-- The only successful non-cut consumed heads are lambda i's principal
(entry necessarily j.0) or APP j's result. Both expose a strictly smaller
read of i.2 at the same *current* stack. This does not equate distinct stacks. -/
theorem reentry [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : rawRead g key fuel (locals ++ i :: Γ) ctx e = some t)
    (notCut : isCut g key i Γ locals ctx e = false)
    (lost : headKept g i j e ≠ true) :
    (e = .port j 0 ∨ Readback.mate g e = some (.port j 2)) ∧
      ∃ k env b, rawRead g key k env ctx (.port i 2) = some b ∧ b.treeSize < t.treeSize := by
  cases fuel with
  | zero => contradiction
  | succ k =>
    obtain ⟨n,slot,tag,mate,label⟩ := read_seen hit
    by_cases ni : n = i
    · subst n
      have lam := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.1
      rw [lam] at label
      cases label
      rcases slot with _|_|slot
      · have step : rawMove g key e ctx = (.abstraction i,ctx) := by simp only [rawMove,mate,lam]; rfl
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
        have entry := unique_mate (ContractWirePath.ends_unique wf)
          (PassiveReadNormal.mate_wire mate).symm live.2.2.2.2.2
        exact ⟨Or.inl entry,k,_,b,read,by simp [Term.treeSize]⟩
      · have step : rawMove g key e ctx = (.binder i,ctx) := by simp only [rawMove,mate,lam]; rfl
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        split at hit <;> try contradiction
        rename_i idx found
        have eq := own_binder_cut found
        simp only [isCut,step,found,eq,beq_self_eq_true] at notCut
        contradiction
      · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,lam,Option.map_some,
          NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
        contradiction
    · by_cases nj : n = j
      · subst n
        have app := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.2.1
        rw [app] at label
        cases label
        rcases slot with _|_|_|slot
        · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,app,Option.map_some,
            NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
          contradiction
        · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,app,Option.map_some,
            NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
          contradiction
        · cases k with
          | zero =>
            simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,app,Option.map_some,
              NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify,
              NativeBalancedFanRead.decode.eq_1,Option.bind_none] at hit
            contradiction
          | succ k =>
            obtain ⟨b,a,body,_,rfl,_⟩ := NativeKeyedBetaLeaf.beta_decompose wf live
              (PassiveReadNormal.mate_wire mate) hit
            exact ⟨Or.inr mate,k,_,b,body,by simp only [Term.treeSize]; omega⟩
        · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,app,Option.map_some,
            NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
          contradiction
      · exact (lost (by simp [headKept,mate,label,ni,nj])).elim

/-- At a surviving entry the lambda-principal case is impossible. Thus
the first failed retained head must meet the consumed APP's result port. -/
theorem survivor_reentry [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : rawRead g key fuel (locals ++ i :: Γ) ctx e = some t)
    (notCut : isCut g key i Γ locals ctx e = false) (lost : headKept g i j e ≠ true)
    (away : e.away i j) :
    Readback.mate g e = some (.port j 2) ∧
      ∃ k env b, rawRead g key k env ctx (.port i 2) = some b ∧ b.treeSize < t.treeSize := by
  obtain ⟨place,body⟩ := reentry wf live hit notCut lost
  rcases place with eq | result
  · subst e
    exact (away.2 rfl).elim
  · exact ⟨result,body⟩

/-- A body read transported to this cursor's stack excludes consumed-head
reentry. The transported read is derived from the old-to-old structural
Compatible relation, not supplied as a desired new read. -/
theorem head_of_compatible [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (root : rawRead g key rootFuel rootEnv rootCtx (.port i 2) = some b)
    (compat : Compatible (rawMove g key) rootFuel rootCtx ctx (.port i 2))
    (hit : rawRead g key fuel (locals ++ i :: Γ) ctx e = some t) (small : t.treeSize ≤ b.treeSize)
    (notCut : isCut g key i Γ locals ctx e = false) : headKept g i j e = true := by
  by_cases kept : headKept g i j e = true
  · exact kept
  · obtain ⟨_,k,env,u,read,less⟩ := reentry wf live hit notCut kept
    have moved := NativeKeyedBetaBody.compatible_read compat root
    have eq := NativeKeyedReadCursorObstruction.same_size_at_cursor moved read
    omega

/-- Only keys observed by the original finite body need agree. This is a
sufficient cross-stack hypothesis with an actual executable old footprint. -/
theorem head_of_observed [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (root : rawRead g key rootFuel rootEnv rootCtx (.port i 2) = some b)
    (agree : ∀ name ∈ NativeKeyedObservedKeys.observed g key rootFuel rootCtx (.port i 2), rootCtx name = ctx name)
    (hit : rawRead g key fuel (locals ++ i :: Γ) ctx e = some t) (small : t.treeSize ≤ b.treeSize)
    (notCut : isCut g key i Γ locals ctx e = false) : headKept g i j e = true :=
  head_of_compatible wf live root (NativeKeyedObservedKeys.compatible_of_observed agree) hit small notCut

/-- An ordinary-readable local body gives the transport automatically, even
when the containing root is only keyed-readable. No agreement premise remains. -/
theorem head_of_ordinary [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (ordinary : DemandTransparentRead.readAt g ordinaryFuel ordinaryEnv (.port i 2) = some v)
    (root : rawRead g key rootFuel rootEnv rootCtx (.port i 2) = some b)
    (hit : rawRead g key fuel (locals ++ i :: Γ) ctx e = some t) (small : t.treeSize ≤ b.treeSize)
    (notCut : isCut g key i Γ locals ctx e = false) : headKept g i j e = true := by
  have old := DemandTransparentRead.readAt_mono ordinary (Nat.le_max_left ordinaryFuel rootFuel)
  have big := NativeReadCorridorTransfer.mono root (Nat.le_max_right ordinaryFuel rootFuel)
  exact head_of_compatible wf live big (NativeKeyedObservedKeys.compatible_of_ordinary old) hit small notCut

/-- A path in the actual old unfolding, including its dynamic stacks and
lexical environments. This is a navigation relation, not a support checker. -/
inductive Descends (m : NativeReadCorridorTransfer.Move K) :
    List Nat → FanContext.Context K → Endpoint → List Nat → FanContext.Context K → Endpoint → Prop where
  | here : Descends m env ctx e env ctx e
  | lam (step : m e ctx = (.abstraction n,next))
      (tail : Descends m (n :: env) next (.port n 2) targetEnv targetCtx q) :
      Descends m env ctx e targetEnv targetCtx q
  | fn (step : m e ctx = (.application f a,next))
      (tail : Descends m env next f targetEnv targetCtx q) :
      Descends m env ctx e targetEnv targetCtx q
  | arg (step : m e ctx = (.application f a,next))
      (tail : Descends m env next a targetEnv targetCtx q) :
      Descends m env ctx e targetEnv targetCtx q
  | follow (step : m e ctx = (.follow f,next))
      (tail : Descends m env next f targetEnv targetCtx q) :
      Descends m env ctx e targetEnv targetCtx q

/-- Successful finite reading supplies a smaller-or-equal subtree read at
every actual descendant. Follow cycles are handled by fuel, not tree size. -/
theorem Descends.read (path : Descends m env ctx e targetEnv targetCtx q)
    (hit : NativeBalancedFanRead.decode m fuel env ctx e = some t) :
    ∃ k u, NativeBalancedFanRead.decode m k targetEnv targetCtx q = some u ∧ u.treeSize ≤ t.treeSize := by
  induction path generalizing fuel t with
  | here => exact ⟨fuel,t,hit,Nat.le_refl _⟩
  | lam step tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [NativeBalancedFanRead.decode.eq_2,step] at hit
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨l,u,read,small⟩ := ih read
      exact ⟨l,u,read,by simp only [Term.treeSize]; omega⟩
  | fn step tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [NativeBalancedFanRead.decode.eq_2,step] at hit
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,_,rfl⟩ := Option.map_eq_some_iff.mp rest
      obtain ⟨l,u,read,small⟩ := ih left
      exact ⟨l,u,read,by simp only [Term.treeSize]; omega⟩
  | arg step tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [NativeBalancedFanRead.decode.eq_2,step] at hit
      obtain ⟨fn,_,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      obtain ⟨l,u,read,small⟩ := ih right
      exact ⟨l,u,read,by simp only [Term.treeSize]; omega⟩
  | follow step tail ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [NativeBalancedFanRead.decode.eq_2,step] at hit
      exact ih hit

theorem descendant_head_of_observed [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (root : rawRead g key rootFuel (i :: Γ) rootCtx (.port i 2) = some b)
    (path : Descends (rawMove g key) (i :: Γ) rootCtx (.port i 2) (locals ++ i :: Γ) ctx e)
    (agree : ∀ name ∈ NativeKeyedObservedKeys.observed g key rootFuel rootCtx (.port i 2), rootCtx name = ctx name)
    (notCut : isCut g key i Γ locals ctx e = false) : headKept g i j e = true := by
  obtain ⟨k,t,hit,small⟩ := path.read root
  exact head_of_observed wf live root agree hit small notCut

/-- A genuine failed head requires a changed key observed by the original
body, not merely a different full stack context on irrelevant keys. This is
a necessary obstruction; no claim of producer-history coherence is made. -/
theorem lost_requires_observed_change [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (root : rawRead g key rootFuel (i :: Γ) rootCtx (.port i 2) = some b)
    (path : Descends (rawMove g key) (i :: Γ) rootCtx (.port i 2) (locals ++ i :: Γ) ctx e)
    (notCut : isCut g key i Γ locals ctx e = false) (lost : headKept g i j e ≠ true) :
    ∃ name ∈ NativeKeyedObservedKeys.observed g key rootFuel rootCtx (.port i 2), rootCtx name ≠ ctx name := by
  apply Classical.byContradiction
  intro no
  have agree : ∀ name ∈ NativeKeyedObservedKeys.observed g key rootFuel rootCtx (.port i 2), rootCtx name = ctx name := by
    intro name mem
    apply Classical.byContradiction
    intro different
    exact no ⟨name,mem,different⟩
  exact lost (descendant_head_of_observed wf live root path agree notCut)

/-- A local ordinary body certificate eliminates every non-cut head guard
in its entire successful keyed body tree, with no per-cursor stack premise. -/
theorem descendant_head_of_ordinary [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (ordinary : DemandTransparentRead.readAt g ordinaryFuel ordinaryEnv (.port i 2) = some v)
    (root : rawRead g key rootFuel (i :: Γ) rootCtx (.port i 2) = some b)
    (path : Descends (rawMove g key) (i :: Γ) rootCtx (.port i 2) (locals ++ i :: Γ) ctx e)
    (notCut : isCut g key i Γ locals ctx e = false) : headKept g i j e = true := by
  obtain ⟨k,t,hit,small⟩ := path.read root
  exact head_of_ordinary wf live ordinary root hit small notCut

/-- Reuse the compiler's real lexical-edge certificate in a containing
well-formed graph. No whole-root ordinary readability is required. -/
theorem descendant_head_of_syntax [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (tree : Compiler.SyntaxAt g syntaxEnv (.port i 2) v)
    (root : rawRead g key rootFuel (i :: Γ) rootCtx (.port i 2) = some b)
    (path : Descends (rawMove g key) (i :: Γ) rootCtx (.port i 2) (locals ++ i :: Γ) ctx e)
    (notCut : isCut g key i Γ locals ctx e = false) : headKept g i j e = true := by
  obtain ⟨k,read⟩ := tree.read (.of_wellFormed wf)
  exact descendant_head_of_ordinary wf live (DemandTransparentRead.of_ordinary read) root path notCut

end S8S10.PortOrigin.NativeKeyedBodyHeads
