import S8S10.NativeBetaBodySubstitution
import S8S10.NativeReadCorridorTransfer
import S8S10.NativeRetainedFanKeyStability

/-! A selected-binder branch of keyed beta substitution. Support and index
checks inspect the old finite reader tree; no target reading is a premise. -/
namespace S8S10.PortOrigin.NativeKeyedBetaLeaf
open NativeBalancedFanRead (rawMove rawRead positions)
open NativeReadCorridorTransfer (Move)
open NativeBetaBodySubstitution (replacement replacement_cut)

/-- Exact successful-index correspondence, along old moves and their actual
stacks. Lambda lifts the renaming and extends both lexical environments.
Repeated owner IDs are permitted unless a selected lookup becomes ambiguous. -/
def RenameSafe (m : Move K) : Nat → (Nat → Nat) → List Nat → List Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_,_,_,_ => True
  | k+1,ρ,Γ,Δ,ctx,e =>
    let (v,next) := m e ctx
    match v with
    | .binder n => ∀ idx, positions Γ n = [idx] → positions Δ n = [ρ idx]
    | .abstraction n => RenameSafe m k (Term.liftRename ρ) (n :: Γ) (n :: Δ) next (.port n 2)
    | .application f a => RenameSafe m k ρ Γ Δ next f ∧ RenameSafe m k ρ Γ Δ next a
    | .follow q => RenameSafe m k ρ Γ Δ next q
    | .stuck => True

theorem rename_read (safe : RenameSafe m fuel ρ Γ Δ ctx e)
    (hit : NativeBalancedFanRead.decode m fuel Γ ctx e = some t) : NativeBalancedFanRead.decode m fuel Δ ctx e = some (t.rename ρ) := by
  induction fuel generalizing ρ Γ Δ ctx e t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨v,next,step⟩ : ∃ v next, m e ctx = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [NativeBalancedFanRead.decode.eq_2,step] at hit ⊢ <;> simp only [RenameSafe,step] at safe
    case stuck => contradiction
    case binder n =>
      split at hit <;> try contradiction
      rename_i idx found
      cases Option.some.inj hit
      simp only [safe idx found,Term.rename]
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp only [ih safe read,Option.map_some,Term.rename]
    case application f a =>
      obtain ⟨u,fn,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨v,arg,rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [ih safe.1 fn,ih safe.2 arg,Option.bind_some,Option.map_some,Term.rename]
    case follow q => exact ih safe hit

/-- Keyed support must include the current fan stacks. Only the first entry
may be consumed; consulted nodes and all recursive entries must survive. -/
def ReadSafe [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat) :
    Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_ => True
  | k+1,ctx,e =>
    (∀ n s, Readback.mate g e = some (.port n s) → n ≠ i ∧ n ≠ j) ∧
    let (v,next) := rawMove g key e ctx
    match v with
    | .abstraction n => (Endpoint.port n 2).away i j ∧ ReadSafe g key i j k next (.port n 2)
    | .application f a => (f.away i j ∧ ReadSafe g key i j k next f) ∧
        (a.away i j ∧ ReadSafe g key i j k next a)
    | .follow q => q.away i j ∧ ReadSafe g key i j k next q
    | _ => True

private theorem read_seen [DecidableEq K] {key : Nat → Tag → K}
    (hit : rawRead g key (k+1) env ctx e = some t) :
    ∃ n s tag, Readback.mate g e = some (.port n s) ∧ Readback.label g n = some tag := by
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
    | port n s =>
      cases lab : Readback.label g n with
      | some tag => exact ⟨n,s,tag,rfl,lab⟩
      | none => exact (used (by simp [rawMove,mate,lab,NativeBalancedFanRead.action,
          NativeOrdinaryComponentRead.classify])).elim

/-- Actual beta installation preserves a safe keyed operand, including every
stack update. The first wire is supplied by a real seam, not a post-read. -/
theorem read_transfer [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (keys : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (safe : ReadSafe g key i j fuel ctx e) (hit : rawRead g key fuel env ctx e = some t)
    (head : ∀ n s, g.HasWire e (.port n s) → (IdentityBetaContext.after g i j).HasWire e' (.port n s)) :
    rawRead (IdentityBetaContext.after g i j) nextKey fuel env ctx e' = some t := by
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  induction fuel generalizing env ctx e e' t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨n,s,tag,mate,label⟩ := read_seen hit
    have away := safe.1 n s mate
    have node := PassiveReadNormal.label_live label
    have newMate := ReadbackSockets.mate_of_wire rh (head n s (PassiveReadNormal.mate_wire mate))
    have newLabel := ReadbackSockets.label_of_mem rh (contract_retains_node node away.1 away.2)
    have same : rawMove (IdentityBetaContext.after g i j) nextKey e' ctx = rawMove g key e ctx := by
      simp only [rawMove,newMate,newLabel,mate,label,Option.map_some,← keys n tag node away.1 away.2]
    have child {q env' ctx' v} (ok : q.away i j ∧ ReadSafe g key i j k ctx' q)
        (read : rawRead g key k env' ctx' q = some v) :
        rawRead (IdentityBetaContext.after g i j) nextKey k env' ctx' q = some v := by
      apply ih ok.2 read
      intro m slot wire
      cases k with
      | zero => contradiction
      | succ k =>
        have away := ok.2.1 m slot (ReadbackSockets.mate_of_wire rg wire)
        exact wire.elim (fun w => .inl (contract_retains_wire w ok.1 away))
          (fun w => .inr (contract_retains_wire w away ok.1))
    obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [rawRead,NativeBalancedFanRead.decode.eq_2,same,step] at hit ⊢
    all_goals simp only [ReadSafe,step] at safe
    case stuck => contradiction
    case binder => exact hit
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp only [child safe.2 read,Option.map_some]
    case application f a =>
      obtain ⟨u,fn,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨v,arg,rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [child safe.2.1 fn,child safe.2.2 arg,Option.bind_some,Option.map_some]
    case follow => exact child safe.2 hit

/-- Selected-binder leaf, under an arbitrary local lexical prefix. The open
argument is renamed by the prefix length before crossing the physical beta
seam. Both safety conditions inspect old moves/lookups only. -/
theorem selected_leaf [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (keys : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (binding : g.HasWire use (.port i 1)) (away : use.away i j)
    (selected : positions (locals ++ i :: Γ) i = [locals.length])
    (safe : ReadSafe g key i j fuel ctx (.port j 1))
    (indices : RenameSafe (rawMove g key) fuel (fun k => locals.length+k) Γ (locals ++ Γ) ctx (.port j 1))
    (operand : rawRead g key fuel Γ ctx (.port j 1) = some a) :
    rawRead g key 1 (locals ++ i :: Γ) ctx use = some (.var locals.length) ∧
    rawRead (IdentityBetaContext.after g i j) nextKey fuel (locals ++ Γ) ctx use =
      some ((Term.var locals.length).substitute (replacement a locals.length)) := by
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have old : rawMove g key use ctx = (.binder i,ctx) := by
    simp only [rawMove,ReadbackSockets.mate_of_wire rg binding,
      ReadbackSockets.label_of_mem rg live.2.1]
    rfl
  refine ⟨by simp only [rawRead,NativeBalancedFanRead.decode.eq_2,old,selected],?_⟩
  have shifted := rename_read indices operand
  have result := read_transfer wf live keys safe shifted (e' := use) (by
    intro n slot wire
    have headAway : n ≠ i ∧ n ≠ j := by
      cases fuel with
      | zero => contradiction
      | succ k => exact safe.1 n slot (ReadbackSockets.mate_of_wire rg wire)
    exact NativeResidualBetaNonDirect.seam wf live 1 (.inl rfl) binding.symm wire away headAway)
  simpa only [Term.substitute,replacement_cut] using result

/-- At an actual visible APP beta, the old decode discovers both source
children at the same incoming stack. The source redex and its ordinary
capture-avoiding contractum follow without reading the post-net. -/
theorem beta_decompose [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (entry : g.HasWire e (.port j 2))
    (hit : rawRead g key (fuel+2) Γ ctx e = some t) :
    ∃ b a, rawRead g key fuel (i :: Γ) ctx (.port i 2) = some b ∧
      rawRead g key (fuel+1) Γ ctx (.port j 1) = some a ∧
      t = .app (.lam b) a ∧ Term.Beta t (b.instantiate a) := by
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have app : rawMove g key e ctx = (.application (.port j 0) (.port j 1),ctx) := by
    simp only [rawMove,ReadbackSockets.mate_of_wire rg entry,
      ReadbackSockets.label_of_mem rg live.2.2.1]
    rfl
  have lam : rawMove g key (.port j 0) ctx = (.abstraction i,ctx) := by
    simp only [rawMove,ReadbackSockets.mate_of_wire rg live.2.2.2.2.2.symm,
      ReadbackSockets.label_of_mem rg live.2.1]
    rfl
  simp only [rawRead,NativeBalancedFanRead.decode.eq_2,app] at hit
  obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨a,arg,rfl⟩ := Option.map_eq_some_iff.mp rest
  simp only [lam] at left
  obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp left
  exact ⟨b,a,body,arg,rfl,Term.Beta.contract b a⟩

/-- Actual retained keys supply the transfer premise for any RefFire.
The incoming argument stack and selected-use stack here are literally the
same ctx; a caller using different stacks must first prove their transport. -/
theorem firing_selected_leaf
    (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (binding : r.net.HasWire use (.port f.positiveId 1))
    (away : use.away f.positiveId f.negativeId)
    (selected : positions (locals ++ f.positiveId :: Γ) f.positiveId = [locals.length])
    (safe : ReadSafe r.net (NativeRetainedFanNames.labelKey r) f.positiveId f.negativeId fuel ctx (.port f.negativeId 1))
    (indices : RenameSafe (rawMove r.net (NativeRetainedFanNames.labelKey r)) fuel
      (fun k => locals.length+k) Γ (locals ++ Γ) ctx (.port f.negativeId 1))
    (operand : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel Γ ctx (.port f.negativeId 1) = some a) :
    rawRead s.net (NativeRetainedFanNames.labelKey s) fuel (locals ++ Γ) ctx use =
      some ((Term.var locals.length).substitute (replacement a locals.length)) := by
  have keys := NativeRetainedFanNames.retained_labelKeys fire
  cases fire with
  | @fire i j p n rhs live rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    exact (selected_leaf wf live keys binding away selected safe indices operand).2

end S8S10.PortOrigin.NativeKeyedBetaLeaf
