import S8S10.NativeKeyedBetaFrontier

namespace S8S10.PortOrigin.NativeKeyedIdentity

open NativeBalancedFanRead (rawMove rawRead positions)
open FanNativeWires (Regular)
open Schedule (Steps)
open NativeKeyedBetaFrontier (steps_map steps_append)

/-- Number of visible visits to the selected APP, including visits in
the argument under a different keyed context. The selected function is an
identity and cannot contain another selected occurrence. -/
def count [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (j : Nat) :
    Nat → FanContext.Context K → Endpoint → Nat
  | 0,_,_ => 0
  | k+1,ctx,e =>
    if Readback.mate g e = some (.port j 2) then count g key j k ctx (.port j 1) + 1 else
    let (view,next) := rawMove g key e ctx
    match view with
    | .abstraction n => count g key j k next (.port n 2)
    | .application f a => count g key j k next f + count g key j k next a
    | .follow q => count g key j k next q
    | _ => 0

-- Same physical beta seam as in the ordinary identity proof, but the
-- cursor's keyed context is handled separately below.
private inductive Cursor (g : Net Tag) (i j : Nat) : Endpoint → Endpoint → Prop where
  | keep (away : e.away i j) : Cursor g i j e e
  | argument (result : g.HasWire (.port j 2) out) (away : out.away i j) : Cursor g i j (.port j 1) out

private theorem outside_lam (reg : Regular g) (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2)) (cur : Cursor g i j e e')
    (wire : g.HasWire e (.port n k)) : n ≠ i := by
  rintro rfl
  have width := FanNativeWires.slot_of_wire reg live.2.1 wire.symm
  change k ≤ 2 at width
  have outside (r : Nat) (x : r = n ∨ r = j) (slot : Nat) (ne : Endpoint.port r slot ≠ .port j 1) :
      e ≠ .port r slot := by
    intro eq
    cases cur with
    | keep away =>
      subst e
      exact x.elim away.1 away.2
    | argument => exact ne eq.symm
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact outside j (.inr rfl) 0 (by simp) (unique_mate reg.unique wire.symm live.2.2.2.2.2)
  · exact outside n (.inl rfl) 2 (by simp) (unique_mate reg.unique wire.symm body)
  · exact outside n (.inl rfl) 1 (by simp [live.1]) (unique_mate reg.unique wire.symm body.symm)

private theorem move_wire (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2)) (cur : Cursor g i j e e')
    (wire : g.HasWire e (.port n k)) (hi : n ≠ i) (hj : n ≠ j) :
    (IdentityBetaContext.after g i j).HasWire e' (.port n k) := by
  cases cur with
  | keep ok =>
    exact wire.elim (fun w => .inl (contract_retains_wire w ok ⟨hi,hj⟩))
      (fun w => .inr (contract_retains_wire w ⟨hi,hj⟩ ok))
  | argument res ok => exact (IdentityBetaContext.splice wf live body wire res ⟨hi,hj⟩ ok).symm

private theorem entering (reg : Regular g) (cur : Cursor g i j e e') (wire : g.HasWire e (.port j 2)) :
    Cursor g i j (.port j 1) e' := by
  cases cur with
  | keep away => exact .argument wire.symm away
  | argument previous away =>
    have eq := unique_mate reg.unique previous wire.symm
    rw [eq] at away
    exact (away.2 rfl).elim

private theorem seen [DecidableEq K] {key : Nat → Tag → K}
    (hit : rawRead g key (k+1) env ctx e = some t) :
    ∃ n slot tag, Readback.mate g e = some (.port n slot) ∧ Readback.label g n = some tag := by
  cases wire : Readback.mate g e with
  | none => simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,wire] at hit
  | some ep =>
    cases ep with
    | pin => simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,wire] at hit
    | port n slot =>
      cases label : Readback.label g n with
      | some tag => exact ⟨n,slot,tag,rfl,label⟩
      | none =>
        cases slot with
        | zero => simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,wire,label,
            NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
        | succ slot =>
          cases slot with
          | zero => simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,wire,label,
              NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
          | succ slot =>
            cases slot <;> simp [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,wire,label,
              NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit

private theorem keptHead (wire : Readback.mate g e = some (.port n slot))
    (label : Readback.label g n = some tag) (hn : n ≠ i ∧ n ≠ j) : NativeBetaBodySubstitution.headKept g i j e = true := by
  cases e <;> simp [NativeBetaBodySubstitution.headKept,wire,label,hn]

private theorem positions_head (n : Nat) (env : List Nat) :
    positions (n::env) n = 0 :: (positions env n).map Nat.succ := by
  unfold positions
  simp [List.zipIdx_cons,List.zipIdx_succ,List.filterMap_map,List.map_filterMap,Function.comp_def]

private theorem direct_body [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2))
    (read : rawRead g key k (i::env) ctx (.port i 2) = some b) :
    b = .var 0 := by
  cases k with
  | zero => contradiction
  | succ k =>
    have mv : rawMove g key (.port i 2) ctx = (.binder i,ctx) := by
      simp only [rawMove,ReadbackSockets.mate_of_wire reg body.symm,
        ReadbackSockets.label_of_mem reg live.2.1]
      rfl
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,mv,positions_head] at read
    cases hs : (positions env i).map Nat.succ with
    | nil => simpa [hs] using read.symm
    | cons => simp [hs] at read

private theorem develop [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2))
    (stable : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (cur : Cursor g i j e e')
    (hit : rawRead g key fuel env ctx e = some v) :
    ∃ w, Steps Term.Beta (count g key j fuel ctx e) v w ∧
      rawRead (IdentityBetaContext.after g i j) nextKey fuel env ctx e' = some w := by
  have rg := Regular.of_wellFormed wf
  have post : (IdentityBetaContext.after g i j).WellFormed nativeSignature bd :=
    contract_wellFormed wf live (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false))
  have rh := Regular.of_wellFormed post
  induction fuel generalizing env ctx e e' v with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨n,slot,tag,mate,label⟩ := seen hit
    have wire := PassiveReadNormal.mate_wire mate
    have node := PassiveReadNormal.label_live label
    have hi := outside_lam rg live body cur wire
    by_cases hj : n = j
    · subst n
      obtain rfl := rg.tag_eq live.2.2.1 node
      have old : rawMove g key e ctx = NativeBalancedFanRead.action (some (.app,key j .app)) j slot ctx := by
        simp [rawMove,mate,label]
      rcases slot with _|_|_|slot <;>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,old,
          NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit <;> try contradiction
      cases k with
      | zero => contradiction
      | succ k =>
        have unrolled : rawRead g key (k+2) env ctx e = some v := by
          simp only [rawRead,NativeBalancedFanRead.decode.eq_2,old,
            NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify]
          exact hit
        obtain ⟨b,a,bread,aread,rfl,_⟩ :=
          NativeKeyedBetaLeaf.beta_decompose wf live wire unrolled
        have eq := direct_body rg live body bread
        subst b
        obtain ⟨w,steps,got⟩ := ih (entering rg cur wire) aread
        have first : Term.Beta (.app (.lam (.var 0)) a) a := .contract (.var 0) a
        refine ⟨w,?_, NativeReadCorridorTransfer.mono got (Nat.le_succ _)⟩
        simpa only [count,mate,if_true] using Steps.cons first steps
    · have retained := move_wire wf live body cur wire hi hj
      have label' := ReadbackSockets.label_of_mem rh (contract_retains_node node hi hj)
      have mate' := ReadbackSockets.mate_of_wire rh retained
      have move_eq : rawMove (IdentityBetaContext.after g i j) nextKey e' ctx = rawMove g key e ctx := by
        simp only [rawMove,mate,label,mate',label',Option.map_some,stable n tag node hi hj]
      have kids := NativeKeyedBetaBody.children_away (key := key) (ctx := ctx) (keptHead mate label ⟨hi,hj⟩)
      have notSelected : Readback.mate g e ≠ some (.port j 2) := by
        rw [mate]
        intro h
        exact hj (Endpoint.port.inj (Option.some.inj h)).1
      obtain ⟨view,next,old⟩ : ∃ view next, rawMove g key e ctx = (view,next) := ⟨_,_,rfl⟩
      rw [old] at move_eq
      cases view <;>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,old,move_eq] at hit ⊢ <;>
        simp only [old, NativeReadCorridorTransfer.Children] at kids <;>
        simp only [count,if_neg notSelected,old]
      case neg.stuck => contradiction
      case neg.binder =>
        exact ⟨v,.nil,hit⟩
      case neg.abstraction n =>
        obtain ⟨b,rd,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨b',steps,got⟩ := ih (.keep kids) rd
        exact ⟨.lam b',steps_map Term.lam Term.Beta.body steps,
          Option.map_eq_some_iff.mpr ⟨b',got,rfl⟩⟩
      case neg.application f a =>
        obtain ⟨fn,fr,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨arg,ar,rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨fn',left,lf⟩ := ih (.keep kids.1) fr
        obtain ⟨arg',right,rt⟩ := ih (.keep kids.2) ar
        exact ⟨.app fn' arg',
          steps_append (steps_map (Term.app · arg) Term.Beta.fn left) (steps_map (Term.app fn') Term.Beta.arg right),
          by simp only [lf,rt,Option.bind_some,Option.map_some]⟩
      case neg.follow q =>
        exact ih (.keep kids) hit

/-- Direct identity beta, at an actual native firing. No ordinary read,
body residual check, no-reentry test or predicted target is required.
At a visible occurrence the physical argument is developed recursively,
including further exposures of the same redex under keyed context. -/
theorem fire_develop (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f s) (beta : f.action = ⟨.lam,.app,none⟩)
    (body : r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (away : e.away f.positiveId f.negativeId)
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx e = some v) :
    ∃ w, Steps Term.Beta (count r.net (NativeRetainedFanNames.labelKey r) f.negativeId fuel ctx e) v w ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) fuel env ctx e = some w := by
  have stable := NativeRetainedFanNames.retained_labelKeys fire
  cases fire with
  | @fire i j p n rhs live rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    exact develop wf live body (fun n tag mem hi hj => stable n tag mem hi hj) (.keep away) hit

end S8S10.PortOrigin.NativeKeyedIdentity
