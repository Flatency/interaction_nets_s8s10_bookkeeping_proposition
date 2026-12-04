import S8S10.NativeKeyedBetaFrontier

/-! Infer exterior retention from actual wiring and successful keyed reads.
Only selected body obligations remain. No sink-only size argument, physical
owner freshness, or assumed post-read is used. -/
namespace S8S10.PortOrigin.NativeKeyedFrontierInference
open NativeBalancedFanRead (rawMove rawRead positions)
open NativeBetaBodySubstitution (headKept)
open NativeKeyedBetaBody (Supported isCut)
open NativeKeyedBetaFrontier (SupportedFrontier)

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

/-- Outside the selected redex frontier, the consumed lambda has not been
entered. A successful read at a surviving nonselected entry therefore
cannot consult either consumed head, regardless of its dynamic fan stacks. -/
theorem exterior_head [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : rawRead g key (k+1) env ctx e = some t)
    (excluded : i ∉ env) (away : e.away i j)
    (notSelected : Readback.mate g e ≠ some (.port j 2)) : headKept g i j e = true := by
  obtain ⟨n,slot,tag,mate,label⟩ := read_seen hit
  by_cases ni : n = i
  · subst n
    have lam := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.1
    rw [lam] at label
    cases label
    rcases slot with _|_|slot
    · have eq := unique_mate (ContractWirePath.ends_unique wf) (PassiveReadNormal.mate_wire mate).symm live.2.2.2.2.2
      subst e
      exact (away.2 rfl).elim
    · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,lam,Option.map_some,
        NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
      split at hit <;> try contradiction
      rename_i idx found
      have mem := NativeKeyedBetaBody.positions_at (env := env) (n := i) (idx := idx)
        (by rw [found]; simp)
      exact (excluded (List.mem_of_getElem? mem)).elim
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
      · exact (notSelected mate).elim
      · simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,mate,app,Option.map_some,
          NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at hit
        contradiction
    · simp [headKept,mate,label,ni,nj]

/-- Only selected body conditions are checked. Exterior head/entry
retention and exclusion of the consumed binder are inferred by the theorem. -/
def Bodies [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat) :
    Nat → List Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_,_ => True
  | k+1,env,ctx,e =>
    if Readback.mate g e = some (.port j 2) then
      match k with
      | 0 => False
      | l+1 => Supported g key i j env (l+1) ctx l [] ctx (.port i 2) ∧
          isCut g key i env [] ctx (.port i 2) = false
    else
      let (v,next) := rawMove g key e ctx
      match v with
      | .abstraction n => Bodies g key i j k (n :: env) next (.port n 2)
      | .application f a => Bodies g key i j k env next f ∧ Bodies g key i j k env next a
      | .follow q => Bodies g key i j k env next q
      | _ => True

instance bodiesDecidable [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j fuel : Nat) (env) (ctx) (e) :
    Decidable (Bodies g key i j fuel env ctx e) := by
  induction fuel generalizing env ctx e with
  | zero => exact .isTrue trivial
  | succ k ih =>
    letI : ∀ env ctx e, Decidable (Bodies g key i j k env ctx e) := ih
    dsimp only [Bodies]
    split
    · cases k <;> dsimp only <;> infer_instance
    · cases (rawMove g key e ctx).1 <;> dsimp only <;> infer_instance

/-- Finite old-only body check; exterior retention is not checked. -/
def check [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j fuel : Nat)
    (env : List Nat) (ctx : FanContext.Context K) (e : Endpoint) : Bool :=
  decide (Bodies g key i j fuel env ctx e)

theorem check_iff [DecidableEq K] {key : Nat → Tag → K} :
    check g key i j fuel env ctx e = true ↔ Bodies g key i j fuel env ctx e := by
  simp [check]

/-- A zero frontier has no selected body responsibilities. This is a
structural fact about the old cursor tree, with no read or history premise. -/
theorem bodies_of_zero [DecidableEq K] {key : Nat → Tag → K}
    (zero : NativeKeyedBetaFrontier.count g key j fuel ctx e = 0) :
    Bodies g key i j fuel env ctx e := by
  induction fuel generalizing env ctx e with
  | zero => trivial
  | succ k ih =>
    by_cases selected : Readback.mate g e = some (.port j 2)
    · simp only [NativeKeyedBetaFrontier.count,if_pos selected] at zero
      contradiction
    · simp only [Bodies,if_neg selected]
      simp only [NativeKeyedBetaFrontier.count,if_neg selected] at zero
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v with
      | stuck | binder => simp only [step]
      | abstraction n =>
        simp only [step] at zero ⊢
        exact ih zero
      | application f a =>
        simp only [step,Nat.add_eq_zero_iff] at zero ⊢
        exact ⟨ih zero.1,ih zero.2⟩
      | follow q =>
        simp only [step] at zero ⊢
        exact ih zero

/-- Actual exterior cursor invariants, stopping at visible redexes. In
particular each selected entry survives and its environment excludes i.
Other owner IDs may repeat; fan stacks are the actual dynamic stacks. -/
def Exterior [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat) :
    Nat → List Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_,_ => True
  | k+1,env,ctx,e => e.away i j ∧ i ∉ env ∧
    if Readback.mate g e = some (.port j 2) then True else
      headKept g i j e = true ∧
      let (v,next) := rawMove g key e ctx
      match v with
      | .abstraction n => Exterior g key i j k (n :: env) next (.port n 2)
      | .application f a => Exterior g key i j k env next f ∧ Exterior g key i j k env next a
      | .follow q => Exterior g key i j k env next q
      | _ => True

/-- All exterior obligations follow from well-formed wiring and a successful
old read. No selected-body assumptions or compiler provenance are needed. -/
theorem infer_exterior [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : rawRead g key fuel env ctx e = some t)
    (excluded : i ∉ env) (away : e.away i j) : Exterior g key i j fuel env ctx e := by
  induction fuel generalizing env ctx e t with
  | zero => trivial
  | succ k ih =>
    refine ⟨away,excluded,?_⟩
    by_cases selected : Readback.mate g e = some (.port j 2)
    · simp only [if_pos selected]
    · have kept := exterior_head wf live hit excluded away selected
      simp only [if_neg selected]
      refine ⟨kept,?_⟩
      have children := NativeKeyedBetaBody.children_away (key := key) (ctx := ctx) kept
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v with
      | stuck | binder => simp only [step]
      | abstraction n =>
        simp only [step]
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        simp only [step,NativeReadCorridorTransfer.Children] at children
        obtain ⟨b,read,_⟩ := Option.map_eq_some_iff.mp hit
        have no : i ∉ n :: env := by
          simp only [List.mem_cons,not_or]
          exact ⟨Ne.symm children.1,excluded⟩
        exact ih read no children
      | application f a =>
        simp only [step]
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        simp only [step,NativeReadCorridorTransfer.Children] at children
        obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨arg,right,_⟩ := Option.map_eq_some_iff.mp rest
        exact ⟨ih left excluded children.1,ih right excluded children.2⟩
      | follow q =>
        simp only [step]
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        simp only [step,NativeReadCorridorTransfer.Children] at children
        exact ih hit excluded children

/-- Separate the inferred exterior from the residual body support. -/
theorem assemble [DecidableEq K] {key : Nat → Tag → K}
    (ext : Exterior g key i j fuel env ctx e) (bodies : Bodies g key i j fuel env ctx e) :
    SupportedFrontier g key i j fuel env ctx e := by
  induction fuel generalizing env ctx e with
  | zero => trivial
  | succ k ih =>
    by_cases selected : Readback.mate g e = some (.port j 2)
    · simpa only [SupportedFrontier,Bodies,selected,if_true] using bodies
    · simp only [SupportedFrontier,if_neg selected]
      have outer := ext.2.2
      simp only [if_neg selected] at outer
      refine ⟨outer.1,?_⟩
      have children := outer.2
      simp only [Bodies,if_neg selected] at bodies
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v <;> simp only [step] at children bodies ⊢
      all_goals first | exact ih children bodies | exact ⟨ih children.1 bodies.1,ih children.2 bodies.2⟩ | trivial

theorem infer_frontier [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : rawRead g key fuel env ctx e = some t) (bodies : Bodies g key i j fuel env ctx e)
    (excluded : i ∉ env) (away : e.away i j) : SupportedFrontier g key i j fuel env ctx e :=
  assemble (infer_exterior wf live hit excluded away) bodies

theorem forget_exterior [DecidableEq K] {key : Nat → Tag → K}
    (support : SupportedFrontier g key i j fuel env ctx e) : Bodies g key i j fuel env ctx e := by
  induction fuel generalizing env ctx e with
  | zero => trivial
  | succ k ih =>
    by_cases selected : Readback.mate g e = some (.port j 2)
    · simpa only [SupportedFrontier,Bodies,if_pos selected] using support
    · simp only [SupportedFrontier,if_neg selected] at support
      simp only [Bodies,if_neg selected]
      have children := support.2
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v <;> simp only [step] at children ⊢
      all_goals first | exact ih children | exact ⟨ih children.1,ih children.2⟩ | trivial

/-- This automatic fact includes survival of every selected frontier entry. -/
theorem root_exterior [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : rawRead g key fuel [] ctx (.pin 0) = some t) : Exterior g key i j fuel [] ctx (.pin 0) :=
  infer_exterior wf live hit (by simp) trivial

/-- At a native root, exclusion and entry survival are automatic. This
is valid for any successful keyed root, not just ordinary-readable roots. -/
theorem root_infer [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : rawRead g key fuel [] ctx (.pin 0) = some t) (bodies : Bodies g key i j fuel [] ctx (.pin 0)) :
    SupportedFrontier g key i j fuel [] ctx (.pin 0) :=
  infer_frontier wf live hit bodies (by simp) trivial

/-- Precisely the old selected-body checks remain, relative to the existing
frontier interface. This is not a necessity claim for all semantic betas. -/
theorem root_frontier_iff [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : rawRead g key fuel [] ctx (.pin 0) = some t) :
    SupportedFrontier g key i j fuel [] ctx (.pin 0) ↔ Bodies g key i j fuel [] ctx (.pin 0) :=
  ⟨forget_exterior,root_infer wf live hit⟩

theorem root_develop (wf : r.net.WellFormed nativeSignature [.neg]) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t)
    (bodies : Bodies r.net (NativeRetainedFanNames.labelKey r) f.positiveId f.negativeId fuel [] ctx (.pin 0)) :
    ∃ u outFuel, Schedule.Steps Term.Beta
      (NativeKeyedBetaFrontier.count r.net (NativeRetainedFanNames.labelKey r) f.negativeId fuel ctx (.pin 0)) t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u := by
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app := by
    cases fire with
    | @fire i j p n rhs live rule =>
      obtain rfl := congrArg Action.positive beta
      obtain rfl := congrArg Action.negative beta
      exact live
  exact NativeKeyedBetaFrontier.root_develop wf fire beta hit (root_infer wf live hit bodies)

/-- An actual beta invisible in the old keyed unfolding preserves the
root term. The finite zero-count check replaces all body assumptions. -/
theorem zero_preserves (wf : r.net.WellFormed nativeSignature [.neg]) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t)
    (zero : NativeKeyedBetaFrontier.count r.net (NativeRetainedFanNames.labelKey r)
      f.negativeId fuel ctx (.pin 0) = 0) :
    ∃ outFuel, rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some t := by
  obtain ⟨u,k,steps,read⟩ := root_develop wf fire beta hit (bodies_of_zero zero)
  rw [zero] at steps
  cases steps
  exact ⟨k,read⟩

end S8S10.PortOrigin.NativeKeyedFrontierInference
