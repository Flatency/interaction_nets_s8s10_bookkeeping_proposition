import S8S10.NativeLamCopyPorts
import S8S10.NativeLamCopyKeys
import S8S10.NativeLamCopyEnvironment
import S8S10.NativeAnnCorridor

/-! A local semantic boundary for actual lambda copying. It connects the
installed ports to the real retained-key executable reader, and exposes the
indexed lexical obligation needed at the selected copied binder. -/
namespace S8S10.PortOrigin.NativeLamCopyLocalRead

open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (labelKey)
open LampingReadbackConstruction (ForkKey)
open FanContext (Context push)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamCopyEnvironment (IndexedOwner)

private theorem branch_slot (b : Bool) : NativeAnnCorridor.slot b = b.toNat + 1 := by
  cases b <;> rfl

/-- Reading the new body of branch b pushes b on the actual consumed fan's
key. Both key recovery and well-formedness follow from the compiled prefix. -/
theorem body_enter (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (b : Bool) (ctx : Context (Option ForkKey)) :
    rawMove u.net (labelKey u) (.port (f.before.nextId + b.toNat) 2) ctx =
      (.follow (.port (f.before.nextId + 3) 0),
        push (labelKey r f.negativeId .dupNeg) b ctx) := by
  have wf := reference_compiled_wellFormed closed pre
  have mate := NativeLamCopyPorts.body_mate edge act wf b
  have labels := NativeLamCopyPorts.installed_labels edge act wf b
  have keys := NativeLamCopyKeys.front_keys_of_steps closed pre edge act
  simpa only [rawMove,mate,labels.2.2,Option.map_some,keys.2,branch_slot] using
    NativeAnnCorridor.enter (labelKey r f.negativeId .dupNeg) b (f.before.nextId+3) ctx

/-- On arrival at the new binder front with b on that same real key, the
executable reader pops precisely b, restores the whole incoming stack, and
selects auxiliary b of the binder front. Arrival itself is an explicit local
wire premise: no traversal of the intervening body is assumed. -/
theorem binder_exit (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (entry : Readback.mate u.net e = some (.port (f.before.nextId+2) 0))
    (b : Bool) (ctx : Context (Option ForkKey)) :
    rawMove u.net (labelKey u) e (push (labelKey r f.negativeId .dupNeg) b ctx) =
      (.follow (.port (f.before.nextId+2) (b.toNat+1)),ctx) := by
  have labels := NativeLamCopyPorts.installed_labels edge act
    (reference_compiled_wellFormed closed pre) b
  have keys := NativeLamCopyKeys.front_keys_of_steps closed pre edge act
  simpa only [rawMove,entry,labels.2.1,Option.map_some,keys.1,branch_slot] using
    NativeAnnCorridor.exit (labelKey r f.negativeId .dupNeg) b (f.before.nextId+2) ctx

/-- The selected auxiliary reaches the binder of exactly the lambda whose
body pushed b. The key stack is unchanged at this syntax layer. -/
theorem selected_binder (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (b : Bool) (ctx : Context (Option ForkKey)) :
    rawMove u.net (labelKey u) (.port (f.before.nextId+2) (b.toNat+1)) ctx =
      (.binder (f.before.nextId+b.toNat),ctx) := by
  have wf := reference_compiled_wellFormed closed pre
  have mate := NativeLamCopyPorts.reverse_binder_mate edge act wf b
  have labels := NativeLamCopyPorts.installed_labels edge act wf b
  simp only [rawMove,mate,labels.1,Option.map_some]
  rfl

/-- The actual two-step binder corridor produces the selected owner's exact
position lookup, including absent or ambiguous-owner failure. -/
theorem binder_read (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (entry : Readback.mate u.net e = some (.port (f.before.nextId+2) 0))
    (b : Bool) (ctx : Context (Option ForkKey)) (fuel : Nat) (env : List Nat) :
    rawRead u.net (labelKey u) (fuel+2) env
        (push (labelKey r f.negativeId .dupNeg) b ctx) e =
      (match NativeBalancedFanRead.positions env (f.before.nextId+b.toNat) with
        | [i] => some (.var i) | _ => none) := by
  simp only [rawRead,NativeBalancedFanRead.decode.eq_2,
    binder_exit closed pre edge act entry b ctx,selected_binder closed pre edge act b ctx]
  rfl

private theorem old_lambda_label (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) :
    Readback.label r.net f.positiveId = some .lam := by
  have tag : f.action.positive = .lam := congrArg Action.positive act
  have live : (f.positiveId,.lam) ∈ r.net.nodes := by
    cases edge with
    | fire active rule => exact tag ▸ active.2.1
  exact ReadbackSockets.label_of_mem (FanNativeWires.Regular.of_wellFormed wf) live

/-- Local old/new binder comparison preserves the exact de Bruijn index.
The environment relation is branch-specific; this is not a theorem about
whole lambda-copy readback or about transport through the copied body. -/
theorem binder_compare (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (oldEntry : Readback.mate r.net e = some (.port f.positiveId 1))
    (newEntry : Readback.mate u.net e' = some (.port (f.before.nextId+2) 0))
    (b : Bool) (ctx : Context (Option ForkKey))
    (related : IndexedOwner f.positiveId (f.before.nextId+b.toNat) env env')
    (oldFuel newFuel : Nat) :
    rawRead r.net (labelKey r) (oldFuel+1) env ctx e =
      rawRead u.net (labelKey u) (newFuel+2) env'
        (push (labelKey r f.negativeId .dupNeg) b ctx) e' := by
  rw [binder_read closed pre edge act newEntry b ctx newFuel env']
  have label := old_lambda_label edge act (reference_compiled_wellFormed closed pre)
  have move : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,ctx) := by
    simp only [rawMove,oldEntry,label,Option.map_some]
    rfl
  simp only [rawRead,NativeBalancedFanRead.decode.eq_2,move,
    NativeLamCopyEnvironment.positions_eq related]
  rfl

end S8S10.PortOrigin.NativeLamCopyLocalRead
