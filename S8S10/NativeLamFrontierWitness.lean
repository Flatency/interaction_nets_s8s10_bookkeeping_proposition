import S8S10.NativeLamFrontierComposition
import S8S10.NativeAppLamCopyPorts
import S8S10.NativeLamMarkerKeyProduction

/-! A regression using the general physical-prefix/frontier splice at the
actual second lambda copy of the closed, nested front-request fixture. -/
namespace S8S10.PortOrigin.NativeLamFrontierWitness

open NativeLamBalancedFrontWitness
open NativeLamMarkerKeyProduction
open NativeBalancedFanRead (rawMove action setStack)
open NativeRetainedFanNames (labelKey)
open NativeRelationalRead (Point)
open NativeLamFanEvents (Event eventAt slotEvent)
open NativeLamFanTrace (Events)
open NativeLamEventSurvival (Clear Guarded)
open NativeLamFanWord (Marked Balanced)
open FanContext (Context push)

private theorem prefix1 : Schedule.Steps (RefStep oracle) 1 (refInit (fun _ => true) source) s1 :=
  .cons ⟨f0,fire0⟩ .nil
private theorem prefix2 : Schedule.Steps (RefStep oracle) 2 (refInit (fun _ => true) source) s2 :=
  prefix1.snoc ⟨f1,fire1⟩
private theorem prefix3 : Schedule.Steps (RefStep oracle) 3 (refInit (fun _ => true) source) s3 :=
  prefix2.snoc ⟨f2,fire2⟩

/-- Names come from the actual two producer births, not terminal s5 keys. -/
theorem request_key : labelKey s3 16 .dupNeg = some requestKey :=
  app2_keys.1.trans (lam1_keys.1.trans entry_key)

theorem result_key : labelKey s3 17 .dupPos = some requestKey :=
  app2_keys.2.trans (lam1_keys.1.trans entry_key)

def startPoint (env : List Nat) (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨env,(.port 6 2,push (some requestKey) b ctx)⟩
def joinPoint (env : List Nat) (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨env,(.port (14+b.toNat) 1,ctx)⟩

private theorem pop_push (b : Bool) (ctx : Context Key) :
    setStack (push (some requestKey) b ctx) (some requestKey) (ctx (some requestKey)) = ctx := by
  funext key
  by_cases same : key = some requestKey <;> simp [setStack,push,same]

/-- The pop is proved in s3, before the lambda copy being tested. -/
theorem old_pop (b : Bool) (ctx : Context Key) :
    rawMove s3.net (labelKey s3) (.port 6 2) (push (some requestKey) b ctx) =
      (.follow (.port 17 (b.toNat+1)),ctx) := by
  have mate : Readback.mate s3.net (.port 6 2) = some (.port 17 0) := rfl
  have label : Readback.label s3.net 17 = some .dupPos := rfl
  have layer : rawMove s3.net (labelKey s3) (.port 6 2) (push (some requestKey) b ctx) =
      (.follow (.port 17 (b.toNat+1)),
        setStack (push (some requestKey) b ctx) (some requestKey) (ctx (some requestKey))) := by
    cases b <;> simp only [rawMove,mate,label,Option.map_some,result_key,action,push] <;> rfl
  simpa only [pop_push] using layer

/-- Both actually inspected prefix layers avoid f3's consumed owners 8/16.
The final APP argument is not inspected by this prefix. -/
theorem prefix_guarded (env : List Nat) (b : Bool) (ctx : Context Key) :
    Guarded s3 f3 (labelKey s3 f3.negativeId .dupNeg)
      (startPoint env b ctx) [] [.pop,.idle] (joinPoint env b ctx) := by
  have wf2 := reference_compiled_wellFormed closed prefix2
  obtain ⟨appAway,posAway⟩ := NativeAppLamCopyPorts.no_collisions fire2 rfl fire3 rfl wf2 b
  have appMate := (NativeAppCopyPorts.branch_mates fire2 rfl wf2 b).1
  have appLabel := (NativeAppCopyPorts.installed_labels fire2 rfl wf2 b).1
  change Readback.mate s3.net (.port 17 (b.toNat+1)) = some (.port (14+b.toNat) 2) at appMate
  change Readback.label s3.net (14+b.toNat) = some .app at appLabel
  have popClear : Clear s3 f3 (.port 6 2) := by
    exact ⟨by change 6 ≠ 8 ∧ 6 ≠ 16; decide,17,0,.dupPos,rfl,rfl,by decide,by decide⟩
  have appClear : Clear s3 f3 (.port 17 (b.toNat+1)) :=
    ⟨posAway,14+b.toNat,2,.app,appMate,appLabel,appAway⟩
  have app := (NativeAppCopyPorts.argument_layers fire2 rfl wf2 b ctx).1
  have popEvent : eventAt s3.net (labelKey s3) (some requestKey) (.port 6 2) = .pop := by
    have mate : Readback.mate s3.net (.port 6 2) = some (.port 17 0) := rfl
    have label : Readback.label s3.net 17 = some .dupPos := rfl
    simp [eventAt,mate,label,result_key,slotEvent]
  have appEvent : eventAt s3.net (labelKey s3) (some requestKey)
      (.port 17 (b.toNat+1)) = .idle := by
    simp [eventAt,appMate,appLabel,slotEvent]
  have tail : Guarded s3 f3 (some requestKey)
      ⟨env,(.port 17 (b.toNat+1),ctx)⟩ [] [.idle] (joinPoint env b ctx) := by
    simpa only [appEvent] using Guarded.app_arg (target := some requestKey)
      (p := (⟨env,(.port 17 (b.toNat+1),ctx)⟩ : Point Key)) appClear app Guarded.refl
  have path := Guarded.follow (p := startPoint env b ctx) popClear (old_pop b ctx) tail
  change Guarded s3 f3 (labelKey s3 16 .dupNeg) _ _ _ _
  simpa only [request_key,startPoint,popEvent] using path

/-- The terminal wire is the actual first APP-copy argument wire. -/
theorem frontier_entry (env : List Nat) (b : Bool) (ctx : Context Key) :
    s3.net.HasWire (joinPoint env b ctx).cursor.1 (.port f3.negativeId (b.toNat+1)) :=
  (NativeAppCopyPorts.installed_wires fire2 rfl b).1

/-- Its exterior guard is automatic from actual APP and active LAM tags. -/
theorem frontier_away (env : List Nat) (b : Bool) (ctx : Context Key) :
    (joinPoint env b ctx).cursor.1.away f3.positiveId f3.negativeId :=
  (NativeAppLamCopyPorts.no_collisions fire2 rfl fire3 rfl
    (reference_compiled_wellFormed closed prefix2) b).1

/-- The prefix consumes the marker, crosses an ordinary APP layer, and
restores that same selected bit at the old frontier. -/
theorem old_marked (b : Bool) : Marked b ([.pop,.idle] ++ [.push b]) :=
  .restore (Balanced.idle Balanced.nil)

/-- This regression invokes the marked-prefix splice theorem, which derives
nonemptiness and the terminal exterior guard itself. The old request
push/owner-8 path becomes a fresh-owner path followed by the same-key push,
with arbitrary incoming environment and complete context. -/
theorem splice_events (env : List Nat) (b : Bool) (ctx : Context Key) :
    Events s3.net (labelKey s3) (some requestKey) (startPoint env b ctx)
      [8] [.pop,.idle,.push b,.idle]
      ⟨8::env,(.port 8 2,push (some requestKey) b ctx)⟩ ∧
    Events s4.net (labelKey s4) (some requestKey) (startPoint env b ctx)
      [18+b.toNat] [.pop,.idle,.idle,.push b]
      ⟨(18+b.toNat)::env,(.port 21 0,push (some requestKey) b ctx)⟩ ∧
    Marked b [.pop,.idle,.push b,.idle] ∧ Marked b [.pop,.idle,.idle,.push b] := by
  have spliced := NativeLamFrontierComposition.splice_marked closed prefix3 fire3 rfl
    (prefix_guarded env b ctx) b (frontier_entry env b ctx) (old_marked b)
  have req : labelKey s3 f3.negativeId .dupNeg = some requestKey := request_key
  rw [req] at spliced
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [List.cons_append,List.nil_append,joinPoint] using spliced.1
  · simpa only [List.cons_append,List.nil_append,joinPoint] using spliced.2.1
  · exact spliced.2.2.1
  · exact spliced.2.2.2.1

end S8S10.PortOrigin.NativeLamFrontierWitness
