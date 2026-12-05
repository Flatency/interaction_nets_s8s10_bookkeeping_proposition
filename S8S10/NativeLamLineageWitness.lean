import S8S10.NativeAppLamAncestry
import S8S10.NativeLamBalancedFrontWitness

/-! A nonempty actual APP/LAM lineage in the existing complex compiled
fixture, before its next APP-copy. Geometry and keys come from the generic
producer theorem; the later s5 whole-body prefix result remains independent. -/
namespace S8S10.PortOrigin.NativeLamLineageWitness

open NativeAppLamAncestry
open NativeLamBalancedFrontWitness
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove)
open NativeLamFanEvents (eventAt)
open NativeLamFanTrace (Events)
open FanContext (Context push)

private theorem before_app : Schedule.Steps (RefStep oracle) 2
    (refInit (fun _ => true) source) s2 :=
  .cons ⟨f0,fire0⟩ (.cons ⟨f1,fire1⟩ .nil)
private theorem after_chain : Schedule.Steps (RefStep oracle) 4
    (refInit (fun _ => true) source) s4 :=
  (before_app.snoc ⟨f2,fire2⟩).snoc ⟨f3,fire3⟩

/-- The real LAM-copy consumes exactly the preceding APP's negative front. -/
theorem real_chain : Chain oracle s3 16 [f3] s4 21 := .snoc .nil fire3 rfl rfl

/-- Branch identity and actual terminal/result key equality are conclusions
of one APP birth followed by the nonempty actual terminal-front chain. -/
theorem real_geometry (b : Bool) :
    Corridor s4 (14+b.toNat) 17 21 b [18+b.toNat] ∧
    labelKey s4 21 .dupNeg = labelKey s4 17 .dupPos :=
  installed_chain closed before_app fire2 rfl real_chain b

/-- Both remaining spine inspections are fixed by the physical lineage:
the only ordinary successor is the copied lambda body, then its matching
negative auxiliary pushes b. There is no interior second positive pop. -/
theorem real_spine_layers (b : Bool) (ctx : Context Key) :
    rawMove s4.net (labelKey s4) (.port (14+b.toNat) 1) ctx =
      (.abstraction (18+b.toNat),ctx) ∧
    eventAt s4.net (labelKey s4) (labelKey s4 21 .dupNeg) (.port (14+b.toNat) 1) = .idle ∧
    rawMove s4.net (labelKey s4) (.port (18+b.toNat) 2) ctx =
      (.follow (.port 21 0),push (labelKey s4 21 .dupNeg) b ctx) ∧
    eventAt s4.net (labelKey s4) (labelKey s4 21 .dupNeg) (.port (18+b.toNat) 2) = .push b := by
  have wf := reference_compiled_wellFormed closed after_chain
  rcases (real_geometry b).1.spine.next wf ctx with
    short | ⟨n,rest,shape,layer,event,tail⟩
  · cases short.1
  · obtain ⟨rfl,rfl⟩ := List.cons.inj shape
    rcases tail.next wf ctx with last | ⟨n,rest,bad,_,_,_⟩
    · exact ⟨layer,event,last.2.1,last.2.2⟩
    · cases bad

/-- The entrance is the actual s4 wire at 6:2; branch and older stack are
arbitrary as stated. The actual pop / APP.arg / lambda / push restores the whole incoming context;
no final head or successful target read is an assumption. -/
theorem real_restoration (b : Bool) (ctx : Context Key)
    (top : ctx (labelKey s4 17 .dupPos) = b::tail) (env : List Nat) :
    Events s4.net (labelKey s4) (labelKey s4 17 .dupPos)
      ⟨env,(.port 6 2,ctx)⟩ [18+b.toNat] [.pop,.idle,.idle,.push b]
      ⟨(18+b.toNat)::env,(.port 21 0,ctx)⟩ := by
  exact restoring_events closed before_app fire2 rfl real_chain
    (by unfold Net.HasWire; decide +kernel) ctx top env

end S8S10.PortOrigin.NativeLamLineageWitness
