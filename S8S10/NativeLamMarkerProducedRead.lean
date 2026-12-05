import S8S10.NativeLamMarkerProductionWitness
import S8S10.NativeLamMarkerKeyProduction
import S8S10.NativeLamMarkerApplication
import S8S10.NativeAppCopySurvivingCorridor

/-! Feed producer-generated/surviving physical branches and actual key
inheritance back into the marked-path leaf proof used by the root transfer. -/
namespace S8S10.PortOrigin.NativeLamMarkerProducedRead

open NativeLamBalancedFrontWitness
open NativeLamMarkerWitness
open NativeLamMarkerApplication (frames)
open NativeBalancedFanRead (rawMove)
open NativeRetainedFanNames (labelKey)
open NativeLamFanTrace (Events)
open FanContext (Context push)

/-- Both restoring pushes use the branch of their actual producer-generated
wire and the key inherited along the real birth/survival chain. No leaf
stack equation or successful read is used to establish either move. -/
theorem produced_pushes (b : Bool) (ctx : Context Key) :
    move (.port (18+b.toNat) 2) ctx =
      (.follow (.port 21 0),push (some requestKey) b ctx) ∧
    move (.port (22+b.toNat) 1) ctx =
      (.follow (.port 24 0),push (some requestKey) b ctx) := by
  obtain ⟨_,_,first,_,last⟩ := NativeLamMarkerProductionWitness.produced_mates b
  obtain ⟨_,_,key21,key24,_⟩ := NativeLamMarkerKeyProduction.produced_key_names
  have label21 : Readback.label s5.net 21 = some .dupNeg := rfl
  have label24 : Readback.label s5.net 24 = some .dupNeg := rfl
  constructor
  · change rawMove s5.net (labelKey s5) _ ctx = _
    simp only [rawMove,first,label21,Option.map_some,key21]
    cases b <;> rfl
  · change rawMove s5.net (labelKey s5) _ ctx = _
    simp only [rawMove,last,label24,Option.map_some,key24]
    cases b <;> rfl

/-- Reconstruct the same real event path using the two derived restoration
moves above; its Marked proof remains the structural two-restore grammar. -/
theorem produced_events (b : Bool) (ctx : Context Key) :
    Events s5.net (labelKey s5) (some requestKey)
      (bodyPoint b ctx) [18+b.toNat] (word b) (binderPoint b ctx) := by
  obtain ⟨first,last⟩ := produced_pushes b ctx
  cases b
  · refine .follow (outer_pop false ctx) ?_
    refine .app_arg rfl ?_
    refine .lam (owners := []) rfl ?_
    refine .follow first ?_
    refine .follow (local_pop false ctx) ?_
    refine .app_arg rfl ?_
    exact .follow last .refl
  · refine .follow (outer_pop true ctx) ?_
    refine .app_arg rfl ?_
    refine .lam (owners := []) rfl ?_
    refine .follow first ?_
    refine .follow (local_pop true ctx) ?_
    refine .app_arg rfl ?_
    exact .follow last .refl

/-- The copied-binder leaf condition follows from the old root success,
produced physical branches, inherited keys, and the finite marked word. -/
theorem leaf_checked (b : Bool) (ctx : Context Key) :
    NativeLamDynamicCheck.Check s5 f5 1 (frames b) (binderPoint b ctx).cursor := by
  obtain ⟨fuel,term,hit⟩ := body_readable b ctx
  have result := NativeLamMarkerScope.restored_leaf
    (f := f5) (before := [(18+b.toNat,18+b.toNat)]) (after := [(10+b.toNat,10+b.toNat)])
    (produced_events b ctx) rfl rfl hit (copied_binder _) (word_marked b)
    (by simp [bodyPoint,FanContext.push]; rfl)
  exact result.2.2.1

/-- The last producer restoration remains an actual path after firing the
pending target LAM copy. Its support is disjoint from that real contraction;
this instantiates finite-history restoration on a nonempty actual delay. -/
theorem restoration_survives_target (b : Bool) (ctx : Context Key) (env : List Nat) :
    NativeLamReadTrace.Trace (rawMove s6.net (labelKey s6))
      ⟨env,(.port 21 0,push (some requestKey) b ctx)⟩ []
      ⟨env,(.port 24 0,push (some requestKey) b ctx)⟩ := by
  have pre4 : Schedule.Steps (RefStep oracle) 4 (refInit (fun _ => true) source) s4 :=
    .cons ⟨f0,fire0⟩ (.cons ⟨f1,fire1⟩ (.cons ⟨f2,fire2⟩ (.cons ⟨f3,fire3⟩ .nil)))
  have key20 : labelKey s4 20 .dupPos = some requestKey :=
    NativeLamMarkerKeyProduction.lam3_keys.1.trans
      (NativeLamMarkerKeyProduction.app2_keys.1.trans
        (NativeLamMarkerKeyProduction.lam1_keys.1.trans NativeLamMarkerKeyProduction.entry_key))
  apply NativeAppCopySurvivingCorridor.restoring_trace (tail := ctx (some requestKey)) closed pre4 fire4 rfl
    (.cons fire5 .nil) (PassiveReadNormal.mate_wire principal_mates.1)
  · intro frame member
    obtain rfl := List.mem_singleton.mp member
    constructor
    · unfold Endpoint.away
      decide +kernel
    · intro n inside
      change n ∈ [22+b.toNat,24,25] at inside
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl | rfl
      · cases b <;> decide +kernel
      · decide +kernel
      · decide +kernel
  · change push (some requestKey) b ctx (labelKey s4 20 .dupPos) = _
    simp only [key20,FanContext.push,ite_true]

end S8S10.PortOrigin.NativeLamMarkerProducedRead
