import S8S10.NativeLamSupplyFrame
import S8S10.NativeLamLineageWitness

/-! Same-producer supply/query in the actual s4 fixture, before APP-copy
 consumes binder front 20. LAM-copy f3 creates lambda 18+b, body front 21,
 and binder front 20. The queried owner is that new 18+b, not old owner 8
 or the distinct outer pending-copy owner 6. No new source is enumerated. -/
namespace S8S10.PortOrigin.NativeLamSupplyFrameWitness

open NativeLamBalancedFrontWitness (Key oracle source operand s3 s4 f0 f1 f2 f3
  fire0 fire1 fire2 fire3 closed requestKey rootPoint)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove rawRead)
open NativeRelationalRead (Point)
open NativeLamReadTrace (Trace)
open NativeLamFanTrace (Events)
open NativeLamFanWord (Balanced)
open FanContext (Context push)

abbrev q : Key := some requestKey
abbrev move := rawMove s4.net (labelKey s4)

def supplyPoint (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[18+b.toNat,6,10+b.toNat],(.port (18+b.toNat) 2,ctx)⟩
def queryPoint (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[18+b.toNat,6,10+b.toNat],(.port 9 0,push q b ctx)⟩

theorem pre3 : Schedule.Steps (RefStep oracle) 3
    (refInit (fun _ => true) source) s3 :=
  .cons ⟨f0,fire0⟩ (.cons ⟨f1,fire1⟩ (.cons ⟨f2,fire2⟩ .nil))

theorem root_to_supply (b : Bool) (ctx : Context Key) :
    Trace move (rootPoint ctx) [18+b.toNat,6,10+b.toNat] (supplyPoint b ctx) := by
  have pop : move (.port 6 2) (push q b ctx) =
      (.follow (.port 17 (b.toNat+1)),ctx) :=
    NativeLamBalancedFrontWitness.outer_pop b ctx
  refine .follow (e := .port 0 0) (ctx := ctx) rfl ?_
  cases b
  · refine .app_fn rfl ?_
    refine .lam (owners := [18,6]) rfl ?_
    refine .follow rfl ?_
    refine .lam (owners := [18]) rfl ?_
    refine .follow pop ?_
    exact .app_arg rfl (.lam (owners := []) rfl .refl)
  · refine .app_arg rfl ?_
    refine .lam (owners := [19,6]) rfl ?_
    refine .follow rfl ?_
    refine .lam (owners := [19]) rfl ?_
    refine .follow pop ?_
    exact .app_arg rfl (.lam (owners := []) rfl .refl)

/-- The new physical body supplier determines the newest lexical frame
through the generic closed-reachable LAM-copy scope theorem. -/
theorem supply_scope (b : Bool) (ctx : Context Key) :
    ∃ older, (supplyPoint b ctx).env = (18+b.toNat) :: older := by
  exact NativeLamBodyScope.root_supply_frame_of_steps closed pre3 fire3 rfl b
    (root_to_supply b ctx) (by cases b <;> rfl)

/-- Both keys come from this real f3 producer's retained records. -/
theorem producer_keys : labelKey s4 21 .dupNeg = q ∧ labelKey s4 20 .dupPos = q :=
  ⟨rfl,rfl⟩

/-- The actual supplying push and ordinary APP.fn descent reach this
same producer's positive binder front. The suffix contributes no lambda. -/
theorem supply_to_query (b : Bool) (ctx : Context Key) :
    Events s4.net (labelKey s4) q (supplyPoint b ctx) []
      [.push b,.idle] (queryPoint b ctx) := by
  cases b <;>
    exact .follow (NativeLamLineageWitness.real_spine_layers _ ctx).2.2.1
      (.app_fn rfl .refl)

theorem query_mate (b : Bool) (ctx : Context Key) :
    Readback.mate s4.net (queryPoint b ctx).cursor.1 = some (.port 20 0) := rfl

theorem balanced_suffix : Balanced [.idle] := .idle .nil

/-- Pop20 chooses the physically corresponding new binder 18+b, whose
unique occurrence in the actual environment is at de Bruijn index zero. -/
theorem query_read (b : Bool) (ctx : Context Key) :
    rawRead s4.net (labelKey s4) 2 (queryPoint b ctx).env
      (queryPoint b ctx).cursor.2 (queryPoint b ctx).cursor.1 = some (.var 0) := by
  cases b <;> rfl


/-- Instantiates the general same-producer theorem at both physical copies.
The old local read supplies singleton binding success and the theorem
identifies the actual body-front supplier with that binder's frame. -/
theorem exact_supply_lookup (b : Bool) (ctx : Context Key) :
    ∃ older, (supplyPoint b ctx).env = (18+b.toNat) :: older ∧
      NativeBalancedFanRead.positions (queryPoint b ctx).env (18+b.toNat) = [0] ∧
      rawRead s4.net (labelKey s4) 2 (queryPoint b ctx).env
        (queryPoint b ctx).cursor.2 (queryPoint b ctx).cursor.1 = some (.var 0) := by
  obtain ⟨older,frame,_,_,_,position,_⟩ :=
    NativeLamSupplyFrame.paired_lookup_of_success closed pre3 fire3 rfl b
      (root_to_supply b ctx) (by cases b <;> rfl)
      (supply_to_query b ctx) balanced_suffix (query_mate b ctx) (query_read b ctx)
  exact ⟨older,frame,position,query_read b ctx⟩

end S8S10.PortOrigin.NativeLamSupplyFrameWitness
