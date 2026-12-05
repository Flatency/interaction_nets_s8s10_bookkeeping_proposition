import S8S10.NativeLamRequestCut
import S8S10.NativeLamMarkerRoot
import S8S10.NativeLamBalancedFrontWitness
import S8S10.NativeLamMarkerWitness

/-! The actual balanced-front example instantiates first-request extraction.
Its guarded prefix is produced from successful old reading and the real
root-to-binder path, rather than supplied as a fixture premise. -/
namespace S8S10.PortOrigin.NativeLamRequestCutWitness

open NativeLamBalancedFrontWitness
open NativeLamMarkerWitness (f5 s6 fire5 copy_action)
open NativeLamRequestCut (Cut root_first_request)
open NativeBalancedFanRead (rawRead positions)
open NativeRetainedFanNames (labelKey)
open FanContext (Context push)
open NativeLamFanTrace (Events)

/-- The actual target still consumes lambda 6 and request 13; the next
allocated lambda owners are 26 and 27. -/
theorem target_ids : f5.positiveId = 6 ∧ f5.negativeId = 13 ∧ f5.before.nextId = 26 :=
  ⟨rfl,rfl,rfl⟩

/-- Both actual copied-binder branches yield a genuine first-request cut.
The exact terminal cursor and entered-owner word remain explicit. -/
theorem extracted_first_cut (b : Bool) (ctx : Context Key) :
    ∃ word, Nonempty (Cut s5 f5 (rootPoint ctx)
      [18+b.toNat,6,10+b.toNat] word (binderPoint b ctx)) := by
  obtain ⟨word,path⟩ := NativeLamFanTrace.extract
    (labelKey s5 f5.negativeId .dupNeg) (to_copied_binder b ctx)
  have terminal : NativeEventsFirstContact.Contact s5 f5 (binderPoint b ctx).cursor.1 :=
    ⟨6,1,principal_mates.2,Or.inl rfl⟩
  exact ⟨word,root_first_request closed pre5 fire5 copy_action path (root_read ctx) terminal⟩

/-- The derived cut supplies old-owner freshness. Actual allocation and
residency of the empty root environment then give both new direct binder
positions, without assuming any old/new index agreement. -/
theorem extracted_cut_positions (b : Bool) (ctx : Context Key) :
    ∃ word, ∃ cut : Cut s5 f5 (rootPoint ctx)
      [18+b.toNat,6,10+b.toNat] word (binderPoint b ctx),
      positions (6 :: cut.point.env) 6 = [0] ∧
      positions ((26+cut.branch.toNat) :: cut.point.env) (26+cut.branch.toNat) = [0] := by
  obtain ⟨word,⟨cut⟩⟩ := extracted_first_cut b ctx
  refine ⟨word,cut,?_⟩
  exact cut.enter_owner_positions (by intro n member; cases member) fire5 copy_action

/-- The extracted cut splices into an actual post-copy root prefix, ending
at the new body-front principal 29. No Marked premise is required. -/
theorem extracted_cut_splice (b : Bool) (ctx : Context Key) :
    ∃ word, ∃ cut : Cut s5 f5 (rootPoint ctx)
      [18+b.toNat,6,10+b.toNat] word (binderPoint b ctx),
      Events s6.net (labelKey s6) (labelKey s5 f5.negativeId .dupNeg)
        (rootPoint ctx) ((26+cut.branch.toNat)::cut.beforeOwners)
        (cut.beforeWord ++ [.idle,.push cut.branch])
        ⟨(26+cut.branch.toNat)::cut.point.env,
          (.port 29 0,push (labelKey s5 f5.negativeId .dupNeg)
            cut.branch cut.point.cursor.2)⟩ := by
  obtain ⟨word,⟨cut⟩⟩ := extracted_first_cut b ctx
  exact ⟨word,cut,(cut.splice closed pre5 fire5 copy_action).2⟩

/-- This complete-root regression invokes the previously established
root_transferred theorem. The cut splice above establishes a post-copy
prefix, and is not used to infer complete-root readability. -/
theorem complete_read_regression (ctx : Context Key) :
    ∃ fuel, rawRead s6.net (labelKey s6) fuel [] ctx (.pin 0) =
      some (.app operand operand) := NativeLamMarkerRoot.root_transferred ctx

end S8S10.PortOrigin.NativeLamRequestCutWitness
