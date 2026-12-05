import S8S10.NativeLamNonfrontWitness
import S8S10.NativeLamReadTrace
import S8S10.NativeLamFanTrace
import S8S10.NativeLamNonfrontRead

/-! The actual delta-delta copy queries the copied binder on all four
root-to-variable paths. Only its existing compiled frames and old moves
are reused here; no old Body certificate or successful post-copy read is
an input to the new root transfer. -/
namespace S8S10.PortOrigin.NativeLamNonfrontBoundaryWitness

open NativeLamFanBodyWitness (s1 s2 f1 copiedTerm closed pre fire1 copy_action)
open NativeLamNonfrontWitness (requestKey request_record request_decoded)
open NativeRetainedFanNames (record labelKey)
open NativeBalancedFanRead (rawRead rawMove)
open NativeRelationalRead (Point)
open NativeLamReadTrace (Trace)
open LampingReadbackConstruction (ForkKey fork)
open FanContext (Context push)

abbrev Key := Option ForkKey

def rootPoint (ctx : Context Key) : Point Key := ⟨[],(.pin 0,ctx)⟩
def binderPoint (b c : Bool) (ctx : Context Key) : Point Key :=
  ⟨[5],(.port 7 0,push (labelKey s1 7 .dupNeg) c (push (some requestKey) b ctx))⟩

/-- The actual retained request still decodes to a non-front input fork. -/
theorem actual_nonfront : (record s1 f1.negativeId .dupNeg).bind fork =
    some (requestKey,false) := request_decoded

/-- One demand layer, one outer APP layer, and the old five-layer branch
read compute the complete old root, for every incoming fan context. -/
theorem old_root (ctx : Context Key) :
    rawRead s1.net (labelKey s1) 7 [] ctx (.pin 0) =
      some (.app copiedTerm copiedTerm) := rfl

private theorem branch_trace (b c : Bool) (ctx : Context Key) :
    Trace (rawMove s1.net (labelKey s1)) ⟨[],(.port 3 b.toNat,ctx)⟩
      [5] (binderPoint b c ctx) := by
  refine .follow (NativeLamNonfrontWitness.entry_layers b ctx).1 ?_
  refine .lam (owners := []) (NativeLamNonfrontWitness.entry_layers b ctx).2 ?_
  cases c
  · refine .app_fn rfl ?_
    exact .follow (e := .port 7 0) (ctx := _) rfl .refl
  · refine .app_arg rfl ?_
    exact .follow (e := .port 7 0) (ctx := _) rfl .refl

/-- Both outer copy entrances and both internal application children are
actual old recursive paths to the copied binder, not arbitrary local states. -/
theorem copied_binder_trace (b c : Bool) (ctx : Context Key) :
    Trace (rawMove s1.net (labelKey s1)) (rootPoint ctx) [5] (binderPoint b c ctx) := by
  refine .follow (e := .port 0 0) (ctx := ctx) rfl ?_
  cases b
  · exact .app_fn rfl (branch_trace false c ctx)
  · exact .app_arg rfl (branch_trace true c ctx)

/-- The same physical terminal really inspects the active copied owner's
binding port, and reads that owner at de Bruijn index zero. -/
theorem copied_binder_terminal (b c : Bool) (ctx : Context Key) :
    Readback.mate s1.net (binderPoint b c ctx).cursor.1 = some (.port f1.positiveId 1) ∧
    rawMove s1.net (labelKey s1) (binderPoint b c ctx).cursor.1
      (binderPoint b c ctx).cursor.2 = (.binder f1.positiveId,(binderPoint b c ctx).cursor.2) ∧
    rawRead s1.net (labelKey s1) 1 (binderPoint b c ctx).env
      (binderPoint b c ctx).cursor.2 (binderPoint b c ctx).cursor.1 = some (.var 0) :=
  ⟨rfl,rfl,rfl⟩

/-- The final request head is inherited from the real source producer.
Isolation of the non-front request proves that internal fan 7 cannot edit
that key; no precomputed fixture key inequality is used. -/
theorem source_derived_leaf_head (b c : Bool) (ctx : Context Key) :
    (binderPoint b c ctx).cursor.2 (some requestKey) = b :: ctx (some requestKey) := by
  have apart := NativeLamNonfrontKeys.other_labelKey_ne
    (kind := Tag.dupNeg) (peer := 7) (q := requestKey) request_record rfl (by decide +kernel)
  simp only [binderPoint,FanContext.push,if_neg (Ne.symm apart),ite_true]

/-- Extract the whole actual path's events. Its final request bit agrees
with the branch which entered the copied lexical frame, for all four paths.
This complete word adds the entry bit; it is not asserted to be balanced. -/
theorem whole_word_match (b c : Bool) (ctx : Context Key) :
    ∃ word, NativeLamFanTrace.Events s1.net (labelKey s1) (some requestKey)
      (rootPoint ctx) [5] word (binderPoint b c ctx) ∧
      NativeLamFanWord.run word (ctx (some requestKey)) =
        some (b :: ctx (some requestKey)) := by
  obtain ⟨word,path⟩ := NativeLamFanTrace.extract (some requestKey) (copied_binder_trace b c ctx)
  refine ⟨word,path,?_⟩
  exact path.effect.trans (congrArg some (source_derived_leaf_head b c ctx))

/-- The same real request auxiliary is installed at fresh lambda branch b.
Both old and new singleton lexical frames select their binder at index zero. -/
theorem paired_entry (b : Bool) :
    Readback.mate s2.net (.port 3 b.toNat) = some (.port (f1.before.nextId+b.toNat) 0) ∧
    NativeBalancedFanRead.positions [5] f1.positiveId = [0] ∧
    NativeBalancedFanRead.positions [f1.before.nextId+b.toNat] (f1.before.nextId+b.toNat) = [0] := by
  refine ⟨NativeLamIdentityPorts.branch_entry_mate fire1 copy_action
    (reference_compiled_wellFormed closed pre) b (NativeLamFanBodyWitness.entry b)
    (NativeLamFanBodyWitness.exterior b),rfl,?_⟩
  cases b <;> rfl

/-- The actual non-front request transports the complete old root read.
All four variable leaves query the copied owner, yet no leaf predicate,
Shape, dynamic Check, frame relation or new path is supplied. -/
theorem root_transferred (ctx : Context Key) :
    ∃ fuel, rawRead s2.net (labelKey s2) fuel [] ctx (.pin 0) =
      some (.app copiedTerm copiedTerm) :=
  NativeLamNonfrontRead.boundary_forward closed pre fire1 copy_action
    request_record rfl (old_root ctx)

end S8S10.PortOrigin.NativeLamNonfrontBoundaryWitness
