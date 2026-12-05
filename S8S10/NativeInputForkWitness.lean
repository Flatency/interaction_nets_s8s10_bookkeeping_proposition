import S8S10.NativeInputForkBridge

namespace S8S10.PortOrigin.NativeInputForkWitness

open Schedule (Trace)
open SourceTableSemantics (Fires)
open NativeInputForkBridge
open RepeatedTrace (canonical initial placement)
open RepeatedSource (source)

def frames := canonical.past.reverse

theorem closed : source.Closed :=
  (no_unresolved_iff_closed placement source).mp (by decide +kernel)

theorem native_prefix (o : Oracle) : Trace (RefFire o) frames initial canonical := by
  obtain ⟨fs,path,_⟩ := (RepeatedTrace.canonical_reachable o).labels
  have log : canonical.past = fs.reverse := by
    simpa [initial] using FixedReference.past_of_trace path
  have same : frames = fs := by simp [frames,log]
  exact same.symm ▸ path

private theorem off : ∀ f ∈ frames, f.action.pairing = none := by
  have checked : frames.all (fun f => f.action.pairing.isNone) = true := by decide +kernel
  intro f mem
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp checked f mem)

private theorem permit_nonfan (run : Trace (RefFire o) fs r u)
    (plain : ∀ f ∈ fs, f.action.pairing = none) : Trace (Fires R source) fs r u := by
  induction run with
  | nil => exact .nil
  | cons fire _ ih =>
    refine .cons (SourceTableSemantics.of_justified fire ?_) (ih (fun f mem => plain f (.tail _ mem)))
    intro b bit
    rw [plain _ (.head _)] at bit
    cases bit

/-- All eight preceding steps are genuinely public for any reader, because
none asks for a fan pairing. This does not license the following COMM. -/
theorem public_prefix : Trace (Fires R source) frames initial canonical :=
  permit_nonfan (native_prefix (fun _ _ _ => false)) off

theorem original : (15,Tag.dupNeg) ∈ (compileRoot placement source).nodes := by decide +kernel

theorem untouched : Untouched 15 frames := by
  unfold Untouched
  decide +kernel

def frame := frameOf (fun _ _ _ => false) canonical 28 15 .dupPos .dupNeg

def after : RefState :=
  ⟨contract nativeSignature canonical.net 28 15 .dupPos .dupNeg
    ((nativeRhs false .dupPos .dupNeg).getD default),frame :: canonical.past⟩

theorem native_comm : RefFire (fun _ _ _ => false) canonical frame after :=
  RefFire.fire RepeatedTrace.simultaneous_meetings.1 rfl

theorem actual_compiled : Schedule.Steps (RefStep (fun _ _ _ => false)) 9
    (refInit placement source) after :=
  (RepeatedTrace.canonical_reachable (fun _ _ _ => false)).snoc ⟨_,native_comm⟩

/-- A non-D0, actually reachable COMM with its semantic gate derived from
its unchanged compiler fork; no public permission for this edge is claimed. -/
theorem gate : NativeFanPublicTrace.Gate canonical frame :=
  gate_comm closed (public_prefix (R := fun _ _ _ _ _ _ => False)) original untouched rfl

theorem input_key : ∃ name,
    CompiledSiteNames.seed (SourcePlacementRecovery.placement initial) source 15 .dupNeg = some name ∧
    NativeRetainedFanNames.key canonical 15 .dupNeg = some (.input name) :=
  public_input_key closed (public_prefix (R := fun _ _ _ _ _ _ => False)) original untouched

/-- The original source-use lists are still the actual negative request,
not merely lists belonging to an unrelated source descriptor. -/
theorem source_groups : ∃ q,
    ResidualRequests.requestAt canonical 15 = some (ResidualRequests.Descriptor.initial q) ∧
    q.left = [RepeatedSource.siteX false] ∧ q.right = [RepeatedSource.siteX true] := by
  obtain ⟨q,look,request,_⟩ := public_request closed
    (public_prefix (R := fun _ _ _ _ _ _ => False)) original untouched
  have concrete : SourceForkRequests.lookup placement source 15 = some
      ⟨RepeatedSource.sharedInnerCut ++ [.fn],RepeatedSource.siteX true,
        [RepeatedSource.siteX false],[RepeatedSource.siteX true]⟩ := by decide +kernel
  cases Option.some.inj (look.symm.trans concrete)
  exact ⟨_,request,rfl,rfl⟩

theorem row_keys_distinct :
    NativeRetainedFanNames.key after frame.before.nextId .dupNeg ≠
      NativeRetainedFanNames.key after (frame.before.nextId + 1) .dupNeg := by decide +kernel

/-- A real projection obstruction after the nine-step native run: two live
negative rows have identical original source-use lists but distinct actual
keys. They are not claimed to be opposite principals of an ANN meeting,
and the preceding COMM's public permission remains unproved. -/
theorem same_source_groups_distinct_keys : ∃ left right,
    (frame.before.nextId,Tag.dupNeg) ∈ after.net.nodes ∧
    (frame.before.nextId + 1,Tag.dupNeg) ∈ after.net.nodes ∧
    ResidualRequests.requestAt after frame.before.nextId = some left ∧
    ResidualRequests.requestAt after (frame.before.nextId + 1) = some right ∧
    left.base.left = right.base.left ∧ left.base.right = right.base.right ∧
    NativeRetainedFanNames.key after frame.before.nextId .dupNeg ≠
      NativeRetainedFanNames.key after (frame.before.nextId + 1) .dupNeg := by
  obtain ⟨p,n,_,_,rows,_⟩ := NativeResidualRequests.comm_rows closed
    (RepeatedTrace.canonical_reachable (fun _ _ _ => false)) native_comm rfl
  refine ⟨p.copied n false,p.copied n true,(rows false).1,(rows true).1,
    (rows false).2,(rows true).2,?_,?_,row_keys_distinct⟩
  all_goals cases bit : n.front <;> simp [ResidualRequests.Descriptor.copied,bit]

/-- The exact remaining obligation for any selected public reader is its
permission of this edge; the semantic key condition needs no further proof. -/
theorem permitted_root_equiv (permission : Fires R source canonical frame after)
    (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    NativeCommReachableRoot.Reads canonical ctx term ↔ NativeCommReachableRoot.Reads after ctx term :=
  root_equiv_comm closed public_prefix permission original untouched rfl ctx

/-- A raw reachable/gated edge is not itself public permission. The empty
reader accepts the whole prefix above but cannot accept this fan edge. -/
theorem empty_reader_denies : ¬ Fires (fun _ _ _ _ _ _ => False) source canonical frame after := by
  intro edge
  obtain ⟨_,_,impossible,_⟩ := edge.2 false rfl
  exact impossible

end S8S10.PortOrigin.NativeInputForkWitness
