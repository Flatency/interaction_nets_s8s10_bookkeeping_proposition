import S8S10.NativeKeyedPublicEndpoint
import S8S10.NativeLamMarkerRoot

/-! Public dispatcher client for the actual nested marker-restoration
lambda copy. Readiness comes from the original two physical body paths. -/
namespace S8S10.PortOrigin.NativeKeyedPublicMarkerRoot
open NativeLamBalancedFrontWitness
open NativeLamMarkerWitness (f5 s6 fire5)
open NativeKeyedPublicEndpoint (Ready)
open NativeCommReachableRoot (Reads)
open SourceTableSemantics (Reader Fires)
open Schedule (Trace Steps)

private theorem nonfan (edge : RefFire o r f s) (no : f.action.pairing = none) :
    Fires R source r f s :=
  SourceTableSemantics.of_justified edge (by intro bit selected; rw [no] at selected; cases selected)

theorem prefix_public (R : Reader) : Trace (Fires R source) [f0,f1,f2,f3,f4] s0 s5 :=
  .cons (nonfan fire0 rfl) (.cons (nonfan fire1 rfl) (.cons (nonfan fire2 rfl)
    (.cons (nonfan fire3 rfl) (.cons (nonfan fire4 rfl) .nil))))

theorem marked_copy_public (R : Reader) : Fires R source s5 f5 s6 :=
  nonfan fire5 rfl

theorem last_ready : Ready s5 f5 := by
  constructor
  · intro no
    cases no
  · intro _ term seen
    obtain ⟨_,old⟩ := seen
    have same := NativeKeyedOrdinaryRead.decode_unique old (root_read (fun _ => []))
    subst term
    exact ⟨13,root_read (fun _ => []),NativeLamMarkerRoot.root_checked (fun _ => [])⟩
  · intro no
    cases no

theorem dispatcher (R : Reader) :
    ∃ count out, Steps Term.Beta count (.app operand operand) out ∧ Reads s6 (fun _ => []) out :=
  NativeKeyedPublicEndpoint.step closed (prefix_public R) (marked_copy_public R) last_ready
    ⟨13,root_read (fun _ => [])⟩

theorem preserves (R : Reader) :
    Fires R source s5 f5 s6 ∧ Reads s6 (fun _ => []) (.app operand operand) :=
  ⟨marked_copy_public R, NativeLamMarkerRoot.root_transferred (fun _ => [])⟩

end S8S10.PortOrigin.NativeKeyedPublicMarkerRoot
