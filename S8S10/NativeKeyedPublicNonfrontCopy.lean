import S8S10.NativeKeyedPublicEndpoint
import S8S10.NativeLamNonfrontBoundaryWitness
import S8S10.NativeLamRetainedBinderRead

namespace S8S10.PortOrigin.NativeKeyedPublicNonfrontCopy

open Schedule (Trace Steps)
open SourceTableSemantics (Reader Fires)
open NativeKeyedPublicEndpoint (Ready)
open NativeLamCopyPorts (lambdaCopy)
open NativeRetainedFanNames (labelKey record)
open NativeLamNonfrontRead (nonfront_check)
open NativeLamRetainedBinderRead (OnlyRetainedBinders)
open LampingReadbackConstruction (fork)
open NativeBalancedFanRead (rawRead)
open NativeCommReachableRoot (Reads)

/-- The actual public history supplies the native geometry. By hypothesis
a lambda copy is either a decoded non-front request or its finite old tree
only queries retained binders. The beta and fan conditions remain separate. -/
theorem ready (closed : source.Closed)
    (pre : Trace (Fires R source) prior (refInit A source) r)
    (edge : Fires R source r f s)
    (onlyLambda : f.action = lambdaCopy)
    (safe : (∃ tree q, record r f.negativeId .dupNeg = some tree ∧
        fork tree = some (q,false)) ∨
      (∀ fuel term, rawRead r.net (labelKey r) fuel [] (fun _ => []) (.pin 0) = some term →
        OnlyRetainedBinders r f fuel (.pin 0,fun _ => []))) :
    Ready r f := by
  constructor
  · intro h
    rw [onlyLambda] at h
    cases h
  · intro act term old
    obtain ⟨fuel,hit⟩ := old
    obtain ⟨_,native,fire⟩ := NativeFanPublicTrace.replay_edge pre edge
    refine ⟨fuel,hit,?_⟩
    rcases safe with ⟨tree,q,found,decoded⟩ | retained
    · exact nonfront_check fire act (reference_compiled_wellFormed closed native.steps)
        found decoded rfl .nil hit
    · exact NativeLamRetainedBinderRead.check_of_only_retained fire act
        (reference_compiled_wellFormed closed native.steps) rfl hit (retained _ _ hit)
  · intro h
    rw [onlyLambda] at h
    cases h

/-- On a public copy in either class, no other readiness conditions are
required. The dispatcher assigns zero source beta steps. -/
theorem step (closed : source.Closed)
    (pre : Trace (Fires R source) prior (refInit A source) r)
    (edge : Fires R source r f s) (act : f.action = lambdaCopy)
    (found : record r f.negativeId .dupNeg = some tree)
    (decoded : fork tree = some (q,false))
    (old : Reads r (fun _ => []) term) : Reads s (fun _ => []) term := by
  have h := ready closed pre edge (onlyLambda := act) (.inl ⟨tree,q,found,decoded⟩)
  obtain ⟨_,native,fire⟩ := NativeFanPublicTrace.replay_edge pre edge
  obtain ⟨_,hit,check⟩ := h.lambda act term old
  exact NativeLamDynamicRead.boundary_forward closed native.steps fire act hit check


namespace Regression

open NativeLamFanBodyWitness (s0 s1 s2 f0 f1 source copiedTerm closed fire0 fire1 copy_action)
open NativeLamNonfrontWitness (requestKey request_record)

private theorem no_report (edge : RefFire o r f s) (none : f.action.pairing = none) :
    Fires R t r f s :=
  SourceTableSemantics.of_justified edge (by intro bit selected; rw [none] at selected; cases selected)

/-- Both actual fixture steps are public for every reader. The second
derived read uses the public replay and the non-front readiness theorem. -/
theorem public_copy (R : Reader) :
    Trace (Fires R source) [f0,f1] s0 s2 ∧
      Reads s2 (fun _ => []) (.app copiedTerm copiedTerm) := by
  have pre : Trace (Fires R source) [f0] s0 s1 := .cons (no_report fire0 rfl) .nil
  have edge : Fires R source s1 f1 s2 := no_report fire1 rfl
  have root := step closed (A := fun _ => true) pre edge copy_action
    request_record (q := requestKey) rfl ⟨7,NativeLamNonfrontBoundaryWitness.old_root _⟩
  exact ⟨pre.append (.cons edge .nil),root⟩

end Regression
end S8S10.PortOrigin.NativeKeyedPublicNonfrontCopy
