import S8S10.SourceTableReference

namespace S8S10.PortOrigin.SourceReachableReplay

open Schedule (Steps Trace)
open SourceTableSemantics (Compatible Fires)
open SourceTableReference (answer)
open SourcePrefixReplay (completeWith accepts_iff)
open FrontCopyFanHistory (compareRequests)

/-- On a reachable prefix the existence of a unique source choice suffices
    at the contacts actually traversed. Competing default answers may be
    chosen independently on every other state, including later contacts. -/
theorem every_completion (ok : Compatible R) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    Trace (Fires R t) fs r u ↔
      ∀ fallback, Trace (RefFire (completeWith (answer R) fallback)) fs r u := by
  constructor
  · intro strict
    obtain ⟨path,explained⟩ := (SourceTableSemantics.explained_iff ok ct pre).mp strict
    apply (accepts_iff path).mp
    apply (TraceSourceJoin.accepts_iff_contacts ..).mpr
    intro c mem
    obtain ⟨_,before⟩ := TraceSourceJoin.reached pre path c mem
    exact (SourceTableReference.reachable_answer ok ct before).mpr (explained c mem)
  · intro all
    have path := all (fun _ _ _ => false)
    have accepted := (accepts_iff path).mpr all
    apply SourceTableSemantics.realize path
    intro c mem
    have initial := RefState.source_of_steps ct pre
    obtain ⟨_,reached⟩ := TraceSourceJoin.reached (.nil (s := r)) path c mem
    have same := congrArg (fun g => Readback.graphInput? (graphOf g)) (RefState.initialNet_steps reached)
    exact ((SourceTableReference.answer_iff (same.trans initial)).mp
      ((TraceSourceJoin.accepts_iff_contacts ..).mp accepted c mem)).1

end S8S10.PortOrigin.SourceReachableReplay
