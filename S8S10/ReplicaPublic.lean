import S8S10.ReplicaOperandWindow
import S8S10.SourceWindowExtension

namespace S8S10.PortOrigin.ReplicaPublic

open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)

def query : SourcePrefixReplay.Lookup := fun r p n =>
  ReplicaWindow.query r p n <|> ReplicaOperandWindow.query r p n

theorem sound : SourceWindowExtension.Sound query := by
  intro A t k r p n b ct pre live hit
  cases h : ReplicaWindow.query r p n with
  | none =>
    exact ReplicaOperandWindow.sound ct pre live (by simpa [query,h] using hit)
  | some d =>
    obtain rfl : d = b := by simpa [query,h] using hit
    exact ReplicaWindow.sound ct pre live h

theorem crossing_hit (hit : ReplicaWindow.query r p n = some b) : query r p n = some b := by
  simp [query,hit]

theorem operand_hit (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) (hit : ReplicaOperandWindow.query r p n = some b) :
    query r p n = some b := by
  cases h : ReplicaWindow.query r p n with
  | none => simp [query,h,hit]
  | some d =>
    have agree := (ReplicaWindow.sound ct pre live h).symm.trans (ReplicaOperandWindow.sound ct pre live hit)
    simp [query,h,agree]

theorem covered_iff (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    (query r p n).isSome ↔ ReplicaWindow.Covered r p n ∨ ReplicaOperandWindow.Covered r p n := by
  cases h : ReplicaWindow.query r p n with
  | none =>
    have miss : ¬ReplicaWindow.Covered r p n := by
      intro hit
      have yes := (ReplicaWindow.query_iff (p := p) (n := n) (b := false) ct pre).mpr ⟨hit,rfl⟩
      simp [h] at yes
    simp only [query,h,miss,false_or]
    constructor
    · intro yes
      obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp yes
      exact ((ReplicaOperandWindow.query_iff ct pre).mp hit).1
    · intro hit
      exact Option.isSome_iff_exists.mpr ⟨true,(ReplicaOperandWindow.query_iff ct pre).mpr ⟨hit,rfl⟩⟩
  | some b =>
    simp [query,h,((ReplicaWindow.query_iff ct pre).mp h).1]

theorem retained (path : Trace (RefFire o) fs r u) (live : HistoryOracle.LiveFan r p n)
    (away : ∀ f ∈ fs, DisjointPair f.positiveId f.negativeId p n) : query u p n = query r p n := by
  simp only [query,ReplicaWindow.retained path live away,ReplicaOperandWindow.retained path live away]

noncomputable abbrev reference := SourceWindowExtension.reference query

theorem cross (v : PublicPrefixReplay.Observers) (rem : Paired) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (hit : query r p n = some b) :
    NestedSpreadReplay.Crosses r p n b (fun _ => reference v rem) :=
  SourceWindowExtension.cross sound v rem ct pre live hit

/-- Other redexes may fire before the selected pair. Once it fires, every
    finite physical prefix free of further fan/fan events has matching readback. -/
theorem delayed_cross (v : PublicPrefixReplay.Observers) (rem : Paired) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (hit : query r p n = some b) (path : Trace (RefFire compareRequests) fs r u)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (p,n)) :
    NestedSpreadReplay.Crosses u p n b (fun _ => reference v rem) := by
  obtain ⟨last,_,away,_⟩ := PropagatedSocket.delay path skip (reference_compiled_wellFormed ct pre) live
  obtain ⟨_,run,_⟩ := pre.labels
  exact cross v rem ct (run.append path).steps last ((retained path live away).trans hit)

end S8S10.PortOrigin.ReplicaPublic
