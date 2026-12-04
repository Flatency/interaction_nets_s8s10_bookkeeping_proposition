import S8S10.SourceTableReference

namespace S8S10.PortOrigin.SourceTableNativeCoverage

open Schedule (Trace Steps)
open FrontCopyFanHistory (compareRequests)
open SourceTableReference (Covered)
open SourceTableSemantics (Reader Fires Compatible explained_iff)
open HistoryOracle (LiveFan)

theorem suffix (ok : Compatible R) (ct : t.Closed) (cover : Covered R A t)
    (prior : Trace (Fires R t) xs (refInit A t) s)
    (path : Trace (RefFire compareRequests) fs s u) : Trace (Fires R t) fs s u := by
  induction path generalizing xs with
  | nil => exact .nil
  | cons edge _ ih =>
    have pre := ((explained_iff ok ct (.nil (s := refInit A t))).mp prior).1.steps
    have one := SourceTableSemantics.of_justified edge (R := R) (t := t) (by
      intro b hit
      obtain ⟨d,ms,rows,read,pick⟩ := cover prior (SourcePrefixReplay.fan_active edge hit)
      have same := (ok.agrees ct pre read pick).symm.trans (SourceTableReference.recorded edge hit)
      exact ⟨ms,rows,read,pick.trans (congrArg some same)⟩)
    exact .cons one (ih (prior.append (.cons one .nil)))

theorem native_iff (ok : Compatible R) (ct : t.Closed) (cover : Covered R A t) :
    Trace (Fires R t) fs (refInit A t) u ↔ Trace (RefFire compareRequests) fs (refInit A t) u :=
  ⟨fun h => ((explained_iff ok ct (.nil (s := refInit A t))).mp h).1, suffix ok ct cover .nil⟩

/-- Enabling every active fan on justified prefixes is equivalent to
    accepting all finite native traces, even when there is no halted run. -/
theorem covered_iff (ok : Compatible R) (ct : t.Closed) :
    Covered R A t ↔ ∀ {fs u}, Trace (RefFire compareRequests) fs (refInit A t) u →
      Trace (Fires R t) fs (refInit A t) u := by
  constructor
  · intro cover _ _ tr
    exact (native_iff ok ct cover).mpr tr
  · intro all fs r p n before live
    have path := ((explained_iff ok ct (.nil (s := refInit A t))).mp before).1
    let mv : Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
    have edge := NativeCoverageTree.next_fire (o := compareRequests) (m := mv) ((First.mem_moves ..).mpr live)
    have extended := path.append (.cons edge .nil)
    have cert := ((explained_iff ok ct (.nil (s := refInit A t))).mp (all extended)).2
    have hist : fs.reverse = r.past := by simpa [refInit] using (FixedReference.past_of_trace path).symm
    let c : SourceHistoryJoin.Contact := ⟨r,p,n,compareRequests r p n⟩
    apply Exists.intro (compareRequests r p n)
    apply cert c
    simp [refInit,ProducerScheduleCoverage.contacts_append,hist,TraceSourceJoin.contacts,c,mv,frameOf,actionOf]

end S8S10.PortOrigin.SourceTableNativeCoverage
