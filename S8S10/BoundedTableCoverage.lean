import S8S10.SourceTableSearch

namespace S8S10.PortOrigin.BoundedTableCoverage

open Schedule (Trace Terminal)
open SourceTableSemantics (Reader Compatible Fires)
open SourceTableSearch (Search)
open FrontCopyFanHistory (compareRequests)
open TraceSourceJoin (contacts)
open NativeCoverageTree (Covered)

/-- Preserve the budget and the source script when transporting a witness
    from one completed schedule to the residual waiting on any other.
    Search and transport are required only on reachable states. -/
theorem check_iff (search : Search R) (ok : Compatible R) (ct : t.Closed)
    (full : Trace (RefFire compareRequests) fs (refInit A t) z) (stop : Terminal (RefStep compareRequests) z) :
    search.check m fs = true ↔ Covered (search.lookup m) compareRequests (refInit A t) := by
  rw [Search.check,TraceSourceJoin.accepts_iff_contacts]
  constructor
  · intro yes
    have names (c : SourceHistoryJoin.Contact) (mem : c ∈ contacts [] fs) :
        (ProducerBindingTransport.key c.state c.positive c.negative).isSome = true := by
      obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil full c mem
      obtain ⟨_,_,_,read,pick⟩ := (search.exact_iff ct pre).mp (yes c mem)
      exact ok.named ct pre read pick
    intro k r p n pre live
    obtain ⟨c,mem,_,old,new_⟩ := ProducerScheduleCoverage.matches_live ct full stop names pre live
    obtain ⟨_,there⟩ := TraceSourceJoin.reached .nil full c mem
    obtain ⟨xs,rows,len,read,pick⟩ := (search.exact_iff ct there).mp (yes c mem)
    obtain ⟨pl,nl⟩ := ProducerBindingTransport.key_iff.mp old
    obtain ⟨pr,nr⟩ := ProducerBindingTransport.key_iff.mp new_
    have here := ok.transport ct there pre (TraceContactCommit.realized full c mem).1 live
      (pl.trans pr.symm) (nl.trans nr.symm) read
    exact (search.exact_iff ct pre).mpr
      ⟨xs,rows,len,here,pick.trans (congrArg some (ok.agrees ct pre here pick)).symm⟩
  · intro all c mem
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil full c mem
    obtain ⟨live,bit⟩ := TraceContactCommit.realized full c mem
    exact (all pre live).trans (congrArg some bit)

/-- A bounded source tree turns a failed search into an actual coverage
    obstruction. The reader must exhibit a legal script for every table. -/
theorem exhaustive_iff (search : Search R) (ok : Compatible R) (ct : t.Closed)
    (leg : ∀ {r p n xs rows}, R t r p n xs rows → ∃ s, FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some s)
    (exhausted : FiniteSourceHistory.check (fun _ => true) m (FiniteSourceHistory.initial t) = true)
    (full : Trace (RefFire compareRequests) fs (refInit A t) z) (stop : Terminal (RefStep compareRequests) z) :
    SourceTableReference.Covered R A t ↔ search.check m fs = true := by
  constructor
  · intro cov
    have strict {xs r} (path : Trace (RefFire compareRequests) xs (refInit A t) r) :
        Trace (Fires R t) xs (refInit A t) r := by
      have go {ys u vs w} (prior : Trace (Fires R t) ys (refInit A t) u)
          (tail : Trace (RefFire compareRequests) vs u w) : Trace (Fires R t) vs u w := by
        induction tail generalizing ys with
        | nil => exact .nil
        | cons edge _ ih =>
          have pre := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp prior).1.steps
          have one := SourceTableSemantics.of_justified edge (R := R) (t := t) (by
            intro b bit
            obtain ⟨d,xs,rows,read,pick⟩ := cov prior (SourcePrefixReplay.fan_active edge bit)
            have eq := (ok.agrees ct pre read pick).symm.trans (SourceTableReference.recorded edge bit)
            exact ⟨xs,rows,read,eq ▸ pick⟩)
          exact .cons one (ih (prior.append (.cons one .nil)))
      exact go .nil path
    rw [Search.check,TraceSourceJoin.accepts_iff_contacts]
    intro c mem
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil full c mem
    obtain ⟨xs,rows,read,pick⟩ := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp
      (strict full)).2 c mem
    obtain ⟨_,ran⟩ := leg read
    exact (search.exact_iff ct pre).mpr ⟨xs,rows,SourceExhaustion.length_of_check exhausted ran,read,pick⟩
  · intro passed
    exact SourceTableReference.covered_of_halt ok ct ((search.trace_iff ok ct full).mpr ⟨_,passed⟩)
      ((ReferenceCertificate.stopped_iff ..).mpr stop)

end S8S10.PortOrigin.BoundedTableCoverage
