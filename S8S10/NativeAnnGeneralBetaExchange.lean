import S8S10.NativeAnnBetaExchange
import S8S10.NativeReadableBetaAdapter

/-! General APP-beta corridors. The reader law is parameterized in the
exchange induction, then instantiated by the real direct/non-direct proofs.
The only readability assumption is at the early-ANN starting endpoint. -/
namespace S8S10.PortOrigin.NativeAnnGeneralBetaExchange
open Lineage Lineage.Orders Schedule
open NativeAnnBetaExchange (ann beta ann_ready beta_ready square)

private theorem site_one (law : NativeReadableBetaAdapter.Law)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature r.net i j .lam .app)
    (waiting : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true)
    (old : DemandTransparentRead.ReadsRoot ((ann p n).after I r).net t) :
    ActiveAt nativeSignature ((beta i j).after I r).net p n .dupPos .dupNeg ∧
    answer I ((beta i j).after I r) p n = some true ∧
    Justified I r ((beta i j).after I r) ∧
    OtherStep (oracle I) p n r ((beta i j).after I r) ∧
    ∃ count w, Steps Term.Beta count t w ∧
      DemandTransparentRead.ReadsRoot ((ann p n).after I ((beta i j).after I r)).net w := by
  have hb := beta_ready (I := I) live
  have ha := ann_ready waiting selected
  have apart := disjoint_of_distinct wf hb ha (by
    intro eq
    have bad := congrArg Site.a eq
    cases bad)
  obtain ⟨ba,ab,eq⟩ := square wf hb ha apart
  have earlyWF := contract_wellFormed wf ha.active (nativeRhs_valid _ _ _ _ (Site.selected ha))
  obtain ⟨count,w,steps,fuel,seen⟩ := law earlyWF ab.secondFire rfl old
  exact ⟨ba.secondReady.active,(ba.sameAnswer ⟨rfl,rfl⟩).trans selected,
    ba.firstJustified,⟨_,ba.firstFire,apart⟩,count,w,steps,
    fuel,(DemandTransparentRead.root_graph eq fuel).trans seen⟩

/-- Preserve the actual reference firing and its history. The square supplies
both authorized orders and the same ANN action/RHS/source answer; beta has
no pairing decision. No anticipated post-beta read is a premise. -/
theorem one (law : NativeReadableBetaAdapter.Law)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire (oracle I) r f s) (action : f.action = ⟨.lam,.app,none⟩)
    (waiting : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true)
    (old : DemandTransparentRead.ReadsRoot ((ann p n).after I r).net t) :
    ActiveAt nativeSignature s.net p n .dupPos .dupNeg ∧
    answer I s p n = some true ∧ Justified I r s ∧ OtherStep (oracle I) p n r s ∧
    ∃ count w, Steps Term.Beta count t w ∧ DemandTransparentRead.ReadsRoot ((ann p n).after I s).net w := by
  cases step with
  | @fire i j a b rhs active rule =>
    obtain rfl := congrArg Action.positive action
    obtain rfl := congrArg Action.negative action
    have patch : (beta i j).rhs I r = rhs := by
      change (nativeRhs (oracle I r i j) .lam .app).getD default = rhs
      rw [rule]
      rfl
    have state : (beta i j).after I r =
        ⟨contract nativeSignature r.net i j .lam .app rhs,
          frameOf (oracle I) r i j .lam .app :: r.past⟩ := by
      unfold Site.after
      rw [patch]
      rfl
    have result := site_one law wf active waiting selected old
    rw [state] at result
    exact result

/-- Every original frame is an APP beta. There is no identity, support,
non-directness or intermediate readability certificate in this predicate. -/
def OnlyBeta (fs : List Frame) : Prop := ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩

/-- The induction constructs one logical count per physical frame and an
exact source reduction of their sum. Readability at each next early-ANN
endpoint is obtained from the preceding square and the strong read law. -/
theorem ordinary_trace (law : NativeReadableBetaAdapter.Law)
    (run : Trace (RefFire (oracle I)) fs r s) (only : OnlyBeta fs)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (waiting : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true)
    (old : DemandTransparentRead.ReadsRoot ((ann p n).after I r).net t) :
    Steps (Justified I) fs.length r s ∧ Steps (OtherStep (oracle I) p n) fs.length r s ∧
    ActiveAt nativeSignature s.net p n .dupPos .dupNeg ∧ answer I s p n = some true ∧
    ∃ (counts : List Nat) (w : Term), counts.length = fs.length ∧ Steps Term.Beta counts.sum t w ∧
      DemandTransparentRead.ReadsRoot ((ann p n).after I s).net w := by
  induction run generalizing t with
  | nil => exact ⟨.nil,.nil,waiting,selected,[],t,rfl,.nil,old⟩
  | @cons r f u fs s head tail ih =>
    obtain ⟨nextActive,nextSelected,just,other,count,v,headSteps,seen⟩ :=
      one law wf head (only f (.head _)) waiting selected old
    obtain ⟨justs,others,active,chosen,counts,w,len,steps,post⟩ :=
      ih (fun a mem => only a (.tail _ mem)) (head.wellFormed wf) nextActive nextSelected seen
    refine ⟨.cons just justs,.cons other others,active,chosen,count :: counts,w,?_,?_,post⟩
    · simpa only [List.length_cons] using congrArg Nat.succ len
    · exact NativeResidualBeta.append_steps headSteps steps

/-- Arbitrary APP-beta corridor, instantiated by the actual complete adapter.
The source input and arbitrary Lineage report population stay fixed. The
result is the real ANN-last endpoint, not an assumed anticipated reading. -/
theorem keyed_trace
    (run : Trace (RefFire (oracle I)) fs r s) (only : OnlyBeta fs)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (waiting : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true)
    (same : NativeRetainedFanNames.labelKey r p .dupPos = NativeRetainedFanNames.labelKey r n .dupNeg)
    (readable : ∃ v, DemandTransparentRead.ReadsRoot ((ann p n).after I r).net v)
    (seen : ∃ fuel, NativeBalancedFanRead.rawRead r.net (NativeRetainedFanNames.labelKey r)
      fuel [] ctx (.pin 0) = some t) :
    Steps (Justified I) fs.length r s ∧ Justified I s ((ann p n).after I s) ∧
    answer I s p n = answer I r p n ∧
    (∀ b, atPort I ⟨s⟩ p b = atPort I ⟨r⟩ p b ∧ atPort I ⟨s⟩ n b = atPort I ⟨r⟩ n b) ∧
    ∃ (counts : List Nat) (w : Term), counts.length = fs.length ∧ Steps Term.Beta counts.sum t w ∧
      DemandTransparentRead.ReadsRoot ((ann p n).after I s).net w := by
  have ha := ann_ready waiting selected
  have action : ((ann p n).frame I r).action = actionOf .dupPos .dupNeg true := by
    simp only [Site.frame,frameOf,ann,oracle,selected,Option.getD_some]
  obtain ⟨fuel,keyed⟩ := (NativeAnnLayerAdapter.fire_actual_root_equiv wf (Site.fire ha) action same ctx).mp seen
  obtain ⟨v,k,ordinary⟩ := readable
  have eq := NativeBalancedFanRead.agrees (NativeRetainedFanNames.labelKey ((ann p n).after I r)) ordinary keyed
  subst v
  obtain ⟨just,other,active,chosen,result⟩ :=
    ordinary_trace NativeReadableBetaAdapter.complete run only wf waiting selected ⟨k,ordinary⟩
  have report := Lineage.waiting (I := I) other waiting
  exact ⟨just,Site.justified (ann_ready active chosen),report.2.1,report.2.2,result⟩

end S8S10.PortOrigin.NativeAnnGeneralBetaExchange
