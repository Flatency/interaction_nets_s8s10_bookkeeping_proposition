import S8S10.ForkChildSearch
import S8S10.OperandRequestHistory
import S8S10.GroupedOperandWindow

namespace S8S10.PortOrigin.ForkOperandReplay

open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)
open SourcePrefixReplay (Lookup semantic bounded accepts)
open OperandRequestHistory (anchor)

/-- A successful pair of producer histories locates a source beta cut.
    Each port must independently resolve there to a copied variable. -/
def locate (r : RefState) (p n : Nat) : Option Source.Addr := do
  let cut ← anchor r p n
  guard (GroupedOperandWindow.valid cut r p n)
  return cut

/-- The choice is read from the bindings in the marked beta successor. -/
def query (r : RefState) (p n : Nat) : Option Bool := do
  let cut ← locate r p n
  PropagatedSocket.query cut r p n

theorem location (h : locate r p n = some cut) :
    anchor r p n = some cut ∧ GroupedOperandWindow.valid cut r p n = true := by
  cases a : anchor r p n with
  | none => simp [locate,a] at h
  | some c =>
    cases b : GroupedOperandWindow.valid c r p n with
    | false => simp [locate,a,b,guard] at h; cases h
    | true =>
      obtain rfl : c = cut := by simpa [locate,a,b,guard] using h
      exact ⟨rfl,b⟩

theorem agreement (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) (h : locate r p n = some cut) :
    query r p n = some true ∧ compareRequests r p n = true := by
  obtain ⟨parent,ports⟩ := location h
  exact ⟨by simpa [query,h] using GroupedOperandWindow.answer live ports,
    (FrontCopyFanHistory.compare_eq ct pre live).trans (OperandRequestHistory.anchor_physical ct pre parent)⟩

theorem retained (path : Trace (RefFire o) fs r u)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (p,n))
    (wf : r.net.WellFormed nativeSignature boundary) (live : HistoryOracle.LiveFan r p n) :
    HistoryOracle.LiveFan u p n ∧ locate u p n = locate r p n := by
  obtain ⟨still,ports,away,_⟩ := PropagatedSocket.delay path skip wf live
  have src : u.source? = r.source? := congrArg (fun g => Readback.graphInput? (graphOf g))
    (RefState.initialNet_steps path.steps)
  have parent := OperandRequestHistory.anchor_retained (p := p) (n := n) path live away
  have valid (cut : Source.Addr) := GroupedOperandWindow.valid_congr
    (r := u) (u := r) (p := p) (a := p) (n := n) (z := n) (cut := cut) src ports
  refine ⟨still,?_⟩
  simp only [locate,parent,valid]

def extend (remaining : Paired) : Paired := fun r p n => (locate r p n).isSome ∨ remaining r p n

noncomputable abbrev reference (v : PublicPrefixReplay.Observers) (rem : Paired) :=
  ForkChildReference.reference v (extend rem)

def base (v : PublicPrefixReplay.Observers) : Lookup := fun r p n =>
  query r p n <|> ForkChildSearch.base v r p n

theorem at_fan (v : PublicPrefixReplay.Observers) (rem : Paired) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    open Classical in reference v rem r p n = (semantic (base v) r p n).getD (decide (rem r p n)) := by
  classical
  rw [reference,ForkChildSearch.at_fan v _ ct pre live]
  cases site : locate r p n with
  | none => simp [semantic,base,query,extend,site]
  | some cut =>
    obtain ⟨q,bit⟩ := agreement ct pre live site
    cases old : semantic (ForkChildSearch.base v) r p n with
    | none => simp [semantic,base,q,extend,site]
    | some b =>
      have same := (ForkChildSearch.semantic_sound v ct pre live old).symm.trans bit
      simp [semantic,base,q,same]

theorem semantic_sound (v : PublicPrefixReplay.Observers) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (hit : semantic (base v) r p n = some b) : compareRequests r p n = b := by
  cases h : locate r p n with
  | none =>
    apply ForkChildSearch.semantic_sound v ct pre live
    simpa [semantic,base,query,h] using hit
  | some cut =>
    obtain ⟨q,bit⟩ := agreement ct pre live h
    obtain rfl : true = b := by simpa [semantic,base,q] using hit
    exact bit

theorem cross (v : PublicPrefixReplay.Observers) (rem : Paired) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (h : locate r p n = some cut) :
    NestedSpreadReplay.Crosses r p n true (fun _ => reference v rem) := by
  obtain ⟨src,bit⟩ := agreement ct pre live h
  apply NestedSpreadReplay.cross_of_answer ct pre live bit
  intro _
  classical
  rw [at_fan v rem ct pre live]
  simp [semantic,base,src]

theorem replay_iff (v : PublicPrefixReplay.Observers) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (path : Trace (RefFire compareRequests) fs r u) :
    (∀ rem, Trace (RefFire (reference v rem)) fs r u) ↔
      ∃ m, ∀ l ≥ m, accepts (bounded (base v) l) r.past fs = true :=
  PublicPrefixReplay.reference_iff_of_lookup (base v) (reference v)
    (fun rem {_ _ _ _} reach live => at_fan v rem ct reach live) pre path

/-- Coverage by operand windows, child-fork rectangles, or earlier source
    histories leaves the same normalization and cost obligations as before. -/
theorem meets_of_windows (v : PublicPrefixReplay.Observers) (rem : Paired)
    (cover : ∀ {A t k r p n}, t.Closed → Steps (RefStep compareRequests) k (refInit A t) r →
      HistoryOracle.LiveFan r p n → PublicPrefixReplay.base v r p n = none →
      (locate r p n).isSome ∨ ForkChildReference.Covered r p n ∨
      ∃ s b, FiniteSourceHistory.Reach (FiniteSourceHistory.initial t) s ∧ FanBindingSearch.SourceWindow r p n s b) :
    let paired := NestedSpreadSpec.extendUsing (DynamicBinderSpec.query v.ann v.comm)
      (FanBindingSearch.extend (ForkChildReference.extend (extend rem)))
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired)) (reference v rem)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ SpreadCopyCompletion.Remaining := by
  apply ForkChildReference.meets_of_residual
  intro A t k r p n ct pre live old noChild
  rcases cover ct pre live old with operand | child | hist
  · obtain ⟨cut,site⟩ := Option.isSome_iff_exists.mp operand
    exact Or.inr (by simp [extend,site,(agreement ct pre live site).2])
  · exact (noChild child).elim
  · exact Or.inl hist

end S8S10.PortOrigin.ForkOperandReplay
