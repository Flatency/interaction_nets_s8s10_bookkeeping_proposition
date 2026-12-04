import S8S10.OmegaFrozenHistory
import S8S10.OmegaDynamicSpec
import S8S10.ReferenceIteration

namespace S8S10.PortOrigin.OmegaPrefixReplay

open FrontCopyFanHistory (compareRequests)
open PublicPrefixReplay (Observers base reference)
open SourcePrefixReplay (accepts bounded)
open Schedule (Trace Steps)

def observers : Observers := ⟨HistoryOracle.witness,fun _ => ⟨[],[]⟩,fun _ => ⟨[],[],[]⟩⟩

private def positive (early : Bool) := if early then 18 else 20

/-- Take the exposed second-generation COMM even when the scheduler
    could take another pair. Its patch is chosen by the actual machine. -/
def endpoint (early : Bool) : RefState :=
  let r := OmegaDynamicSpec.frontier early
  let p := positive early
  let rhs := (nativeRhs (compareRequests r p 13) .dupPos .dupNeg).getD default
  ⟨contract nativeSignature r.net p 13 .dupPos .dupNeg rhs,
    frameOf compareRequests r p 13 .dupPos .dupNeg :: r.past⟩

theorem reachable (early : Bool) : Trace (RefFire compareRequests) (endpoint early).past.reverse
    (refInit (fun _ => true) ReferenceExamples.omega) (endpoint early) := by
  obtain ⟨⟨k,pre⟩,site⟩ := OmegaDynamicSpec.examples early
  obtain ⟨fs,path,_⟩ := pre.labels
  have live := (OmegaDynamicCoverage.locate_iff.mp site).2.1
  let r := OmegaDynamicSpec.frontier early
  let p := positive early
  obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl (compareRequests r p 13))
  have edge : RefFire compareRequests r (frameOf compareRequests r p 13 .dupPos .dupNeg) (endpoint early) := by
    unfold endpoint
    change RefFire compareRequests r _ ⟨contract nativeSignature r.net p 13 _ _
      ((nativeRhs (compareRequests r p 13) .dupPos .dupNeg).getD default),_⟩
    rw [rule]
    exact RefFire.fire live rule
  have both := path.append (.cons edge .nil)
  have history := FixedReference.past_of_trace both
  rw [history]
  simpa [refInit] using both

theorem fan_order (early : Bool) :
    ((endpoint early).past.reverse.filterMap (fun f => f.action.pairing)) =
      (if early then [false,false] else [false,true,true,false]) := by
  cases early <;> decide +kernel

theorem budget (early : Bool) :
    accepts (bounded (base observers) fuel) [] (endpoint early).past.reverse = true ↔ 1 ≤ fuel := by
  have first : accepts (bounded (base observers) 1) [] (endpoint early).past.reverse = true := by
    cases early <;> decide +kernel
  cases fuel with
  | zero =>
    have miss : accepts (bounded (base observers) 0) [] (endpoint early).past.reverse = false := by
      cases early <;> decide +kernel
    simp [miss]
  | succ k => exact ⟨fun _ => Nat.succ_le_succ (Nat.zero_le _),
      fun h => SourcePrefixReplay.enlarge first h⟩

theorem all_references (early : Bool) (v : Observers) (rem : Paired) :
    Trace (RefFire (reference v rem)) (endpoint early).past.reverse
      (refInit (fun _ => true) ReferenceExamples.omega) (endpoint early) := by
  have ct : ReferenceExamples.omega.Closed := by
    simp [ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  exact (PublicPrefixReplay.certificate_iff observers ct (.nil : Steps (RefStep compareRequests) 0 _ _)
    (reachable early)).mp ⟨1,(budget early).mpr (Nat.le_refl _)⟩ v rem

def conservative (n : Nat) :=
  Nat.repeat (ReferenceDriver.tick compareRequests) n (refInit allLAPP ReferenceExamples.omega)

private def newborn (argument : Bool) : Nat × Nat := if argument then (25,18) else (24,19)

theorem frozen_sites (argument : Bool) :
    OmegaSocketCoverage.locate (conservative 8) (newborn argument).1 (newborn argument).2 =
      some (if argument then .frozenArgument else .frozenFunction) := by
  cases argument <;> decide +kernel

theorem conservative_trace (n : Nat) : Trace (RefFire compareRequests) (conservative n).past.reverse
    (refInit allLAPP ReferenceExamples.omega) (conservative n) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests n (refInit allLAPP ReferenceExamples.omega)
  obtain ⟨fs,path,_⟩ := pre.labels
  have hist : (conservative n).past = fs.reverse ++ [] := FixedReference.past_of_trace path
  simpa [hist] using path

theorem conservative_path : Trace (RefFire compareRequests) (conservative 15).past.reverse
    (refInit allLAPP ReferenceExamples.omega) (conservative 15) := conservative_trace 15

/-- Both LAPP sockets cross before the next dynamic COMM. The reference
    computes each of the four answers, and one beta of search is enough. -/
theorem conservative_replay :
    (conservative 15).past.reverse.filterMap (fun f => f.action.pairing) = [false,true,true,false] ∧
    (∀ fuel, accepts (bounded (base observers) fuel) [] (conservative 15).past.reverse = true ↔ 1 ≤ fuel) ∧
    ∀ v rem, Trace (RefFire (reference v rem)) (conservative 15).past.reverse
      (refInit allLAPP ReferenceExamples.omega) (conservative 15) := by
  have zero : accepts (bounded (base observers) 0) [] (conservative 15).past.reverse = false := by decide +kernel
  have one : accepts (bounded (base observers) 1) [] (conservative 15).past.reverse = true := by decide +kernel
  have ct : ReferenceExamples.omega.Closed := by
    simp [ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  refine ⟨by decide +kernel,?_,(PublicPrefixReplay.certificate_iff observers ct
    (.nil : Steps (RefStep compareRequests) 0 _ _) conservative_path).mp ⟨1,one⟩⟩
  intro fuel
  cases fuel with
  | zero => simp [zero]
  | succ k => exact ⟨fun _ => Nat.succ_le_succ (Nat.zero_le _),SourcePrefixReplay.enlarge one⟩

/-- Resolve both frozen operands just after the second COMM. The empty
    source script cannot see the copied application. One root beta suffices. -/
theorem next_frozen (argument : Bool) :
    let p := if argument then 37 else 36
    let n := if argument then 30 else 31
    let r := conservative 15
    FrozenFanContact.query r p n [] = none ∧
    FrozenFanContact.query r p n [[]] = some true ∧
    (∀ fuel, bounded (base observers) fuel r p n = some true ↔ 1 ≤ fuel) ∧
    ∀ v rem, reference v rem r p n = true := by
  dsimp only
  let p := if argument then 37 else 36
  let n := if argument then 30 else 31
  let r := conservative 15
  have empty : FrozenFanContact.query r p n [] = none := by cases argument <;> decide +kernel
  have one : FrozenFanContact.query r p n [[]] = some true := by cases argument <;> decide +kernel
  have old : base observers r p n = none := by cases argument <;> decide +kernel
  have ct : ReferenceExamples.omega.Closed := by
    simp [ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  have reach := conservative_path.steps
  have live := (FanBindingSearch.agreement ct reach (show FanBindingSearch.Covered r p n from ⟨[[]],one⟩)).1
  refine ⟨empty,one,?_,?_⟩
  · intro fuel
    change (base observers r p n <|> FanBindingSearch.answer r p n fuel) = some true ↔ _
    rw [old]
    change FanBindingSearch.answer r p n fuel = some true ↔ _
    rw [FanBindingSearch.answer_iff]
    constructor
    · rintro ⟨ms,len,hit⟩
      cases ms with
      | nil => simp [FanBindingSearch.Witness,empty] at hit
      | cons a as => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) len
    · exact fun h => ⟨[[]],h,one⟩
  · intro v rem
    rw [PublicPrefixReplay.at_fan v rem ct reach live]
    change ((base v r p n <|> FanBindingSearch.support r p n).getD _) = true
    rw [PublicPrefixReplay.base_eq v observers ct reach,old]
    have yes := FanBindingSearch.support_iff.mpr (show ∃ ms, FanBindingSearch.Witness r p n ms true from ⟨[[]],one⟩)
    simp [yes]

/-- Both operand contacts are physically present again after the third COMM.
    The exact source script is inferred for arbitrary histories, including
    unsuccessful ones. Only the live ports and their ancestry are computed. -/
theorem third_frozen (b : Bool) :
    let r := conservative 22
    let p := if b then 49 else 48
    let n := if b then 42 else 43
    (∀ ms bit, FrozenFanContact.query r p n ms = some bit ↔ ms = [[],[]] ∧ bit = true) ∧
    (∀ fuel, (FanBindingSearch.searchFrozen r p n fuel).isSome = true ↔ 2 ≤ fuel) ∧
    ∀ v rem, NestedSpreadReplay.Crosses r p n true (fun _ => reference v rem) := by
  let p := if b then 49 else 48
  let n := if b then 42 else 43
  have live : HistoryOracle.LiveFan (conservative 22) p n := by
    unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
    cases b <;> decide +kernel
  have coords : OmegaFrozenHistory.coordinates (conservative 22) p n = some (2,b,b) := by
    cases b <;> decide +kernel
  have pre := (conservative_trace 22).steps
  refine ⟨fun ms bit => ?_,fun fuel => ?_,fun v rem => OmegaFrozenHistory.cross v rem pre live coords⟩
  · simpa using (OmegaFrozenHistory.query_iff (moves := ms) (bit := bit) pre live coords)
  · simpa using (OmegaFrozenHistory.budget (fuel := fuel) pre live coords)

end S8S10.PortOrigin.OmegaPrefixReplay
