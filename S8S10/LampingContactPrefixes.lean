import S8S10.LampingPrefixSearch
import S8S10.LampingPrefixMeaning
import S8S10.OpenLampingPinHistories
import S8S10.RepeatedLampingCalls
import S8S10.RepeatedLampingPrefixAudit

namespace S8S10.PortOrigin.LampingContactPrefixes

open Lamping
open Source (Addr)
open LampingProjection (encode direction address)
open LampingPrefixObservation (stage Stage Parents Cells AtContact Forces)
open LampingPrefixSearch (requests audit all_prefixes)
open LampingJoinedPorts (events)
open FiniteSourceHistory (run initial)

namespace Open
open Source (openSource openPlace openOccurrence copyY originalU originalX)
open OpenLampingPinHistories (name)
private abbrev g := compileRoot openPlace openSource
private def needed := [[originalU],[originalX]]
private theorem owners : requests g name = some needed := by decide +kernel
private theorem cut : audit needed (fun ps _ => ps.isEmpty) 1 [] (initial openSource) = true := by decide +kernel

/-- Any nonempty source prefix has already consumed at least one of the
    two named binders. No continuation can recreate that producer word. -/
theorem exposure_iff (ran : run (initial openSource) (ps.map address) = some s) :
    (events g s name).isSome = true ↔ ps = [] := by
  constructor
  · intro h
    obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp h
    exact List.isEmpty_iff.mp (all_prefixes owners cut ran found)
  · rintro rfl
    cases ran
    rw [OpenLampingPinHistories.producer_events]
    rfl

def coords : Cells (Addr × Addr) := fun i j => some [(openOccurrence i j,copyY i)]
private def start := (stage openSource g name []).get (by decide +kernel)

/-- Quantification over source prefixes is internal to AtContact. The
    compiled first contact alone determines the coordinates and parents. -/
theorem first (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (early : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) :
    AtContact openSource r p n xs marks ↔ xs = coords ∧ marks = start.parents g name := by
  have named := OpenLampingPinHistories.named_at_first pre early live
  have base : r.initialNet = g := RefState.initialNet_of_steps pre
  have zero : stage openSource g name [] = some start := (Option.some_get _).symm
  have matrix : start.cells g name = coords := by funext i j; cases i <;> cases j <;> decide +kernel
  constructor
  · rintro ⟨key,h,_,past,st,_,found,rows,parents⟩
    cases Option.some.inj (named.symm.trans h)
    rw [base] at found rows parents
    obtain ⟨ran,_,_,ev⟩ := LampingPrefixObservation.stage_inputs found
    have empty := (exposure_iff ran).mp (Option.isSome_iff_exists.mpr ⟨_,ev⟩)
    rw [empty,zero] at found
    cases found
    exact ⟨rows.symm.trans matrix,parents.symm⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨name,named,_,.nil _,start,.nil _,?_,?_,?_⟩ <;> rw [base]
    · exact zero
    · exact matrix

theorem forces_comm (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (early : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : Forces openSource r p n d ↔ d = false := by
  have comm : Forces openSource r p n false := by
    refine ⟨⟨_,_,(first pre early live).mpr ⟨rfl,rfl⟩⟩,?_⟩
    intro xs marks seen
    rw [((first pre early live).mp seen).1]
    decide +kernel
  exact ⟨fun other => other.unique comm,fun h => h ▸ comm⟩

theorem public_comm (answers : Answers (LampingPrefixMeaning.meaning remaining) o)
    (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (early : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : o r p n = false := by
  have cert := LampingPrefixMeaning.of_forces ((forces_comm pre early live).mpr rfl)
  exact ((LampingPrefixMeaning.answers_iff remaining o).mp answers OpenPlacementResult.closed pre live).1 false cert

end Open

namespace Repeated
open RepeatedSource (source innerAfter)
private abbrev g := graph

theorem at_exposure (ran : run (initial source) (ps.map address) = some s)
    (hit : events g s (key c) = some ((p,u),(q,z))) :
    ∃ st, stage source g (key c) ps = some st ∧
      (p = RepeatedLocalHistory.underLambda c ∨ p = innerAfter c) ∧
      st.cells g (key c) = coords p ∧ st.parents g (key c) = origins c := by
  have yes := all_prefixes (owners c) (certificate c) ran hit
  simp only [checkCells,hit] at yes
  cases found : stage source g (key c) ps with
  | none => simp [found] at yes
  | some st =>
    rw [found] at yes
    obtain ⟨place,rows⟩ := Bool.and_eq_true_iff.mp yes
    have bits (i : Bool) : i ∈ [false,true] := by cases i <;> simp
    have both (i j : Bool) := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (List.all_eq_true.mp rows i (bits i)) j (bits j))
    exact ⟨st,rfl,by simpa using place,funext fun i => funext fun j => beq_iff_eq.mp (both i j).1,
      funext fun i => funext fun j => beq_iff_eq.mp (both i j).2⟩

private theorem at_prefix {past : Lambda.ParallelHistory (encode source) mid} (whole : Lambda.CompleteDerivation past)
    (base : r.initialNet = g) (named : ProducerBindingTransport.key r p n = some (key c))
    (ran : run (initial source) (past.derivation.paths.map address) = some s)
    (hit : (events g s (key c)).map (fun pair => pair.1.1) = some cut) :
    AtContact source r p n (coords cut) (origins c) := by
  obtain ⟨⟨⟨_,u⟩,⟨other,z⟩⟩,ev,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨st,found,_,rows,marks⟩ := at_exposure ran ev
  exact ⟨_,named,_,past,st,whole,base ▸ found,base ▸ rows,base ▸ marks⟩

private def callStep (c : Bool) : Lambda.BetaAt (encode RepeatedSource.afterOuter.erase)
    (RepeatedLampingCalls.call c) (encode (RepeatedLampingCalls.afterCall c).erase) :=
  LampingProjection.beta_at (s := RepeatedSource.afterOuter) (p := innerAfter c) (by cases c <;> decide)

/-- Both coordinates really occur for the very same native pair. The
    second complete prefix also contracts the enclosing dynamic call. -/
theorem both (base : r.initialNet = g) (named : ProducerBindingTransport.key r p n = some (key c)) :
    AtContact source r p n (coords (RepeatedLocalHistory.underLambda c)) (origins c) ∧
    AtContact source r p n (coords (innerAfter c)) (origins c) := by
  let past := Lambda.ParallelHistory.single RepeatedLampingFamily.first
  have complete : Lambda.CompleteDerivation past := .step (.nil _) (LampingProjection.initial_family _)
  let next := Lambda.singleContraction (callStep c)
  have whole : Lambda.CompleteFamilyStep past next :=
    LampingProjection.whole_of_familyAt past ⟨_,(callStep c).redex⟩ (RepeatedLampingCalls.created_family c).2 next
  constructor
  · apply at_prefix complete base named (s := RepeatedSource.afterOuter) rfl
    cases c <;> decide +kernel
  · apply at_prefix (.step complete whole) base named (s := RepeatedLampingCalls.afterCall c)
    · cases c <;> rfl
    · cases c <;> decide +kernel

theorem contact (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (named : ProducerBindingTransport.key r p n = some (key c)) :
    AtContact source r p n xs marks ↔
      (xs = coords (RepeatedLocalHistory.underLambda c) ∨ xs = coords (innerAfter c)) ∧ marks = origins c := by
  have base : r.initialNet = g := RefState.initialNet_of_steps pre
  constructor
  · rintro ⟨_,key',_,past,st,_,found,rows,parents⟩
    cases Option.some.inj (named.symm.trans key')
    rw [base] at found rows parents
    obtain ⟨ran,cut,other,hit⟩ := LampingPrefixObservation.stage_inputs found
    obtain ⟨st',eq,place,cells,marks⟩ := at_exposure ran hit
    cases Option.some.inj (found.symm.trans eq)
    exact ⟨place.elim (fun h => Or.inl (h ▸ rows.symm.trans cells)) (fun h => Or.inr (h ▸ rows.symm.trans cells)),parents.symm.trans marks⟩
  · rintro ⟨h,rfl⟩
    obtain h | h := h <;> subst xs
    · exact (both base named).1
    · exact (both base named).2

theorem forces_ann (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (named : ProducerBindingTransport.key r p n = some (key c)) : Forces source r p n d ↔ d = true := by
  have ann : Forces source r p n true := by
    refine ⟨⟨_,_,(both (RefState.initialNet_of_steps pre) named).1⟩,?_⟩
    intro xs marks seen
    obtain ⟨h, _⟩ := (contact pre named).mp seen
    obtain rfl | rfl := h <;> cases c <;> decide +kernel
  exact ⟨fun other => other.unique ann,fun h => h ▸ ann⟩

theorem distinct_coordinates (c : Bool) : coords (RepeatedLocalHistory.underLambda c) ≠ coords (innerAfter c) := by
  intro eq
  have h := congrFun (congrFun eq false) false
  cases c <;> cases h

theorem distinct_calls : origins false ≠ origins true := by
  intro eq
  cases congrFun (congrFun eq false) false

end Repeated
end S8S10.PortOrigin.LampingContactPrefixes
