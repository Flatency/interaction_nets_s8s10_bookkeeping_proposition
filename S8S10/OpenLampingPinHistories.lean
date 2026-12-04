import S8S10.LampingPinHistories
import S8S10.LampingJoinedPorts
import S8S10.OpenLampingFamily
import S8S10.LampingReferenceChoices

namespace S8S10.PortOrigin.OpenLampingPinHistories

open Lamping
open Source (Addr openPlace openSource copyY openOccurrence innerRedex originalY originalZ outerSite innerSite)
open LampingProjection (encode direction address)
open LampingPinHistories (cut snapshot probe)
open FiniteSourceHistory (step initial run)
open OpenLampingFamily (afterOuter copies)

private def spread := actionOf .lam .dupNeg false
def name : ProducerBindingTransport.Key :=
  (.output spread 2 (.input (.lambda originalY)) (.input (.fork Source.originalU (outerSite true))),
   .output spread 3 (.input (.lambda originalZ)) (.input (.fork Source.originalX (innerSite true))))
def afterInner := (step (initial openSource) innerRedex).get (by decide)

theorem cuts : cut openPlace openSource name.1 .dupPos = some [] ∧
    cut openPlace openSource name.2 .dupNeg = some innerRedex := by decide +kernel

private theorem positive : snapshot openPlace openSource name.1 .dupPos = some afterOuter := by
  rw [snapshot,cuts.1]; rfl
private theorem negative : snapshot openPlace openSource name.2 .dupNeg = some afterInner := by
  rw [snapshot,cuts.2]; rfl

private def outer : Lambda.BetaAt (encode openSource) [] (encode afterOuter.erase) := ⟨_,_,rfl,rfl⟩
private def inner : Lambda.BetaAt (encode openSource) (innerRedex.map direction) (encode afterInner.erase) := ⟨_,_,rfl,rfl⟩
def posMembers := (Lambda.singleContraction outer).residualSet [innerRedex.map direction]
def negMembers := (Lambda.singleContraction inner).residualSet [[]]
private abbrev dst := encode Source.developed

theorem residuals : posMembers = [copies false,copies true] ∧ negMembers = [[]] := by decide

private def posTail : Lambda.ParallelStep posMembers (encode afterOuter.erase) dst := by
  refine ⟨[copies false,copies true],(Lambda.Marked.mark posMembers (encode afterOuter.erase)).dev,(Lambda.Marked.completeOld_iff ..).mpr
    ⟨?_,Lambda.Marked.normal_dev _⟩,rfl⟩
  exact .cons (.lam (.appL (.appL (.lam (.root ..))))) (.cons (.lam (.appR (.lam (.root ..)))) (.nil _))

private def negTail : Lambda.ParallelStep negMembers (encode afterInner.erase) dst := by
  refine ⟨[[]],(Lambda.Marked.mark negMembers (encode afterInner.erase)).dev,
    (Lambda.Marked.completeOld_iff ..).mpr ⟨?_,Lambda.Marked.normal_dev _⟩,rfl⟩
  exact .cons (.root ..) (.nil _)

/-- Both complete scripts originate in the same initial selection. The
    number of residual steps differs because the outer beta copies the inner. -/
theorem common_development (l : Lambda.ParallelStep posMembers (encode afterOuter.erase) dst)
    (h : Lambda.ParallelStep negMembers (encode afterInner.erase) dst) :
    Lambda.PermEq ((Lambda.ParallelHistory.single (Lambda.singleContraction outer)).append (.single l))
      ((Lambda.ParallelHistory.single (Lambda.singleContraction inner)).append (.single h)) :=
  .moves ⟨_,_,l,h⟩

private def input := run (initial afterOuter.erase) (posTail.paths.map address)
private def finalImage := input.get (by decide)
def coordinates (i j : Bool) := ((outerSite i,originalY),(innerSite j,originalZ ++ [.body]))

private def expected (i j : Bool) (v b : Addr) :=
  if v = openOccurrence i j ∧ b = copyY i then some (coordinates i j) else none

private theorem checks : [false,true].all (fun i => [false,true].all (fun j =>
    (FiniteSourceHistory.addresses finalImage).all (fun v => (FiniteSourceHistory.addresses finalImage).all (fun b =>
      probe openPlace openSource name (posTail.paths.map address) (negTail.paths.map address) i j v b ==
        expected i j v b)))) = true := by decide +kernel

private theorem all_addresses (i j : Bool) (v b : Addr) :
    probe openPlace openSource name (posTail.paths.map address) (negTail.paths.map address) i j v b =
      expected i j v b := by
  let positions := FiniteSourceHistory.addresses finalImage
  have bit (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  by_cases valid : v ∈ positions ∧ b ∈ positions
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp checks i (bit i)) j (bit j)) v valid.1) b valid.2)
  · have miss : ¬ (v = openOccurrence i j ∧ b = copyY i) := by
      rintro ⟨rfl,rfl⟩
      apply valid
      cases i <;> cases j <;> decide
    rw [expected,if_neg miss]
    cases hit : probe openPlace openSource name (posTail.paths.map address) (negTail.paths.map address) i j v b with
    | none => rfl
    | some pair =>
      have ran : run (initial afterOuter.erase) (posTail.paths.map address) = some finalImage := (Option.some_get _).symm
      exact (valid (LampingPinHistories.probe_positions positive ran hit)).elim

theorem bindings (l : Lambda.ParallelStep posMembers (encode afterOuter.erase) x)
    (h : Lambda.ParallelStep negMembers (encode afterInner.erase) y) (i j : Bool) (v b : Addr) :
    probe openPlace openSource name (l.paths.map address) (h.paths.map address) i j v b =
      (if v = openOccurrence i j ∧ b = copyY i then some (coordinates i j) else none) := by
  have ex := l.endpoint posTail
  have ey := h.endpoint negTail
  subst x y
  have eq := LampingPinHistories.permutation positive negative
    (Lambda.PermEq.development l posTail) (Lambda.PermEq.development h negTail)
  simp only [Lambda.ParallelHistory.single_derivation] at eq
  exact (congrFun (congrFun (congrFun (congrFun eq i) j) v) b).trans (all_addresses i j v b)

private def births (r : RefState) (p n : Nat) :=
  LampingContactTransport.directBirth spread 2 7 6 r.past p && LampingContactTransport.directBirth spread 3 12 11 r.past n

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem first_births : First.check births 11 Trace.openStart = true := by decide +kernel

theorem named_at_first (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : ProducerBindingTransport.key r p n = some name := by
  obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp
    (((First.check_sound first_births o).at_first (First.before_of_history pre first) live).2)
  apply ProducerBindingTransport.key_iff.mpr
  simp only [SocketCausality.atNode,RefState.initialNet_steps pre]
  constructor
  · exact LampingContactTransport.direct_name (by decide +kernel) (by decide +kernel)
      (rhs := ForkChainLabels.lamPatch) rfl rfl pos
  · exact LampingContactTransport.direct_name (by decide +kernel) (by decide +kernel)
      (rhs := ForkChainLabels.lamPatch) rfl rfl neg

/-- The single-cut check can read all sockets, yet misses every binding.
    The two-cut probe uses the same producer name in the same physical state. -/
theorem single_window_empty : ∃ w, LampingNamedWindow.window openPlace openSource name.1 = some w ∧
    (∀ i j, LampingNamedWindow.rows openPlace openSource name w i j = some []) ∧
    LampingNamedWindow.query openPlace openSource name = none := by
  let w := (LampingNamedWindow.window openPlace openSource name.1).get (by decide +kernel)
  exact ⟨w,(Option.some_get _).symm,by decide +kernel,by decide +kernel⟩

/-- One reachable Lamping graph checks both endpoints for every native
    first encounter and every independently completed pair of source paths. -/
theorem first_comm :
    ∃ before after_, LampingProjection.FamilyAccess (encode openSource) (encode afterOuter.erase)
      dst [copies false,copies true] before after_ ∧
      ∀ {o k r p n}, Schedule.Steps (RefStep o) k Trace.openStart r → Trace.NoEarlierFan r →
        HistoryOracle.LiveFan r p n →
        ∃ key, ProducerBindingTransport.key r p n = some key ∧
          ∀ {x y} (l : Lambda.ParallelStep posMembers (encode afterOuter.erase) x)
            (h : Lambda.ParallelStep negMembers (encode afterInner.erase) y),
            let test := probe openPlace openSource key (l.paths.map address) (h.paths.map address)
            (∀ i j v b, (test i j v b).isSome = true ↔ OpenLampingFamily.PortWire after_ r p n i j v b) ∧
            ∀ d, PreservesBinding (fun i j => ∃ v b, (test i j v b).isSome = true) d ↔ d = false := by
  obtain ⟨before,after_,stage⟩ := OpenLampingFamily.shared_stage
  refine ⟨before,after_,stage,?_⟩
  intro o k r p n pre first live
  refine ⟨name,named_at_first pre first live,?_⟩
  intro x y l h
  dsimp only
  constructor
  · intro i j v b
    rw [bindings l h,OpenLampingFamily.exact_wire stage.after_matches pre first live]
    split <;> simp_all
  · have full (i j : Bool) := bindings l h i j (openOccurrence i j) (copyY i)
    have yes (i j : Bool) : ∃ v b,
        (probe openPlace openSource name (l.paths.map address) (h.paths.map address) i j v b).isSome = true :=
      ⟨openOccurrence i j,copyY i,by rw [full i j]; simp⟩
    intro d
    cases d with
    | false => simp [PreservesBinding,yes,Patch.supports_comm]
    | true => simp [PreservesBinding,yes,Patch.supports_ann]

theorem supported_iff (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (l : Lambda.ParallelStep posMembers (encode afterOuter.erase) x)
    (h : Lambda.ParallelStep negMembers (encode afterInner.erase) y) :
    HistoryOracle.SupportedChoice r p n d ↔
      PreservesBinding (fun i j => ∃ v b, ((ProducerBindingTransport.key r p n).bind fun key =>
        probe openPlace openSource key (l.paths.map address) (h.paths.map address) i j v b).isSome = true) d := by
  obtain ⟨_,_,stage,cert⟩ := first_comm
  obtain ⟨key,named,reads⟩ := cert pre first live
  rw [LampingReferenceChoices.open_crossing stage pre first live,named]
  simp only [Option.bind_some, (reads l h).1]

theorem producer_events : LampingJoinedPorts.events (compileRoot openPlace openSource) (initial openSource) name =
    some (([],afterOuter),(innerRedex,afterInner)) := by decide +kernel

private theorem joined_canonical (i j : Bool) :
    LampingJoinedPorts.table (compileRoot openPlace openSource) (initial openSource) name
      (posTail.paths.map address) (negTail.paths.map address) i j = some [(openOccurrence i j,copyY i)] := by
  cases i <;> cases j <;> decide +kernel

theorem first_reference (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) :
    ∃ key, ProducerBindingTransport.key r p n = some key ∧
      LampingJoinedPorts.ReadsAt (.nil (encode openSource)) (compileRoot openPlace openSource) (initial openSource) key
        (fun i j => some [(openOccurrence i j,copyY i)]) := by
  have read := LampingJoinedPorts.initial_singletons OpenPlacementResult.closed producer_events outer inner
    (by decide +kernel) (by decide +kernel) posTail negTail
  exact ⟨name,named_at_first pre first live,(funext fun i => funext (joined_canonical i)) ▸ read⟩

/-- Every native first contact and each pair of complete residual
    developments gives exactly one lexical edge in each cell. -/
theorem joined_ports (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (l : Lambda.ParallelStep posMembers (encode afterOuter.erase) x)
    (h : Lambda.ParallelStep negMembers (encode afterInner.erase) y) (i j : Bool) :
    LampingJoinedPorts.atNative r p n (initial openSource) (l.paths.map address) (h.paths.map address) i j =
      some [(openOccurrence i j,copyY i)] := by
  cases l.endpoint posTail
  cases h.endpoint negTail
  rw [LampingJoinedPorts.at_named pre (named_at_first pre first live)]
  have eq := LampingJoinedPorts.permutation producer_events
    (Lambda.PermEq.development l posTail) (Lambda.PermEq.development h negTail)
  simp only [Lambda.ParallelHistory.single_derivation] at eq
  exact (congrFun (congrFun eq i) j).trans (joined_canonical i j)

theorem joined_comm (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (l : Lambda.ParallelStep posMembers (encode afterOuter.erase) x)
    (h : Lambda.ParallelStep negMembers (encode afterInner.erase) y) :
    BindingChoice.select (LampingJoinedPorts.atNative r p n (initial openSource) (l.paths.map address) (h.paths.map address)) =
      some false := by
  rw [funext fun i => funext (joined_ports pre first live l h i)]
  decide +kernel

theorem joined_supported (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (l : Lambda.ParallelStep posMembers (encode afterOuter.erase) x)
    (h : Lambda.ParallelStep negMembers (encode afterInner.erase) y) :
    HistoryOracle.SupportedChoice r p n d ↔
      BindingChoice.select (LampingJoinedPorts.atNative r p n (initial openSource) (l.paths.map address) (h.paths.map address)) = some d := by
  rw [← HistoryOracle.query_iff pre,HistoryOracle.query_at_open pre first live,joined_comm pre first live l h]

end S8S10.PortOrigin.OpenLampingPinHistories
