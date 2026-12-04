import S8S10.RepeatedProducerIdentity
import S8S10.RepeatedNewbornPin
import S8S10.RepeatedNextSourceInterval
import S8S10.RepeatedCommBudget
import S8S10.FinitePublicCoverage

namespace S8S10.PortOrigin.RepeatedNextAllSchedules

open Schedule (Steps Trace)
open RepeatedCoverageFrontier (closed)
open RepeatedAllScheduleContacts (classify live_class empty_probe)
open FrontCopyFanHistory (compareRequests)
open HistoryOracle (LiveFan)
open RepeatedTrace (initial)
open GroupedReferenceProjection (charge)

abbrev Provider := (s : HistoryOracle.Site) → HistoryOracle.Observation s

/-- Both arms inspect the four lexical cells of the actual waiting pair.
    The second can already see a marked substitution in the initial source.
    The six representative events enter the coverage proof only. -/
def query (v : Provider) : SourcePrefixReplay.Lookup := fun r p n =>
  HistoryOracle.queryWith v r p n <|>
    BindingChoice.select (FanJointWitness.cells r p n (FiniteSourceHistory.initial RepeatedSource.source))

theorem total (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n) (v : Provider) :
    query v r p n = some (compareRequests r p n) := by
  cases h : HistoryOracle.locate r p n with
  | some s =>
    have yes := (HistoryOracle.queryWith_iff v pre).mpr
      (RepeatedGridReplay.supported .frontCopy (A := RepeatedTrace.placement) pre
        ((HistoryOracle.locate_iff pre).mp h))
    change HistoryOracle.queryWith v r p n = some (compareRequests r p n) at yes
    simp [query,yes]
  | none =>
    obtain ⟨i,_,hit⟩ := live_class pre live
    have small : i.val < 3 := by
      apply Classical.byContradiction
      intro ge
      let j : Fin 3 := ⟨i.val - 3, by omega⟩
      have eq : RepeatedProducerIdentity.index j = i := Fin.ext (by dsimp [RepeatedProducerIdentity.index,j]; omega)
      have found := RepeatedProducerIdentity.locate j pre live (eq ▸ hit)
      rw [h] at found
      contradiction
    simp [query,HistoryOracle.queryWith,h,FanJointWitness.select_cells,empty_probe pre live hit,small]

theorem covers (q : SourcePrefixReplay.Lookup) (v : PublicPrefixReplay.Observers) :
    SourceWindowExtension.Covers q v RepeatedTrace.placement RepeatedSource.source := by
  intro k r p n pre live miss
  cases old : HistoryOracle.queryWith v.history r p n with
  | some b =>
    simp [PublicPrefixReplay.base,ForkChainSpec.query,ResidualSourceSpec.query,
      IdentityForkOracle.combined,old] at miss
  | none =>
    have answer := total pre live v.history
    simp [query,old,FanJointWitness.select_cells] at answer
    have src := RefState.source_of_steps closed pre
    apply Or.inr
    apply (FanBindingPrefix.grouped_window_iff src).mpr
    apply Or.inr ∘ Or.inr
    refine ⟨compareRequests r p n,[],(FanBindingPrefix.observe_iff src).mpr ⟨⟨_,rfl⟩,[],[],rfl,?_⟩⟩
    exact (FanBindingPrefix.probe_iff (xs := []) src rfl).mp answer

/-- The occupied auxiliary routes read from the source at this pair. -/
def bound (v : Provider) (r : RefState) (p n : Nat) : Bool → Bool → Prop :=
  match HistoryOracle.locate r p n with
  | some s => BindingChoice.binding ((v s).probe r p n)
  | none => BindingChoice.binding (FanJointWitness.cells r p n (FiniteSourceHistory.initial RepeatedSource.source))

theorem preserves (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (v : Provider) (d : Bool) : PreservesBinding (bound v r p n) d ↔ d = compareRequests r p n := by
  cases loc : HistoryOracle.locate r p n with
  | some s =>
    have hit := (HistoryOracle.queryWith_iff v pre).mpr
      (RepeatedGridReplay.supported .frontCopy (A := RepeatedTrace.placement) pre
        ((HistoryOracle.locate_iff pre).mp loc))
    simp only [HistoryOracle.queryWith,loc] at hit
    simpa only [bound,loc] using ((BindingChoice.select_eq_some_iff ..).mp hit).2 d
  | none =>
    have hit := total pre live v
    simp [query,HistoryOracle.queryWith,loc] at hit
    simpa only [bound,loc] using ((BindingChoice.select_eq_some_iff ..).mp hit).2 d

/-- The bound on COMM multiplicity is an independent check on timing.
    The table in 'total' still supplies the positive source witness. -/
theorem remaining_ann (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (spent : ∃ f ∈ r.past, f.action.pairing = some false) : compareRequests r p n = true := by
  cases bit : compareRequests r p n with
  | true => rfl
  | false =>
    let move : Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
    have mem : move ∈ First.moves r.net := (First.mem_moves ..).mpr live
    have bound := RepeatedCommBudget.front (pre.snoc ⟨_,NativeCoverageTree.next_fire (o := compareRequests) mem⟩)
    obtain ⟨f,prior,comm⟩ := spent
    simp [NativeCoverageTree.next,move,frameOf,actionOf,bit] at bound
    exact False.elim (bound f prior comm)

/-- Source justification, physical step and all observations after it
    refer to the same redex and successor. -/
def Crossing (r : RefState) (c : Charge) (h : Graph GroupedRequestMachine.Node) : Prop :=
    ∃ f u, RefFire compareRequests r f u ∧ c = charge f ∧ graphOf (FrontCopyReplay.decode u) = h ∧
      f.action.pairing = some true ∧
      (∀ v : Provider, query v r f.positiveId f.negativeId = some true ∧
        ∀ d, PreservesBinding (bound v r f.positiveId f.negativeId) d ↔ d = true) ∧
      ∀ {ds target}, Trace (Fire FrontCopyMachine.machine) ds h target →
        ∃ fs z, ds = fs.map charge ∧
          (∀ v rem, Trace (RefFire (SourceWindowExtension.reference (fun _ _ _ => none) v rem))
            (f :: fs) r z) ∧
          (∀ depth, FrontCopyTerminal.atFuel z depth = GroupedKeyedObservation.atFuel target depth) ∧
          ∀ term, FrontCopyTerminal.fanObservation.denotes z term ↔ RetainedRoot.physical target term

theorem after_comm (pre : Steps (RefStep compareRequests) k initial r)
    (spent : ∃ f ∈ r.past, f.action.pairing = some false)
    (edge : Fire FrontCopyMachine.machine (graphOf (FrontCopyReplay.decode r)) c h)
    (fan : (c.commit.bind Action.pairing).isSome = true) : Crossing r c h := by
  have wf : (FrontCopyReplay.decode r).WellFormed (cellSignature GroupedRequestMachine.Record Empty) [.neg] := by
    change (GroupedRequestMachine.decorate r.net _).wellFormedB _ _ = true
    rw [GroupedRequestMachine.decorate_wellFormed]
    exact reference_compiled_wellFormed closed pre
  obtain ⟨f,u,old,paid,there⟩ := FrontCopyReplay.physical_step wf edge
  have native := (FrontCopyFanRefinement.fire_iff (A := RepeatedTrace.placement) closed pre).mpr old
  have present : f.action.pairing.isSome = true := by simpa [paid,charge] using fan
  obtain ⟨bit,atFan⟩ := Option.isSome_iff_exists.mp present
  have live := SourcePrefixReplay.fan_active native atFan
  have ann := remaining_ann pre live spent
  have recorded : f.action.pairing = some true := by
    cases native with
    | @fire i j a b rhs active rule =>
      by_cases both : a = .dupPos ∧ b = .dupNeg
      · simpa [frameOf,actionOf,both] using ann
      · simp [frameOf,actionOf,both] at present
  refine ⟨f,u,native,paid,there,recorded,fun v => ⟨(total pre live v).trans (congrArg some ann),
    fun d => (preserves pre live v d).trans (by rw [ann])⟩,?_⟩
  intro ds target tail
  obtain ⟨fs,z,tr,cost,_,fuel,root⟩ := FrontCopyPrefixRead.lift (A := RepeatedTrace.placement)
    closed (pre.snoc ⟨f,native⟩) (there.symm ▸ tail)
  let empty : SourcePrefixReplay.Lookup := fun _ _ _ => none
  have sound : SourceWindowExtension.Sound empty := fun _ _ _ hit => by cases hit
  exact ⟨fs,z,cost, fun v rem => (FinitePublicCoverage.trace_iff (q := empty) (v := v)
    sound closed (covers empty v) pre rem).mp (.cons native tr),fuel,root⟩

/-- Start at the compiled physical graph. The prefix may contain any
    interleaving before the COMM; neither its index nor node IDs are given. -/
theorem scheduled (pre : Trace (Fire FrontCopyMachine.machine) cs
    (graphOf (GroupedRequestMachine.init RepeatedTrace.placement RepeatedSource.source)) g)
    (comm : ∃ cost ∈ cs, cost.commit.bind Action.pairing = some false)
    (event : Fire FrontCopyMachine.machine g c h) (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ fs r, Trace (RefFire compareRequests) fs initial r ∧ cs = fs.map charge ∧
      graphOf (FrontCopyReplay.decode r) = g ∧ Crossing r c h := by
  have seed := FrontCopyReplay.decode_initial RepeatedTrace.placement closed
  have start : Steps (RefStep compareRequests) 0 initial initial := .nil
  obtain ⟨fs,r,path,paid,here,_,_⟩ := FrontCopyPrefixRead.lift (A := RepeatedTrace.placement)
    closed start ((congrArg graphOf seed).symm ▸ pre)
  obtain ⟨cost,member,pair⟩ := comm
  obtain ⟨f,used,rfl⟩ := List.mem_map.mp (paid ▸ member)
  have hist : r.past = fs.reverse := by simpa [RepeatedTrace.initial,refInit] using FixedReference.past_of_trace path
  exact ⟨fs,r,path,paid,here,after_comm path.steps ⟨f,hist ▸ List.mem_reverse.mpr used,pair⟩ (here ▸ event) fan⟩

end S8S10.PortOrigin.RepeatedNextAllSchedules
