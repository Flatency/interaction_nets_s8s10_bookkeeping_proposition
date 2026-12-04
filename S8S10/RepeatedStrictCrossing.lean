import S8S10.RepeatedSourceCrossing
import S8S10.RepeatedNewbornPin
import S8S10.ExtendedSourceMachine
import S8S10.SourceTableQuietPrefix
import S8S10.SourceReadAdequacy

namespace S8S10.PortOrigin.RepeatedStrictCrossing

open Schedule (Steps Trace)
open RepeatedTrace (initial)
open RepeatedSource (source)
open RepeatedCoverageFrontier (closed)
open RepeatedBinderHistory (positive negative xBinder)
open FrontCopyFanHistory (compareRequests)
open GroupedReferenceProjection (charge)
open ExtendedSourceMachine (Read Fires)
open HistoryOracle (LiveFan)

/-- The COMM output pin selects a static use. At that very pair, the
    public reader obtains the two dynamic binders from a marked source
    window, including both empty off-diagonal entries. -/
theorem newborn (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (pin : (SocketCausality.atNode r p .dupPos).bind RepeatedNewbornPin.outputUse = some use) :
    let rows := RepeatedOperandInterval.cell r p n
    Read source r p n [] rows ∧
    (∀ i j call, rows i j = some [(Lineage.inserted (positive i) (negative use),
      Lineage.inserted (positive call) xBinder)] ↔ i = j ∧ call = i) ∧
    (∀ i j, rows i j = some (if i = j then [(RepeatedNewbornObservation.sourceSite use).wire i] else [])) ∧
    BindingChoice.select rows = some true := by
  obtain ⟨loc,owners,_,_⟩ := RepeatedNewbornPin.newborn pre live pin
  have cells := RepeatedNewbornObservation.source_cells use
  have full : ∀ i j, ((RepeatedNewbornObservation.sourceSite use).cell
      (FiniteSourceHistory.initial source) i j).isSome = true := fun i j => by rw [cells]; rfl
  have eq : RepeatedOperandInterval.cell r p n =
      (RepeatedNewbornObservation.sourceSite use).cell (FiniteSourceHistory.initial source) := by
    funext i j
    simp [RepeatedOperandInterval.cell,loc]
  exact ⟨eq ▸ Or.inl (Or.inl (SourceBindingAgreement.Read.frozen loc rfl full)),
    owners,eq ▸ cells,eq ▸ FrozenFanContact.choice full⟩

private theorem source_ann (path : Trace (RefFire compareRequests) fs initial r)
    (comm : ∃ f ∈ fs, f.action.pairing = some false) (live : LiveFan r p n) :
    SourceTableSemantics.Justifies Read source r p n true := by
  obtain ⟨rows,observed,pick⟩ := RepeatedSourceCrossing.after_first path comm live
  have src := RefState.source_of_steps closed path.steps
  cases observed with
  | atSource xs bound legal =>
    have witness := (FanBindingPrefix.probe_iff src legal).mp (FanJointWitness.select_cells.symm.trans pick)
    obtain ⟨table,read,sel⟩ := (SourceBindingAgreement.read_iff src).mpr (Or.inl witness)
    exact ⟨xs,table,Or.inl (Or.inl read),sel⟩
  | afterCopy xs bound found legal window fired =>
    exact ⟨xs,_,Or.inl (Or.inl (SourceBindingAgreement.Read.identity found legal window fired)),pick⟩

/-- The physical scheduler chooses the crossing. Only a prior COMM and the
    presence of a fan/fan charge are input. Every admissible fallback replays
    the same charged prefix from compilation through the chosen observation. -/
theorem next (before : Trace (Fire FrontCopyMachine.machine) cs
    (graphOf (GroupedRequestMachine.init RepeatedTrace.placement source)) g)
    (comm : ∃ c ∈ cs, c.commit.bind Action.pairing = some false)
    (edge : Fire FrontCopyMachine.machine g c h) (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ fs r f u xs rows, Trace (Fires source) fs initial r ∧ cs = fs.map charge ∧
      graphOf (FrontCopyReplay.decode r) = g ∧ Fires source r f u ∧ c = charge f ∧
      graphOf (FrontCopyReplay.decode u) = h ∧
      Read source r f.positiveId f.negativeId xs rows ∧ BindingChoice.select rows = some true ∧
      SourceTableReference.answer Read r f.positiveId f.negativeId = some true ∧
      f.action.pairing = some true ∧
      (∀ use, (SocketCausality.atNode r f.positiveId .dupPos).bind RepeatedNewbornPin.outputUse = some use →
        rows = RepeatedOperandInterval.cell r f.positiveId f.negativeId ∧
        ∀ i j call, rows i j =
          some [(Lineage.inserted (positive i) (negative use),Lineage.inserted (positive call) xBinder)] ↔
            i = j ∧ call = i) ∧
      ∀ {ds target}, Trace (Fire FrontCopyMachine.machine) ds h target → FirstCommPhysicalPrefixes.NoMeeting ds →
        ∃ hs z, ds = hs.map charge ∧ Trace (Fires source) hs u z ∧
          (∀ fallback, Trace (RefFire (SourcePrefixReplay.completeWith (SourceTableReference.answer Read) fallback))
            (fs ++ f :: hs) initial z) ∧
          (∀ depth, FrontCopyTerminal.atFuel z depth = GroupedKeyedObservation.atFuel target depth) ∧
          ∀ v, FrontCopyTerminal.fanObservation.denotes z v ↔ RetainedRoot.physical target v := by
  have seed := FrontCopyReplay.decode_initial RepeatedTrace.placement closed
  obtain ⟨fs,r,path,paid,here,_,_⟩ := FrontCopyPrefixRead.lift (A := RepeatedTrace.placement)
    closed (.nil (s := initial)) ((congrArg graphOf seed).symm ▸ before)
  have wf : (FrontCopyReplay.decode r).WellFormed (cellSignature GroupedRequestMachine.Record Empty) [.neg] := by
    change (GroupedRequestMachine.decorate r.net _).wellFormedB _ _ = true
    rw [GroupedRequestMachine.decorate_wellFormed]
    exact reference_compiled_wellFormed closed path.steps
  obtain ⟨f,u,step,cost,there⟩ := FrontCopyReplay.physical_step wf (here ▸ edge)
  have native := (FrontCopyFanRefinement.fire_iff closed path.steps).mpr step
  obtain ⟨bit,hasBit⟩ := Option.isSome_iff_exists.mp (show f.action.pairing.isSome = true by simpa [cost,charge] using fan)
  have live := SourcePrefixReplay.fan_active native hasBit
  obtain ⟨prior,mem,committed⟩ := comm
  obtain ⟨earlier,used,rfl⟩ := List.mem_map.mp (paid ▸ mem)
  obtain ⟨xs,rows,read,selected,fromPin⟩ : ∃ xs rows, Read source r f.positiveId f.negativeId xs rows ∧
      BindingChoice.select rows = some true ∧
      ∀ use, (SocketCausality.atNode r f.positiveId .dupPos).bind RepeatedNewbornPin.outputUse = some use →
        rows = RepeatedOperandInterval.cell r f.positiveId f.negativeId := by
    cases pin : (SocketCausality.atNode r f.positiveId .dupPos).bind RepeatedNewbornPin.outputUse with
    | none =>
      obtain ⟨xs,rows,read,selected⟩ := source_ann path ⟨earlier,used,committed⟩ live
      exact ⟨xs,rows,read,selected,fun _ impossible => by cases impossible⟩
    | some use =>
      obtain ⟨read,_,_,selected⟩ := newborn path.steps live pin
      exact ⟨[],_,read,selected,fun _ _ => rfl⟩
  have why : SourceTableSemantics.Justifies Read source r f.positiveId f.negativeId true :=
    ⟨xs,rows,read,selected⟩
  have strictPath := ExtendedSourceMachine.prior_trace (GroupedSourceMachine.old_trace
    (SourceReadAdequacy.of_covered closed RepeatedIdentityCoverage.covered (.nil (s := initial)) path))
  have strictStep := ExtendedSourceMachine.prior_trace (GroupedSourceMachine.old_trace
    (SourceReadAdequacy.of_covered closed RepeatedIdentityCoverage.covered path.steps (.cons native .nil)))
  have strict : Fires source r f u := by cases strictStep with | cons s t => cases t; exact s
  have ann := ExtendedSourceMachine.coherent live (strict.2 bit hasBit) why
  subst bit
  refine ⟨fs,r,f,u,xs,rows,strictPath,paid,here,strict,cost,there,read,selected,
    (SourceTableReference.reachable_answer ExtendedSourceMachine.compatible closed path.steps).mpr why,
    hasBit,fun use pin => ⟨fromPin use pin,by rw [fromPin use pin]; exact (newborn path.steps live pin).2.1⟩,?_⟩
  intro ds target tail quiet
  obtain ⟨hs,z,rest,charges,_,fuel,root⟩ := SourceTableReference.quiet_physical_prefix
    ExtendedSourceMachine.compatible closed (strictPath.append (.cons strict .nil)) (there.symm ▸ tail) quiet
  exact ⟨hs,z,charges,rest,(ExtendedSourceMachine.public_prefix closed).mp
    (strictPath.append (.cons strict rest)),fuel,root⟩

end S8S10.PortOrigin.RepeatedStrictCrossing
