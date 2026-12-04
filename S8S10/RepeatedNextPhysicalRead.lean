import S8S10.RepeatedNextPhysicalInterval
import S8S10.RepeatedNextOriginTable

namespace S8S10.PortOrigin.RepeatedNextPhysicalRead

open Schedule (Trace)
open RepeatedTrace (initial placement)
open RepeatedSource (source)
open RepeatedCoverageFrontier (closed)
open FrontCopyFanHistory (compareRequests)
open GroupedReferenceProjection (charge)
open ExtendedSourceMachine (Read Fires)
open RepeatedNextPhysicalInterval (Phys pairing locate)
open RepeatedNextOriginTable (Origin rows newbornWire)

/-- Both observations are partial. Equality at a given depth includes two
    unfinished traversals; the last clause compares denotations at the root. -/
def Observes (r : RefState) (g : Graph GroupedRequestMachine.Node) : Prop :=
  (∀ depth, AmbientHistoryRead.atFuel r depth = AmbientCopyObservation.atFuel g depth) ∧
  ∀ v, AmbientHistoryRead.denotes r v ↔ AmbientCopySpec.physical g v

/-- The reference successor is chosen once, before quantifying over the
    physical continuation. Every lifted prefix retains its individual charges. -/
def Continues (u : RefState) (h : Graph GroupedRequestMachine.Node) : Prop :=
  ∀ {ds target}, Trace Phys ds h target → ∃ hs z,
    Trace (Fires source) hs u z ∧ ds = hs.map charge ∧
    graphOf (FrontCopyReplay.decode z) = target ∧ Observes z target

/-- All completions of the public source oracle replay the very same
    frames up to the observation. Their default answers play no role. -/
theorem Continues.replay (tail : Continues u h) (prior : Trace (Fires source) fs initial u)
    (physical : Trace Phys ds h target) : ∃ hs z, ds = hs.map charge ∧
    (∀ fallback, Trace (RefFire (SourcePrefixReplay.completeWith (SourceTableReference.answer Read) fallback))
      (fs ++ hs) initial z) ∧ Observes z target := by
  obtain ⟨hs,z,steps,fees,_,obs⟩ := tail physical
  exact ⟨hs,z,fees,(ExtendedSourceMachine.public_prefix closed).mp (prior.append steps),obs⟩

/-- Lift finite physical continuations from this particular reference history. -/
theorem continues (pre : Trace (RefFire compareRequests) fs initial u)
    (rep : graphOf (FrontCopyReplay.decode u) = h) : Continues u h := by
  intro ds target physical
  obtain ⟨hs,z,path,fees,last,_,_⟩ := FrontCopyPrefixRead.lift (A := placement) closed pre.steps (rep.symm ▸ physical)
  have reached := (pre.append path).steps
  exact ⟨hs,z,(RepeatedPinRead.pool pre.steps path).1,fees,last,
    fun depth => last ▸ AmbientHistoryRead.agreement closed reached depth,
    fun v => last ▸ AmbientHistoryRead.root_agreement (v := v) closed reached⟩

/-- Use the two cuts computed from the whole physical log. Reconstruct
    the actual reference frame, determine the second patch from the marked
    source wires, and carry its successor into any later finite observation. -/
theorem certified (path : Trace Phys cs RepeatedNextPhysicalInterval.start target) (cut : locate cs = some (a,b)) :
    ∃ q h fs r f u xs wire,
      Trace Phys (a.before ++ a.event :: b.before) RepeatedNextPhysicalInterval.start q ∧
      Phys q b.event h ∧ Trace Phys b.after_ h target ∧
      Trace (Fires source) fs initial r ∧ fs.map charge = a.before ++ a.event :: b.before ∧
      graphOf (FrontCopyReplay.decode r) = q ∧ Fires source r f u ∧ b.event = charge f ∧
      graphOf (FrontCopyReplay.decode u) = h ∧
      Origin r f.positiveId f.negativeId xs wire ∧ Read source r f.positiveId f.negativeId xs (rows wire) ∧
      (wire false).2 ≠ (wire true).2 ∧
      (∀ use, (SocketCausality.atNode r f.positiveId .dupPos).bind RepeatedNewbornPin.outputUse = some use →
        ∀ i, wire i = newbornWire use i) ∧
      (∀ choice, PreservesBinding (BindingChoice.binding (rows wire)) choice ↔ choice = true) ∧
      pairing b.event = some true ∧ Continues u h := by
  obtain ⟨_,_,q,h,early,comm,_,first,delay,_,event,fan,post,_⟩ := RepeatedNextPhysicalInterval.split path cut
  have before := early.append (.cons comm delay)
  have seed : graphOf (FrontCopyReplay.decode initial) = RepeatedNextPhysicalInterval.start :=
    congrArg graphOf (FrontCopyReplay.decode_initial placement closed)
  have physical : Trace Phys (a.before ++ a.event :: b.before) (graphOf (FrontCopyReplay.decode initial)) q :=
    seed.symm ▸ before
  obtain ⟨fs,r,prior,fees,here,_,_⟩ := FrontCopyPrefixRead.lift (A := placement) closed (.nil (s := initial)) physical
  have member : a.event ∈ fs.map charge := fees ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨earlier,mem,paid⟩ := List.mem_map.mp member
  have spent : earlier.action.pairing = some false := by simpa [← paid,charge] using first
  have wf : (FrontCopyReplay.decode r).WellFormed (cellSignature GroupedRequestMachine.Record Empty) [.neg] := by
    change (GroupedRequestMachine.decorate r.net _).wellFormedB _ _ = true
    rw [GroupedRequestMachine.decorate_wellFormed]
    exact reference_compiled_wellFormed closed prior.steps
  obtain ⟨f,u,edge,cost,there⟩ := FrontCopyReplay.physical_step wf (here ▸ event)
  have native := (FrontCopyFanRefinement.fire_iff closed prior.steps).mpr edge
  obtain ⟨bit,atFan⟩ := Option.isSome_iff_exists.mp
    (show f.action.pairing.isSome = true by simpa [cost,charge] using fan)
  have live := SourcePrefixReplay.fan_active native atFan
  obtain ⟨xs,wire,origin,read,apart,pin,select⟩ := RepeatedNextOriginTable.recover prior ⟨earlier,mem,spent⟩ live
  have only := ((BindingChoice.select_eq_some_iff ..).mp select).2
  have ann := (SourceTableReference.recorded native atFan).symm.trans
    (ExtendedSourceMachine.compatible.agrees closed prior.steps read select)
  subst bit
  have strict := SourceTableSemantics.of_justified (R := Read) (t := source) native
    (fun d hb => by cases Option.some.inj (hb.symm.trans atFan); exact ⟨xs,rows wire,read,select⟩)
  exact ⟨q,h,fs,r,f,u,xs,wire,before,event,post,(RepeatedPinRead.pool .nil prior).1,fees.symm,here,
    strict,cost,there,origin,read,apart,pin,only,by simpa [cost,charge] using atFan,
    continues (prior.append (.cons native .nil)) there⟩

end S8S10.PortOrigin.RepeatedNextPhysicalRead
