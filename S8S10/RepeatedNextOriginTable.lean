import S8S10.RepeatedStrictCrossing


namespace S8S10.PortOrigin.RepeatedNextOriginTable

open Schedule (Trace)
open RepeatedTrace (initial)
open RepeatedSource (source)
open RepeatedBinderHistory (positive negative xBinder)
open RepeatedCoverageFrontier (closed)
open FrontCopyFanHistory (compareRequests)
open SocketCausality (atNode)
open RepeatedNewbornPin (outputUse)
open HistoryOracle (LiveFan)
open Development (Mark)
open ExtendedSourceMachine (Read)
open RepeatedAllScheduleContacts (producer)

attribute [local irreducible] RepeatedAllScheduleContacts.producer

abbrev Wire := Mark × Mark
def rows (wire : Bool → Wire) : FanJointWitness.Cells := fun i j => some (if i = j then [wire i] else [])
def newbornWire (use i : Bool) : Wire :=
  (Lineage.inserted (positive i) (negative use),Lineage.inserted (positive i) xBinder)

/-- A COMM output remembers a static operand. The identity case recovers
    both principals from a single LAM spread and checks a marked source step. -/
inductive Origin (r : RefState) (p n : Nat) : List Source.Addr → (Bool → Wire) → Prop
  | newborn (use : Bool) (pin : (atNode r p .dupPos).bind outputUse = some use)
      (found : FrozenFanContact.locate r p n = some (RepeatedNewbornObservation.sourceSite use)) :
      Origin r p n [] (newbornWire use)
  | identity (d : GeneralIdentityBindings.Description) (obj req : SocketCausality.Tree)
      (positive : atNode r p .dupPos = some (DynamicBinderAncestry.lamOut 2 obj req))
      (negative : atNode r n .dupNeg = some (DynamicBinderAncestry.lamOut 3 obj req))
      (found : GeneralIdentityBindings.locate r p n = some d)
      (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial source) xs = some s)
      (w : GeneralIdentityBindings.Window d s cut) (fired : FiniteSourceHistory.step s cut = some u) :
      Origin r p n xs w.wire

set_option maxRecDepth 100000 in
private theorem small_output : outputUse (producer 1).1 = some true ∧ outputUse (producer 2).1 = some false := by
  decide +kernel

/-- At a waiting pair the four binding cells and their two distinct
    binders are obtained before the pair fires, for every native prefix
    that has passed the original COMM. -/
theorem recover (path : Trace (RefFire compareRequests) fs initial r)
    (comm : ∃ f ∈ fs, f.action.pairing = some false) (live : LiveFan r p n) :
    ∃ xs wire, Origin r p n xs wire ∧ Read source r p n xs (rows wire) ∧
      (wire false).2 ≠ (wire true).2 ∧
      (∀ use, (atNode r p .dupPos).bind outputUse = some use → ∀ i, wire i = newbornWire use i) ∧
      BindingChoice.select (rows wire) = some true := by
  cases pin : (atNode r p .dupPos).bind outputUse with
  | some use =>
    obtain ⟨found,_,_,_⟩ := RepeatedNewbornPin.newborn path.steps live pin
    obtain ⟨read,owners,cells,pick⟩ := RepeatedStrictCrossing.newborn path.steps live pin
    have exactTable : RepeatedOperandInterval.cell r p n = rows (newbornWire use) := by
      funext i j
      by_cases eq : i = j
      · subst j
        simpa only [rows,if_pos rfl,newbornWire] using (owners i i i).mpr ⟨rfl,rfl⟩
      · simpa only [rows,if_neg eq] using cells i j
    refine ⟨[],newbornWire use,.newborn use pin found,exactTable ▸ read,?_,?_,exactTable ▸ pick⟩
    · change (Lineage.inserted (positive false) xBinder) ≠ (Lineage.inserted (positive true) xBinder)
      decide +kernel
    · intro v same i
      obtain rfl := Option.some.inj same
      rfl
  | none =>
    obtain ⟨i,key,hit⟩ := RepeatedAllScheduleContacts.live_class path.steps live
    have left := (ProducerBindingTransport.key_iff.mp key).1
    have off : outputUse (producer i).1 = none := by simpa only [left,Option.bind_some] using pin
    have nz := RepeatedSourceCrossing.after_first_not_original path comm hit
    have notOne : i ≠ 1 := by rintro rfl; exact Option.noConfusion (off.symm.trans small_output.1)
    have notTwo : i ≠ 2 := by rintro rfl; exact Option.noConfusion (off.symm.trans small_output.2)
    have late : 3 ≤ i.val := by
      apply Classical.byContradiction
      intro h
      have zero : i.val ≠ 0 := fun h => nz (Fin.ext h)
      have one : i.val ≠ 1 := fun h => notOne (Fin.ext h)
      have two : i.val ≠ 2 := fun h => notTwo (Fin.ext h)
      omega
    have witnessed := RepeatedIdentityCoverage.query path.steps live hit late
    have src := RefState.source_of_steps (A := RepeatedTrace.placement) closed path.steps
    obtain ⟨⟨d,s,cut,found,legal,⟨w⟩⟩,_⟩ := (GeneralIdentityBindings.query_iff src).mp witnessed
    obtain ⟨u,fired⟩ := CompiledForkBeta.step_here w.redex
    obtain ⟨_,obj,req,px,nx,_⟩ := GeneralIdentityBindings.locate_iff.mp found
    have eq : w.cell u = rows w.wire := funext fun i => funext fun j => GeneralIdentityBindings.cell_value w fired i j
    have read : Read source r p n (RepeatedIdentityCoverage.script i) (w.cell u) :=
      Or.inl (Or.inl (SourceBindingAgreement.Read.identity found legal w fired))
    have pick := GeneralIdentityBindings.select w fired
    rw [eq] at read pick
    refine ⟨_,w.wire,.identity d obj req px nx found legal w fired,read,
      GeneralIdentityBindings.distinct_binders w,?_,pick⟩
    intro v no; contradiction

end S8S10.PortOrigin.RepeatedNextOriginTable
