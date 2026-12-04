import S8S10.RepeatedPinRead
import S8S10.AmbientHistoryObserver

namespace S8S10.PortOrigin.RepeatedAmbientCrossing

open Schedule (Trace)
open RepeatedTrace (initial placement)
open RepeatedSource (source)
open RepeatedCoverageFrontier (closed)
open ExtendedSourceMachine (Read Fires)
open RepeatedBinderHistory (positive negative xBinder)
open GroupedReferenceProjection (charge)

/-- Fix the source evidence and the reference successor as soon as the
    scheduler fires a fan following the first COMM. Every finite physical
    continuation, including the empty one and ones with later fans,
    admits the same ambient root observation at every depth. -/
theorem next (before : Trace (Fire FrontCopyMachine.machine) cs
    (graphOf (GroupedRequestMachine.init placement source)) g)
    (comm : ∃ c ∈ cs, c.commit.bind Action.pairing = some false)
    (edge : Fire FrontCopyMachine.machine g c h) (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ fs r f u xs rows, Trace (Fires source) fs initial r ∧ cs = fs.map charge ∧
      Fires source r f u ∧ c = charge f ∧ c.commit.bind Action.pairing = some true ∧
      Read source r f.positiveId f.negativeId xs rows ∧
      (∀ b, PreservesBinding (BindingChoice.binding rows) b ↔ b = true) ∧
      (∀ use, (SocketCausality.atNode r f.positiveId .dupPos).bind RepeatedNewbornPin.outputUse = some use →
        ∀ i j call, rows i j = some [(Lineage.inserted (positive i) (negative use),
          Lineage.inserted (positive call) xBinder)] ↔ i = j ∧ call = i) ∧
      ∀ {ds target}, Trace (Fire FrontCopyMachine.machine) ds h target →
        ∃ hs z, Trace (Fires source) hs u z ∧ ds = hs.map charge ∧
          (∀ fallback, Trace (RefFire (SourcePrefixReplay.completeWith (SourceTableReference.answer Read) fallback))
            (fs ++ f :: hs) initial z) ∧
          (∀ depth, AmbientHistoryRead.atFuel z depth = AmbientCopyObservation.atFuel target depth) ∧
          ∀ v, AmbientHistoryRead.denotes z v ↔ AmbientCopySpec.physical target v := by
  obtain ⟨fs,r,f,u,xs,rows,history,paid,_,strict,cost,net,read,sel,_,ann,marks,_⟩ :=
    RepeatedStrictCrossing.next before comm edge fan
  refine ⟨fs,r,f,u,xs,rows,history,paid,strict,cost,by simpa only [cost,charge,Option.bind_some] using ann,
    read,((BindingChoice.select_eq_some_iff ..).mp sel).2,fun use pin => (marks use pin).2,?_⟩
  intro ds target tail
  have pre := ((SourceTableSemantics.explained_iff ExtendedSourceMachine.compatible closed (.nil (s := initial))).mp
    (history.append (.cons strict .nil))).1
  obtain ⟨hs,z,path,costs,same,_,_⟩ := FrontCopyPrefixRead.lift (A := placement) closed pre.steps (net.symm ▸ tail)
  have strictTail := (RepeatedPinRead.pool pre.steps path).1
  have last := (pre.append path).steps
  exact ⟨hs,z,strictTail,costs,(ExtendedSourceMachine.public_prefix closed).mp
    (history.append (.cons strict strictTail)),fun depth => same ▸ AmbientHistoryRead.agreement closed last depth,
    fun _ => same ▸ AmbientHistoryRead.root_agreement closed last⟩

end S8S10.PortOrigin.RepeatedAmbientCrossing
