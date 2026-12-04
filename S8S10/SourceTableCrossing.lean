import S8S10.SourceTableQuietPrefix
import S8S10.AmbientHistoryObserver

namespace S8S10.PortOrigin.SourceTableCrossing

open Schedule (Trace)
open SourceTableSemantics (Reader Justifies Compatible Fires)
open GroupedReferenceProjection (charge)
open FrontCopyFanHistory (compareRequests)
open FirstCommPhysicalPrefixes (NoMeeting)

abbrev physical (r : RefState) := graphOf (FrontCopyReplay.decode r)

/-- A reference frame and the physical patch at its two named principals.
    The successor is fixed even for a scheduler which stops observing immediately. -/
structure Crosses (R : Reader) (t : Term) (r : RefState) (p n : Nat) (d : Bool)
    (f : Frame) (u : RefState) : Prop where
  positive : f.positiveId = p
  negative : f.negativeId = n
  action : f.action = actionOf .dupPos .dupNeg d
  strict : Fires R t r f u
  site : FrontCopyFanRefinement.Site r (physical r) (charge f) (physical u) f
  suffix : ∀ {cs target}, Trace (Fire FrontCopyMachine.machine) cs (physical u) target → NoMeeting cs →
    ∃ hs z, cs = hs.map charge ∧ Trace (Fires R t) hs u z ∧ physical z = target ∧
      (∀ o, Trace (RefFire o) (f :: hs) r z ↔ o r p n = d) ∧
      (∀ fuel, AmbientHistoryRead.atFuel z fuel = AmbientCopyObservation.atFuel target fuel) ∧
      ∀ v, AmbientHistoryRead.denotes z v ↔ AmbientCopySpec.physical target v

theorem Crosses.fire (h : Crosses R t r p n d f u) :
    Fire FrontCopyMachine.machine (physical r) (charge f) (physical u) := by
  obtain ⟨raw,a,b,patch,before,_,_,active,rule,_,paid,after_⟩ := h.site
  rw [← before,paid,← after_]
  exact Fire.fire active rule

/-- Exactly the source-supported decisions admit a physical crossing with
    strict reference replay. Requires coverage only at the queried redex
    in the forward construction. -/
theorem crosses_iff (ok : Compatible R) (ct : t.Closed)
    (past : Trace (Fires R t) fs (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    (∃ f u, Crosses R t r p n d f u) ↔ Justifies R t r p n d := by
  constructor
  · rintro ⟨f,u,h⟩
    rw [← h.positive,← h.negative]
    exact h.strict.2 d (by rw [h.action]; rfl)
  · rintro ⟨xs,rows,read,selected⟩
    have prior := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp past).1
    have bit := ok.agrees ct prior.steps read selected
    let m : PortOrigin.Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
    have edge := NativeCoverageTree.next_fire (o := compareRequests) (m := m) ((First.mem_moves ..).mpr live)
    obtain ⟨_,g,_,_,rel⟩ := FrontCopyFanRefinement.refinement.replayTrace prior
      (FrontCopyFanRefinement.refinement.initial A _ ct)
    obtain ⟨a,b,patch,active,rule,commit,after_⟩ := FrontCopyReplay.native_occurrence
      ((FrontCopyFanRefinement.fire_iff ct prior.steps).mp edge)
      (FrontCopyAvailability.enabled_total g _ rel.1.2)
    have checked := SourceTableSemantics.of_justified (R := R) (t := t) edge (by
      intro b hit
      have answer : compareRequests r p n = b := Option.some.inj hit
      exact ⟨xs,rows,read,(answer.symm.trans bit) ▸ selected⟩)
    refine ⟨_,_,⟨rfl,rfl,congrArg (actionOf .dupPos .dupNeg) bit,checked,
      ⟨_,a,b,patch,rfl,GroupedRequestMachine.erase_decorate ..,rfl,active,rule,commit,
        by simp only [charge,commit,noManagers],congrArg graphOf after_.symm⟩,?_⟩⟩
    intro cs target path quiet
    have before := past.append (.cons checked .nil)
    obtain ⟨hs,z,tr,fees,last,_,_⟩ := SourceTableReference.quiet_physical_prefix ok ct before path quiet
    have pre := prior.steps.snoc ⟨_,edge⟩
    have native := ((SourceTableSemantics.explained_iff ok ct pre).mp tr).1
    have reached := (prior.append (.cons edge native)).steps
    refine ⟨hs,z,fees,tr,last,fun o => ?_,fun k => last ▸ AmbientHistoryRead.agreement ct reached k,
      fun v => last ▸ AmbientHistoryRead.root_agreement (v := v) ct reached⟩
    constructor
    · intro replay
      cases replay with
      | cons first _ => exact SourceTableReference.recorded first (congrArg some bit)
    · intro answer
      apply Trace.cons (SourcePrefixReplay.switch_step edge (by
        intro b hit
        exact (answer.trans bit.symm).trans (Option.some.inj hit)))
      exact FixedReference.switch_trace native
        (fun f mem => quiet (charge f) (fees ▸ List.mem_map_of_mem (f := charge) mem)) o

theorem covered_iff (ok : Compatible R) (ct : t.Closed) :
    SourceTableReference.Covered R A t ↔ ∀ {fs r p n}, Trace (Fires R t) fs (refInit A t) r →
      HistoryOracle.LiveFan r p n → ∃ d f u, Crosses R t r p n d f u := by
  constructor
  · intro cover _ _ _ _ past live
    obtain ⟨d,h⟩ := cover past live
    exact ⟨d,(crosses_iff ok ct past live).mpr h⟩
  · intro progress _ _ _ _ past live
    obtain ⟨d,h⟩ := progress past live
    exact ⟨d,(crosses_iff ok ct past live).mp h⟩

end S8S10.PortOrigin.SourceTableCrossing
