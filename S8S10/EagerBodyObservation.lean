import S8S10.GroupedEagerResidualGap
import S8S10.FanStackDepth
import S8S10.FanFreeReadback

namespace S8S10.PortOrigin.EagerBodyObservation

open GroupedSelfLive (src nf closed)
open GroupedEagerResidualGap (seed g producer)
open SourceReportSchedules (Reports Selects reader)
open ProducerBindingTransport (key Key)
open GroupedResidualCertificate (entry)
open SourceTableSemantics (Justifies Fires)
open Schedule (Trace Steps Unlabelled MaximalRun)
open TraceSourceJoin (contacts)
open FrontCopyFanHistory (compareRequests)
open ResidualRequestReadback (observation)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def run (o : Oracle) (n : Nat) := Nat.repeat (ReferenceDriver.tick o) n seed
abbrev ann : Oracle := fun _ _ _ => true
abbrev comm : Oracle := fun _ _ _ => false
abbrev wrongFirst := run ann 20
abbrev wrongSecond := run comm 30
abbrev good := run compareRequests 24

theorem native (o : Oracle) (n : Nat) : Trace (RefFire o) (run o n).past.reverse seed (run o n) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix o n seed
  obtain ⟨fs,path,_⟩ := pre.labels
  change Trace (RefFire o) fs seed (run o n) at path
  have back : (run o n).past = fs.reverse := by simpa only [seed,refInit,List.append_nil] using FixedReference.past_of_trace path
  exact (show (run o n).past.reverse = fs from (congrArg List.reverse back).trans (List.reverse_reverse _)).symm ▸ path

def events (z : RefState) := (contacts [] z.past.reverse).map entry

theorem first_empty : events (GroupedEagerResidualGap.atStep 12) = [] := by decide +kernel
theorem second_pre : events GroupedEagerResidualGap.stop = [(some GroupedSelfLive.pair,false)] := by decide +kernel
theorem ann_sites : events wrongFirst = [(some GroupedSelfLive.pair,true)] := by decide +kernel
theorem comm_sites : events wrongSecond = [(some GroupedSelfLive.pair,false),(some producer,false)] := by decide +kernel
theorem good_sites : events good = [(some GroupedSelfLive.pair,false),(some producer,true)] := by decide +kernel

/-- For arbitrary report families only the decisions actually committed
    on a finite raw prefix are needed. Empty or missing reports elsewhere
    do not justify, or obstruct, an unrelated step. -/
theorem permit {D : Reports} (path : Trace (RefFire o) fs (refInit A t) z)
    (ok : ∀ e ∈ (contacts [] fs).map entry, ∃ k, e.1 = some k ∧ Selects D t (compileRoot A t) k e.2) :
    Trace (Fires (reader D) t) fs (refInit A t) z := by
  apply SourceTableSemantics.realize path
  intro c mem
  obtain ⟨k,named,rule⟩ := ok (entry c) (List.mem_map_of_mem mem)
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil path c mem
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps pre]
  exact rule

private theorem dead {r : RefState} (no : ReferenceCertificate.stopped r.net = true) :
    NoActivePair nativeSignature r.net :=
  (ref_terminal_iff ann r).mp ((ReferenceCertificate.stopped_iff ann r).mp no)

theorem stops : NoActivePair nativeSignature wrongFirst.net ∧ NoActivePair nativeSignature wrongSecond.net ∧
    NoActivePair nativeSignature good.net :=
  ⟨dead (by decide +kernel),dead (by decide +kernel),dead (by decide +kernel)⟩

theorem costs : wrongFirst.past.length = 20 ∧ wrongSecond.past.length = 30 ∧ good.past.length = 24 := by decide +kernel

theorem root : Readback.graphRoot? (graphOf good.net) = some nf := by decide +kernel

private theorem failed {r : RefState} (bare : Readback.graphRoot? (graphOf r.net) = none)
    (joined : SoleFanAncestry.separate r.past = false)
    (keys : ∀ fuel, LineageRootObservation.read r.net (ResidualRequestAlignment.keyAt r) fuel ⟨[],fun _ => [],.pin 0⟩ ≠ some v) :
    ¬ observation.denotes r v := by
  change ¬ RetainedRoot.atRoot _ (IntervalRoot.shared _ _) _ at *
  simp only [RetainedRoot.atRoot,bare,IntervalRoot.shared,joined,Bool.false_eq_true,if_false]
  exact fun ⟨fuel,h⟩ => keys fuel h

theorem no_first (v : Term) : ¬ observation.denotes wrongFirst v := by
  have bare : Readback.graphRoot? (graphOf wrongFirst.net) = none := by decide +kernel
  have all_ : wrongFirst.net.nodes.all (fun x => x.2 != Tag.dupPos) = true := by decide +kernel
  apply failed bare (by decide +kernel)
  intro fuel result
  have plain : ReadsRoot wrongFirst.net v := ⟨fuel,FanFreeReadback.ordinary_of_keyed _
    (fun i mem => Bool.noConfusion (List.all_eq_true.mp all_ (i,.dupPos) mem)) result⟩
  simpa [bare] using (Readback.graphRoot_spec (graphOf wrongFirst.net) v).mp plain

theorem no_second (v : Term) : ¬ observation.denotes wrongSecond v := by
  apply failed (by decide +kernel) (by decide +kernel)
  intro fuel read
  have off : FanStackDepth.feasible wrongSecond.net 4 0 (.pin 0) = false := by decide +kernel
  rw [FanStackDepth.no_keyed_read off _ fuel] at read
  cases read

end S8S10.PortOrigin.EagerBodyObservation
