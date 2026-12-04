import S8S10.GroupedResidualObservation

namespace S8S10.PortOrigin.GroupedResidualRootPolicies

open GroupedSelfLive (src place nf)
open GroupedSelfConsequences (seed)
open GroupedResidualObservation (first both frames last)
open ProducerBindingTransport (key Key key_iff)
open ProducerPolicySchedules (Policy oracle)
open Schedule (Trace MaximalRun)
open LampingReferenceTraces (AnyFire)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

/-- The fallback is unconstrained. No claim about any other input or
    about source-report admission is part of this three-key comparison. -/
def policy (fallback : Policy) (right : Bool) : Policy := fun l r =>
  match l,r with
  | some a,some b =>
    if (a,b) = GroupedSelfLive.pair then false else
    if (a,b) = GroupedSelfBlocked.pair false then true else
    if (a,b) = GroupedSelfBlocked.pair true then right else fallback l r
  | _,_ => fallback l r

private def sample (c : SourceHistoryJoin.Contact) := (key c.state c.positive c.negative,c.answer)

theorem names (b : Bool) : (TraceSourceJoin.contacts [] (frames true b true)).map sample =
    [(some GroupedSelfLive.pair,false),(some (GroupedSelfBlocked.pair true),b),(some (GroupedSelfBlocked.pair false),true)] :=
  by cases b <;> decide +kernel

private theorem separate : GroupedSelfBlocked.pair false ≠ GroupedSelfLive.pair ∧
    GroupedSelfBlocked.pair true ≠ GroupedSelfLive.pair ∧ GroupedSelfBlocked.pair true ≠ GroupedSelfBlocked.pair false :=
  by decide +kernel

set_option maxHeartbeats 300000

private theorem forget {R : SourceTableSemantics.Reader} (tr : Trace (SourceTableSemantics.Fires R t) xs s u) :
    Trace AnyFire xs s u := by
  induction tr with
  | nil => exact .nil
  | cons h _ ih => obtain ⟨b,e⟩ := h.1; exact .cons ⟨_,e⟩ ih

private theorem raw (b : Bool) : Trace AnyFire (frames true b true) seed (last true b true) := by
  have right := NativeCoverageTree.next_fire (o := fun _ _ _ => b) (m := GroupedResidualObservation.move_ true)
    ((First.mem_moves ..).mpr (GroupedSelfBlocked.live true))
  have left := NativeCoverageTree.next_fire (o := fun _ _ _ => true) (m := GroupedResidualObservation.move_ false)
    ((First.mem_moves ..).mpr (GroupedResidualObservation.other_live true b))
  exact (forget GroupedSelfBlocked.path).append (.cons ⟨_,right⟩ (.cons ⟨_,left⟩
    (LampingReferenceTraces.forget (GroupedResidualObservation.native_tail true b true))))

/-- The specified trace replays for every policy agreeing at the three
    named sites. Its frames are independent of all other choices. -/
theorem path (fallback : Policy) (b : Bool) :
    Trace (RefFire (oracle (policy fallback b))) (frames true b true) seed (last true b true) := by
  apply (LampingReferenceTraces.replay_iff (raw b)).mpr
  intro c mem
  have hs : sample c ∈ (TraceSourceJoin.contacts [] (frames true b true)).map sample := List.mem_map_of_mem mem
  rw [names] at hs
  have atK {k : Key} {d : Bool} (site : sample c = (some k,d)) :
      oracle (policy fallback b) c.state c.positive c.negative =
      (if k = GroupedSelfLive.pair then false else if k = GroupedSelfBlocked.pair false then true else
        if k = GroupedSelfBlocked.pair true then b else fallback (some k.1) (some k.2)) ∧ c.answer = d := by
    obtain ⟨l,r⟩ := key_iff.mp (show key c.state c.positive c.negative = some k from congrArg Prod.fst site)
    exact ⟨by simp only [oracle,policy,l,r],congrArg Prod.snd site⟩
  rcases List.mem_cons.mp hs with h | h
  · obtain ⟨which,ans⟩ := atK h
    simp only [if_true] at which
    exact which.trans ans.symm
  · rcases List.mem_cons.mp h with h | h
    · obtain ⟨which,ans⟩ := atK h
      simpa only [separate.2.1,separate.2.2,if_false,if_true,ans] using which
    · obtain ⟨which,ans⟩ := atK (List.mem_singleton.mp h)
      simpa only [separate.1,if_false,if_true,ans] using which

private theorem maximal_of {A : Placement} {t wanted : Term} {q : Policy} {fs : List Frame} {z : RefState}
    (ct : t.Closed) (run : Trace (RefFire (oracle q)) fs (refInit A t) z) (len : fs.length = cost)
    (halt : NoActivePair nativeSignature z.net) (root : Readback.graphRoot? (graphOf z.net) = some wanted)
    (tr : MaximalRun (RefStep (oracle q)) (refInit A t) out) :
    ∃ r, out = some (cost,r) ∧ graphOf r.net = graphOf z.net ∧ NoActivePair nativeSignature r.net ∧
      Readback.graphRoot? (graphOf r.net) = some wanted ∧ ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = wanted := by
  obtain ⟨r,fin,_,eq⟩ := ProducerPolicySchedules.all_schedules ct run.steps ((ref_terminal_iff _ _).mpr halt) tr
  rw [len] at fin
  cases fin
  have normal : NoActivePair nativeSignature r.net := by cases tr with | finite _ h => exact (ref_terminal_iff _ _).mp h
  have rooted : Readback.graphRoot? (graphOf r.net) = some wanted := eq ▸ root
  refine ⟨r,rfl,eq,normal,rooted,fun v => ?_⟩
  change RetainedRoot.atRoot (graphOf r.net) _ v ↔ v = wanted
  simp [RetainedRoot.atRoot,rooted,eq_comm]

/-- At this source and placement all maximal schedules terminate, have
    the recorded cost, and read λz. z I I under the actual retained observer. -/
theorem maximal (fallback : Policy) (b : Bool)
    (tr : MaximalRun (RefStep (oracle (policy fallback b))) seed out) :
    ∃ r, out = some (if b then 37 else 43,r) ∧ graphOf r.net = graphOf (last true b true).net ∧
      NoActivePair nativeSignature r.net ∧ Readback.graphRoot? (graphOf r.net) = some nf ∧
      ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = nf :=
  maximal_of GroupedSelfLive.closed (path fallback b) (GroupedResidualObservation.right_options b).2.2
    (GroupedResidualObservation.terminal true b true) (GroupedResidualObservation.bare true b true) tr

end S8S10.PortOrigin.GroupedResidualRootPolicies
