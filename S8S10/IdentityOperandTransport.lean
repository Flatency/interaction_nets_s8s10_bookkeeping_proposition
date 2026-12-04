import S8S10.FanFreeDescent
import S8S10.Problem

namespace S8S10.IdentityOperandTransport

open Schedule (Trace Terminal MaximalRun)
open FixedReference (State WF Step state oracle)

/-- One terminating fan-free schedule on the quotient of well-formed bare
    nets, recording its ordinary result and its exact native cost. -/
def FanFreeResult (g : Graph Tag) (v : Term) (n : Nat) : Prop :=
  ∃ (s z : State) (actions : List Action), s.val = g ∧
    Trace (Step false) actions s z ∧ Terminal (Schedule.Unlabelled (Step false)) z ∧
    (∀ a ∈ actions, a.pairing = none) ∧ actions.length = n ∧ GraphReadsRoot z.val v

namespace FanFreeResult

theorem of_trace (wf : WF r) (path : Trace (RefFire o) fs r u)
    (stop : Terminal (RefStep o) u) (off : ∀ f ∈ fs, f.action.pairing = none)
    (read : ReadsRoot u.net v) : FanFreeResult (graphOf r.net) v fs.length := by
  have fixed := FixedReference.switch_trace path off (oracle false)
  have endWF := FixedReference.wellFormed_trace wf fixed
  have terminal : Terminal (RefStep (oracle false)) u := (ref_terminal_iff ..).mpr ((ref_terminal_iff ..).mp stop)
  refine ⟨state r wf,state u endWF,fs.map Frame.action,rfl,FixedReference.project_trace wf fixed,
    (FixedReference.terminal_iff endWF false).mpr terminal,?_,List.length_map ..,read⟩
  intro a mem
  obtain ⟨f,atFrame,rfl⟩ := List.mem_map.mp mem
  exact off f atFrame

/-- A plain prefix may end in another allocation, wire presentation and
    history. Only equality of bare graph quotients is used to attach the suffix. -/
theorem prepend (lower : FanFreeResult g v n) (wf : WF r)
    (pre : Trace (RefFire o) fs r u) (off : ∀ f ∈ fs, f.action.pairing = none)
    (join : graphOf u.net = g) : FanFreeResult (graphOf r.net) v (fs.length + n) := by
  obtain ⟨s,z,cs,hg,tail,stop,plain,len,read⟩ := lower
  have fixed := FixedReference.switch_trace pre off (oracle false)
  have front := FixedReference.project_trace wf fixed
  have eq : state u (FixedReference.wellFormed_trace wf fixed) = s := Subtype.ext (join.trans hg.symm)
  rw [eq] at front
  refine ⟨state r wf,z,fs.map Frame.action ++ cs,rfl,front.append tail,stop,?_,by simp [len],read⟩
  intro a mem
  rcases List.mem_append.mp mem with first | later
  · obtain ⟨f,h,rfl⟩ := List.mem_map.mp first
    exact off f h
  · exact plain _ later

/-- Replay the witness on any representative of the certified graph, with
    freshly produced frame IDs. The received history is unconstrained. -/
theorem realize (cert : FanFreeResult (graphOf r.net) v n) (wf : WF r) :
    ∃ fs z, Trace (RefFire (oracle false)) fs r z ∧ Terminal (RefStep (oracle false)) z ∧
      (∀ f ∈ fs, f.action.pairing = none) ∧ fs.length = n ∧ ReadsRoot z.net v := by
  obtain ⟨s,endState,cs,eq,path,stop,plain,len,read⟩ := cert
  have startEq : state r wf = s := Subtype.ext eq.symm
  rw [←startEq] at path
  obtain ⟨fs,z,tr,actions,graph⟩ := FixedReference.replay_trace wf path
  have endWF := FixedReference.wellFormed_trace wf tr
  have endEq : state z endWF = endState := Subtype.ext graph
  rw [←endEq] at stop
  refine ⟨fs,z,tr,(FixedReference.terminal_iff endWF false).mp stop,?_,?_,?_⟩
  · intro f h
    exact plain _ (actions ▸ List.mem_map_of_mem (f := Frame.action) h)
  · simpa only [←actions,List.length_map] using len
  · change GraphReadsRoot (graphOf z.net) v
    rw [graph]
    exact read

theorem no_exposed (cert : FanFreeResult (graphOf r.net) v n) (wf : WF r)
    (pre : Trace (RefFire o) fs r u) :
    fs.length ≤ n ∧ ∀ i j, ¬ ActiveAt nativeSignature u.net i j .dupPos .dupNeg := by
  obtain ⟨_,_,tr,stop,off,rfl,_⟩ := cert.realize wf
  exact (FanFreeDescent.no_exposed wf tr stop off pre).2

theorem maximal_exact (cert : FanFreeResult (graphOf r.net) v n) (wf : WF r)
    (run : MaximalRun (RefStep o) r outcome) :
    ∃ z fs, outcome = some (n,z) ∧ fs.length = n ∧ Trace (RefFire o) fs r z ∧
      (∀ f ∈ fs, f.action.pairing = none) ∧ ReadsRoot z.net v := by
  obtain ⟨_,endState,tr,stop,off,rfl,read⟩ := cert.realize wf
  obtain ⟨z,fs,out,path,same,labels⟩ := FanFreeDescent.maximal wf tr stop off run
  refine ⟨z,fs,out,by simpa using labels.length_eq.symm,path,?_,?_⟩
  · intro f h
    obtain ⟨a,mem,act⟩ := List.mem_map.mp (labels.mem_iff.mpr (List.mem_map_of_mem (f := Frame.action) h))
    exact act ▸ off a mem
  · change GraphReadsRoot (graphOf z.net) v
    rw [same]
    exact read

theorem maximal (cert : FanFreeResult (graphOf r.net) v n) (wf : WF r)
    (run : MaximalRun (RefStep o) r outcome) :
    ∃ z fs, outcome = some (n,z) ∧ Trace (RefFire o) fs r z ∧
      (∀ f ∈ fs, f.action.pairing = none) ∧ ReadsRoot z.net v := by
  obtain ⟨z,fs,out,_,tr,plain,read⟩ := cert.maximal_exact wf run
  exact ⟨z,fs,out,tr,plain,read⟩

end FanFreeResult
end S8S10.IdentityOperandTransport
