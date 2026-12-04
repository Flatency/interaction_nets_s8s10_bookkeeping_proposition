import S8S10.FrozenDisjointCheckpoints

namespace S8S10.PortOrigin.FrozenCheckpointGraphs

open Lamping
open Development (Mark Marked)
open FrozenDisjointCheckpoints (seen leaf)
open FrozenInputWindowFrontier (producer)
open FrozenChurchDynamicBinding (middle developed)
open TwoCommReadbackExample (source)
open FrozenSocketOrigins (locate reqMarks)
open FiniteSourceHistory (initial run)
open VariablePortReference (owner)
open LampingProjection (encode)

/-- Trace each moving fan to its request independently. Do not assume the
    two lists describe the same uses, even though they do in this example. -/
def requests (g : Net Tag) (k : ProducerBindingTransport.Key) : Option (SourceSocketPins.Request × SourceSocketPins.Request) := do
  let .front (.node .lam _) 0 p ← locate g k.1 | none
  let .front (.node .lapp _) 0 n ← locate g k.2 | none
  return (← reqMarks p,← reqMarks n)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def moving := (requests FrozenInputWindowFrontier.g (producer 7)).get (by decide +kernel)

def oldUses := moving.1.uses.first ++ moving.1.uses.second ++ moving.2.uses.first ++ moving.2.uses.second

theorem earlier : requests FrozenInputWindowFrontier.g (producer 7) = some moving ∧
    moving.1.caller = seen.caller ∧ moving.2.caller = seen.caller ∧ moving.1.uses = moving.2.uses ∧
    moving.1.uses.first.length = 1 ∧ moving.1.uses.second.length = 1 ∧
    moving.1.uses.first ≠ moving.1.uses.second ∧ oldUses.all (fun x => owner middle x == some seen.caller) := by
  exact ⟨(Option.some_get _).symm,by decide +kernel⟩

abbrev Graph := AG.ActualNet (AG.Boundary (encode source))
def Loop (z : Graph) (s : Marked) (v b : Mark) : Prop :=
  ∃ a l, RepeatedSource.markAt s a = some v ∧ RepeatedSource.markAt s l = some b ∧
    ∃ es, LampingBindingCursor.LexicalLoop z.net (.inl ()) a l es

private theorem loop_iff (matching : AG.Matches z.net (.inl ()) (encode s.erase))
    (legal : run (initial source) xs = some s) : Loop z s v b ↔ owner s v = some b := by
  simp only [Loop,← LampingBindingCursor.binding_iff matching,VariablePortReference.owner_iff legal]

/-- A single physical Lamping beta separates two useful graph observations.
    The caller and its arm uses are checked before that beta, the two object
    bindings afterwards. This identifies both ends of the historical
    comparison without imposing a current S8S10 pairing. -/
theorem adjacent : ∃ (l r : Graph) (fs : List AG.Schema) (idx : Nat),
    AG.GraphTrace (AG.ActualNet.initial _) l fs ∧ AG.GraphStep (.beta idx) l r ∧
    (∀ x ∈ oldUses, ∀ rival, Loop l middle x rival ↔ rival = seen.caller) ∧
    (∀ a ∈ seen.objects, ∀ b ∈ seen.binders, Loop r developed (leaf a) b ↔ a.copies = b.copies) := by
  obtain ⟨l,r,stage⟩ := FrozenChurchDynamicBinding.graph_stage
  obtain ⟨_,_,_,_,_,_,_,_,pre,one,matchL,matchR⟩ := stage
  obtain ⟨mid,fire,_,_,_,_,present⟩ := FrozenDisjointCheckpoints.histories
  have late : run (initial source) ([[]] ++ [[.body]]) = some developed := by
    rw [FiniteSourceHistory.run_append,mid,Option.bind_some]
    simp [run,fire]
  refine ⟨l,r,_,_,pre,one,fun x member rival => ?_,fun a obj b bind => ?_⟩
  · have eq := beq_iff_eq.mp (List.all_eq_true.mp earlier.2.2.2.2.2.2.2 x member)
    rw [loop_iff matchL mid,eq,Option.some.injEq,eq_comm]
  · exact (loop_iff matchR late).trans (FrozenDisjointCheckpoints.lexical
      (FiniteSourceHistory.reach_of_run late) obj bind (List.all_eq_true.mp present _ (List.mem_map_of_mem obj)))

end S8S10.PortOrigin.FrozenCheckpointGraphs
