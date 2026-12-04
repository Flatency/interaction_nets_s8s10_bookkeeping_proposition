import S8S10.OperandLexicalWindow
import S8S10.ForkOperandReplay
import S8S10.ForkOperandCells

namespace S8S10.PortOrigin.ForkOperandExample

open Schedule (Trace Steps)
open FrontCopyFanHistory (compareRequests)
open ForkOperandCells (Site closed)
open ForkChildWindow (source)
open ForkChildSearch (afterChild)
open ForkOperandReplay (locate reference base)

theorem located (s : Site) : locate afterChild s.nodes.1 s.nodes.2 = some [] := by
  have roots : OperandRequestHistory.anchor afterChild s.nodes.1 s.nodes.2 = some [] := by
    cases s <;> decide +kernel
  have lex : OperandLexicalWindow.valid [] afterChild s.nodes.1 s.nodes.2 := by
    cases s <;> decide +kernel
  simp [locate,roots,OperandLexicalWindow.grouped lex,guard]

/-- All three pairs are already waiting. Other interactions, including the
    other two ANN steps, can intervene before the selected pair is fired. -/
theorem public_cross (s : Site) (v : PublicPrefixReplay.Observers) (rem : Paired)
    (delay : Trace (RefFire compareRequests) fs afterChild r)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ s.nodes) :
    NestedSpreadReplay.Crosses r s.nodes.1 s.nodes.2 true (fun _ => reference v rem) := by
  obtain ⟨_,pre⟩ := ForkOperandCells.reached
  obtain ⟨live,kept⟩ := ForkOperandReplay.retained (p := s.nodes.1) (n := s.nodes.2) delay skip
    (reference_compiled_wellFormed closed pre) (ForkOperandCells.live s)
  obtain ⟨_,tr,_⟩ := pre.labels
  exact ForkOperandReplay.cross v rem closed (tr.append delay).steps live (kept.trans (located s))

def afterOperands := Nat.repeat (ReferenceDriver.tick compareRequests) 14 (refInit allLAPP source)

/-- Replay all five fan decisions from the compiled graph. The small
    executable certificate suffices for every completion of the reference. -/
theorem fourteen :
    afterOperands.past.length = 14 ∧
    afterOperands.past.reverse.filterMap (fun f => f.action.pairing) = [false,false,true,true,true] ∧
    ∀ v rem, Trace (RefFire (reference v rem)) afterOperands.past.reverse (refInit allLAPP source) afterOperands := by
  let fixed : PublicPrefixReplay.Observers := ⟨HistoryOracle.witness,fun _ => ⟨[],[]⟩,fun _ => ⟨[],[],[]⟩⟩
  have ok : SourcePrefixReplay.accepts (SourcePrefixReplay.bounded (base fixed) 0) [] afterOperands.past.reverse := by
    decide +kernel
  obtain ⟨_,steps⟩ := ReferenceDriver.repeat_prefix compareRequests 14 (refInit allLAPP source)
  obtain ⟨fs,run,_⟩ := steps.labels
  have hist : afterOperands.past = fs.reverse ++ [] := FixedReference.past_of_trace run
  have path : Trace (RefFire compareRequests) afterOperands.past.reverse (refInit allLAPP source) afterOperands := by
    simpa [hist] using run
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro v rem
  have start := (ForkOperandReplay.replay_iff fixed closed .nil path).mpr
    ⟨0,fun _ le => SourcePrefixReplay.enlarge ok le⟩ rem
  exact (PublicPrefixReplay.observer_trace fixed v (ForkChildReference.extend (ForkOperandReplay.extend rem))
    closed .nil path).mp start

end S8S10.PortOrigin.ForkOperandExample
