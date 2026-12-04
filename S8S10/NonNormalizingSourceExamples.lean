import S8S10.OpenHistoryMeeting
import S8S10.RepeatedHistoryMeeting
import S8S10.SourceHistoryContext

namespace S8S10.PortOrigin.NonNormalizingSourceExamples
open Source (Addr)
open FiniteSourceHistory (initial run)
open ReferenceExamples (omega)

def program (component : Term) : Term := .lam (.app (.app (.var 0) component) omega)

theorem no_nf (component nf : Term) : ¬ (program component).NormalFormOf nf :=
  SourceHistoryContext.no_normal_form_under_binder component nf

/-- Perform a real step in Ω before and after the component's history. -/
def inContext (moves : List Addr) : List Addr :=
  [.body, .arg] :: moves.map (fun p => [.body,.fn,.arg] ++ p) ++ [[.body,.arg]]

def componentPath : Addr → Option Addr
  | .body :: rest => SourceHistoryContext.leftPath rest
  | _ => none

theorem projected (moves : List Addr) : (inContext moves).filterMap componentPath = moves := by
  simp [inContext, componentPath, SourceHistoryContext.leftPath, List.filterMap_map,
    Function.comp_def]

/-- The four lexical wires of COMM can be read although the enclosing closed
    program has no normal form. The saved windows need not coexist. -/
theorem open_witness :
    let moves := inContext OpenLocalHistory.staggered
    (run (initial (program Source.openSource)) moves).isSome = true ∧
    ∀ i j, OpenLocalHistory.wires (moves.filterMap componentPath)
      (OpenLocalHistory.positive i) (OpenLocalHistory.negative j) =
        some [OpenLocalHistory.expected i j] := by
  refine ⟨by decide, ?_⟩
  rw [projected]
  exact OpenLocalHistory.wires_eq OpenLocalHistory.orders_expose.2.2

/-- The left invocation's ANN observation is retained while Ω steps in the
    same finite source development. -/
theorem repeated_witness :
    let a := RepeatedSource.innerAfter false
    let moves := inContext [[], a, a]
    (run (initial (program RepeatedSource.source)) moves).isSome = true ∧
    ∃ part, RepeatedHistoryMeeting.Seen (moves.filterMap componentPath) false part ∧
      ∀ j l, RepeatedLocalHistory.wires part (some (RepeatedMeetings.expected .binder false j))
        (some (RepeatedMeetings.expected .body false l)) =
          some (if j == l then [(RepeatedLocalHistory.occurrence l, RepeatedLocalHistory.binder j)]
                else []) := by
  refine ⟨by decide, ?_⟩
  rw [projected]
  obtain ⟨part, small, _, _⟩ := RepeatedHistoryMeeting.two_source_histories
  exact ⟨part, small, RepeatedHistoryMeeting.observed_wires small⟩

end S8S10.PortOrigin.NonNormalizingSourceExamples
