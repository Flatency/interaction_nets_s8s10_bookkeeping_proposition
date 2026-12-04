import S8S10.GateBaseCuts
import S8S10.GateOperandPlacements

namespace S8S10.PortOrigin.GateBaseWindows

open GroupedSelfLive (src closed)
open ProducerBindingTransport (Key)
open SocketCausality (Tree)
open GateOperandPlacements (argumentBody)
open SourceReportSchedules (Selects)

private def lam := actionOf .lam .dupNeg false
private def lapp := actionOf .lapp .dupNeg false
private def app := actionOf .dupPos .app false
private def swap := actionOf .dupPos .dupNeg false
private def fn_ : Tree := .input (.lambda [.arg,.body,.fn])
private def front : Tree := .output lapp 3 (.input (.application [.arg,.body]))
  (.output lam 3 (.input (.lambda [.arg])) (.input (.fork [.fn] [.fn,.body,.body,.arg])))
def birth : Key := (.output lam 2 fn_ front,.input (.fork [.arg,.body,.fn] [.arg,.body,.fn,.body,.arg]))
private def branch (s : Nat) := Tree.output swap s birth.1 birth.2
private def shared := Tree.output lam 3 fn_ front
private def argument : Tree := .input (.application argumentBody)

/-- After the common birth, the two possibilities for the argument body
    expose different native producers for the two diagonal cuts. -/
def sites (eager : Bool) : List (Option Key × Bool) :=
  (some birth,false) :: (if eager then
    [(some (.output app 3 (branch 2) argument,shared),true),
     (some (branch 3,.output app 2 (branch 2) argument),true)]
  else [(some (branch 3,.output lapp 2 argument shared),true),
        (some (branch 2,.output lapp 3 argument shared),true)])

def test (A : Placement) := A [.arg,.body] || (sites (A argumentBody)).all fun e =>
  e.1.any fun k => if e.2 then GateBaseCuts.diagonal src (compileRoot A src) k
                   else GateBaseCuts.born src (compileRoot A src) k

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option maxHeartbeats 0 in
private theorem audit : (AffinePlacements.markings src).all (fun m => test (AffinePlacements.place m)) = true := by
  decide +kernel

theorem all_masks (A : Placement) : test A = true := by
  let m := (AffinePlacements.appPaths [] src).filter A
  obtain ⟨mem,net⟩ := AffinePlacements.filtered_marking src A
  have at_ (p) (h : p ∈ AffinePlacements.appPaths [] src) : AffinePlacements.place m p = A p := by
    simp [m,AffinePlacements.place,h]
  have x := at_ [.arg,.body] (by decide +kernel)
  have y := at_ argumentBody (by decide +kernel)
  have h := List.all_eq_true.mp audit m mem
  change test (AffinePlacements.place m) = true at h
  change compileRoot (AffinePlacements.place m) src = _ at net
  unfold test at h ⊢
  rw [x,y,net] at h
  exact h

theorem selected (A : Placement) (frozen : A [.arg,.body] = false)
    (mem : (some k,d) ∈ sites (A argumentBody)) :
    Selects SparseReferenceSchedules.meaning src (compileRoot A src) k d := by
  have h := all_masks A
  simp only [test,frozen,Bool.false_or] at h
  have yes := List.all_eq_true.mp h _ mem
  cases d with
  | false => exact GateBaseCuts.comm closed (by simpa using yes)
  | true => exact GateBaseCuts.ann closed (by simpa using yes)

end S8S10.PortOrigin.GateBaseWindows

