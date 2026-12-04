import S8S10.CommForkHistories
import S8S10.PortOriginFirst

namespace S8S10.PortOrigin.CommForkScript

open Trace (Move runScript)
open SourceReportSchedules (reader)
open SourceTableSemantics (Fires)
open CommForkRecognition (site check)
open CommForkHistories (reports)
open ProducerBindingTransport (key)

/-- A finite trace certificate for this partial reference reader. A fan
    step needs a recognized pre-contact. An unsupported pairing is rejected. -/
def allowed (t : Term) (r : RefState) (m : Move) :=
  (First.moves r.net).contains m && (nativeRhs false m.a m.b).isSome &&
  match (actionOf m.a m.b false).pairing with
  | none => true
  | some b => !b && ((key r m.i m.j).bind site).any (check r.initialNet t)

theorem move (ok : allowed t r m = true) :
    Fires (reader reports) t r (frameOf (fun _ _ _ => false) r m.i m.j m.a m.b) (m.fire r) := by
  obtain ⟨both,pin⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨active,def_⟩ := Bool.and_eq_true_iff.mp both
  have act := (First.mem_moves ..).mp (List.contains_iff_mem.mp active)
  have rule : nativeRhs false m.a m.b = some ((nativeRhs false m.a m.b).getD default) := by
    obtain ⟨rhs,h⟩ := Option.isSome_iff_exists.mp def_; rw [h]; rfl
  apply SourceTableSemantics.of_justified (RefFire.fire (oracle := fun _ _ _ => false) act rule)
  intro b paired
  change (actionOf m.a m.b false).pairing = some b at paired
  simp only [paired,Bool.and_eq_true,Option.any_eq_true] at pin
  obtain ⟨bit,a,got,ck⟩ := pin
  obtain ⟨k,name,hit⟩ := Option.bind_eq_some_iff.mp got
  exact (CommForkHistories.justifies name hit (CommForkRecognition.check_iff.mp ck)).mpr (by simpa using bit)

def accepts (t : Term) (r : RefState) : List Move → Bool
  | [] => true
  | m :: ms => allowed t r m && accepts t (m.fire r) ms

theorem reachable (ok : accepts t r ms = true) :
    Schedule.Steps (Schedule.Unlabelled (Fires (reader reports) t)) ms.length r (runScript r ms) := by
  induction ms generalizing r with
  | nil => exact .nil
  | cons m ms ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons ⟨_,move one⟩ (ih rest)

end S8S10.PortOrigin.CommForkScript
