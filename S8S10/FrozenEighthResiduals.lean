import S8S10.FrozenCheckpointGraphs
import S8S10.BinderSocketReports

namespace S8S10.PortOrigin.FrozenEighthResiduals

open Development (Mark)
open FrozenInputWindowFrontier (g producer atSite script)
open FrozenDisjointCheckpoints (seen leaf)
open FrozenCheckpointGraphs (Loop Graph oldUses)
open FrozenChurchDynamicBinding (middle developed)
open TwoCommReadbackExample (source closed)
open IntervalSocketResiduals (sides inputs argument)
open FiniteSourceHistory (run initial)
open ProducerBindingTransport (key)
open SourceReportSchedules (reader)
open SourceTableSemantics (Justifies)
open Lamping

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def sockets := (sides g (producer 7)).get (by decide +kernel)
def data_ := (inputs source sockets).get (by decide +kernel)

theorem physical_key : IntervalSocketResiduals.decode source g (producer 7) = some data_.pins := by
  unfold IntervalSocketResiduals.decode
  rw [show sides g (producer 7) = some sockets from (Option.some_get _).symm]
  change (do let d ← inputs source sockets; return d.pins) = some data_.pins
  rw [show inputs source sockets = some data_ from (Option.some_get _).symm]
  rfl

theorem window : Nonempty (CopyScopeHistory.Window data_.pins middle [.body]) :=
  ⟨(SourceSocketPins.window data_.pins middle [.body]).get (by decide +kernel)⟩

theorem binding_table :
    IntervalSocketResiduals.physical sockets (VariablePortReference.owner developed) = data_.pins.cells ∧
    ∀ i j, (data_.pins.cells i j).map List.length = some (if i = j then 1 else 0) := by
  obtain ⟨w⟩ := window
  have fire := FrozenDisjointCheckpoints.histories.2.1
  have ran : run (initial source) script = some developed := by decide +kernel
  exact ⟨IntervalSocketResiduals.physical_eq data_ w fire ran,fun i j => by cases i <;> cases j <;> decide +kernel⟩

/-- Compare every pair of physical residual marks. The two observations
    are separated by exactly one physical Lamping beta in the same replay. -/
theorem graph : ∃ (l r : FrozenCheckpointGraphs.Graph) (fs : List AG.Schema) (idx : Nat),
    AG.GraphTrace (AG.ActualNet.initial _) l fs ∧ AG.GraphStep (.beta idx) l r ∧
    (∀ m ∈ oldUses, ∀ owner, Loop l middle m owner ↔ owner = seen.caller) ∧
    ∀ i j, (sockets.binder.arm i).length = 1 ∧ (sockets.arg.arm j).length = 1 ∧
      ∀ b ∈ sockets.binder.arm i, ∀ a ∈ sockets.arg.arm j, (Loop r developed (argument a) b ↔ i = j) := by
  obtain ⟨l,r,fs,idx,path,fire,early,late⟩ := FrozenCheckpointGraphs.adjacent
  refine ⟨l,r,fs,idx,path,fire,early,?_⟩
  intro i j
  let bs := sockets.binder.arm i
  let vs := sockets.arg.arm j
  have check : bs.length = 1 ∧ vs.length = 1 ∧ bs.all (fun b => seen.binders.contains b &&
      vs.all fun a => seen.objects.contains a && ((a.copies == b.copies) == (i == j))) := by
    cases i <;> cases j <;> decide +kernel
  refine ⟨check.1,check.2.1,?_⟩
  intro b bm a am
  obtain ⟨bound,other⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check.2.2 b bm)
  obtain ⟨obj,words⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp other a am)
  have lexical := late a (List.contains_iff_mem.mp obj) b (List.contains_iff_mem.mp bound)
  exact lexical.trans (by simpa only [beq_iff_eq] using (Bool.eq_iff_iff.mp (beq_iff_eq.mp words)))

theorem across (base : r.initialNet = g) (named : key r p n = some (producer 7)) :
    reader IntervalSocketResiduals.combined source r p n script data_.pins.cells ∧
    (∀ xs w, reader IntervalSocketResiduals.combined source r p n xs w → w = data_.pins.cells ∧ 2 ≤ xs.length) ∧
    ∀ d, Justifies (reader IntervalSocketResiduals.combined) source r p n d ↔ d = true := by
  have test : SourceSocketPins.check source data_.pins [[]] [.body] = true := by decide +kernel
  have obs := (InputGraphCopyWindows.reports_iff (locate := IntervalSocketResiduals.decode) closed).mpr
    ⟨_,physical_key,SourceSocketPins.witnessed (pre := [[]]) (cut := [.body]) test⟩
  have one : reader IntervalSocketResiduals.combined source r p n script data_.pins.cells :=
    ⟨_,named,base.symm ▸ Or.inr obs⟩
  have old {xs w} (h : InputGraphCopyWindows.allReports source g (producer 7) xs w) : False :=
    FrozenInputWindowFrontier.at35.2.2 xs w ⟨_,FrozenInputWindowFrontier.named 7,
      (show (atSite 7).state.initialNet = g by decide +kernel).symm ▸ h⟩
  have copied : data_.pins.funBinder.copies ≠ [] := by decide +kernel
  have law {xs w} (rd : reader IntervalSocketResiduals.combined source r p n xs w) : w = data_.pins.cells ∧ 2 ≤ xs.length := by
    obtain ⟨k,hit,rd⟩ := rd
    cases Option.some.inj (hit.symm.trans named)
    rw [base] at rd
    exact rd.elim (fun h => (old h).elim) (fun h => ⟨InputGraphCopyWindows.value closed physical_key h,
      InputGraphCopyWindows.copied_min physical_key copied closed h⟩)
  have sel : BindingChoice.select data_.pins.cells = some true := by decide +kernel
  exact ⟨one,fun _ _ => law,fun _ => ⟨fun ⟨_,_,rd,pick⟩ => Option.some.inj (pick.symm.trans ((law rd).1 ▸ sel)),
    fun eq => ⟨_,_,one,eq ▸ sel⟩⟩⟩

end S8S10.PortOrigin.FrozenEighthResiduals
