import S8S10.CopiedFanGraphWindow
import S8S10.FrozenChurchSubdivision

namespace S8S10.PortOrigin.CopiedFanChurch

open TwoCommReadbackExample (source closed)
open FrozenChurchSubdivision (child)
open FrozenChurchDynamicBinding (originalPair middle developed)
open ProducerBindingTransport (Key key)
open SourceReportSchedules (reader)
open SourceTableSemantics (Justifies)
open CopiedFanWindow (Window reports)
open CopiedFanReports (site groups restrict)
open FiniteSourceHistory (run step initial)
open CommForkReport (table)
open Lamping

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev g := compileRoot allLAPP source
def k := (key child 107 51).get (by decide +kernel)
def script : List Source.Addr := [[],[.body]]
def rows := table g k developed
def arms := (groups g k.2).get (by decide +kernel)

theorem reached : ∃ o, Schedule.Steps (RefStep o) 37 (refInit allLAPP source) child :=
  FrozenChurchSubdivision.reached

theorem exposed : HistoryOracle.LiveFan child 107 51 ∧ key child 107 51 = some k ∧
    (match k.2 with | .output action slot _ _ => action == actionOf .dupPos .dupNeg false && slot == 1 | _ => false) = true :=
  ⟨FrozenChurchSubdivision.live,(Option.some_get _).symm,by decide +kernel⟩

theorem linked : site g k = some (originalPair,true) := by decide +kernel

private def sibling : SocketCausality.Tree → SocketCausality.Tree
  | .output a n x y => .output a (if n == 1 then 0 else 1) x y
  | u => u

private def request (n : SocketCausality.Tree) := (FrozenSocketOrigins.locate g n).bind FrozenSocketOrigins.Origin.request

/-- The two actual outputs of the earlier COMM carry the same lexical
    fork and use groups. They refer to distinct dynamic lambda copies.
    Swapping just that output makes the child contact fail recognition. -/
theorem siblings :
    ∃ p q x y, request k.2 = some p ∧ request (sibling k.2) = some q ∧
      p.cut = q.cut ∧ p.uses = q.uses ∧ p.owner.marks = [x] ∧ q.owner.marks = [y] ∧
      x.origin = y.origin ∧ x.copies ≠ y.copies ∧ (site g (k.1,sibling k.2)).isNone = true := by
  let p := (request k.2).get (by decide +kernel)
  let q := (request (sibling k.2)).get (by decide +kernel)
  refine ⟨p,q,p.owner.marks.head (by decide +kernel),q.owner.marks.head (by decide +kernel),
    (Option.some_get _).symm,(Option.some_get _).symm,?_⟩
  decide +kernel

theorem window : Window source g originalPair true script developed :=
  ⟨script,[],developed,by simp,by decide +kernel,rfl,by decide +kernel⟩

/-- The same physical site already has four defined but empty observations
    before the second beta. Neither prefix of that shorter script covers the parent. -/
theorem early : (∀ i j, table g k middle i j = some []) ∧
    ¬ ∃ s, Window source g originalPair true [[]] s := by
  refine ⟨fun i j => ?_,?_⟩
  · cases i <;> cases j <;> decide +kernel
  · rintro ⟨s,pre,tail,_,path,ran,_,covered⟩
    rcases List.append_eq_cons_iff.mp path.symm with ⟨rfl,_⟩ | ⟨l,rfl,empty⟩
    · obtain rfl := Option.some.inj ran
      exact Bool.noConfusion ((show CopiedFanWindow.covers g originalPair true (initial source) = false by decide +kernel).symm.trans covered)
    · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty.symm
      have first : run (initial source) [[]] = some middle := by decide +kernel
      obtain rfl := Option.some.inj (ran.symm.trans first)
      exact Bool.noConfusion ((show CopiedFanWindow.covers g originalPair true middle = false by decide +kernel).symm.trans covered)

theorem inherited : rows = restrict arms true (table g originalPair developed) := by
  obtain ⟨a,found,eq⟩ := CopiedFanReports.source allLAPP closed linked
  have named : groups g k.2 = some arms := (Option.some_get _).symm
  exact (Option.some.inj (found.symm.trans named)) ▸ eq developed

theorem counts (i j : Bool) : (rows i j).map List.length = some (if i then 2 else 1) := by
  cases i <;> cases j <;> decide +kernel

/-- Compute the witnesses in the *parent* right column. The general
    occupancy theorem determines the native choice at the child. -/
theorem choice : BindingChoice.select rows = some false := by
  rw [inherited,CopiedFanSpecification.comm_iff]
  intro i j
  let row := (table g originalPair developed i true).get (by cases i <;> decide +kernel)
  have w : row.any (fun e => (arms.get j).contains e.1.origin) = true := by cases i <;> cases j <;> decide +kernel
  obtain ⟨x,mem,test⟩ := List.any_eq_true.mp w
  exact ⟨row,(Option.some_get _).symm,x,mem,List.contains_iff_mem.mp test⟩

theorem observed (pre : Schedule.Steps (RefStep o) m (refInit allLAPP source) r)
    (named : key r p n = some k) :
    reader reports source r p n xs w ↔ (∃ s, Window source g originalPair true xs s) ∧ w = rows := by
  have canonical := CopiedFanWindow.determined allLAPP closed linked window
  constructor
  · rintro ⟨l,atKey,rep⟩
    cases Option.some.inj (atKey.symm.trans named)
    rw [RefState.initialNet_of_steps pre] at rep
    obtain ⟨win,eq⟩ := (CopiedFanWindow.reports_iff allLAPP closed linked).mp rep
    exact ⟨win,eq.trans canonical.symm⟩
  · rintro ⟨win,rfl⟩
    refine ⟨k,named,?_⟩
    rw [RefState.initialNet_of_steps pre]
    exact (CopiedFanWindow.reports_iff allLAPP closed linked).mpr ⟨win,canonical⟩

theorem decision (pre : Schedule.Steps (RefStep o) m (refInit allLAPP source) r)
    (named : key r p n = some k) : Justifies (reader reports) source r p n b ↔ b = false := by
  constructor
  · rintro ⟨xs,w,rep,sel⟩
    obtain rfl := ((observed pre named).mp rep).2
    exact Option.some.inj (sel.symm.trans choice)
  · rintro rfl
    exact ⟨script,rows,(observed pre named).mpr ⟨⟨developed,window⟩,rfl⟩,choice⟩

/-- A single reachable graph after the two source beta steps certifies
    every returned wire, including reports obtained using other windows. -/
theorem graph : ∃ (z : AG.ActualNet (AG.Boundary (LampingProjection.encode source))) (fs : List AG.Schema),
    AG.GraphTrace (AG.ActualNet.initial _) z fs ∧ ∀ {xs w}, reports source g k xs w →
      w = CommForkSpecification.graphTable g k developed (LampingProjection.AccessBinds z.net (.inl ())) ∧
      ∀ i j ws, w i j = some ws → ∀ x b, (x,b) ∈ ws → ∀ rival,
        LampingCheckpointWires.seed developed (LampingProjection.AccessBinds z.net (.inl ())) x rival ↔ rival = b := by
  obtain ⟨z,fs,trace,matched,_⟩ := FrozenChurchDynamicBinding.graph
  exact ⟨z,fs,trace,fun rep => CopiedFanWindow.audit allLAPP closed linked window matched rep⟩

theorem graphs_iff : ∀ xs w, reports source g k xs w ↔ CopiedFanGraphWindow.graphs source g k xs w := by
  obtain ⟨z,fs,tr,match_,_⟩ := FrozenChurchDynamicBinding.graph
  exact (CopiedFanGraphWindow.along allLAPP closed window tr match_ (.first linked)).2

end S8S10.PortOrigin.CopiedFanChurch
