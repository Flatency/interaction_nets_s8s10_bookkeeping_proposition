import S8S10.SingleScheduleAudit
import S8S10.RepeatedCoverageFrontier

namespace S8S10.PortOrigin.RepeatedAllScheduleContacts

open Schedule (Steps Trace Terminal)
open FrontCopyFanHistory (compareRequests)
open ProducerBindingTransport (key Same Key)
open HistoryOracle (LiveFan)
open SourceHistoryJoin (Contact)
open RepeatedTrace (initial)
open RepeatedCoverageFrontier (closed)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def result := ReferenceDriver.finish? compareRequests 39 initial

def endpoint := result.getD initial

private theorem finished : result = some endpoint := by
  have h : result.isSome = true := by decide +kernel
  generalize eq : result = v at *
  cases v <;> simp_all [endpoint]

def frames := endpoint.past.reverse

theorem full : Trace (RefFire compareRequests) frames initial endpoint := by
  obtain ⟨⟨_,_,pre⟩,_⟩ := ReferenceDriver.sound finished
  obtain ⟨fs,tr,_⟩ := pre.labels
  have hist : endpoint.past = fs.reverse := by
    simpa [initial,refInit] using FixedReference.past_of_trace tr
  simpa only [frames,hist,List.reverse_reverse] using tr

theorem halted : Terminal (RefStep compareRequests) endpoint :=
  (ReferenceDriver.sound finished).2

def contacts := TraceSourceJoin.contacts [] frames

theorem six : contacts.length = 6 := by decide +kernel

/-- The canonical schedule names six distinct ordered pairs of producer trees. -/
def donor (i : Fin 6) : Contact := contacts.get (i.cast six.symm)

theorem member (i : Fin 6) : donor i ∈ contacts := List.get_mem _ _

theorem index_of_mem (h : c ∈ contacts) : ∃ i, donor i = c := by
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem h
  exact ⟨(⟨j,hj⟩ : Fin contacts.length).cast six,eq⟩

def site (i : Fin 6) : HistoryOracle.Site :=
  ([.binderCross,.useGrid true,.useGrid false,.outerIdentity,.repeated true,.repeated false] :
    List HistoryOracle.Site)[i.val]'i.isLt

attribute [local irreducible] endpoint donor

def name (i : Fin 6) := ProducerScheduleCoverage.name (donor i)

private theorem named : ∀ i, (name i).isSome = true := by decide +kernel

def producer (i : Fin 6) : Key := (name i).get (named i)

theorem named_at (i : Fin 6) : name i = some (producer i) := (Option.some_get _).symm

/-- Match solely on the ordered causal parents of the current principals. -/
def matchKey (k : Key) : Option (Fin 6) :=
  (List.finRange 6).find? fun i => producer i == k

theorem match_self : ∀ i, matchKey (producer i) = some i := by decide +kernel

def classify (r : RefState) (p n : Nat) := (key r p n).bind matchKey

theorem live_class (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n) :
    ∃ i : Fin 6, key r p n = some (producer i) ∧ classify r p n = some i := by
  have allNamed (c : Contact) (h : c ∈ contacts) : (key c.state c.positive c.negative).isSome = true := by
    obtain ⟨i,rfl⟩ := index_of_mem h
    exact named i
  obtain ⟨c,mem,z,first,second⟩ := ProducerScheduleCoverage.matches_live closed full halted allNamed pre live
  obtain ⟨i,rfl⟩ := index_of_mem mem
  have eq : key r p n = some (producer i) := second.trans (first.symm.trans (named_at i))
  exact ⟨i,eq,by simp [classify,eq,match_self]⟩

theorem classify_iff {i : Fin 6} : classify r p n = some i ↔ key r p n = some (producer i) := by
  constructor
  · intro h
    obtain ⟨z,hz,hit⟩ := Option.bind_eq_some_iff.mp h
    have same := List.find?_some (l := List.finRange 6) (p := fun j => producer j == z) hit
    rw [beq_iff_eq.mp same]
    exact hz
  · intro h
    simp [classify,h,match_self]

private theorem recognized : ∀ i : Fin 6, HistoryOracle.locate (donor i).state
    (donor i).positive (donor i).negative = some (site i) := by decide +kernel

theorem donor_reached (i : Fin 6) : ∃ k, Steps (RefStep compareRequests) k initial (donor i).state :=
  TraceSourceJoin.reached .nil full _ (member i)

theorem donor_located (i : Fin 6) :
    HistoryOracle.Located (site i) (donor i).state (donor i).positive (donor i).negative := by
  obtain ⟨_,pre⟩ := donor_reached i
  exact (HistoryOracle.locate_iff pre).mp (recognized i)

theorem donor_live (i : Fin 6) : LiveFan (donor i).state (donor i).positive (donor i).negative :=
  (TraceContactCommit.realized full _ (member i)).1

private theorem donor_bit : ∀ i : Fin 6, (donor i).answer = decide (i ≠ 0) := by decide +kernel

/-- Recover the actual FrontCopy decision from the two producer trees.
    The current action and its recorded bit are absent from the key. -/
theorem decision (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) : compareRequests r p n = decide (i ≠ 0) := by
  obtain ⟨_,old⟩ := donor_reached i
  have base := (RefState.initialNet_steps pre).trans (RefState.initialNet_steps old).symm
  obtain ⟨px,nx⟩ := ProducerBindingTransport.key_iff.mp (classify_iff.mp hit)
  obtain ⟨py,ny⟩ := ProducerBindingTransport.key_iff.mp (named_at i)
  rw [← donor_bit,← (TraceContactCommit.realized full _ (member i)).2,
    FrontCopyFanHistory.compare_eq closed pre live, FrontCopyFanHistory.compare_eq closed old (donor_live i)]
  simp only [FrontCopyReplay.oracle,SocketCausality.records px,SocketCausality.records nx,
    SocketCausality.records py,SocketCausality.records ny,FrontCopySeed.seed_congr base,base]

theorem cells_at (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) : FanJointWitness.cells r p n =
    FanJointWitness.cells (donor i).state (donor i).positive (donor i).negative := by
  obtain ⟨_,old⟩ := donor_reached i
  exact ProducerBindingTransport.cells ((RefState.initialNet_steps pre).trans (RefState.initialNet_steps old).symm)
    live (donor_live i) ⟨producer i,classify_iff.mp hit,named_at i⟩

theorem frozen_at (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) : FrozenFanContact.locate r p n =
    FrozenFanContact.locate (donor i).state (donor i).positive (donor i).negative := by
  obtain ⟨_,old⟩ := donor_reached i
  have base := (RefState.initialNet_steps pre).trans (RefState.initialNet_steps old).symm
  obtain ⟨x,y⟩ := ProducerBindingTransport.key_iff.mp (classify_iff.mp hit)
  obtain ⟨z,w⟩ := ProducerBindingTransport.key_iff.mp (named_at i)
  simp [FrozenFanContact.locate,live,donor_live,x,y,z,w,base,guard]

/-- The donor source observation may be supplied by any legal script for
    its site. Its four ordered wire lists select the actual waiting pair's bit. -/
theorem donor_select (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) :
    BindingChoice.select ((provide (site i)).probe (donor i).state (donor i).positive (donor i).negative) =
      some (compareRequests r p n) := by
  obtain ⟨_,before⟩ := donor_reached i
  have supported := RepeatedGridReplay.supported .frontCopy before (donor_located i)
  have chosen := (HistoryOracle.queryWith_iff provide before).mpr supported
  simp only [HistoryOracle.queryWith,recognized] at chosen
  rw [decision pre live hit,← donor_bit]
  exact chosen.trans (congrArg some (TraceContactCommit.realized full _ (member i)).2)

private def emptyProbe (i : Fin 6) : Option Bool :=
  FanBindingPrefix.probe (donor i).state (donor i).positive (donor i).negative
    (FiniteSourceHistory.initial RepeatedSource.source)

private theorem empty_checked : ∀ i : Fin 6, emptyProbe i =
    if i.val < 3 then some (decide (i ≠ 0)) else none := by decide +kernel

/-- On the COMM and its two grid classes the empty legal source script
    already suffices. This evaluates the probe at the actual waiting pair. -/
theorem empty_probe (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) :
    FanBindingPrefix.probe r p n (FiniteSourceHistory.initial RepeatedSource.source) =
      if i.val < 3 then some (compareRequests r p n) else none := by
  rw [decision pre live hit,← empty_checked,emptyProbe,← FanJointWitness.select_cells,
    ← FanJointWitness.select_cells,cells_at pre live hit]

private theorem frozen_classes : ∀ i : Fin 6, (FrozenFanContact.locate
    (donor i).state (donor i).positive (donor i).negative).map (fun s => (s.column,s.argument)) =
      if i = 1 then some (true,true) else if i = 2 then some (false,false) else none := by
  decide +kernel

theorem grid_coordinates (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) :
    (FrozenFanContact.locate r p n).map (fun s => (s.column,s.argument)) =
      if i = 1 then some (true,true) else if i = 2 then some (false,false) else none := by
  rw [frozen_at pre live hit,frozen_classes]

/-- Each physical coordinate on either COMM-born grid is read in the initial
    marked term, with the actual ordered principals and frozen source marks. -/
theorem grid_wires (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (hit : classify r p n = some i) (grid : i = 1 ∨ i = 2) :
    ∃ d, FrozenFanContact.locate r p n = some d ∧
      (∀ row col, d.cell (FiniteSourceHistory.initial RepeatedSource.source) row col =
        some (if row = col then [d.wire row] else [])) := by
  have showBit : i ≠ 0 := by rcases grid with rfl | rfl <;> decide
  have small : i.val < 3 := by rcases grid with rfl | rfl <;> decide
  have chosen := empty_probe pre live hit
  rw [decision pre live hit] at chosen
  simp [small,showBit] at chosen
  have src := RefState.source_of_steps closed pre
  have wit := (FanBindingPrefix.probe_iff (xs := []) src rfl).mp chosen
  obtain ⟨d,_,s,found,src',legal,ws,_⟩ := FrozenFanContact.query_hit wit
  cases src.symm.trans src'
  cases legal
  exact ⟨d,found,ws⟩

end S8S10.PortOrigin.RepeatedAllScheduleContacts





