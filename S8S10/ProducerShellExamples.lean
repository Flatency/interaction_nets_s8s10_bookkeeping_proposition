import S8S10.ProducerShellPorts
import S8S10.CompleteRepeatedCalls
import S8S10.CompleteOpenBindings

namespace S8S10.PortOrigin.ProducerShellExamples

open Source (Addr binderAt openSource)
open Development (Marked)
open FiniteSourceHistory (initial addresses run check)
open CompletePortLamping (Ports table lexical entries graphReports)
open LambdaSocketRows (Sockets)
open ProducerShellPorts (fromTree interpreted)
open CompleteKeyTraceExample.OpenBinding (firstName)
open BinaryCopyExamples (openTickets repTickets)
open BindingChoice (binding select)

/-- Look up each variable's lexical owner once. The test admits the pair
    exactly when it satisfies the independently observed arm predicates. -/
def wire (s : Marked) (left right : Addr → Addr → Bool) :=
  (addresses s).any fun v => (binderAt s.erase v).any fun a => left v a && right v a

theorem wire_iff : wire s left right = true ↔
    ∃ v a, binderAt s.erase v = some a ∧ left v a = true ∧ right v a = true := by
  constructor
  · intro h
    obtain ⟨v,_,found⟩ := List.any_eq_true.mp h
    obtain ⟨a,own,accept⟩ := (Option.any_eq_true ..).mp found
    exact ⟨v,a,own,Bool.and_eq_true_iff.mp accept⟩
  · rintro ⟨v,a,own,l,r⟩
    obtain ⟨x,atV⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total s own).1
    exact List.any_eq_true.mpr ⟨v,SourceMarkWords.address_mem atV,
      (Option.any_eq_true ..).mpr ⟨a,own,Bool.and_eq_true_iff.mpr ⟨l,r⟩⟩⟩

def cell (s : Marked) (p : Ports) (i j : Bool) : Option Bool := do
  let left ← p.positive i
  let right ← p.negative j
  return wire s left right

def grid (s : Marked) (p : Ports) (i j : Bool) : Option (List Unit) :=
  (cell s p i j).map (fun b => if b then [()] else [])

private theorem lexical_wire (s : Marked) (left right : Addr → Addr → Bool) :
    (!(entries s (lexical s) left right).isEmpty) = wire s left right := by
  apply Bool.eq_iff_iff.mpr
  rw [wire_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨⟨x,b⟩,inside⟩
    obtain ⟨v,a,_,_,l,r,h⟩ := CompletePortLamping.mem_entries.mp inside
    exact ⟨v,a,h,l,r⟩
  · rintro ⟨v,a,h,l,r⟩
    have marks := LexicalWireMarks.total s h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp marks.1
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp marks.2
    exact ⟨(x,b),CompletePortLamping.mem_entries.mpr ⟨v,a,hx,hb,l,r,h⟩⟩

/-- Includes unsuccessful decodes and present empty lists. -/
theorem cell_exact (s : Marked) (p : Ports) (i j : Bool) :
    ((table s (lexical s) p i j).map fun xs => !xs.isEmpty) = cell s p i j := by
  cases l : p.positive i <;> cases r : p.negative j <;> simp only [table,cell,l,r] <;>
    first | rfl | exact congrArg some (lexical_wire ..)

theorem selected (s : Marked) (p : Ports) :
    select (table s (lexical s) p) = select (grid s p) := by
  have same (i j : Bool) : (table s (lexical s) p i j).isSome = (grid s p i j).isSome ∧
      (binding (table s (lexical s) p) i j ↔ binding (grid s p) i j) := by
    rw [show grid s p i j = ((table s (lexical s) p i j).map (fun xs => !xs.isEmpty)).map
      (fun b => if b then [()] else []) from congrArg _ (cell_exact s p i j).symm]
    cases e : table s (lexical s) p i j with
    | none => simp [binding,grid,← cell_exact,e]
    | some xs => cases xs <;> simp [binding,grid,← cell_exact,e]
  apply Option.ext
  intro d
  simp only [BindingChoice.select_eq_some_iff,PreservesBinding,(same _ _).1,(same _ _).2]

def choice (t : Term) (tickets : Sockets) (s : Marked) := select (grid s (interpreted t s tickets))

def onScript (t : Term) (tickets : Sockets) (xs : List Addr) := (run (initial t) xs).bind (choice t tickets)

def Decodes (t : Term) (g : Net Tag) (nm : CompleteMeetingKeys.Key) (tickets : Sockets) :=
  fromTree t g true nm.1 = some tickets.positive ∧ fromTree t g false nm.2 = some tickets.negative

/-- On each individual legal script the executable test decides whether
    one complete source query on this script justifies the indicated bit. -/
theorem on_site (ct : t.Closed) (id : CompleteMeetingKeys.key t r p n = some nm)
    (matched : Decodes t r.initialNet nm tickets) :
    (∃ w, CompleteKeyReference.reader (graphReports ProducerShellPorts.map) t r p n xs w ∧ select w = some b) ↔
      onScript t tickets xs = some b := by
  simp only [CompleteKeyReference.reader,id,Option.some.injEq,exists_eq_left',CompletePortLamping.reports_iff _ ct]
  constructor
  · rintro ⟨_,⟨s,ran,rfl⟩,pick⟩
    rw [ProducerShellPorts.ports matched.1 matched.2,selected] at pick
    simpa only [onScript,ran,Option.bind_some,choice] using pick
  · intro hit
    obtain ⟨s,ran,pick⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨_,⟨s,ran,rfl⟩,by rw [ProducerShellPorts.ports matched.1 matched.2,selected]; exact pick⟩

private theorem justified (ct : t.Closed) (id : CompleteMeetingKeys.key t r p n = some nm)
    (matched : Decodes t r.initialNet nm tickets) :
    SourceTableSemantics.Justifies (CompleteKeyReference.reader (graphReports ProducerShellPorts.map)) t r p n b ↔
      ∃ xs, onScript t tickets xs = some b :=
  exists_congr fun _ => on_site ct id matched

set_option maxRecDepth 100000

private def consistent (t : Term) (tickets : Sockets) (d : Bool) (s : Marked) :=
  (choice t tickets s).all (· == d)

set_option maxHeartbeats 0 in
private theorem rep_cert (c : Bool) : check (consistent RepeatedSource.source (repTickets c) true) 7
    (initial RepeatedSource.source) = true := by cases c <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem open_cert : check (consistent openSource openTickets false) 12 (initial openSource) = true := by
  decide +kernel

/-- Fuel zero admits a state only if it has no successors. A successful
    certificate therefore covers scripts of arbitrary length. -/
private theorem unique_on (all_ : check (consistent t tickets d) fuel (initial t) = true)
    (hit : onScript t tickets xs = some b) : b = d := by
  obtain ⟨s,ran,pick⟩ := Option.bind_eq_some_iff.mp hit
  have agrees := FiniteSourceHistory.check_sound all_ (FiniteSourceHistory.reach_of_run ran)
  simpa [consistent,pick] using agrees

theorem repeated_script (c early : Bool) :
    onScript RepeatedSource.source (repTickets c) (SocketRowExposures.order early) = some true := by
  cases c <;> cases early <;> decide +kernel

theorem open_script (early : Bool) :
    onScript openSource openTickets (if early then OpenLocalHistory.innerFirst else OpenLocalHistory.outerFirst) = some false := by
  cases early <;> decide +kernel

theorem repeat_tickets (c : Bool) : Decodes RepeatedSource.source RepeatedTrace.initial.net
    (CompleteRepeatedCalls.name c) (repTickets c) := by
  unfold Decodes
  cases c <;> decide +kernel

theorem open_tickets : Decodes openSource Trace.openStart.net firstName openTickets := by
  unfold Decodes
  decide +kernel

theorem repeated (pre : Schedule.Steps (RefStep o) len RepeatedTrace.initial r)
    (named : CompleteRepeatedCalls.Named r p n c) :
    SourceTableSemantics.Justifies (CompleteKeyReference.reader (graphReports ProducerShellPorts.map))
      RepeatedSource.source r p n b ↔ b = true := by
  have decoder : Decodes RepeatedSource.source r.initialNet (CompleteRepeatedCalls.name c) (repTickets c) := by
    rw [RefState.initialNet_of_steps pre]
    exact repeat_tickets c
  rw [justified RepeatedCoverageFrontier.closed named decoder]
  exact ⟨fun ⟨_,hit⟩ => unique_on (rep_cert c) hit,fun eq => eq ▸ ⟨_,repeated_script c true⟩⟩

theorem open_named (pre : Schedule.Steps (RefStep o) len Trace.openStart r)
    (named : CompleteMeetingKeys.key openSource r p n = some firstName) :
    SourceTableSemantics.Justifies (CompleteKeyReference.reader (graphReports ProducerShellPorts.map))
      openSource r p n b ↔ b = false := by
  have decoder : Decodes openSource r.initialNet firstName openTickets := by
    rw [RefState.initialNet_of_steps pre]
    exact open_tickets
  rw [justified OpenPlacementResult.closed named decoder]
  exact ⟨fun ⟨_,hit⟩ => unique_on open_cert hit,fun eq => eq ▸ ⟨_,open_script true⟩⟩

/-- Even if a native schedule is specified only by the first live contact,
    the complete key and both tickets can be recovered from its producers. -/
theorem open_first (pre : Schedule.Steps (RefStep o) len Trace.openStart r)
    (first : Trace.NoEarlierFan r) (live : HistoryOracle.LiveFan r p n) :
    SourceTableSemantics.Justifies (CompleteKeyReference.reader (graphReports ProducerShellPorts.map))
      openSource r p n b ↔ b = false := by
  obtain ⟨nm,id⟩ := CompleteMeetingKeys.total OpenPlacementResult.closed pre live
  obtain ⟨_,base,_,⟨_,raw,canon⟩,_,_⟩ := OpenSourceTable.first_read pre first live OpenLocalHistory.orders_expose.1
  have old : ProducerBindingTransport.key r p n = some BinaryCopyExamples.openKey :=
    raw.trans (canon.symm.trans (Option.some_get _).symm)
  have fronts : SocketRowHistory.fromKey r.initialNet BinaryCopyExamples.openKey = some openTickets :=
    base ▸ BinaryCopyExamples.open_native
  have dec := ProducerShellPorts.tickets_at ((CompleteMeetingKeys.old_key_eq id).symm.trans old) fronts
  rw [justified OpenPlacementResult.closed id dec]
  exact ⟨fun ⟨_,hit⟩ => unique_on open_cert hit,fun eq => eq ▸ ⟨_,open_script true⟩⟩

def mask (t : Term) (tickets : Sockets) (s : Marked) : List (Option Bool) :=
  [false,true].flatMap fun i => [false,true].map fun j => cell s (interpreted t s tickets) i j

/-- Both surviving rows can be seen along this lawful script. Its snapshots
    show the first and second row at different times. Here `some false`
    records an observed cell with an empty list. -/
theorem staggered_masks :
    (List.range 5).map (fun n => (run (initial openSource) (OpenLocalHistory.staggered.take n)).map
      (mask openSource openTickets)) =
    [some [none,none,none,none],some [none,none,none,none],
     some [some true,some true,some false,some false],some [none,none,none,none],
     some [some false,some false,some true,some true]] := by decide +kernel

theorem staggered_prefix (n : Fin (OpenLocalHistory.staggered.length + 1)) :
    onScript openSource openTickets (OpenLocalHistory.staggered.take n) = none := by
  revert n
  decide +kernel

/-- Return the actual report on either source order at any native prefix
    exposing this complete meeting. -/
theorem repeated_reports (pre : Schedule.Steps (RefStep o) len RepeatedTrace.initial r)
    (id : CompleteRepeatedCalls.Named r p n c) (early : Bool) :
    ∃ w, CompleteKeyReference.reader (graphReports ProducerShellPorts.map) RepeatedSource.source r p n
      (SocketRowExposures.order early) w ∧ select w = some true :=
  (on_site RepeatedCoverageFrontier.closed id (RefState.initialNet_of_steps pre ▸ repeat_tickets c)).mpr
    (repeated_script c early)

theorem open_reports (pre : Schedule.Steps (RefStep o) len Trace.openStart r)
    (id : CompleteMeetingKeys.key openSource r p n = some firstName) (early : Bool) :
    ∃ w, CompleteKeyReference.reader (graphReports ProducerShellPorts.map) openSource r p n
      (if early then OpenLocalHistory.innerFirst else OpenLocalHistory.outerFirst) w ∧ select w = some false :=
  (on_site OpenPlacementResult.closed id (RefState.initialNet_of_steps pre ▸ open_tickets)).mpr (open_script early)

theorem staggered_undecided (pre : Schedule.Steps (RefStep o) len Trace.openStart r)
    (id : CompleteMeetingKeys.key openSource r p n = some firstName)
    (i : Fin (OpenLocalHistory.staggered.length + 1)) (b : Bool) :
    ¬ ∃ w, CompleteKeyReference.reader (graphReports ProducerShellPorts.map) openSource r p n
      (OpenLocalHistory.staggered.take i) w ∧ select w = some b := by
  have decode : Decodes openSource r.initialNet firstName openTickets := by
    rw [RefState.initialNet_of_steps pre]
    exact open_tickets
  rw [on_site OpenPlacementResult.closed id decode,staggered_prefix]
  exact Option.noConfusion

end S8S10.PortOrigin.ProducerShellExamples
