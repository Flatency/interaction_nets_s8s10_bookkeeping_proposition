import S8S10.InputGraphMeetingSpec
import S8S10.LampingBinderCut
import S8S10.LampingSourceTableReader

namespace S8S10.PortOrigin.InputGraphSocketBindings

open Development (Marked Mark)
open Source (Addr binderAt)
open SourceMarkWords (address? code)
open RepeatedSource (markAt)
open VariableHistorySearch (State Valid start advance)
open FiniteSourceHistory (initial step run)
open PropagatedSocket (Socket Wire)
open LampingBinderCut (Window)
open LampingSourceTableReader (markings)
open ProducerBindingTransport (Key)
open SourceReportSchedules (Reports)

/-- Resolve a variable address at any finite checkpoint. Look up only its
    original binder on the input graph, then transport it along its actual
    copies and locate the resulting binder mark in the current snapshot. -/
def dynamicAt (base : Addr → Option Addr) (st : State) (v : Addr) : Option Addr := do
  let x ← markAt st.term v
  let b ← VariableHistorySeed.answer base st x
  address? st.term (code b)

theorem dynamicAt_eq (ct : t.Closed) (valid : Valid t ps st) :
    dynamicAt (InputGraphBindingLookup.input t ct) st v = binderAt st.term.erase v := by
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run valid.ran) (SourceMarkWords.initial_free _)
  unfold dynamicAt
  cases hv : markAt st.term v with
  | none =>
    cases h : binderAt st.term.erase v with
    | none => rfl
    | some b => simpa [hv] using (LexicalWireMarks.total st.term h).1
  | some x =>
    change (VariableHistorySeed.answer _ st x).bind _ = _
    rw [InputGraphBindingLookup.dynamic ct valid]
    change (((address? st.term (code x)).bind fun a => (binderAt st.term.erase a).bind fun b => markAt st.term b).bind _) = _
    rw [SourceMarkWords.address_of_read free hv,Option.bind_some]
    cases h : binderAt st.term.erase v with
    | none => rfl
    | some b =>
      obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total st.term h).2
      simp [hm,SourceMarkWords.address_of_read free hm]

/-- Follow the copied subtree first. Parameterizing only the owner lookup
    keeps the native socket's branch order, including empty arms. -/
def wires (before u : Marked) (ownerAt : Addr → Option Addr) (s : Socket) : List PropagatedSocket.Wire :=
  let nodes := FiniteSourceHistory.addresses u
  let roots := nodes.filter fun root =>
    match SourceEventOrigins.read before u root with
    | some [use,obj] => s.uses.contains use && s.focus.contains obj
    | _ => false
  nodes.filterMap fun v => do
    guard (roots.any (fun r => r.isPrefixOf v))
    return (v,← ownerAt v)

theorem wires_source : wires before u (binderAt u.erase) pin = PropagatedSocket.wires before u pin := rfl

def rows (w : Window) (t : Term) (u : Marked) (ownerAt : Addr → Option Addr) (i j : Bool) :=
  let edges := wires (initial t) u ownerAt
  match w.positive with
  | .subtree => some ((edges (w.pins.pos.get i)).filter (edges (w.pins.neg.get j)).contains)
  | .binder =>
    let pin := w.pins.pos.get i
    some ((edges (w.pins.neg.get j)).filter fun e => pin.uses.any fun use => pin.focus.any fun owner =>
      SourceEventOrigins.read (initial t) u e.2 == some [use,owner])

theorem rows_eq (ct : t.Closed) (valid : Valid t ps st) (w : Window) :
    rows w t st.term (dynamicAt (InputGraphBindingLookup.input t ct) st) = w.rows t st.term := by
  rw [show dynamicAt (InputGraphBindingLookup.input t ct) st = binderAt st.term.erase from funext (fun _ => dynamicAt_eq ct valid)]
  cases w with | mk pins role => cases role <;> rfl

theorem select_marks (w : Window) (t : Term) (u : Marked) :
    BindingChoice.select (markings u (w.rows t u)) = BindingChoice.select (w.rows t u) := by
  apply LampingSourceTableReader.select_bound_rows
  intro i j ws eq pair mem
  cases w with | mk pins role =>
    cases role <;> cases eq <;> exact (PropagatedSocket.mem_wires.mp (List.mem_filter.mp mem).1).1

def exposure (t : Term) (g : Net Tag) (k : Key) : Option LampingBinderCut.Exposure := do
  let w ← LampingBinderCut.window g k
  let cut ← w.pins.commonCut t
  return ⟨w,cut,← step (initial t) cut⟩

theorem fires (hit : exposure t g k = some e) : step (initial t) e.cut = some e.next := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,fire,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact fire

def fromInput (t : Term) (base : Addr → Option Addr) (e : LampingBinderCut.Exposure) : FanJointWitness.Cells :=
  let st := advance (VariableHistorySearch.start t) e.cut e.next
  markings e.next (rows e.ports t e.next (dynamicAt base st))

theorem fromInput_eq (ct : t.Closed) (hit : exposure t g k = some e) :
    fromInput t (InputGraphBindingLookup.input t ct) e = markings e.next (e.ports.rows t e.next) := by
  exact congrArg (markings _) (rows_eq ct (VariableHistorySearch.at_next (VariableHistorySearch.at_start t) (fires hit)) _)

/-- The canonical legal one-beta window. Both readouts use the same physical
    socket test. Neither supplies a pairing bit as an input. -/
def source : Reports := fun t g k xs out => ∃ e, exposure t g k = some e ∧ xs = [e.cut] ∧
  out = markings e.next (e.ports.rows t e.next)
def computed : Reports := fun t g k xs out => ∃ (ct : t.Closed) (e : LampingBinderCut.Exposure), exposure t g k = some e ∧ xs = [e.cut] ∧
  out = fromInput t (InputGraphBindingLookup.input t ct) e

theorem reports_iff (ct : t.Closed) : computed t g k xs w ↔ source t g k xs w :=
  ⟨fun ⟨_,e,h,len,val⟩ => ⟨e,h,len,val.trans (fromInput_eq ct h)⟩,
   fun ⟨e,h,len,val⟩ => ⟨ct,e,h,len,val.trans (fromInput_eq ct h).symm⟩⟩

theorem selects_iff (ct : t.Closed) :
    SourceReportSchedules.Selects computed t g k d ↔
      (exposure t g k).bind (fun e => BindingChoice.select (e.ports.rows t e.next)) = some d := by
  constructor
  · rintro ⟨xs,w,rd,sel⟩
    obtain ⟨e,hit,_,rfl⟩ := (reports_iff ct).mp rd
    simpa [hit,select_marks] using sel
  · intro h
    obtain ⟨e,hit,sel⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_,_,(reports_iff ct).mpr ⟨e,hit,rfl,rfl⟩,(select_marks ..).trans sel⟩

end S8S10.PortOrigin.InputGraphSocketBindings
