import S8S10.RepeatedMeetings
import S8S10.PortOrigin

namespace S8S10.PortOrigin.RepeatedOrigin
open RepeatedMeetings (input endpoint pos neg expected)
open RepeatedSource (source realRows inputI siteF siteX binderPath variablePath afterInner)
open Source (Addr)

/-- All binder rows descended from the particular I supplied to the shared
    redex. The population used to check earlier fan actions has exactly the
    four members produced by source substitution. -/
theorem source_population :
    input.rows = [false, true].flatMap (fun i => [false, true].map fun j =>
      (⟨inputI, binderPath i j, [siteF i, siteX j, siteF i]⟩ : Development.Row)) := by decide

def positive (alt call branch : Bool) :=
  Lineage.atPort input (endpoint alt) (pos alt call) branch

def negative (alt call branch : Bool) :=
  Lineage.atPort input (endpoint alt) (neg alt call) branch

/-- The original decoder requires an input lambda and an input fork. The
    later physical copies lie outside its domain; the false positives below
    concern its static *relation* once given a projected source location. -/
theorem direct_decoder_outside_domain (alt i : Bool) :
    decode input.net input.root source (endpoint alt).ref (pos alt i) (neg alt i) = none := by
  cases alt <;> cases i <;> decide +kernel

/-- Match marks obtained at the physical ports against the mark on the
    variable use immediately before the corresponding *source* beta step. -/
theorem source_request (alt i j : Bool) :
    (positive alt i j).map Lineage.Port.request = RepeatedSource.useMark i j ∧
    (negative alt i j).map Lineage.Port.request = RepeatedSource.useMark i j := by
  obtain ⟨hp, hn⟩ := RepeatedMeetings.ports alt i j
  simp only [positive, negative, hp, hn, (RepeatedSource.dynamic_origins i j).2.1]
  exact ⟨rfl,rfl⟩

private def coarse (p : Lineage.Port) : List Addr :=
  (residuals [none] realRows ⟨p.target.origin, p.side, .useSite p.request.origin⟩).map Address.path

private def qualified (p : Lineage.Port) : List Addr :=
  Qualified.qualifiedPaths realRows p.target.origin p.side p.request

/-- Already at one real port, before comparing two ports, the static rule
    picks both calls' binders. The ordered history gives a singleton fibre. -/
theorem single_port_fibres (alt i j : Bool) :
    (positive alt i j).map coarse = some [binderPath false j, binderPath true j] ∧
    (positive alt i j).map qualified = some [binderPath i j] ∧
    (negative alt i j).map qualified = some [variablePath i j] := by
  rw [positive, negative, (RepeatedMeetings.ports alt i j).1, (RepeatedMeetings.ports alt i j).2]
  cases i <;> cases j <;> decide

/-- A two-port probe. Ports from different simultaneously active pairs can
    be compared without ever wiring them together or executing either redex. -/
def wires (fibre : Lineage.Port → List Addr) (p n : Option Lineage.Port) :
    Option (List (Addr × Addr)) := do
  let binder ← p
  let body ← n
  guard (binder.side == .binder && body.side == .body)
  let binders := fibre binder
  return (fibre body).filterMap fun occ => do
    let owner ← Source.binderAt afterInner.erase occ
    guard (binders.contains owner)
    return (occ, owner)

def oldWires := wires coarse
def newWires := wires qualified

/-- At either physical endpoint the old filter accepts each of the two
    bindings, even when the ports being probed belong to different calls. -/
theorem old_cross_call (alt j : Bool) :
    oldWires (positive alt false j) (negative alt true j) =
      some [(variablePath false j, binderPath false j), (variablePath true j, binderPath true j)] := by
  simp only [positive, negative, (RepeatedMeetings.ports alt false j).1,
    (RepeatedMeetings.ports alt true j).2]
  cases j <;> decide

theorem port_bindings (alt i j k l : Bool) :
    newWires (positive alt i j) (negative alt k l) =
      some (if i == k && j == l then [(variablePath k l, binderPath i j)] else []) := by
  simp only [positive, negative, (RepeatedMeetings.ports alt i j).1,
    (RepeatedMeetings.ports alt k l).2]
  cases i <;> cases j <;> cases k <;> cases l <;> decide

/-- Both orders recover the same two source marks per port, as well as the
    same complete set of lexical binding witnesses for each pair of slots. -/
theorem same_across_schedules (i j k l : Bool) :
    positive false i j = positive true i j ∧ negative false k l = negative true k l ∧
    newWires (positive false i j) (negative false k l) =
      newWires (positive true i j) (negative true k l) := by
  simp only [positive, negative, (RepeatedMeetings.ports false i j).1,
    (RepeatedMeetings.ports true i j).1, (RepeatedMeetings.ports false k l).2,
    (RepeatedMeetings.ports true k l).2, and_self]

def binding (alt i j l : Bool) :=
  (newWires (positive alt i j) (negative alt i l)).any (fun ws => !ws.isEmpty) = true

private theorem binding_iff (alt i j l : Bool) : binding alt i j l ↔ j = l := by
  unfold binding
  rw [port_bindings]
  cases i <;> cases j <;> cases l <;> decide

/-- The two genuine active pairs are inspected before either fires. For
    each, compare the independently recovered binding with both native RHSs. -/
theorem encounter (alt i : Bool) (choice : Bool) :
    ActiveAt nativeSignature (endpoint alt).ref.net (pos alt i) (neg alt i) .dupPos .dupNeg ∧
    (PreservesBinding (binding alt i) choice ↔ choice = true) := by
  refine ⟨RepeatedMeetings.active alt i, ?_⟩
  cases choice
  · constructor
    · intro h
      have bad := (binding_iff alt i false true).mp ((h false true).mp (by decide))
      contradiction
    · intro h; contradiction
  · simp [PreservesBinding, Patch.supports_ann, binding_iff]

/-- Cross-check the history replayer's prediction against the independent
    lexical probe at the still uncontracted meeting. -/
theorem answer_iff_binding (alt i choice : Bool) :
    Lineage.answer input (endpoint alt).ref (pos alt i) (neg alt i) = some choice ↔
      PreservesBinding (binding alt i) choice := by
  rw [(encounter alt i choice).2]
  have found : Lineage.answer input (endpoint alt).ref (pos alt i) (neg alt i) = some true := by
    cases alt <;> cases i <;> decide +kernel
  rw [found]
  simp [eq_comm]

end S8S10.PortOrigin.RepeatedOrigin
