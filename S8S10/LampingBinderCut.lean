import S8S10.LampingCommonCut
import S8S10.LampingBindingCursor
import S8S10.LampingGroupedForks

namespace S8S10.PortOrigin.LampingBinderCut

open Lamping
open Source (Addr)
open FiniteSourceHistory (initial step)
open LampingProjection (encode)
open PropagatedSocket (Socket wires)
open ProducerBindingTransport (Key key)

inductive Role where
  | subtree
  | binder
  deriving DecidableEq, Repr

structure Window where
  pins : LampingCommonCut.Ports
  positive : Role

/-- The positive principal is on the original lambda's binder auxiliary.
    Read the branch order by following the native RHS back to the copying
    fan. Each branch names the original lambda and its own source uses. -/
private def binderPins (g : Net Tag) (tree : SocketCausality.Tree) : Option (Branches Socket) := do
  let .output a slot (.input (.lambda owner)) _ := tree | none
  guard (a == actionOf .lam .dupNeg false)
  let (false,0,_) ← PropagatedSocket.frontLayout a slot | none
  return ⟨⟨[owner], ← SocketCausality.groups g tree false⟩,
    ⟨[owner], ← SocketCausality.groups g tree true⟩⟩

/-- Ordinary subtree sockets keep the existing common-cut interpretation. -/
def window (g : Net Tag) (pair : Key) : Option Window := do
  if let some pins := LampingCommonCut.ports g pair then return ⟨pins,.subtree⟩
  let pos ← binderPins g pair.1
  let neg := pair.2
  return ⟨⟨pos,⟨← SocketCausality.socket g neg false,← SocketCausality.socket g neg true⟩⟩,.binder⟩

private def parentAt (s u : Development.Marked) (pin : Socket) (b : Addr) : Bool :=
  pin.uses.any fun use => pin.focus.any fun owner => SourceEventOrigins.read s u b == some [use,owner]

def Window.rows (w : Window) (t : Term) (u : Development.Marked) (i j : Bool) :=
  match w.positive with
  | .subtree => w.pins.rows t u i j
  | .binder => some ((wires (initial t) u (w.pins.neg.get j)).filter fun e =>
      parentAt (initial t) u (w.pins.pos.get i) e.2)

/-- A binder socket selects the lambda occurrence itself. The ordinary
    socket selects variables anywhere below the copied subterm. -/
def Window.admits (w : Window) (t : Term) (u : Development.Marked) (i j : Bool) (v b : Addr) : Prop :=
  let left := w.pins.pos.get i
  LampingSocketAccess.Selects (w.pins.neg.get j) (initial t) u v ∧
  match w.positive with
  | .subtree => LampingSocketAccess.Selects left (initial t) u v
  | .binder => ∃ use ∈ left.uses, ∃ owner ∈ left.focus,
      SourceEventOrigins.read (initial t) u b = some [use,owner]

variable {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
  {g : Graph.Net AG.signature N B W} {root : B}

theorem rows_iff (w : Window) (matchesTerm : AG.Matches g root (encode u.erase)) :
    (∃ ws, w.rows t u i j = some ws ∧ (v,b) ∈ ws) ↔
      w.admits t u i j v b ∧ ∃ es, LampingBindingCursor.LexicalLoop g root v b es := by
  have mem (pin : Socket) : (v,b) ∈ wires (initial t) u pin ↔
      Source.binderAt u.erase v = some b ∧ LampingSocketAccess.Selects pin (initial t) u v :=
    PropagatedSocket.mem_wires
  rw [← LampingBindingCursor.binding_iff matchesTerm]
  rcases w with ⟨pins,_ | _⟩ <;>
    simp [Window.rows,Window.admits,LampingCommonCut.Ports.rows,List.mem_filter,mem,parentAt,List.any_eq_true]
  · exact ⟨fun ⟨⟨lex,left⟩,_,right⟩ => ⟨⟨right,left⟩,lex⟩,
      fun ⟨⟨right,left⟩,lex⟩ => ⟨⟨lex,left⟩,lex,right⟩⟩
  · exact ⟨fun ⟨⟨lex,right⟩,left⟩ => ⟨⟨right,left⟩,lex⟩,
      fun ⟨⟨right,left⟩,lex⟩ => ⟨⟨lex,right⟩,left⟩⟩

structure Exposure where
  ports : Window
  cut : Addr
  next : Development.Marked

/-- All four auxiliaries must identify the same actual source redex. -/
def expose (t : Term) (r : RefState) (p n : Nat) : Option Exposure := do
  let name ← key r p n
  let w ← window r.initialNet name
  let cut ← w.pins.commonCut t
  return ⟨w,cut,← step (initial t) cut⟩

theorem same_exposure (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (other : Schedule.Steps (RefStep q) l (refInit A t) s)
    (same : ProducerBindingTransport.Same r p n s a b) : expose t r p n = expose t s a b := by
  obtain ⟨name,left,right⟩ := same
  simp [expose,left,right,RefState.initialNet_of_steps pre,RefState.initialNet_of_steps other]

theorem source_step (hit : expose t r p n = some e) : step (initial t) e.cut = some e.next := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,fire,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  exact fire

/-- Include these observations wherever all four sockets locate a redex.
    Unresolved sockets contribute no claim about a candidate patch. -/
def admissible {t : Term} (ct : t.Closed) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  LampingGroupedForks.permits ct r p n d ∧
    ∀ e, expose t r p n = some e → LampingPrefixMeaning.Fits (e.ports.rows t e.next) d

theorem fits_iff (w : Window) (matching : AG.Matches g root (encode u.erase)) :
    LampingPrefixMeaning.Fits (w.rows t u) d ↔
      PreservesBinding (fun i j => ∃ v b, w.admits t u i j v b ∧
        ∃ es, LampingBindingCursor.LexicalLoop g root v b es) d := by
  have total (i j : Bool) : (w.rows t u i j).isSome = true := by
    rcases w with ⟨_,_ | _⟩ <;> rfl
  have occupied (i j : Bool) : BindingChoice.binding (w.rows t u) i j ↔
      ∃ v b, w.admits t u i j v b ∧ ∃ es, LampingBindingCursor.LexicalLoop g root v b es := by
    simp only [← rows_iff w matching]
    cases h : w.rows t u i j with
    | none => simp [BindingChoice.binding,h]
    | some ws =>
      cases ws with
      | nil => simp [BindingChoice.binding,h]
      | cons entry rest =>
        obtain ⟨v,b⟩ := entry
        exact ⟨fun _ => ⟨v,b,_,rfl,List.mem_cons_self⟩,fun _ => by simp [BindingChoice.binding,h]⟩
  exact ⟨fun fits i j => (fits i j (total i j)).trans (occupied i j),
    fun valid i j _ => (valid i j).trans (occupied i j).symm⟩

/-- Every candidate binder in every cell is checked on one reachable graph.
    A finite source beta suffices, including when the source diverges. -/
theorem graph (ct : t.Closed) (hit : expose t r p n = some e) :
    ∃ (target : AG.ActualNet (AG.Boundary (encode t))) (fs : List AG.Schema),
      AG.GraphTrace (AG.ActualNet.initial (encode t)) target fs ∧
      ∀ i j v b, (∃ ws, e.ports.rows t e.next i j = some ws ∧ (v,b) ∈ ws) ↔
        e.ports.admits t e.next i j v b ∧ ∃ es, LampingBindingCursor.LexicalLoop target.net (.inl ()) v b es := by
  obtain ⟨target,fs,_,trace,matching⟩ := LampingProjection.realize_first ct (source_step hit)
  exact ⟨target,fs,trace,fun _ _ _ _ => rows_iff _ matching⟩

/-- The reference-side obligation is independent of implementation records.
    It ranges over finite live prefixes, including prefixes of infinite runs. -/
def Respects (o : Oracle) : Prop :=
  ∀ {A t k r p n} (ct : t.Closed), Schedule.Steps (RefStep o) k (refInit A t) r →
    HistoryOracle.LiveFan r p n → admissible ct r p n (o r p n)

/-- Use the existing public refinement to locate an actual implementation
    commit. The same patch must preserve the loops at that precise site.
    Exposing a window and respecting its evidence are reference obligations. -/
theorem physical_commit {impl : Implementation R M} {read : Observer R M} {g h : Live impl}
    (spec : MeetsSpec meaning o impl I read F obs) (respect : Respects o) (ct : t.Closed)
    (pre : Schedule.Trace (LiveFire impl) cs (start impl A t ct) g)
    (fire : LiveFire impl g charge h) (fan : charge.commit = some (actionOf .dupPos .dupNeg d)) :
    ∃ fs r event, Schedule.Trace (RefFire o) fs (refInit A t) r ∧ cs.filterMap Charge.commit = fs.map Frame.action ∧
      I.site r g.val charge h.val event ∧ HistoryOracle.LiveFan r event.positiveId event.negativeId ∧
      ∀ e, expose t r event.positiveId event.negativeId = some e →
        ∃ (target : AG.ActualNet (AG.Boundary (encode t))) (schemas : List AG.Schema),
          AG.GraphTrace (AG.ActualNet.initial (encode t)) target schemas ∧
          PreservesBinding (fun i j => ∃ v b, e.ports.admits t e.next i j v b ∧
            ∃ es, LampingBindingCursor.LexicalLoop target.net (.inl ()) v b es) d := by
  obtain ⟨base,_,sim,_,site⟩ := spec
  obtain ⟨fs,r,path,commits,related⟩ := sim.project (sim.initial A t ct) pre
  obtain ⟨event,link,live,answer⟩ := sim.fan_answer base.answers ct path.steps related fire fan
  have bit := Bool.eq_iff_iff.mpr (answer.trans (base.answers ct path.steps live).symm)
  refine ⟨fs,r,event,path,commits,site _ _ _ _ _ link,live,?_⟩
  intro e exposed
  obtain ⟨target,schemas,_,trace,matching⟩ := LampingProjection.realize_first ct (source_step exposed)
  refine ⟨target,schemas,trace,(fits_iff _ matching).mp ?_⟩
  exact bit ▸ (respect ct path.steps live).2 e exposed

end S8S10.PortOrigin.LampingBinderCut
