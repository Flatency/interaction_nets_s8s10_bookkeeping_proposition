import S8S10.CopyScopeHistory
import S8S10.ThreeCallsSubdivided

namespace S8S10.PortOrigin.ThreeCallSourceHistories

open ThreeCallsIncidence (term identity seed site pos closed)
open ThreeCallsSecondContact (endpoint positive negative)
open Source (Addr)
open SubdividedSourcePorts (Scope)
open CopyScopeHistory (pins reader inspect)
open SourceTableSemantics (Justifies Fires)
open Schedule (Trace)
open FiniteSourceHistory (initial run)

def contact (e deep : Bool) : SourceHistoryJoin.Contact :=
  if deep then ⟨endpoint e,positive e,negative e,false⟩ else ThreeCallsSecondContact.first e

def scope (base : Addr) (deep : Bool) : Scope :=
  let outer := base ++ [.fn,.body,.fn]
  let mid := base ++ ThreeCallsSubdivided.callUse false
  let inner := base ++ ThreeCallsSubdivided.callUse true
  let rows := if deep then ⟨[mid],[inner]⟩ else (⟨[outer],[mid,inner]⟩ : Branches (List Addr))
  ⟨base,base ++ [.arg],rows,rows.first ++ rows.second,
    ⟨[base ++ ThreeCallsSubdivided.leaf false],[base ++ ThreeCallsSubdivided.leaf true]⟩⟩

def table (base : Addr) (deep : Bool) := (pins (scope base deep)).cells

private def location (t : Term) (c : SourceHistoryJoin.Contact) :=
  (ProducerBindingTransport.key c.state c.positive c.negative).bind (fun k => RecursiveCopyScope.locate t c.state.initialNet k.1 k.2)

set_option maxRecDepth 20000 in
theorem located (e d : Bool) : location term (contact e d) = some (d.toNat,scope [] d) := by
  cases e <;> cases d <;> decide +kernel

/-- Check only the marked input to the beta, using relative addresses to
    propose positions. The history relation permits other position maps. -/
private def inspectAt (base cut : Addr) (d : Bool) (s : Development.Marked) :=
  inspect (pins (scope base d)) s cut [] (fun m => m.origin.drop (base.length+2)) (fun x => x.origin.drop (base.length+2))

private theorem exposed (d : Bool) : (inspectAt [] [] d (initial term)).isSome = true := by cases d <;> decide +kernel

theorem selected (d : Bool) : BindingChoice.select (table [] d) = some false := by cases d <;> decide +kernel

theorem cells (d : Bool) : CopyScopeHistory.developed (pins (scope [] d)) term [[]] (table [] d) :=
  CopyScopeHistory.of_window (t := term) (pre := []) ((inspectAt [] [] d (initial term)).get (exposed d)) rfl

theorem reading (e d : Bool) :
    let c := contact e d
    ∀ xs out, reader term c.state c.positive c.negative xs out ↔
      CopyScopeHistory.developed (pins (scope [] d)) term xs out := by
  obtain ⟨k,id_,where_⟩ := Option.bind_eq_some_iff.mp (located e d)
  dsimp only
  intro xs out
  constructor
  · rintro ⟨k',id',dep,w,eq,dev⟩
    cases Option.some.inj (id'.symm.trans id_)
    cases Option.some.inj (eq.symm.trans where_)
    exact dev
  · exact fun h => ⟨k,id_,_,_,where_,h⟩

theorem actual_choice (e d : Bool) :
    let c := contact e d
    Justifies reader term c.state c.positive c.negative b ↔ b = false := by
  constructor
  · rintro ⟨xs,tbl,read,pick⟩
    have eq := CopyScopeHistory.value ((reading e d _ _).mp read)
    exact Option.some.inj ((eq ▸ pick).symm.trans (selected d))
  · rintro rfl
    exact ⟨_,_,(reading e d _ _).mpr (cells d),selected d⟩

def lastFrame (e : Bool) := frameOf (fun _ _ _ => false) (endpoint e) (positive e) (negative e) .dupPos .dupNeg
def lastMove (e : Bool) : PortOrigin.Trace.Move := ⟨positive e,negative e,.dupPos,.dupNeg⟩
def path (e : Bool) := ThreeCallsSecondContact.path e ++ [lastFrame e]
def after (e : Bool) := NativeCoverageTree.next (fun _ _ _ => false) (endpoint e) (lastMove e)

/-- Both sites fire on the same admitted path from compilation. -/
theorem crosses (e : Bool) : Trace (Fires reader term) (path e) (seed e) (after e) := by
  have first : Trace (Fires reader term) (ThreeCallsSecondContact.path e) (seed e) (endpoint e) := by
    apply SourceTableSemantics.realize (ThreeCallsSecondContact.native e)
    intro c mem
    change c ∈ TraceSourceJoin.contacts [] _ at mem
    obtain rfl := List.mem_singleton.mp ((ThreeCallsSecondContact.prefix_info e).2 ▸ mem)
    exact (actual_choice e false).mpr rfl
  have next := NativeCoverageTree.next_fire (o := fun _ _ _ => false) (m := lastMove e)
    ((First.mem_moves ..).mpr (ThreeCallsSecondContact.waiting e))
  exact first.append (.cons (SourceTableSemantics.of_justified next (fun b bit =>
    (actual_choice e true).mpr (Option.some.inj bit).symm)) .nil)

private theorem in_path (e d : Bool) : contact e d ∈ TraceSourceJoin.contacts (seed e).past (path e) := by
  have eq : TraceSourceJoin.contacts (seed e).past (path e) = [contact e false, contact e true] := by cases e <;> rfl
  rw [eq]
  cases d <;> simp

/-- Start at the compiled input. A single extension of any admitted prefix
    contains both contacts with their respective source evidence. The
    upstream script may be chosen independently at either occurrence. -/
theorem from_input (e : Bool) (other : Trace (Fires reader term) ys (seed e) u) :
    ∃ gs w, Trace (Fires reader term) gs u w ∧ gs.length ≤ (path e).length ∧
      ∀ d, ∃ a ∈ TraceSourceJoin.contacts [] (ys ++ gs),
        ProducerBindingTransport.Same (contact e d).state (contact e d).positive (contact e d).negative
          a.state a.positive a.negative ∧ a.answer = false ∧
        reader term a.state a.positive a.negative [[]] (table [] d) ∧
        ∀ xs out, reader term a.state a.positive a.negative xs out → out = table [] d := by
  have wf : (seed e).net.WellFormed nativeSignature [.neg] := compileRoot_wellFormed (ThreeCallsIncidence.place e) term closed
  obtain ⟨gs,w,tail,len,all⟩ := SourceReportSchedules.match_contacts (s := seed e) (t := term) CopyScopeHistory.consistent wf (crosses e) other
  refine ⟨gs,w,tail,len,fun d => ?_⟩
  obtain ⟨a,hit,same,bit,tables⟩ := all _ (in_path e d)
  have val : (contact e d).answer = false := by cases d <;> rfl
  have equivalent xs out := (Iff.of_eq (congrFun (congrFun tables xs) out)).trans (reading e d xs out)
  exact ⟨a,hit,same,bit.trans val,(equivalent _ _).mpr (cells d),
    fun xs out read => CopyScopeHistory.value ((equivalent xs out).mp read)⟩

/-- The independent outer beta moves the source cut, retaining its marks. -/
def wrapped := Term.app (.lam term) identity
def inner : Addr := [.fn,.body]
def partialTerm := (FiniteSourceHistory.step (initial wrapped) []).get (by decide)

private theorem before (d : Bool) : (inspectAt inner inner d (initial wrapped)).isSome = true := by cases d <;> decide +kernel
private theorem later (d : Bool) : (inspectAt inner [] d partialTerm).isSome = true := by cases d <;> decide +kernel

theorem two_histories (d : Bool) :
    CopyScopeHistory.developed (pins (scope inner d)) wrapped [inner] (table inner d) ∧
    CopyScopeHistory.developed (pins (scope inner d)) wrapped [[],[]] (table inner d) := by
  refine ⟨CopyScopeHistory.of_window (t := wrapped) (pre := []) ((inspectAt inner inner d (initial wrapped)).get (before d)) rfl,?_⟩
  apply CopyScopeHistory.of_window ((inspectAt inner [] d partialTerm).get (later d)) (pre := [[]])
  simp [run,partialTerm,Option.some_get]

end S8S10.PortOrigin.ThreeCallSourceHistories
