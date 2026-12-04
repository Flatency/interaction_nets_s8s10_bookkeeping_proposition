import S8S10.OldGroupedCutAgreement
import S8S10.LampingResidualSockets
import S8S10.SourceHistoryContext

namespace S8S10.PortOrigin.ResidualInitialCut

open Development (Marked)
open Source (Addr)
open PropagatedSocket (Socket wires)
open LampingBinderCut (Window)
open FiniteSourceHistory (initial step run)
open LampingResidualSockets (locate relocate)
open ReturnForkPartition (Common)
open CopiedSubtreeWires (Copy)

/-- All four pins are relocated by unique surviving origin. The window's
    positive role is retained, including the original lambda binder role. -/
def move (s : Marked) (w : Window) : Option Window := do
  return ⟨← relocate s w.pins,w.positive⟩

structure Exposure (s : Marked) where
  window : Window
  cut : Addr
  next : Marked
  freshNext : Marked

/-- Addresses of the variable and its owner after firing the common cut.
    Event parents are decoded relative to the current source syntax. -/
def Exposure.rows {s : Marked} (e : Exposure s) : LampingContactReadings.Table :=
  e.window.rows s.erase e.freshNext

def read (g : Net Tag) (k : ProducerBindingTransport.Key) (s : Marked) : Option (Exposure s) := do
  let old ← LampingBinderCut.window g k
  let w ← move s old
  let c ← w.pins.commonCut s.erase
  let u ← step s c
  let v ← step (initial s.erase) c
  return ⟨w,c,u,v⟩

theorem read_spec {s : Marked} {e : Exposure s} (found : read g k s = some e) :
    (∃ old, LampingBinderCut.window g k = some old ∧ move s old = some e.window) ∧
      e.window.pins.commonCut s.erase = some e.cut ∧ step s e.cut = some e.next ∧
      step (initial s.erase) e.cut = some e.freshNext := by
  obtain ⟨old,orig,h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨w,moved,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,common,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,actual,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,fresh,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨⟨old,orig,moved⟩,common,actual,fresh⟩

/-- Both post-states have the same term and hence the same lexical wires
    at each address. Only the actual successor retains the source history. -/
theorem same_term (found : read g k s = some e) : e.next.erase = e.freshNext.erase := by
  obtain ⟨_,_,actual,fresh⟩ := read_spec found
  have one : run s [e.cut] = some e.next := by simp [run,actual]
  obtain ⟨v,rv,eq⟩ := SourceHistoryContext.replay_same_addresses (FiniteSourceHistory.initial_erase s.erase).symm one
  have h : e.freshNext = v := by simpa [run,fresh] using rv
  exact eq.trans (congrArg Marked.erase h.symm)

/-- Each address pair in a reported cell is a lexical wire of the
    actual successor, where its original copy marks can be recovered. -/
theorem lexical (found : read g k s = some e) (cell : e.rows i j = some edges)
    (entry : (v,b) ∈ edges) : Source.binderAt e.next.erase v = some b := by
  rw [same_term found]
  cases role : e.window.positive with
  | binder =>
    simp only [Exposure.rows,LampingBinderCut.Window.rows,role,Option.some.injEq] at cell
    rw [← cell] at entry
    exact (PropagatedSocket.mem_wires.mp (List.mem_filter.mp entry).1).1
  | subtree =>
    simp only [Exposure.rows,LampingBinderCut.Window.rows,role,LampingCommonCut.Ports.rows,Option.some.injEq] at cell
    rw [← cell] at entry
    exact (PropagatedSocket.mem_wires.mp (List.mem_filter.mp entry).1).1

theorem locate_injective (l : locate s a = some p) (r : locate s b = some p) : a = b :=
  Option.some.inj ((LampingResidualSockets.locate_spec l).1.symm.trans (LampingResidualSockets.locate_spec r).1)

private def Mapped (s : Marked) (p q : Socket) :=
  p.focus.mapM (locate s) = some q.focus ∧ p.uses.mapM (locate s) = some q.uses

private theorem mapped (h : (do return (⟨← p.focus.mapM (locate s),← p.uses.mapM (locate s)⟩ : Socket))
    = some q) : Mapped s p q := by
  obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨hf,hu⟩

private theorem mapped_arms (hit : move s w = some v) (i : Bool) :
    Mapped s (w.pins.pos.get i) (v.pins.pos.get i) ∧
      Mapped s (w.pins.neg.get i) (v.pins.neg.get i) := by
  obtain ⟨pins,rel,last⟩ := Option.bind_eq_some_iff.mp hit
  cases last
  obtain ⟨_,l,h⟩ := Option.bind_eq_some_iff.mp rel
  obtain ⟨_,r,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,n,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,m,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  cases i
  · exact ⟨mapped l,mapped n⟩
  · exact ⟨mapped r,mapped m⟩

theorem common_before (hit : move s w = some v)
    (overlap : Common (v.pins.pos.get i).uses (v.pins.neg.get j).uses) :
    Common (w.pins.pos.get i).uses (w.pins.neg.get j).uses := by
  obtain ⟨x,hx,hy⟩ := overlap
  obtain ⟨a,ha,la⟩ := (GroupedSocketDomain.map_mem (mapped_arms hit i).1.2).mp hx
  obtain ⟨b,hb,lb⟩ := (GroupedSocketDomain.map_mem (mapped_arms hit j).2.2).mp hy
  exact ⟨a,ha,(locate_injective la lb).symm ▸ hb⟩

private theorem shared_use {t : Term} {p q : Socket}
    (cp : LampingSocketAccess.sourceCut t p = some c) (cq : LampingSocketAccess.sourceCut t q = some c)
    (fire : step (initial t) c = some u)
    (lp : (v,b) ∈ wires (initial t) u p) (rn : (v,b) ∈ wires (initial t) u q) : Common p.uses q.uses := by
  obtain ⟨⟨body,arg,redex⟩,_,pu,_,pf⟩ := LampingSocketAccess.cut_lexical cp
  obtain ⟨_,_,qu,_,qf⟩ := LampingSocketAccess.cut_lexical cq
  obtain ⟨a,ha,x,hx,left⟩ := ReturnGroupedCutWires.mem_singletons.mp lp
  obtain ⟨d,hd,y,hy,right⟩ := ReturnGroupedCutWires.mem_singletons.mp rn
  have vx := ReturnCutWires.focus_valid (.refl _) (.cons fire (.refl _)) rfl left
  have vy := ReturnCutWires.focus_valid (.refl _) (.cons fire (.refl _)) rfl right
  rw [FiniteSourceHistory.initial_erase] at vx vy
  obtain ⟨l,rfl,rfl⟩ := InitialBinderCutSupport.first_copy redex (pu _ ha) (pf _ hx) vx
  obtain ⟨r,rfl,rfl⟩ := InitialBinderCutSupport.first_copy redex (qu _ hd) (qf _ hy) vy
  have marked := (CompiledForkBeta.initial_subtree t c).trans (congrArg _ redex)
  have ll : (v,b) ∈ wires (initial t) u (l.socket c) := by simpa [Copy.socket] using left
  have rr : (v,b) ∈ wires (initial t) u (r.socket c) := by simpa [Copy.socket] using right
  have eq := CopiedSubtreeWires.same_use_of_wire (.refl _) fire marked l r
    (List.mem_filter.mpr ⟨ll,List.contains_iff_mem.mpr rr⟩)
  exact ⟨_,ha,eq ▸ hd⟩

theorem rows_common (w : Window) (cut : w.pins.commonCut t = some c) (fire : step (initial t) c = some u)
    (entry : BindingChoice.binding (w.rows t u) i j) : Common (w.pins.pos.get i).uses (w.pins.neg.get j).uses := by
  cases role : w.positive with
  | binder => exact ((InitialBinderCutSupport.rows_iff w role cut fire i j).mp entry).1
  | subtree =>
    have cuts := (ReturnCutExposure.common_iff _).mp cut
    simp only [BindingChoice.binding,LampingBinderCut.Window.rows,role,LampingCommonCut.Ports.rows,
      Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem] at entry
    obtain ⟨⟨v,b⟩,yes⟩ := entry
    obtain ⟨l,r⟩ := List.mem_filter.mp yes
    exact shared_use (cuts i).1 (cuts j).2 fire l (List.contains_iff_mem.mp r)

theorem missing (found : read g k s = some e) : ∃ i j, ¬ BindingChoice.binding e.rows i j := by
  obtain ⟨⟨old,win,moved⟩,cut,_,fresh⟩ := read_spec found
  obtain ⟨i,j,empty⟩ := OldGroupedCutAgreement.window_missing win
  exact ⟨i,j,fun entry => empty (common_before moved (rows_common _ cut fresh entry))⟩

/-- A residual cut at any marked state has an empty cell. No closedness
    or normalization assumption, and no choice of source schedule, is needed. -/
theorem no_comm (found : read g k s = some e) : BindingChoice.select e.rows ≠ some false := by
  intro pick
  obtain ⟨i,j,empty⟩ := missing found
  exact empty (((((BindingChoice.select_eq_some_iff ..).mp pick).2 false).mpr rfl i j).mp (Patch.supports_comm i j))

end S8S10.PortOrigin.ResidualInitialCut
