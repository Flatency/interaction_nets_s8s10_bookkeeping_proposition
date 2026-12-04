import S8S10.LampingPortContinuation
import S8S10.PortHistoryMeaning

namespace S8S10.PortOrigin.PortHistoryGraphWindows

open Lamping
open Lambda.Labelled (LTerm)
open Lambda (ParallelHistory)
open AG (GraphTrace LabelledGraphProjection)
open LampingReferenceFactor (GraphFor)
open LampingPortContinuation (start Point script)
open PortHistory (Plan Window Table History sourceRead)
open LampingProjection (encode AccessBinds)
open FiniteSourceHistory (run)
open Development (Marked)

/-- Choose graph observations before choosing source reductions. Each
    segment is an actual trace and may contain beta and auxiliary events. -/
inductive Visits (t : Term) : Plan → GraphFor t → Type 1 where
  | first (w : Window) {g ss} (pre : GraphTrace (LampingReferenceFactor.initial t) g ss) :
      Visits t (.start w) g
  | next {q g z ds} (past : Visits t q g) (side : Bool) (w : Window) (tail_ : GraphTrace g z ds) :
      Visits t (.cross q side w) z

def Visits.schemas (v : Visits t q g) : List AG.Schema :=
  match v with
  | @Visits.first _ _ _ ss _ => ss
  | @Visits.next _ _ _ _ ds past _ _ _ => past.schemas ++ ds

/-- The binder query at each window uses that window's own graph. The
    marked source is retained to locate occurrences and trace both endpoints
    across later windows. A suffix cannot relabel the preceding history. -/
inductive Reading {t : Term} : {q : Plan} → {g : GraphFor t} → Visits t q g →
    (a : LTerm) → ParallelHistory (LampingPortContinuation.start t).erase a.erase →
    {ps : List Source.Addr} → {s : Marked} → History t q ps s → Table → Prop where
  | first {g ss a x s} (w : Window) (pre : GraphTrace (LampingReferenceFactor.initial t) g ss)
      (p : Point t g ss a x s) :
      Reading (.first w pre) a x (.start w p.marked) (w.graph (AccessBinds g.net (.inl ())) t s)
  | next {q g z ds a x ps s h prev} {v : Visits t q g} {u b} {y : ParallelHistory a.erase b.erase}
      (old : @Reading t q g v a x ps s h prev) (side : Bool) (w : Window) (tail_ : GraphTrace g z ds)
      (event : LabelledGraphProjection g z (.inl ()) ds a b y) (leg : run s (script y) = some u)
      (encoded : encode u.erase = b.erase) :
      Reading (.next v side w tail_) b (x.append y) (h.cross side w leg)
        (prev.extend (w.graph (AccessBinds z.net (.inl ())) t u) s side)

theorem Reading.point (rd : @Reading t q g v a x ps s h tab) : ps = script x ∧ Point t g v.schemas a x s := by
  induction rd with
  | first _ _ p => exact ⟨rfl,p⟩
  | next old side w tail_ ev leg enc ih =>
    obtain ⟨idx,p⟩ := ih
    exact ⟨by rw [LampingPortContinuation.script_append,idx],LampingPortContinuation.append p.projected ev,
      by rw [LampingPortContinuation.script_append,FiniteSourceHistory.run_append,p.marked]; exact leg,enc⟩

theorem Reading.exact (ct : t.Closed) (rd : Reading (t := t) v a x h tab) : tab = h.read (sourceRead t) := by
  induction rd with
  | first w pre p => exact w.same (fun _ _ => p.binds ct)
  | next old side w tail_ ev leg enc ih =>
    have new_ := Reading.next old side w tail_ ev leg enc
    simp only [History.read,sourceRead,ih,w.same (fun _ _ => new_.point.2.binds ct)]

/-- Existing choices remain fixed when appending an arbitrary graph
    segment. Both the complete table and the positive bindings in a
    partially exposed cell come from the extended marked history. -/
theorem Reading.extend (ct : t.Closed) (rd : @Reading t q g v a x ps s h tab)
    (side : Bool) (w : Window) (tail_ : GraphTrace g z ds) :
    ∃ (b : LTerm) (y : ParallelHistory a.erase b.erase) (u : Marked), ∃ leg : run s (script y) = some u,
      Reading (.next v side w tail_) b (x.append y) (h.cross side w leg)
        (tab.extend (w.graph (AccessBinds z.net (.inl ())) t u) s side) := by
  obtain ⟨b,y,u,event,leg,new_⟩ := rd.point.2.advance ct tail_
  exact ⟨b,y,u,leg,.next rd side w tail_ event leg new_.erased⟩

theorem Visits.realize (ct : t.Closed) (v : Visits t q g) :
    ∃ (a : LTerm) (x : ParallelHistory (LampingPortContinuation.start t).erase a.erase) (ps : List Source.Addr) (s : Marked) (h : History t q ps s) (tab : Table),
      Reading v a x h tab := by
  induction v with
  | first w pre =>
    obtain ⟨a,x,s,aligned,leg,p⟩ := (LampingPortContinuation.origin t).advance ct pre
    exact ⟨a,x,_,s,_,_,.first w pre p⟩
  | next past side w tail_ ih =>
    obtain ⟨a,x,ps,s,h,tab,rd⟩ := ih
    obtain ⟨b,y,u,leg,r⟩ := rd.extend ct side w tail_
    exact ⟨b,x.append y,_,u,_,_,r⟩

theorem Reading.binding (ct : t.Closed) (rd : Reading (t := t) v a x h tab) :
    PortHistoryMeaning.Incidence h i j ↔ ∃ z, z ∈ tab.wires i j := by
  rw [rd.exact ct]
  exact PortHistoryMeaning.incidence_iff h

theorem Reading.choice (ct : t.Closed) (rd : Reading (t := t) v a x h tab) :
    BindingChoice.select tab.visible = some d ↔ PortHistoryMeaning.Fits h d := by
  rw [rd.exact ct]
  exact (PortHistoryMeaning.fits_iff h).symm

end S8S10.PortOrigin.PortHistoryGraphWindows

