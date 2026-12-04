import S8S10.SocketRowExposures

namespace S8S10.PortOrigin.SocketRowBindings

open Source (Addr)
open Development (Mark Marked)
open LambdaSocketRows (Answer Hit locate now)
open BinaryCopyExamples (openTickets repTickets)
open FiniteSourceHistory (initial check run)
open SocketRowHistory (At)

def shortLong (site use : Addr) : List (List Addr) := [[site,use],[site,use,site]]
def openWires (i j : Bool) : List (Mark × Mark) := (shortLong (Source.outerSite i) (Source.innerSite j)).map fun word =>
  (⟨Source.originalZ ++ [.body],word⟩,⟨Source.originalY,[Source.outerSite i]⟩)
def repeatedWires (c i j : Bool) : List (Mark × Mark) :=
  if i != j then [] else (shortLong (RepeatedSource.siteF c) (RepeatedSource.siteX i)).map fun word =>
    (⟨RepeatedSource.inputI ++ [.body],word⟩,⟨RepeatedSource.inputI,word⟩)

def precise (t : Term) (k : LambdaSocketRows.Sockets) (w : Bool → Bool → List (Mark × Mark)) (s : Marked) :=
  [false,true].all fun i => (locate t s k i).all fun row => (now row s).any fun a =>
    [false,true].all fun j =>
      match a.get j with
      | [] => (w i j).isEmpty
      | [h] => h.path == [Branch.body] && (h.varMark,h.binder) ∈ w i j
      | _ => false

/-- These two fixtures may repeat the outer site in a copy word. This
    projection is only used for their comparison, never for discovery. -/
def name (x : Mark) : Mark := {x with copies := x.copies.eraseDups}
def names (a : Answer) (j : Bool) := (a.get j).map fun h => (name h.varMark,name h.binder)
def expected (w : List (Mark × Mark)) := (w.map fun (x,b) => (name x,name b)).eraseDups

def inspect (t : Term) (k : LambdaSocketRows.Sockets) (w : Bool → Bool → List (Mark × Mark)) (s : Marked) :=
  precise t k w s && [false,true].all fun i => (locate t s k i).all fun row => (now row s).any fun a =>
    [false,true].all fun j => names a j == expected (w i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem open_check : check (inspect Source.openSource openTickets openWires) 12 (initial Source.openSource) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem repeated_check (c : Bool) :
    check (inspect RepeatedSource.source (repTickets c) (repeatedWires c)) 7 (initial RepeatedSource.source) = true := by
  cases c <;> decide +kernel

theorem bindings (cert : check (inspect t k w) fuel (initial t) = true) (hit : At t k xs i a) (j : Bool) :
    names a j = expected (w i j) ∧
    ((a.get j = [] ∧ w i j = []) ∨ ∃ h, a.get j = [h] ∧ h.path = [.body] ∧ (h.varMark,h.binder) ∈ w i j) := by
  obtain ⟨_,_,s,row,_,go,loc,seen⟩ := hit
  have ok := Bool.and_eq_true_iff.mp (FiniteSourceHistory.check_sound cert (FiniteSourceHistory.reach_of_run go))
  have mem (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have exact_ := List.all_eq_true.mp ok.1 i (mem i)
  have norm := List.all_eq_true.mp ok.2 i (mem i)
  simp only [loc,Option.all_some,seen,Option.any_some] at exact_ norm
  refine ⟨beq_iff_eq.mp (List.all_eq_true.mp norm j (mem j)),?_⟩
  have one := List.all_eq_true.mp exact_ j (mem j)
  cases arm : a.get j with
  | nil => exact Or.inl ⟨rfl,List.isEmpty_iff.mp (by simpa [arm] using one)⟩
  | cons h hs =>
    cases hs with
    | nil =>
      have both : h.path = [Branch.body] ∧ (h.varMark,h.binder) ∈ w i j := by simpa [arm] using one
      exact Or.inr ⟨h,rfl,both⟩
    | cons => simp [arm] at one

theorem across (cert : check (inspect t k w) fuel (initial t) = true)
    (left : At t k xs i a) (right : At t k ys i b) (j : Bool) : names a j = names b j :=
  (bindings cert left j).1.trans (bindings cert right j).1.symm

/-- After removing a duplicated outer site in this example, distinct calls
    and distinct branches still name distinct dynamic binders. -/
theorem identifies (c i d j : Bool) :
    (expected (repeatedWires c i i)).map Prod.snd = (expected (repeatedWires d j j)).map Prod.snd ↔ c = d ∧ i = j := by
  cases c <;> cases i <;> cases d <;> cases j <;> decide +kernel

end S8S10.PortOrigin.SocketRowBindings
