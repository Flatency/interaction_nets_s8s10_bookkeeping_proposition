import S8S10.GroupedConservativeGap

namespace S8S10.PortOrigin.SparseGroupedSource

open Source (Addr binderAt)
open Development (Mark Marked)
open GroupedLambdaSockets (Sockets Shell shells)
open FiniteSourceHistory (initial run)
open GroupedConservativeGap (missing sockets)
open GroupedConservativeAudit (g)
open GroupedSelfLive (src)
open SourceReportSchedules (Reports Selects)
open BindingChoice (binding select)

abbrev Wire := Mark × Mark

/-- The two lambda occurrences are found independently. The address of the
    owner is read on the whole current term, including enclosing binders. -/
def between (s : Marked) (positive negative : Shell) : List Wire :=
  (LambdaSocketRows.leaves (negative.1 ++ [.body]) negative.2.2).filterMap fun (v,x) =>
    if binderAt s.erase v == some positive.1 then some (x,positive.2.1) else none

def candidates (t : Term) (s : Marked) (tickets : List Mark) : List Shell :=
  tickets.flatMap fun m => shells t s m []

/-- Retain all genuine wires from all matching ticket pairs, even in a
    partly exposed group. No missing ticket contributes a wire. -/
def wires (t : Term) (s : Marked) (k : Sockets) (i j : Bool) : List Wire :=
  (candidates t s (k.positive.get i)).flatMap fun p =>
    (candidates t s (k.negative.get j)).flatMap (between s p)

def CellWire (t : Term) (k : Sockets) (i j : Bool) (w : Wire) : Prop :=
  ∃ ps s, run (initial t) ps = some s ∧ w ∈ wires t s k i j

def exposed (t : Term) (s : Marked) (tickets : List Mark) : Bool :=
  !tickets.isEmpty && tickets.all fun m => !(shells t s m []).isEmpty

/-- A negative result at this snapshot is meaningful only when every ticket
    on both arms actually has a matching lambda at this snapshot. -/
def observe (t : Term) (s : Marked) (k : Sockets) : FanJointWitness.Cells := fun i j =>
  if exposed t s (k.positive.get i) && exposed t s (k.negative.get j)
  then some (wires t s k i j) else none

/-- A certified empty cell was jointly exposed on some legal script. No
    ticket pair carries a wire on any legal script, even a partially exposed one. -/
def CertifiedEmpty (t : Term) (k : Sockets) (i j : Bool) : Prop :=
  (∃ ps s, run (initial t) ps = some s ∧ observe t s k i j = some []) ∧
    ∀ w, ¬ CellWire t k i j w

/-- All four cells are read at the end of the very same legal script. -/
def reports : Reports := fun t net key ps w =>
  ∃ k s, GroupedLambdaSockets.fromKey net key = some k ∧ run (initial t) ps = some s ∧
    w = observe t s k ∧ ∀ i j, (w i j).isSome = true

theorem observe_some : observe t s k i j = some ws ↔
    exposed t s (k.positive.get i) = true ∧ exposed t s (k.negative.get j) = true ∧
      ws = wires t s k i j := by
  cases a : exposed t s (k.positive.get i) <;> cases b : exposed t s (k.negative.get j) <;>
    simp [observe,a,b,eq_comm]

theorem report_wire (decoded : GroupedLambdaSockets.fromKey net key = some k)
    (rd : reports t net key ps w) (entry : binding w i j) : ∃ z, CellWire t k i j z := by
  obtain ⟨k',s,dec,ran,rfl,_⟩ := rd
  cases Option.some.inj (dec.symm.trans decoded)
  obtain ⟨ws,seen,yes⟩ := (Option.any_eq_true ..).mp entry
  obtain ⟨x,hx⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using yes)
  exact ⟨x,ps,s,ran,(observe_some.mp seen).2.2 ▸ hx⟩

theorem mem_between {p n : Shell} : (x,b) ∈ between s p n ↔ b = p.2.1 ∧
    ∃ v, (v,x) ∈ LambdaSocketRows.leaves (n.1 ++ [.body]) n.2.2 ∧ binderAt s.erase v = some p.1 := by
  constructor
  · intro h
    obtain ⟨⟨v,z⟩,leaf,wire⟩ := List.mem_filterMap.mp h
    dsimp only at wire
    split at wire <;> try contradiction
    cases wire
    exact ⟨rfl,v,leaf,beq_iff_eq.mp (by assumption)⟩
  · rintro ⟨rfl,v,leaf,bound⟩
    exact List.mem_filterMap.mpr ⟨(v,x),leaf,by simp [bound]⟩

theorem mem_wires : (x,b) ∈ wires t s k i j ↔
    ∃ pt ∈ k.positive.get i, ∃ nt ∈ k.negative.get j,
      ∃ p ∈ shells t s pt [], ∃ n ∈ shells t s nt [],
        b = p.2.1 ∧ ∃ v, (v,x) ∈ LambdaSocketRows.leaves (n.1 ++ [.body]) n.2.2 ∧
          binderAt s.erase v = some p.1 := by
  simp only [wires,candidates,List.mem_flatMap,mem_between]
  constructor
  · rintro ⟨p,⟨pt,hp,ps⟩,n,⟨nt,hn,ns⟩,rest⟩
    exact ⟨pt,hp,nt,hn,p,ps,n,ns,rest⟩
  · rintro ⟨pt,hp,nt,hn,p,ps,n,ns,rest⟩
    exact ⟨p,⟨pt,hp,ps⟩,n,⟨nt,hn,ns⟩,rest⟩

section Lamping

open Lamping.Graph (FiniteNames)
open LampingProjection (encode)
variable {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]

/-- After the two tickets have located their lambda occurrences, the Lamping
    graph supplies a rooted physical binding loop for the indicated leaf. -/
def GraphWire (G : Lamping.Graph.Net Lamping.AG.signature N B W) (root : B)
    (t : Term) (s : Marked) (k : Sockets) (i j : Bool) (x b : Mark) : Prop :=
  ∃ pt ∈ k.positive.get i, ∃ nt ∈ k.negative.get j,
    ∃ p ∈ shells t s pt [], ∃ n ∈ shells t s nt [],
      b = p.2.1 ∧ ∃ v, (v,x) ∈ LambdaSocketRows.leaves (n.1 ++ [.body]) n.2.2 ∧
        ∃ edges, LampingBindingCursor.LexicalLoop G root v p.1 edges

theorem graph_iff {G : Lamping.Graph.Net Lamping.AG.signature N B W} {root : B}
    (matched : Lamping.AG.Matches G root (encode s.erase)) :
    (x,b) ∈ wires t s k i j ↔ GraphWire G root t s k i j x b := by
  simp only [mem_wires,GraphWire,← LampingBindingCursor.binding_iff matched]

/-- Every finite actual Lamping trace gives a single marked source state
    on which all these lexical comparisons are simultaneously exact. -/
theorem projected (ct : t.Closed)
    (G : Lamping.AG.ActualNet (Lamping.AG.Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase))
    (tr : Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) G steps) :
    ∃ ps s, run (initial t) ps = some s ∧ ∀ k i j x b,
      (x,b) ∈ wires t s k i j ↔ GraphWire G.net (.inl ()) t s k i j x b := by
  obtain ⟨_,_,s,_,_,go,_,_,matched,_⟩ := LampingProjection.project ct G tr
  exact ⟨_,s,go,fun _ _ _ _ _ => graph_iff matched⟩

end Lamping

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

/-- Contract the duplicating inner application and the outer application;
    leave both copies of the gate redex intact. -/
abbrev script := GroupedSelfLive.prefix_
def snapshot := (run (initial src) script).get (by decide +kernel)
theorem ran : run (initial src) script = some snapshot := (Option.some_get _).symm
def table (b : Bool) := observe src snapshot (sockets b)
theorem decoded (b : Bool) : GroupedLambdaSockets.fromKey g (missing b) = some (sockets b) := (Option.some_get _).symm

theorem size (b i j : Bool) : ((table b i j).map List.length) = some (if i = j then 1 else 0) := by
  cases b <;> cases i <;> cases j <;> decide +kernel

theorem evidence (b : Bool) : reports src g (missing b) script (table b) :=
  ⟨sockets b,snapshot,decoded b,ran,rfl,fun i j => by cases b <;> cases i <;> cases j <;> decide +kernel⟩

private def apart (k : Sockets) (s : Marked) :=
  (wires src s k false true).isEmpty && (wires src s k true false).isEmpty

theorem off_wire (b : Bool) (ne : i ≠ j) : ¬ CellWire src (sockets b) i j w := by
  rintro ⟨ps,s,go,wire⟩
  have check : FiniteSourceHistory.check (apart (sockets b)) 9 (initial src) = true := by cases b <;> decide +kernel
  have no := Bool.and_eq_true_iff.mp (FiniteSourceHistory.check_sound check (FiniteSourceHistory.reach_of_run go))
  cases i <;> cases j <;> first
    | contradiction
    | simp [List.isEmpty_iff.mp no.1] at wire
    | simp [List.isEmpty_iff.mp no.2] at wire

theorem diagonal (b i j : Bool) : (∃ w, CellWire src (sockets b) i j w) ↔ i = j := by
  constructor
  · rintro ⟨w,h⟩
    exact Classical.byContradiction fun ne => off_wire b ne h
  · rintro rfl
    have h : (wires src snapshot (sockets b) i i).isEmpty = false := by cases b <;> cases i <;> decide +kernel
    obtain ⟨w,mem⟩ := List.isEmpty_eq_false_iff_exists_mem.mp h
    exact ⟨w,script,snapshot,ran,mem⟩

theorem off_diagonal (b : Bool) (ne : i ≠ j) : CertifiedEmpty src (sockets b) i j := by
  refine ⟨⟨script,snapshot,ran,?_⟩,fun _ => off_wire b ne⟩
  cases b <;> cases i <;> cases j <;> first | contradiction | decide +kernel

theorem choice (b : Bool) : Selects (PositiveReportSupport.confirmed reports) src g (missing b) d ↔ d = true := by
  have ann : Selects (PositiveReportSupport.confirmed reports) src g (missing b) true := by
    refine PositiveReportSupport.ann_iff.mpr ⟨⟨script,table b,evidence b,?_⟩,?_⟩
    · cases b <;> decide +kernel
    · rintro ⟨_,_,rd,i,j,ne,entry⟩
      exact ne ((diagonal b i j).mp (report_wire (decoded b) rd entry))
  exact ⟨fun h => PositiveReportSupport.consistent _ h ann,fun eq => eq ▸ ann⟩

/-- The same term under the mixed placement also supplies a genuine COMM
    control for this reading. At the earlier mixed contact, opening just
    two gates leaves the other two local cells empty. Opening the remaining
    gates on that same source script exhibits all four lexical bindings. -/
def mixedState (short : Bool) := (run (initial src) (GroupedSelfLive.script short)).get
  (by cases short <;> decide +kernel)
def mixedTable (short : Bool) := observe src (mixedState short) GroupedSelfLive.tickets

theorem mixed_local (short : Bool) :
    reports src GroupedSelfLive.start.net GroupedSelfLive.pair (GroupedSelfLive.script short) (mixedTable short) ∧
      select (mixedTable short) = some short := by
  refine ⟨⟨GroupedSelfLive.tickets,mixedState short,GroupedSelfLive.decoded,(Option.some_get _).symm,rfl,?_⟩,?_⟩
  · intro i j
    cases short <;> cases i <;> cases j <;> decide +kernel
  · cases short <;> decide +kernel

theorem mixed_choice : Selects (PositiveReportSupport.confirmed reports) src GroupedSelfLive.start.net
    GroupedSelfLive.pair d ↔ d = false := by
  have comm : Selects (PositiveReportSupport.confirmed reports) src GroupedSelfLive.start.net
      GroupedSelfLive.pair false := PositiveReportSupport.comm_iff.mpr ⟨_,_,mixed_local false⟩
  exact ⟨fun h => PositiveReportSupport.consistent _ h comm,fun eq => eq ▸ comm⟩

end S8S10.PortOrigin.SparseGroupedSource
