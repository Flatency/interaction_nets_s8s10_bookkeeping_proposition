import S8S10.FanChainTrace
import S8S10.LineageSquare

namespace S8S10.PortOrigin.FanPathSquare

open FanChainTrace (Selector Event Path Kept Routed fanTag)
open Lineage (Input history)
open Lineage.Orders (Site Ordered)

/-- Identify an observed fan by its old address or by its producing site and
    exact route, including the local RHS node, socket, and child polarity. -/
inductive SquareCell where
  | old (cell : FanChainTrace.Cell)
  | bornX (route : Selector)
  | bornY (route : Selector)
  deriving DecidableEq, Repr

def event (s : Site) (I : Input) (r : RefState) (route : Selector) : Event :=
  ⟨s.frame I r, route⟩

def SquareCell.anchor (name : SquareCell) (I : Input) (r : RefState) (x y : Site) : FanChainTrace.Cell :=
  match name with
  | .old c => c
  | .bornX u => (event x I r u).input
  | .bornY u => (event y I r u).input

def SquareCell.left (name : SquareCell) (I : Input) (r : RefState) (x y : Site) : FanChainTrace.Cell :=
  match name with
  | .old c => c
  | .bornX u => (event x I r u).output
  | .bornY u => (event y I (x.after I r) u).output

def SquareCell.right (name : SquareCell) (I : Input) (r : RefState) (x y : Site) : FanChainTrace.Cell :=
  match name with
  | .old c => c
  | .bornX u => (event x I (y.after I r) u).output
  | .bornY u => (event y I r u).output

def SquareCell.tailLeft (name : SquareCell) (I : Input) (r : RefState) (x y : Site) : List Event :=
  match name with
  | .old _ => []
  | .bornX u => [event x I r u]
  | .bornY u => [event y I (x.after I r) u]

def SquareCell.tailRight (name : SquareCell) (I : Input) (r : RefState) (x y : Site) : List Event :=
  match name with
  | .old _ => []
  | .bornX u => [event x I (y.after I r) u]
  | .bornY u => [event y I r u]

def SquareCell.Valid (name : SquareCell) (I : Input) (r : RefState) (x y : Site) : Prop :=
  match name with
  | .old c => (c.id,fanTag c.side) ∈ r.net.nodes ∧ c.id ≠ x.p ∧ c.id ≠ x.n ∧
      c.id ≠ y.p ∧ c.id ≠ y.n
  | .bornX u => (u.localId,fanTag u.child) ∈ (x.rhs I r).nodes
  | .bornY u => (u.localId,fanTag u.child) ∈ (y.rhs I r).nodes

theorem SquareCell.label_eq {name : SquareCell} (v : name.Valid I r x y)
    (agree : Lineage.Square.OriginsAgree I r x y) :
    (history I (y.after I (x.after I r)).past).lookup (name.left I r x y).id =
    (history I (x.after I (y.after I r)).past).lookup (name.right I r x y).id := by
  cases name with
  | old c => exact agree.old _ _ v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  | bornX u => exact agree.bornX _ _ v
  | bornY u => exact agree.bornY _ _ v

/-- Both histories share the entire routed prefix. The two terminal event
    lists refer to the same producer and selector in their respective orders. -/
structure Compared (I : Input) (r : RefState) (x y : Site) (older : List Frame)
    (start finish : FanChainTrace.Cell) (es : List Event) (name : SquareCell) (front : List Event) : Prop where
  prefixPath : Path older r.past start (name.anchor I r x y) front
  valid : name.Valid I r x y
  leftEnd : finish = name.left I r x y
  leftEvents : es = front ++ name.tailLeft I r x y
  rightPath : Path older (x.after I (y.after I r)).past start (name.right I r x y)
    (front ++ name.tailRight I r x y)
  labels : (history I (y.after I (x.after I r)).past).lookup (name.left I r x y).id =
    (history I (x.after I (y.after I r)).past).lookup (name.right I r x y).id

/-- Peel the last physical frame even when the path has no selected events. -/
theorem peelLast {older past : List Frame} {f : Frame}
    (bound : older.length ≤ past.length) (path : Path older (f :: past) start finish es) :
    (Path older past start finish es ∧ Kept f finish) ∨
    ∃ front route, Path older past start (Event.input ⟨f,route⟩) front ∧
      Routed ⟨f,route⟩ ∧ finish = Event.output ⟨f,route⟩ ∧ es = front ++ [⟨f,route⟩] := by
  cases path with
  | nil => simp at bound; omega
  | wait prev kept => exact .inl ⟨prev, kept⟩
  | fire prev routed => exact .inr ⟨_,_,prev,routed,rfl,rfl⟩

private theorem route_congr {f g : Frame} {u : Selector} (eq : f.action = g.action)
    (h : Routed ⟨f,u⟩) : Routed ⟨g,u⟩ := by
  unfold Routed at h ⊢
  simpa only [eq] using h

private theorem slot_mem {s : Site} {u : Selector} (h : s.Ready I r)
    (routed : Routed (event s I r u)) : (u.localId,fanTag u.child) ∈ (s.rhs I r).nodes := by
  have sel : let f := s.frame I r
             nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative =
               some (s.rhs I r) := (Lineage.actual_patch ..).trans (s.selected h)
  obtain ⟨par,sock,child,side⟩ := u
  cases par <;> obtain ⟨_,_,rhs,eq,mem,_⟩ := routed <;>
    exact (Option.some.inj (eq.symm.trans sel)) ▸ mem

private theorem input_kept {s t : Site} {u : Selector} (h : s.Ready I r)
    (routed : Routed (event s I r u)) (apart : DisjointPair t.p t.n s.p s.n) :
    Kept (t.frame I r) (event s I r u).input := by
  obtain ⟨par,sock,child,side⟩ := u
  cases par with
  | pos => exact ⟨routed.1 ▸ h.active.2.1, apart.1, apart.2.1⟩
  | neg => exact ⟨routed.1 ▸ h.active.2.2.1, apart.2.2.1, apart.2.2.2⟩

private theorem output_kept {s t : Site} {u : Selector} (h : t.Ready I r)
    (mem : (u.localId,fanTag u.child) ∈ (s.rhs I r).nodes) :
    Kept (t.frame I (s.after I r)) (event s I r u).output :=
  ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩),
   (r.net.fresh_disjoint h.active.2.1 u.localId).symm,
   (r.net.fresh_disjoint h.active.2.2.1 u.localId).symm⟩

private theorem output_ne_input {s t : Site} {u v : Selector} (h : t.Ready I r) :
    (event s I r u).output ≠ (event t I (s.after I r) v).input := by
  intro eq
  have ids := congrArg FanChainTrace.Cell.id eq
  obtain ⟨par,sock,child,side⟩ := v
  cases par with
  | pos => exact r.net.fresh_disjoint h.active.2.1 _ ids.symm
  | neg => exact r.net.fresh_disjoint h.active.2.2.1 _ ids.symm

/-- Exchange the final two disjoint firings of a routed path. The length
    bound says that its starting history is at or before the common prefix.
    A waiting-only path may have an empty prefix and an empty event list. -/
theorem exchange_of_origins {I : Input} {r : RefState} {x y : Site} {older : List Frame}
    (agree : Lineage.Square.OriginsAgree I r x y)
    (hx : x.Ready I r) (hy : y.Ready I r) (apart : DisjointPair x.p x.n y.p y.n)
    (bound : older.length ≤ r.past.length)
    (path : Path older (y.after I (x.after I r)).past start finish es) :
    ∃ name front, Compared I r x y older start finish es name front := by
  obtain ⟨xy,yx⟩ := Lineage.Orders.disjoint_orders hx hy apart
  have rev : DisjointPair y.p y.n x.p x.n :=
    ⟨apart.1.symm,apart.2.2.1.symm,apart.2.1.symm,apart.2.2.2.symm⟩
  have middle : older.length ≤ (x.after I r).past.length := by
    change older.length ≤ (_ :: r.past).length
    simp only [List.length_cons]
    omega
  rcases peelLast middle path with ⟨prev, ky⟩ | ⟨fy,v,prev,rv,rfl,rfl⟩
  · rcases peelLast bound prev with ⟨base,kx⟩ | ⟨front,u,base,ru,rfl,rfl⟩
    · have valid : (SquareCell.old finish).Valid I r x y :=
        ⟨kx.1,kx.2.1,kx.2.2,ky.2.1,ky.2.2⟩
      have ky' : Kept (y.frame I r) finish := ⟨kx.1,ky.2⟩
      have kx' : Kept (x.frame I (y.after I r)) finish :=
        ⟨contract_retains_node kx.1 ky.2.1 ky.2.2,kx.2⟩
      exact ⟨.old finish,_,base,valid,rfl,(List.append_nil _).symm,
        by simpa [SquareCell.tailRight] using (base.wait ky').wait kx',SquareCell.label_eq (name := .old finish) valid agree⟩
    · have valid := slot_mem hx ru
      have ku := input_kept hx ru rev
      have ru' : Routed (event x I (y.after I r) u) := route_congr yx.sameAction.symm ru
      exact ⟨.bornX u,front,base,valid,rfl,rfl,(base.wait ku).fire (e := event x I (y.after I r) u) ru',
        SquareCell.label_eq (name := .bornX u) valid agree⟩
  · rcases peelLast bound prev with ⟨base,_⟩ | ⟨_,u,_,_,hit,_⟩
    · have rv' : Routed (event y I r v) := route_congr xy.sameAction rv
      have valid := slot_mem hy rv'
      exact ⟨.bornY v,fy,base,valid,rfl,rfl,(base.fire (e := event y I r v) rv').wait (output_kept (s := y) hx valid),
        SquareCell.label_eq (name := .bornY v) valid agree⟩
    · exact False.elim (output_ne_input (s := x) (u := u) (v := v) hy hit.symm)

theorem exchange {I : Input} {r : RefState} {x y : Site} {older : List Frame}
    (pre : Schedule.Steps (RefStep o) k ⟨I.net, []⟩ r)
    (hx : x.Ready I r) (hy : y.Ready I r) (apart : DisjointPair x.p x.n y.p y.n)
    (bound : older.length ≤ r.past.length)
    (path : Path older (y.after I (x.after I r)).past start finish es) :
    ∃ name front, Compared I r x y older start finish es name front :=
  exchange_of_origins (Lineage.Square.reachable_square pre hx hy apart).2.2 hx hy apart bound path


/-- Everything a rule inspecting the selected route and its two parent
    labels can observe, before erasing any source address or copy history. -/
structure Sample where
  action : Action
  route : Selector
  positive : Option Lineage.Label
  negative : Option Lineage.Label

def sample (I : Input) (past : List Frame) (e : Event) : Sample :=
  ⟨e.frame.action,e.route,(history I past).lookup e.frame.positiveId,
    (history I past).lookup e.frame.negativeId⟩

/-- Record both parent reads at each actual selected occurrence. Physical
    waits and firings are checked just as in the underlying fan path. -/
inductive Observed (I : Input) : List Frame → List Frame → FanChainTrace.Cell →
    FanChainTrace.Cell → List Event → List Sample → Prop where
  | nil : Observed I past past x x [] []
  | wait (prev : Observed I older past x y es rows) (kept : Kept f y) :
      Observed I older (f :: past) x y es rows
  | fire (prev : Observed I older past x e.input es rows) (routed : Routed e) :
      Observed I older (e.frame :: past) x e.output (es ++ [e]) (rows ++ [sample I past e])

theorem Observed.path (seen : Observed I a b x y es rows) : Path a b x y es := by
  induction seen with
  | nil => exact .nil
  | wait _ kept ih => exact ih.wait kept
  | fire _ routed ih => exact ih.fire routed

theorem Observed.ofPath (I : Input) (path : Path a b x y es) :
    ∃ rows, Observed I a b x y es rows := by
  induction path with
  | nil => exact ⟨[],.nil⟩
  | wait _ kept ih => obtain ⟨_,obs⟩ := ih; exact ⟨_,obs.wait kept⟩
  | fire _ routed ih => obtain ⟨_,obs⟩ := ih; exact ⟨_,obs.fire routed⟩

theorem Observed.append (left : Observed I a b x y es rows) (right : Observed I b c y z fs more) :
    Observed I a c x z (es ++ fs) (rows ++ more) := by
  induction right with
  | nil => simpa using left
  | wait _ kept ih => exact (ih left).wait kept
  | fire _ route ih => simpa [List.append_assoc] using (ih left).fire route

private theorem sample_off {s t : Site} (h : s.Ready I r) (other : Ordered I r t s)
    (apart : DisjointPair t.p t.n s.p s.n) (u : Selector) :
    sample I (t.after I r).past (event s I (t.after I r) u) = sample I r.past (event s I r u) := by
  unfold sample event
  simp only [other.sameAction]
  congr 1
  · exact Lineage.history_after_other other.firstFire h.active.2.1 apart.1 apart.2.1
  · exact Lineage.history_after_other other.firstFire h.active.2.2.1 apart.2.2.1 apart.2.2.2

/-- The one-sided path fixes each source-side read, including reads in its
    common prefix. Disjointness preserves both parent labels of a moved firing. -/
theorem Compared.observations (comp : Compared I r x y older start finish es name front)
    (hx : x.Ready I r) (hy : y.Ready I r) (apart : DisjointPair x.p x.n y.p y.n)
    (path : Path older (y.after I (x.after I r)).past start finish es) :
    ∃ rows, Observed I older (y.after I (x.after I r)).past start finish es rows ∧
      Observed I older (x.after I (y.after I r)).past start (name.right I r x y)
        (front ++ name.tailRight I r x y) rows := by
  obtain ⟨xy,yx⟩ := Lineage.Orders.disjoint_orders hx hy apart
  have rev : DisjointPair y.p y.n x.p x.n :=
    ⟨apart.1.symm,apart.2.2.1.symm,apart.2.1.symm,apart.2.2.2.symm⟩
  obtain ⟨rows,base⟩ := Observed.ofPath I comp.prefixPath
  obtain ⟨_,valid,rfl,rfl,_,_⟩ := comp
  cases name with
  | old c =>
    obtain ⟨m,xp,xn,yp,yn⟩ := valid
    have kx : Kept (x.frame I r) c := ⟨m,xp,xn⟩
    have ky : Kept (y.frame I r) c := ⟨m,yp,yn⟩
    have kx' : Kept (x.frame I (y.after I r)) c := ⟨contract_retains_node m yp yn,xp,xn⟩
    have ky' : Kept (y.frame I (x.after I r)) c := ⟨contract_retains_node m xp xn,yp,yn⟩
    exact ⟨rows,by simpa [SquareCell.tailLeft] using (base.wait kx).wait ky',
      by simpa [SquareCell.tailRight] using (base.wait ky).wait kx'⟩
  | bornX u =>
    have e : event x I r u ∈ front ++ (SquareCell.bornX u).tailLeft I r x y := by simp [SquareCell.tailLeft]
    obtain ⟨_,_,_,route⟩ := path.locate e
    have route' : Routed (event x I (y.after I r) u) := route_congr yx.sameAction.symm route
    have left := (base.fire (e := event x I r u) route).wait (output_kept hy valid)
    have right := (base.wait (input_kept hx route rev)).fire (e := event x I (y.after I r) u) route'
    have off := sample_off hx yx rev u
    change sample I (y.frame I r :: r.past) _ = _ at off
    rw [off] at right
    exact ⟨_, left, right⟩
  | bornY u =>
    have e : event y I (x.after I r) u ∈ front ++ (SquareCell.bornY u).tailLeft I r x y := by simp [SquareCell.tailLeft]
    obtain ⟨_,_,_,route⟩ := path.locate e
    have route' : Routed (event y I r u) := route_congr xy.sameAction route
    have left := (base.wait (input_kept hy route' apart)).fire (e := event y I (x.after I r) u) route
    have right := (base.fire (e := event y I r u) route').wait (output_kept hx valid)
    have off := sample_off hy xy apart u
    change sample I (x.frame I r :: r.past) _ = _ at off
    rw [off] at left
    exact ⟨_, left, right⟩

end S8S10.PortOrigin.FanPathSquare
