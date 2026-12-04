import S8S10.ForkOperandExample
import S8S10.GroupedBindingAgreement
import S8S10.SourceTableSemantics
import S8S10.LexicalWireMarks

namespace S8S10.PortOrigin.GroupedOperandRead

open Development (Marked Mark)
open Source (Addr)
open SocketCausality (Tree atNode)
open PropagatedSocket (Socket Wire)
open FanJointWitness (Cells)
open FiniteSourceHistory (initial step)
open FrontCopyFanHistory (compareRequests)
open HistoryOracle (LiveFan)
open Schedule (Steps)

/-- Read both dynamic marks at the ends of an actual lexical wire. -/
def markWire (u : Marked) (w : PropagatedSocket.Wire) : Option (Mark × Mark) := do
  return (← RepeatedSource.markAt u w.1, ← RepeatedSource.markAt u w.2)

def observe (r : RefState) (p n : Nat) (s u : Marked) : Cells := fun i j => do
  let ws ← PropagatedSocket.table r s u p n i j
  ws.mapM (markWire u)

/-- All four direct socket traversals must be recoverable from the local
    producer trees. This equality can be transported to another history. -/
def NamedPorts (r : RefState) (p n : Nat) : Prop :=
  ∃ x y, atNode r p .dupPos = some x ∧ atNode r n .dupNeg = some y ∧ ∀ i : Bool,
    (SocketCausality.socket r.initialNet x i).isSome = true ∧
    (SocketCausality.socket r.initialNet y i).isSome = true

/-- The operand window contracts its own beta in the initial marked term.
    Full address groups at each port are retained without bounding their size. -/
structure Evidence (t : Term) (r : RefState) (p n : Nat) (cut : Addr) (u : Marked) : Prop where
  live : LiveFan r p n
  source : r.source? = some t
  named : NamedPorts r p n
  located : ForkOperandReplay.locate r p n = some cut
  fired : step (initial t) cut = some u
 
private theorem map_total {f : α → Option β} {l : List α} (ok : ∀ x ∈ l, (f x).isSome = true) :
    (l.mapM f).isSome = true := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (ok x List.mem_cons_self)
    obtain ⟨bs,hbs⟩ := Option.isSome_iff_exists.mp (ih fun y hy => ok y (List.mem_cons_of_mem _ hy))
    simp [List.mapM_cons,hb,hbs]

private theorem mark_cell (s u : Marked) (cell : PropagatedSocket.table r s u p n i j = some ws) :
    (observe r p n s u i j).isSome = true := by
  rw [observe,cell]
  change (List.mapM (markWire u) ws).isSome = true
  obtain ⟨pos,hp,rest⟩ := Option.bind_eq_some_iff.mp cell
  obtain ⟨neg,hn,eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain rfl := Option.some.inj eq
  apply map_total
  rintro ⟨v,l⟩ mem
  have bound := (PropagatedSocket.mem_wires.mp (List.mem_filter.mp mem).1).1
  obtain ⟨vok,lok⟩ := LexicalWireMarks.total u bound
  obtain ⟨vm,hv⟩ := Option.isSome_iff_exists.mp vok
  obtain ⟨lm,hl⟩ := Option.isSome_iff_exists.mp lok
  simp [markWire,hv,hl]

private theorem Evidence.raw (w : Evidence t r p n cut u) :
    BindingChoice.select (PropagatedSocket.table r (initial t) u p n) = some true := by
  simpa [PropagatedSocket.query,w.live,guard,w.source,w.fired] using
    GroupedOperandWindow.answer w.live (ForkOperandReplay.location w.located).2

theorem Evidence.marked (w : Evidence t r p n cut u) (i j : Bool) :
    (observe r p n (initial t) u i j).isSome = true := by
  obtain ⟨ws,cell⟩ := Option.isSome_iff_exists.mp (((BindingChoice.select_eq_some_iff ..).mp w.raw).1 i j)
  exact mark_cell _ _ cell

def Read : SourceTableSemantics.Reader := fun t r p n xs rows =>
  xs = [] ∧ ∃ cut u, Evidence t r p n cut u ∧ rows = observe r p n (initial t) u

/-- A recovered producer pair and its checked source window suffice to construct a table. -/
theorem of_locate (live : LiveFan r p n) (src : r.source? = some t) (ports : NamedPorts r p n)
    (hit : ForkOperandReplay.locate r p n = some cut) : ∃ rows, Read t r p n [] rows := by
  obtain ⟨_,_,_,u,_,_,src',_,fired,_⟩ := GroupedOperandWindow.evidence (ForkOperandReplay.location hit).2
  cases Option.some.inj (src.symm.trans src')
  exact ⟨_,rfl,cut,u,⟨live,src,ports,hit,fired⟩,rfl⟩

private theorem map_length {f : α → Option β} {l : List α} (ok : l.mapM f = some result) :
    result.length = l.length := by
  induction l generalizing result with
  | nil => cases ok; rfl
  | cons x l ih =>
    cases h : f x <;> simp only [List.mapM_cons,h,Option.bind_eq_bind,Option.bind_none,Option.bind_some] at ok
    · contradiction
    · cases z : List.mapM f l <;> simp [z] at ok
      obtain rfl := ok
      simp [ih z]

theorem select (read : Read t r p n xs rows) : BindingChoice.select rows = some true := by
  obtain ⟨_,cut,u,w,rfl⟩ := read
  have old := w.raw
  apply BindingChoice.select_by_occupancy true w.marked
  intro i j
  obtain ⟨port,got⟩ := Option.isSome_iff_exists.mp (w.marked i j)
  obtain ⟨ws,cell,mapped⟩ := Option.bind_eq_some_iff.mp got
  have len := map_length mapped
  have occ := ((BindingChoice.select_eq_some_iff ..).mp old).2 true |>.mpr rfl i j
  have empty : port = [] ↔ ws = [] := by rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,len]
  simpa [BindingChoice.binding,got,cell,empty] using occ.symm

theorem agrees (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (read : Read t r p n xs rows) (selected : BindingChoice.select rows = some bit) : compareRequests r p n = bit := by
  obtain rfl := Option.some.inj ((select read).symm.trans selected)
  obtain ⟨_,_,_,loc,_⟩ := read
  exact (ForkOperandReplay.agreement ct pre loc.live loc.located).2

theorem named (read : Read t r p n xs rows) : (ProducerBindingTransport.key r p n).isSome = true := by
  obtain ⟨_,_,_,loc,_⟩ := read
  obtain ⟨x,y,hx,hy,_⟩ := loc.named
  exact Option.isSome_iff_exists.mpr ⟨(x,y),ProducerBindingTransport.key_iff.mpr ⟨hx,hy⟩⟩

private theorem ports_congr (h : NamedPorts r p n) (base : r.initialNet = v.initialNet)
    (pos : atNode r p .dupPos = atNode v a .dupPos) (neg : atNode r n .dupNeg = atNode v b .dupNeg) :
    NamedPorts v a b ∧ ∀ i,
      PropagatedSocket.socket r p .dupPos i = PropagatedSocket.socket v a .dupPos i ∧
      PropagatedSocket.socket r n .dupNeg i = PropagatedSocket.socket v b .dupNeg i := by
  obtain ⟨x,y,hx,hy,all⟩ := h
  have ux := pos.symm.trans hx
  have uy := neg.symm.trans hy
  refine ⟨⟨x,y,ux,uy,base ▸ all⟩,?_⟩
  intro i
  obtain ⟨sp,hp⟩ := Option.isSome_iff_exists.mp (all i).1
  obtain ⟨sn,hn⟩ := Option.isSome_iff_exists.mp (all i).2
  exact ⟨(SocketCausality.direct hx hp).trans (SocketCausality.direct ux (base ▸ hp)).symm,
    (SocketCausality.direct hy hn).trans (SocketCausality.direct uy (base ▸ hn)).symm⟩

theorem transfer (read : Read t r p n xs rows) (base : r.initialNet = v.initialNet) (live : LiveFan v a b)
    (pos : atNode r p .dupPos = atNode v a .dupPos) (neg : atNode r n .dupNeg = atNode v b .dupNeg) :
    Read t v a b xs rows := by
  obtain ⟨rfl,cut,u,w,rfl⟩ := read
  obtain ⟨nw,socks⟩ := ports_congr w.named base pos neg
  have src : v.source? = r.source? := congrArg (fun g => Readback.graphInput? (graphOf g)) base.symm
  have valid := GroupedOperandWindow.valid_congr (cut := cut) src.symm socks
  have anc : OperandRequestHistory.anchor r p n = OperandRequestHistory.anchor v a b := by
    simp only [OperandRequestHistory.anchor,pos,neg]
  obtain ⟨anchor,passes⟩ := ForkOperandReplay.location w.located
  have where_ : ForkOperandReplay.locate v a b = some cut := by
    simp [ForkOperandReplay.locate,anc.symm.trans anchor,valid.symm.trans passes,guard]
  have eq : observe r p n (initial t) u = observe v a b (initial t) u := by
    funext i j
    simp only [observe,PropagatedSocket.table,(socks i).1,(socks j).2]
  exact ⟨rfl,cut,u,⟨live,src.trans w.source,nw,where_,w.fired⟩,eq⟩

theorem compatible : SourceTableSemantics.Compatible Read where
  agrees ct pre h sel := agrees ct pre h sel
  named _ _ h _ := named h
  transport _ pre other _ there pos neg h := transfer h
    ((RefState.initialNet_steps pre).trans (RefState.initialNet_steps other).symm) there pos neg

/-- At a fixed site the initial beta address and its successor are both
    determined. Successful reports therefore retain the exact marked wires. -/
theorem agreement (a : Read t r p n xs one) (b : Read t r p n ys two) : one = two := by
  obtain ⟨_,_,u,l,rfl⟩ := a
  obtain ⟨_,_,v,h,rfl⟩ := b
  cases Option.some.inj (l.located.symm.trans h.located)
  cases Option.some.inj (l.fired.symm.trans h.fired)
  rfl

private theorem operand_parent (h : Read t r p n xs table) :
    ∃ y a, atNode r n .dupNeg = some y ∧ OperandRequestHistory.origin false y = some a := by
  obtain ⟨_,_,_,v,_⟩ := h
  obtain ⟨_,y,a,_,neg,_,id,_⟩ := OperandRequestHistory.anchor_origins (ForkOperandReplay.location v.located).1
  exact ⟨y,a,neg,id⟩

/-- An inherited operand request cannot be an original compiled fork or
    the copied-fork output of COMM. -/
private theorem no_dynamic (h : DynamicBinderAncestry.Derives g tree label) (fork : label = .fork f) :
    OperandRequestHistory.origin false tree = none := by
  cases h <;> try contradiction
  case fork => rfl
  case copyFork _ _ _ i => cases i <;> rfl

theorem not_grouped (h : Read t r p n xs table) : ¬ GroupedForkRead.Read t r p n ys other := by
  obtain ⟨y,a,atNeg,got⟩ := operand_parent h
  intro cross
  obtain ⟨m,loc,_⟩ := GroupedForkRead.value cross
  cases Option.some.inj (atNeg.symm.trans loc.negative)
  contradiction

theorem old_choice (h : Read t r p n xs table) (old : SourceBindingAgreement.Read t r p n ys other) :
    BindingChoice.select other = some true := by
  obtain ⟨y,a,atNeg,got⟩ := operand_parent h
  obtain ⟨site,loc,w⟩ := old
  cases site with
  | frozen d => exact w.select
  | identity d => exact w.select
  | dynamic d =>
    obtain ⟨z,found,der⟩ := (DynamicBinderMeeting.locate_iff.mp loc).negative
    cases Option.some.inj (atNeg.symm.trans found)
    exact Option.noConfusion ((no_dynamic der rfl).symm.trans got)

open ForkChildSearch (afterChild)
open ForkChildWindow (source)
open ForkOperandCells (Site before afterBeta)

def exampleWire (s : Site) (i : Bool) : Mark × Mark :=
  let request : Mark := ⟨[.fn,.body,if i then .arg else .fn],[]⟩
  (Lineage.inserted request ⟨[.arg,.body] ++ s.inside,[]⟩,Lineage.inserted request ⟨[.arg],[]⟩)

def exampleTable (s : Site) : Cells := fun i j => some (if i = j then [exampleWire s i] else [])

private theorem example_ports (s : Site) : NamedPorts afterChild s.nodes.1 s.nodes.2 := by
  let x := (atNode afterChild s.nodes.1 .dupPos).get (by cases s <;> decide +kernel)
  let y := (atNode afterChild s.nodes.2 .dupNeg).get (by cases s <;> decide +kernel)
  refine ⟨x,y,(Option.some_get _).symm,(Option.some_get _).symm,?_⟩
  intro i
  cases s <;> cases i <;> decide +kernel

theorem example_read (s : Site) : Read source afterChild s.nodes.1 s.nodes.2 [] (exampleTable s) := by
  have vals : exampleTable s = observe afterChild s.nodes.1 s.nodes.2 before afterBeta := by
    funext i j
    cases s <;> cases i <;> cases j <;> decide +kernel
  refine ⟨rfl,[],afterBeta,⟨ForkOperandCells.live s,?_,example_ports s,ForkOperandExample.located s,
    ForkOperandCells.root_beta⟩,vals⟩
  decide +kernel

end S8S10.PortOrigin.GroupedOperandRead
