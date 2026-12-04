import S8S10.FanResidualOrigins
import S8S10.FanPathSuffix

namespace S8S10.PortOrigin.FanResidualReplay

open Lineage (Input Supported history)
open Lineage.Orders (Site Ordered)
open FanExchangeGraph (swap Correspond)
open FanPathSquare (Observed Compared SquareCell Sample)
open FanPathSuffix (FramePair Mirrored Lifted mapCell)
open FanChainTrace (Path Event)

/-- The graph, its live labels and the incidence conditions used to replay a
    later native interaction. Histories on the two sides can have different frames. -/
structure Matched (I : Input) (base : Nat) (l t : RefState) : Prop where
  graph : Correspond base l.net t.net
  labels : LabelsMatch I (swap base) l t
  leftReg : FanNativeWires.Regular l.net
  rightReg : FanNativeWires.Regular t.net
  leftSupport : Supported I l
  rightSupport : Supported I t

theorem Enabled.afterIndependent (on : Enabled I r y) (ord : Ordered I r x y) :
    Enabled I (x.after I r) y := by
  refine ⟨ord.secondReady.active,on.neg,?_⟩
  rcases on.rule with ⟨tag,ans⟩ | lam
  · exact .inl ⟨tag,(ord.sameAnswer ⟨tag,on.neg⟩).trans ans⟩
  · exact .inr lam

theorem Matched.pair (m : Matched I base l t) (on : Enabled I l s)
    (on' : Enabled I t (nameSite (swap base) s)) :
    FramePair (swap base) l t (s.after I l) ((nameSite (swap base) s).after I t)
      (s.frame I l) ((nameSite (swap base) s).frame I t) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,(action_agree on on').symm,
    fun h => (m.graph.node ..).mp h,m.graph.fresh,on.active.2.1,on.active.2.2.1⟩

/-- Induction constructs a right-hand run at renamed active pairs. The step
    lemma transports the graph and its labels through one actual firing. -/
theorem replay_of_step (initial : Matched I base a b) (run : Run I a sites l)
    (step : ∀ {l t s}, Matched I base l t → Enabled I l s →
      Enabled I t (nameSite (swap base) s) →
      Matched I base (s.after I l) ((nameSite (swap base) s).after I t)) :
    ∃ t, Run I b (sites.map (nameSite (swap base))) t ∧ Matched I base l t ∧
      Mirrored (swap base) (LabelsMatch I (swap base)) a b l t := by
  induction run with
  | nil => exact ⟨_,.nil,initial,.nil⟩
  | snoc _ on ih =>
    obtain ⟨t,run',m,mirror⟩ := ih
    have on' := on.other m.labels (m.graph.active on.active)
    exact ⟨_,by simpa using run'.snoc on',step m on on',mirror.snoc (m.pair on on') m.labels⟩

/-- One common prefix, the producer and precise output socket at the exchange,
    followed by paired physical occurrences and their socket selectors. -/
inductive SameResidual (I : Input) (r : RefState) (x y : Site) (older : List Frame)
    (start finish : FanChainTrace.Cell) (l t : RefState) : List Event → List Event → Prop where
  | join {front xs ys} (name : SquareCell)
      (common : Path older r.past start (name.anchor I r x y) front)
      (valid : name.Valid I r x y)
      (original : Path older (y.after I (x.after I r)).past start (name.left I r x y)
        (front ++ name.tailLeft I r x y))
      (exchanged : Path older (x.after I (y.after I r)).past start (name.right I r x y)
        (front ++ name.tailRight I r x y))
      (suffixPath : Lifted (swap r.net.nextId) (fun _ _ => True)
        (y.after I (x.after I r)) (x.after I (y.after I r)) (name.left I r x y) l t finish xs ys) :
      SameResidual I r x y older start finish l t ((front ++ name.tailLeft I r x y) ++ xs)
        ((front ++ name.tailRight I r x y) ++ ys)

structure ChainAgreement (I : Input) (r : RefState) (x y : Site) (older : List Frame)
    (start finish : FanChainTrace.Cell) (l t : RefState) (es fs : List Event) : Prop where
  residual : SameResidual I r x y older start finish l t es fs
  reads : ∃ rows : List Sample, Observed I older l.past start finish es rows ∧
    Observed I older t.past start (mapCell (swap r.net.nextId) finish) fs rows
  label : (history I l.past).lookup finish.id = (history I t.past).lookup (swap r.net.nextId finish.id)
  port : ∀ j, Lineage.atPort I ⟨l⟩ finish.id j = Lineage.atPort I ⟨t⟩ (swap r.net.nextId finish.id) j

theorem compare_chain_of_origins (origins : Lineage.Square.OriginsAgree I r x y)
    (hx : Enabled I r x) (hy : Enabled I r y) (apart : DisjointPair x.p x.n y.p y.n)
    (finalMatch : Matched I r.net.nextId l t)
    (mirror : Mirrored (swap r.net.nextId) (LabelsMatch I (swap r.net.nextId))
      (y.after I (x.after I r)) (x.after I (y.after I r)) l t)
    (bound : older.length ≤ r.past.length) (path : Path older l.past start finish es) :
    ∃ fs, ChainAgreement I r x y older start finish l t es fs := by
  have toWindow : older.length ≤ (y.after I (x.after I r)).past.length := by
    change older.length ≤ (_ :: _ :: r.past).length
    simp only [List.length_cons]
    omega
  obtain ⟨pivot,w,xs,ys,prefixPath,rfl,lift⟩ :=
    FanPathSuffix.split_lift (fun _ _ eq => FanExchangeGraph.swap_injective eq) mirror toWindow path
  obtain ⟨name,front,comp⟩ := FanPathSquare.exchange_of_origins origins hx.ready hy.ready apart bound prefixPath
  obtain ⟨early,seen,seen'⟩ := comp.observations hx.ready hy.ready apart prefixPath
  obtain ⟨late,suf,suf'⟩ := lift.observations I (fun h => h)
  have idAtCut : mapCell (swap r.net.nextId) pivot = name.right I r x y := by
    rw [comp.leftEnd]
    exact square_names hx hy comp.valid
  rw [← idAtCut] at seen'
  have finalRead := all_ports finalMatch.graph (regular_unique finalMatch.leftReg)
    (regular_unique finalMatch.rightReg) finalMatch.labels finalMatch.leftSupport
    finalMatch.rightSupport finish.id
  refine ⟨_,?_,⟨_,seen.append suf,seen'.append suf'⟩,finalRead.1,finalRead.2⟩
  rw [comp.leftEvents]
  exact .join name comp.prefixPath comp.valid (comp.leftEnd ▸ comp.leftEvents ▸ prefixPath)
    comp.rightPath (comp.leftEnd ▸ lift.forget)

theorem compare_chain (pre : Schedule.Steps (RefStep o) k ⟨I.net,[]⟩ r)
    (hx : Enabled I r x) (hy : Enabled I r y) (apart : DisjointPair x.p x.n y.p y.n)
    (finalMatch : Matched I r.net.nextId l t)
    (mirror : Mirrored (swap r.net.nextId) (LabelsMatch I (swap r.net.nextId))
      (y.after I (x.after I r)) (x.after I (y.after I r)) l t)
    (bound : older.length ≤ r.past.length) (path : Path older l.past start finish es) :
    ∃ fs, ChainAgreement I r x y older start finish l t es fs :=
  compare_chain_of_origins (Lineage.Square.reachable_square pre hx.ready hy.ready apart).2.2
    hx hy apart finalMatch mirror bound path

end S8S10.PortOrigin.FanResidualReplay
