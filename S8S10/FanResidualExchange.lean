import S8S10.FanResidualChain
import S8S10.FanExchangeNative

namespace S8S10.PortOrigin.FanResidualReplay

open Lineage (Input Supported)
open Lineage.Orders (Site Ordered)
open FanNativeWires (Regular)
open FanExchangeGraph (swap)
open FanChainTrace (Path)

private theorem Enabled.net_eq (h : Enabled I r s) :
    (s.after I r).net = FanExchangeGraph.fire r.net s.p s.n s.a (s.rhs I r) := by
  change contract _ _ _ _ _ s.b _ = _
  rw [h.neg]

theorem Enabled.regular (h : Enabled I r s) (reg : Regular r.net) : Regular (s.after I r).net := by
  rw [h.net_eq]
  exact FanNativeWires.regular_after reg (h.neg ▸ h.active) h.kind h.patch

theorem Run.regular (run : Run I a sites b) (reg : Regular a.net) : Regular b.net := by
  induction run with
  | nil => exact reg
  | snoc _ on ih => exact on.regular ih

theorem Matched.after (m : Matched I base l t) (on : Enabled I l s)
    (on' : Enabled I t (nameSite (swap base) s)) :
    Matched I base (s.after I l) ((nameSite (swap base) s).after I t) := by
  constructor
  · rw [on.net_eq,on'.net_eq,← patch_agree on on']
    exact FanExchangeGraph.advance m.graph m.leftReg m.rightReg (on.neg ▸ on.active) on.kind on.patch
  · exact labels_step on on' FanExchangeGraph.swap_injective (fun h => (m.graph.node ..).mp h)
      m.graph.fresh m.leftSupport m.rightSupport m.labels
  · exact on.regular m.leftReg
  · exact on'.regular m.rightReg
  · exact Lineage.supported_step m.leftSupport (s.fire on.ready)
  · exact Lineage.supported_step m.rightSupport (Site.fire on'.ready)

private theorem match_window (sup : Supported I r)
    (reg : Regular r.net) (hx : Enabled I r x) (hy : Enabled I r y)
    (apart : DisjointPair x.p x.n y.p y.n) (xy : Ordered I r x y) (yx : Ordered I r y x)
    (origins : Lineage.Square.OriginsAgree I r x y) :
    Matched I r.net.nextId (y.after I (x.after I r)) (x.after I (y.after I r)) := by
  have hy' := hy.afterIndependent xy
  have hx' := hx.afterIndependent yx
  constructor
  · rw [hy'.net_eq,hx'.net_eq,xy.sameRhs,yx.sameRhs,hx.net_eq,hy.net_eq]
    exact FanExchangeGraph.square reg (hx.neg ▸ hx.active) (hy.neg ▸ hy.active) apart
      hx.kind hy.kind hx.patch hy.patch
  · exact square_labels hx hy xy origins
  · exact hy'.regular (hx.regular reg)
  · exact hx'.regular (hy.regular reg)
  · exact Lineage.supported_step (Lineage.supported_step sup xy.firstFire) xy.secondFire
  · exact Lineage.supported_step (Lineage.supported_step sup yx.firstFire) yx.secondFire

/-- A single swapped execution works for all paths through this exchange. -/
def Exchanged (I : Input) (r : RefState) (x y : Site) (sites : List Site) (l : RefState) : Prop :=
  Ordered I r y x ∧ ∃ t, Run I (x.after I (y.after I r))
    (sites.map (nameSite (swap r.net.nextId))) t ∧
    ∀ {older : List Frame} {start finish es}, older.length ≤ r.past.length →
      Path older l.past start finish es → ∃ fs, ChainAgreement I r x y older start finish l t es fs

theorem adjacent_exchange_matched (sup : Supported I r) (reg : Regular r.net)
    (hx : Enabled I r x) (hy : Enabled I r y) (apart : DisjointPair x.p x.n y.p y.n)
    (suffixRun : Run I (y.after I (x.after I r)) sites l) :
    Ordered I r y x ∧ ∃ t, Run I (x.after I (y.after I r)) (sites.map (nameSite (swap r.net.nextId))) t ∧
      Matched I r.net.nextId l t ∧ ∀ {older : List Frame} {start finish es}, older.length ≤ r.past.length →
      Path older l.past start finish es → ∃ fs, ChainAgreement I r x y older start finish l t es fs := by
  obtain ⟨xy,yx⟩ := Lineage.Orders.disjoint_orders hx.ready hy.ready apart
  have origins := Lineage.Square.swap_origins sup hx.ready hy.ready apart xy yx
  have window := match_window sup reg hx hy apart xy yx origins
  obtain ⟨t,replayed,m,mirror⟩ := replay_of_step window suffixRun (fun a b c => a.after b c)
  exact ⟨yx,t,replayed,m,fun bound path => compare_chain_of_origins origins hx hy apart m mirror bound path⟩

theorem adjacent_exchange_of_supported (sup : Supported I r) (reg : Regular r.net)
    (hx : Enabled I r x) (hy : Enabled I r y) (apart : DisjointPair x.p x.n y.p y.n)
    (suffixRun : Run I (y.after I (x.after I r)) sites l) : Exchanged I r x y sites l := by
  obtain ⟨ord,t,run,_,paths⟩ := adjacent_exchange_matched sup reg hx hy apart suffixRun
  exact ⟨ord,t,run,paths⟩

/-- Swap two adjacent disjoint COMM or lambda-copy interactions. From a
    finite continuation on the original side, construct one swapped run that
    transports *every* fan path crossing the window. Local source reads,
    the complete terminal label, and both auxiliary-port origins agree.

    The prefix may contain other rules. Regularity is needed only at the
    exchange point and follows there from native well-formedness. -/
theorem adjacent_exchange (pre : Schedule.Steps (RefStep o) k ⟨I.net,[]⟩ r)
    (reg : Regular r.net) (hx : Enabled I r x) (hy : Enabled I r y)
    (apart : DisjointPair x.p x.n y.p y.n)
    (suffixRun : Run I (y.after I (x.after I r)) sites l) : Exchanged I r x y sites l :=
  adjacent_exchange_of_supported (Lineage.supported_reachable pre) reg hx hy apart suffixRun

private theorem old_principal {id base : Nat} {e : Endpoint} (low : id < base)
    (routed : FanNativeWires.route a p n base e = some (.port id 0)) : e = .port id 0 := by
  cases e with
  | pin => simp [FanNativeWires.route] at routed
  | port i k =>
    unfold FanNativeWires.route at routed
    (repeat' split at routed) <;> simp_all <;> omega

/-- Inspect the original chronological schedule alone. If the two nodes
    consumed by the second firing predate the first allocation, recover its
    active pair and, for COMM, its source answer already at the common cut. -/
theorem enabled_before (reg : Regular r.net) (hx : Enabled I r x)
    (hy : Enabled I (x.after I r) y) (hp : y.p < r.net.nextId) (hn : y.n < r.net.nextId) :
    Enabled I r y ∧ DisjointPair x.p x.n y.p y.n := by
  have prior {id tag} (low : id < r.net.nextId) (mem : (id,tag) ∈ (x.after I r).net.nodes) :
      (id,tag) ∈ r.net.nodes ∧ id ≠ x.p ∧ id ≠ x.n := by
    rcases FanExchangeGraph.contract_member.mp mem with keep | ⟨k,_,eq⟩
    · exact keep
    · omega
  obtain ⟨pos,pp,pn⟩ := prior hp hy.active.2.1
  obtain ⟨neg,np,nn⟩ := prior hn hy.active.2.2.1
  have apart : DisjointPair x.p x.n y.p y.n := ⟨pp,pn,np,nn⟩
  have wire := hy.active.2.2.2.2.2
  rw [hx.net_eq] at wire
  rcases (FanNativeWires.wire_iff reg (hx.neg ▸ hx.active) hx.kind hx.patch _ _).mp wire with
    ⟨e,d,original,he,hd⟩ | ⟨i,j,_,_,grid⟩
  · rw [old_principal hp he,old_principal hn hd] at original
    refine ⟨⟨⟨hy.active.1,pos,neg,hy.active.2.2.2.1,hy.active.2.2.2.2.1,original⟩,hy.neg,?_⟩,apart⟩
    rcases hy.rule with ⟨tag,ans⟩ | lam
    · exact .inl ⟨tag,(Lineage.answer_after_other (I := I) (x.fire hx.ready) y.p y.n
        (tag ▸ pos) (hy.neg ▸ neg) apart).symm.trans ans⟩
    · exact .inr lam
  · rcases grid with ⟨eq,_⟩ | ⟨eq,_⟩ <;> simp at eq

theorem adjacent_exchange_of_prefix (pre : Schedule.Steps (RefStep o) k ⟨I.net,[]⟩ r)
    (reg : Regular r.net) (first : Enabled I r x) (second : Enabled I (x.after I r) y)
    (hp : y.p < r.net.nextId) (hn : y.n < r.net.nextId)
    (suffixRun : Run I (y.after I (x.after I r)) sites l) : Exchanged I r x y sites l := by
  obtain ⟨before,apart⟩ := enabled_before reg first second hp hn
  exact adjacent_exchange pre reg first before apart suffixRun

end S8S10.PortOrigin.FanResidualReplay
