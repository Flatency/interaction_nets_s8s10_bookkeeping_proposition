import S8S10.LineageSquare
import S8S10.ProducerBindingTransport

namespace S8S10.PortOrigin.ProducerLineageTransport

open SocketCausality (Tree extract)
open Lineage (Input Label Labels history newborn)
open Schedule (Steps)

/-- Evaluate the existing local rule with its two inputs in positive/negative
    order. The indices here are just arguments of the local rule. -/
private def arguments (p n : Option Label) : Labels :=
  (p.map (0, ·)).toList ++ (n.map (1, ·)).toList

private theorem first (p n : Option Label) : (arguments p n).lookup 0 = p := by
  cases p <;> cases n <;> rfl

private theorem second (p n : Option Label) : (arguments p n).lookup 1 = n := by
  cases p <;> cases n <;> rfl

def evaluate (I : Input) : Tree → Option Label
  | .input name => do
    let (id,_) ← SocketCausality.resolve I.net name
    (Lineage.inputLabels I).lookup id
  | .output action slot pos neg => do
    let patch ← nativeRhs (action.pairing.getD false) action.positive action.negative
    newborn (arguments (evaluate I pos) (evaluate I neg)) ⟨I.net,0,1,action⟩ patch slot

private def Agrees (I : Input) (r : RefState) : Prop :=
  ∀ {id tag tree}, (id,tag) ∈ r.net.nodes → extract I.net r.past id tag = some tree →
    (history I r.past).lookup id = evaluate I tree

private theorem start (I : Input) : Agrees I ⟨I.net,[]⟩ := by
  intro id tag tree _ hit
  obtain ⟨_,rfl,_,h⟩ := SocketCausality.base_input hit
  simp [evaluate,h,history]

private theorem along (supp : Lineage.Supported I r) (before : Agrees I r) (fire : RefFire o r f u) :
    Agrees I u := by
  intro id tag tree member hit
  have hist : u.past = f :: r.past := by cases fire; rfl
  have net : f.before = r.net := by cases fire; rfl
  rw [hist] at hit
  by_cases old : id < f.before.nextId
  · obtain ⟨away,earlier⟩ := SocketCausality.old_input old hit
    have was : (id,tag) ∈ r.net.nodes := by
      cases fire with
      | @fire i j a b patch active rule =>
        rcases List.mem_append.mp member with kept | fresh
        · exact (List.mem_filter.mp kept).1
        · obtain ⟨⟨slot,t⟩,_,eq⟩ := List.mem_map.mp fresh
          have index : r.net.nextId + slot = id := (Prod.mk.inj eq).1
          change id < r.net.nextId at old
          omega
    exact (Lineage.history_after_other fire was away.1 away.2).trans (before was earlier)
  · obtain ⟨patch,x,y,rule,slot,left,right,rfl⟩ := SocketCausality.born old hit
    change nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative = some patch at rule
    obtain ⟨xs,ys,layout,_⟩ := List.lookup_eq_some_iff.mp slot
    have mem : (id-f.before.nextId,tag) ∈ patch.nodes := by simp [layout]
    have forced := Lineage.Square.birth_lookup fire supp rule mem
    rw [show f.before.nextId + (id - f.before.nextId) = id by omega] at forced
    have parents : (f.positiveId,f.action.positive) ∈ r.net.nodes ∧
        (f.negativeId,f.action.negative) ∈ r.net.nodes := by
      cases fire with | fire active _ => exact ⟨active.2.1,active.2.2.1⟩
    rw [forced,evaluate,rule]
    apply Lineage.Square.newborn_congr
    · exact (before parents.1 left).trans (first ..).symm
    · exact (before parents.2 right).trans (second ..).symm
    · rfl

theorem label (I : Input) {id : Nat} (pre : Steps (RefStep o) k ⟨I.net,[]⟩ r)
    (member : (id,tag) ∈ r.net.nodes) (hit : SocketCausality.atNode r id tag = some tree) :
    (history I r.past).lookup id = evaluate I tree := by
  have extend {s u j} (path : Steps (RefStep o) j s u) :
      Lineage.Supported I s → Agrees I s → Agrees I u := by
    induction path with
    | nil => exact fun _ h => h
    | cons step _ ih =>
      obtain ⟨f,edge⟩ := step
      exact fun supp prior => ih (Lineage.supported_step supp edge) (along supp prior edge)
  unfold SocketCausality.atNode at hit
  rw [RefState.initialNet_of_steps pre] at hit
  exact extend pre (Lineage.supported_initial I) (start I) member hit

theorem parents (I : Input) (l : Steps (RefStep o) k ⟨I.net,[]⟩ r)
    (h : Steps (RefStep o') k' ⟨I.net,[]⟩ u)
    (left : HistoryOracle.LiveFan r p n) (right : HistoryOracle.LiveFan u a b)
    (same : ProducerBindingTransport.Same r p n u a b) :
    (history I r.past).lookup p = (history I u.past).lookup a ∧
    (history I r.past).lookup n = (history I u.past).lookup b := by
  obtain ⟨_,hp,ha⟩ := same
  obtain ⟨px,nx⟩ := ProducerBindingTransport.key_iff.mp hp
  obtain ⟨py,ny⟩ := ProducerBindingTransport.key_iff.mp ha
  exact ⟨(label I l left.2.1 px).trans (label I h right.2.1 py).symm,
    (label I l left.2.2.1 nx).trans (label I h right.2.2.1 ny).symm⟩

end S8S10.PortOrigin.ProducerLineageTransport
