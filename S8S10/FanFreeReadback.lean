import S8S10.FrontCopyTerminal

namespace S8S10.PortOrigin.FanFreeReadback

open Readback (view mate label readAt)
open LineageRootObservation (Cursor visit read)

/-- A missing key on a negative fan can stop the keyed reader early. -/
private def Agrees (missing : Prop) (keyed plain : Option α) : Prop :=
  keyed = plain ∨ keyed = none ∧ missing

private theorem Agrees.map {a b : Option α} (h : Agrees p a b) (f : α → β) :
    Agrees p (a.map f) (b.map f) := by
  rcases h with rfl | ⟨rfl,m⟩
  · exact .inl rfl
  · exact .inr ⟨rfl,m⟩

private theorem Agrees.bind (h : Agrees p a b) (next : ∀ x, Agrees p (f x) (g x)) :
    Agrees p (a.bind f) (b.bind g) := by
  rcases h with rfl | ⟨rfl,m⟩
  · cases a with
    | none => exact .inl rfl
    | some x => exact next x
  · exact .inr ⟨rfl,m⟩

private theorem stuck_visit [DecidableEq K] (keys : Nat → Option K) (c : Cursor K)
    (pos : ∀ n, (n,.dupPos) ∉ g.nodes) (stuck : view g c.sink = .stuck) :
    visit g keys c = none := by
  simp only [visit,stuck]
  cases w : mate g c.sink with
  | none => rfl
  | some e => cases e with
    | pin => rfl
    | port n slot => cases slot with
      | succ => rfl
      | zero =>
        have ne : label g n ≠ some .dupPos := fun h => pos n (PassiveReadNormal.label_live h)
        simp [beq_eq_false_iff_ne.mpr ne,guard]

private theorem agreement [DecidableEq K] (keys : Nat → Option K)
    (pos : ∀ n, (n,.dupPos) ∉ g.nodes) (k : Nat) (c : Cursor K) :
    Agrees (∃ n, (n,.dupNeg) ∈ g.nodes ∧ keys n = none)
      (read g keys k c) (readAt g k c.env c.sink) := by
  induction k generalizing c with
  | zero => exact .inl rfl
  | succ k ih =>
    cases v : view g c.sink with
    | stuck => exact .inl (by simp [LineageRootObservation.read,stuck_visit keys c pos v,readAt,v])
    | binder n =>
      apply Or.inl
      simp only [LineageRootObservation.read,visit,readAt,v]
      cases c.env.finIdxOf? n <;> rfl
    | abstraction n =>
      simpa only [LineageRootObservation.read,visit,readAt,v] using
        Agrees.map (ih {c with env := n :: c.env, sink := .port n 2}) Term.lam
    | application f a =>
      simpa only [LineageRootObservation.read,visit,readAt,v] using
        Agrees.bind (ih {c with sink := f}) (fun t => Agrees.map (ih {c with sink := a}) (Term.app t))
    | follow out =>
      have geom := PassiveReadNormal.geometry g c.sink
      rw [v] at geom
      cases geom with
      | @follow n slot tag _ =>
        have live := PassiveReadNormal.label_live tag
        cases key : keys n with
        | none => exact .inr ⟨by simp [LineageRootObservation.read,visit,v,key],n,live,key⟩
        | some q =>
          cases w : mate g c.sink with
          | none => simp [view,w] at v
          | some ep => cases ep with
            | pin => simp [view,w] at v
            | port i j =>
              simpa [LineageRootObservation.read,visit,readAt,v,key,w] using
                ih {c with branches := FanContext.push q (j == 2) c.branches, sink := .port n 0}

/-- In the absence of positive fans, every successful keyed read agrees
    with the ordinary decoder at the very same fuel. -/
theorem ordinary_of_keyed [DecidableEq K] (keys : Nat → Option K)
    (pos : ∀ n, (n,.dupPos) ∉ g.nodes) (hit : read g keys k c = some t) :
    readAt g k c.env c.sink = some t := by
  rcases agreement keys pos k c with agree | ⟨fail,_⟩
  · exact agree ▸ hit
  · rw [fail] at hit
    contradiction

/-- With a key on every negative fan, both readers return the same Option,
    for any lexical environment and initial branch stacks. -/
theorem finite_read [DecidableEq K] (keys : Nat → Option K)
    (pos : ∀ n, (n,.dupPos) ∉ g.nodes) (neg : ∀ n, (n,.dupNeg) ∈ g.nodes → keys n ≠ none)
    (k : Nat) (c : Cursor K) : read g keys k c = readAt g k c.env c.sink := by
  rcases agreement keys pos k c with agree | ⟨_,n,live,absent⟩
  · exact agree
  · exact (neg n live absent).elim

theorem fan_free_read [DecidableEq K] (keys : Nat → Option K)
    (pos : ∀ n, (n,.dupPos) ∉ g.nodes) (neg : ∀ n, (n,.dupNeg) ∉ g.nodes)
    (k : Nat) (c : Cursor K) : read g keys k c = readAt g k c.env c.sink :=
  finite_read keys pos (fun n live => (neg n live).elim) k c

/-- Retaining the ordinary read first makes even missing negative-fan
    keys irrelevant when there are no positive fans. -/
theorem retained_with_keys [DecidableEq K] (keys : Nat → Option K)
    (pos : ∀ n, (n,.dupPos) ∉ g.nodes) (v : Term) :
    RetainedRoot.atRoot (graphOf g)
      (fun w => ∃ k, read g keys k ⟨[],fun _ => [],.pin 0⟩ = some w) v ↔ ReadsRoot g v := by
  change _ ↔ GraphReadsRoot (graphOf g) v
  rw [Readback.graphRoot_spec]
  cases hit : Readback.graphRoot? (graphOf g) with
  | some w => simp [RetainedRoot.atRoot,hit]
  | none =>
    simp only [RetainedRoot.atRoot,hit]
    constructor
    · rintro ⟨k,seen⟩
      have ordinary : ReadsRoot g v := ⟨k,ordinary_of_keyed keys pos seen⟩
      exact hit ▸ (Readback.graphRoot_spec (graphOf g) v).mp ordinary
    · intro impossible
      cases impossible

theorem retained_iff (r : RefState) (pos : ∀ n, (n,.dupPos) ∉ r.net.nodes) (v : Term) :
    FrontCopyTerminal.fanObservation.denotes r v ↔ ReadsRoot r.net v :=
  retained_with_keys (FrontCopyFanHistory.keyAt r) pos v

/-- Failure at the ordinary wire-count fuel bound rules out every retained answer. -/
theorem retained_failure_iff (r : RefState) (pos : ∀ n, (n,.dupPos) ∉ r.net.nodes) :
    (¬ ∃ v, FrontCopyTerminal.fanObservation.denotes r v) ↔
      Readback.graphRoot? (graphOf r.net) = none := by
  simp only [retained_iff r pos]
  change (¬ ∃ v, GraphReadsRoot (graphOf r.net) v) ↔ _
  simp only [Readback.graphRoot_spec]
  cases Readback.graphRoot? (graphOf r.net) <;> simp

end S8S10.PortOrigin.FanFreeReadback
