import S8S10.ContractColorExtension
import S8S10.WireObservation
import S8S10.PhysicalSquare

namespace S8S10.ContractSquare

open ContractColorExtension (Mono oldColor rhsColor)
open ResidualAllocation (PairPatch Alignment)
open RepresentativeFire (Names Declares PortsDeclared)

private abbrev Paint := Endpoint → Bool

private def old (sig : Signature α) (p : PairPatch α) (color : Paint) (s : Nat → Bool) : Paint :=
  oldColor p.pos p.neg (sig.aux p.positive).length color s false

private theorem old_keeps (p : PairPatch α) (sig : Signature α) (c : Paint) (s : Nat → Bool)
    (hp : n ≠ p.pos) (hn : n ≠ p.neg) (k : Nat) :
    old sig p c s (.port n k) = c (.port n k) := by
  simp [old,oldColor,ContractWire.oldEnd,hp,hn,ContractColorExtension.lift]

private theorem old_owns (p : PairPatch α) (sig : Signature α) (c d : Paint) (s : Nat → Bool)
    (owned : n = p.pos ∨ n = p.neg) (k : Nat) :
    old sig p c s (.port n k) = old sig p d s (.port n k) := by
  rcases owned with rfl|rfl <;> cases k <;> by_cases eq : p.neg = p.pos <;>
    simp [old,oldColor,ContractWire.oldEnd,eq,ContractColorExtension.lift]

private theorem mono_iff {g : Net α} (decl : PortsDeclared g) (c d : Paint)
    (agree : ∀ e, Declares g e → c e = d e) : Mono c g.wires ↔ Mono d g.wires := by
  constructor <;> intro mono u v mem
  · rw [← agree u (decl _ mem).1,← agree v (decl _ mem).2]
    exact mono u v mem
  · rw [agree u (decl _ mem).1,agree v (decl _ mem).2]
    exact mono u v mem

/-- For fixed socket colors on both redexes, the saved old-end colors
    commute. At a consumed node only that redex supplies the color. -/
private theorem old_agree {sig : Signature α} {g : Net α} {p q : PairPatch α} {f : Names}
    (matchIds : Alignment sig g p q f) (apart : DisjointPair p.pos p.neg q.pos q.neg)
    (c : Paint) (sp sq : Nat → Bool) (e : Endpoint) (support : Declares g e) :
    old sig p (old sig q (c ∘ renameEndpoint f.name) sq) sp e =
      old sig q (old sig p c sp) sq e := by
  cases e with
  | pin => rfl
  | port n k =>
    by_cases bp : n = p.pos ∨ n = p.neg
    · have fq : n ≠ q.pos ∧ n ≠ q.neg := by
        obtain ⟨h₁,h₂,h₃,h₄⟩ := apart
        rcases bp with rfl|rfl
        · exact ⟨h₁.symm,h₃.symm⟩
        · exact ⟨h₂.symm,h₄.symm⟩
      rw [old_keeps _ _ _ _ fq.1 fq.2]
      exact old_owns _ _ _ _ _ bp _
    · obtain ⟨pp,pn⟩ := not_or.mp bp
      rw [old_keeps _ _ _ _ pp pn]
      by_cases bq : n = q.pos ∨ n = q.neg
      · exact old_owns _ _ _ _ _ bq _
      · obtain ⟨qp,qn⟩ := not_or.mp bq
        obtain ⟨t,node⟩ := support
        simp only [old_keeps _ _ _ _ qp qn,old_keeps _ _ _ _ pp pn,Function.comp_apply,renameEndpoint,
          matchIds.survivor n t node pp pn qp qn]

private theorem first_agree {sig : Signature α} {g : Net α} {p q : PairPatch α} {f : Names}
    (matchIds : Alignment sig g p q f) (eq : q.Enabled sig g)
    (c : Paint) (sp sq : Nat → Bool) (e : Endpoint) (support : Declares p.rhs e) :
    rhsColor g.nextId (old sig q (c ∘ renameEndpoint f.name) sq) sp e =
      rhsColor (q.fire sig g).nextId c sp e := by
  cases e with
  | pin => rfl
  | port k slot =>
    obtain ⟨t,node⟩ := support
    change old sig q (c ∘ renameEndpoint f.name) sq (.port (g.nextId+k) slot) = c (.port _ slot)
    rw [old_keeps _ _ _ _ (Ne.symm (g.fresh_disjoint eq.2.1 k)) (Ne.symm (g.fresh_disjoint eq.2.2.1 k))]
    simp only [Function.comp_apply,renameEndpoint,matchIds.first k t node]

private theorem second_agree {sig : Signature α} {g : Net α} {p q : PairPatch α} {f : Names}
    (matchIds : Alignment sig g p q f) (ep : p.Enabled sig g)
    (c : Paint) (sp sq : Nat → Bool) (e : Endpoint) (support : Declares q.rhs e) :
    rhsColor (p.fire sig g).nextId (c ∘ renameEndpoint f.name) sq e =
      rhsColor g.nextId (old sig p c sp) sq e := by
  cases e with
  | pin => rfl
  | port k slot =>
    obtain ⟨t,node⟩ := support
    change c (.port (f.name ((p.fire sig g).nextId+k)) slot) = old sig p c sp (.port (g.nextId+k) slot)
    rw [old_keeps _ _ _ _ (Ne.symm (g.fresh_disjoint ep.2.1 k)) (Ne.symm (g.fresh_disjoint ep.2.2.1 k)),
      matchIds.second k t node]

/-- Both sequential replacements allow exactly the same exterior colors.
    The two independent socket assignments witness both orders. -/
theorem colorings {sig : Signature α} {g : Net α} {p q : PairPatch α} {f : Names}
    (input : g.WellFormed sig boundary) (ep : p.Enabled sig g) (eq : q.Enabled sig g)
    (apart : DisjointPair p.pos p.neg q.pos q.neg) (pt : p.Typed sig) (qt : q.Typed sig)
    (matchIds : Alignment sig g p q f) (c : Paint) :
    WireObservation.Monochrome (q.fire sig (p.fire sig g)) (c ∘ renameEndpoint f.name) ↔
      WireObservation.Monochrome (p.fire sig (q.fire sig g)) c := by
  have rev : DisjointPair q.pos q.neg p.pos p.neg :=
    ⟨apart.1.symm,apart.2.2.1.symm,apart.2.1.symm,apart.2.2.2.symm⟩
  have pref : (p.fire sig g).WellFormed sig boundary := contract_wellFormed input ep pt
  have qref : (q.fire sig g).WellFormed sig boundary := contract_wellFormed input eq qt
  have laterQ : q.Enabled sig (p.fire sig g) := eq.after_disjoint apart
  have laterP : p.Enabled sig (q.fire sig g) := ep.after_disjoint rev
  have single {g : Net α} {p : PairPatch α} (wf : g.WellFormed sig boundary) (atPair : p.Enabled sig g)
      (typed : p.Typed sig) (c : Paint) :
      Mono c (p.fire sig g).wires ↔ ∃ s, Mono (old sig p c s) g.wires ∧
        Mono (rhsColor g.nextId c s) p.rhs.wires :=
    ContractColorExtension.contract_iff wf atPair typed c false
  change Mono _ _ ↔ Mono _ _
  rw [single pref laterQ qt,single qref laterP pt]
  constructor
  · rintro ⟨sq,first,qOk⟩
    obtain ⟨sp,base,pOk⟩ := (single input ep pt _).mp first
    refine ⟨sp,(single input eq qt _).mpr ⟨sq,?_,?_⟩,?_⟩
    · exact (mono_iff (.of_wellFormed input) _ _ (old_agree matchIds apart c sp sq)).mp base
    · exact (mono_iff (.of_wellFormed qt) _ _ (second_agree matchIds ep c sp sq)).mp qOk
    · exact (mono_iff (.of_wellFormed pt) _ _ (first_agree matchIds eq c sp sq)).mp pOk
  · rintro ⟨sp,first,pOk⟩
    obtain ⟨sq,base,qOk⟩ := (single input eq qt _).mp first
    refine ⟨sq,(single input ep pt _).mpr ⟨sp,?_,?_⟩,?_⟩
    · exact (mono_iff (.of_wellFormed input) _ _ (old_agree matchIds apart c sp sq)).mpr base
    · exact (mono_iff (.of_wellFormed pt) _ _ (first_agree matchIds eq c sp sq)).mpr pOk
    · exact (mono_iff (.of_wellFormed qt) _ _ (second_agree matchIds ep c sp sq)).mpr qOk

/-- Arbitrary typed, disjoint interaction pairs commute modulo the graph
    presentation, including their entire wire tables. -/
theorem commutes (sig : Signature α) (boundary : List Polarity) : PhysicalSquare.Commutes sig boundary := by
  intro g p q wf ep eq apart pt qt
  obtain ⟨f,matchIds⟩ := ResidualAllocation.compare sig g p q ep eq (ReachableNodeIds.of_wellFormed wf) pt qt
  have rev : DisjointPair q.pos q.neg p.pos p.neg := ⟨apart.1.symm,apart.2.2.1.symm,apart.2.1.symm,apart.2.2.2.symm⟩
  have left := contract_wellFormed (contract_wellFormed wf ep pt) (eq.after_disjoint apart) qt
  have right := contract_wellFormed (contract_wellFormed wf eq qt) (ep.after_disjoint rev) pt
  exact WireObservation.graphOf_eq_of_colorings f left right matchIds.nodes (colorings wf ep eq apart pt qt matchIds)

end S8S10.ContractSquare
