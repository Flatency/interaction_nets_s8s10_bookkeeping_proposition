import S8S10.LocalRequestChoice
import S8S10.FiniteHistoryOracle

namespace S8S10.PortOrigin.RepeatedLocalDecisions

open Development (Mark)
open Lineage (Label Request Port)
open RepeatedEveryPrefix (sourceInput)
open HistoryOracle (Located query)
open LocalRequestChoice (choose)

private def Bound (origin : Source.Addr) (uses : Branches Source.Addr) : Prop :=
  Source.binderAt sourceInput.source uses.first = some origin

private instance (origin uses) : Decidable (Bound origin uses) := by unfold Bound; infer_instance

/-- Every seed request's first ordered use has the recorded lexical binder.
    Lineage transport preserves this fact, including when it extends copy marks. -/
private theorem input_bound : Lineage.BookProperty Bound (Lineage.inputLabels sourceInput) := by
  unfold Lineage.BookProperty
  decide +kernel

private theorem decoded {r : RefState} {k : Nat} {v : Port}
    (h : Lineage.atPort sourceInput ⟨r⟩ k false = some v) :
    ∃ l q, (Lineage.history sourceInput r.past).lookup k = some l ∧
      l.request = some q ∧ q.branch false = v.request := by
  cases label : (Lineage.history sourceInput r.past).lookup k with
  | none => simp [Lineage.atPort, label] at h
  | some l =>
    cases l with
    | «syntax» | fork => simp [Lineage.atPort, label] at h
    | front q a =>
      cases a with
      | none => simp [Lineage.atPort, label] at h
      | some a =>
        obtain ⟨owner, side⟩ := a
        refine ⟨_,q,rfl,rfl,?_⟩
        by_cases tag : r.net.nodes.lookup k == some (if side == .binder then Tag.dupPos else Tag.dupNeg)
        · simp only [Lineage.atPort, label, Option.bind_some, tag, guard, pure, bind] at h
          exact congrArg Port.request (Option.some.inj h)
        · simp at tag
          simp [Lineage.atPort, label, tag, guard, failure] at h

private theorem marks_eq {p n : Mark} (a : p.origin = n.origin) (b : p.copies = n.copies) : p = n := by
  cases p; cases n; simp_all

/-- The first decoded use recovers the binder's original address by lexical
    lookup in the input. Its copy list is already the binder's full copy list. -/
private theorem same_owner {vp vn : Port}
    (hp : Lineage.atPort sourceInput ⟨r⟩ p false = some vp)
    (hn : Lineage.atPort sourceInput ⟨r⟩ n false = some vn) (eq : vp.request = vn.request) :
    choose ((Lineage.history sourceInput r.past).lookup p)
      ((Lineage.history sourceInput r.past).lookup n) = some true := by
  obtain ⟨pl,pq,lp,rp,bp⟩ := decoded hp
  obtain ⟨nl,nq,ln,rn,bn⟩ := decoded hn
  have po := Lineage.history_request_property sourceInput Bound input_bound r.past lp rp
  have no := Lineage.history_request_property sourceInput Bound input_bound r.past ln rn
  have same := bp.trans (eq.trans bn.symm)
  have use : pq.uses.first = nq.uses.first := congrArg Mark.origin same
  have copies := congrArg Mark.copies same
  unfold Bound at po no
  rw [use,no] at po
  have binders := marks_eq (Option.some.inj po).symm copies
  simp [choose,lp,ln,rp,rn,binders]

/-- On each independently located repeated-example meeting, the two locally
    carried binder marks reproduce the choice determined by the source wires.
    The site's identity occurs only in the proof. -/
theorem choose_eq_query (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (known : Located s r p n) :
    choose ((Lineage.history sourceInput r.past).lookup p)
      ((Lineage.history sourceInput r.past).lookup n) = query r p n := by
  cases s with
  | repeated i =>
    rw [HistoryOracle.query_at_repeated pre known.2]
    have h := RepeatedEveryPrefix.ports_without_rows pre known.2 false
    exact same_owner h.1 h.2 rfl
  | outerIdentity =>
    rw [HistoryOracle.query_at_identity pre known.2.1 known.2.2]
    have h := RepeatedIdentityPorts.ports pre known.2.2 false
    exact same_owner h.1 h.2 rfl
  | binderCross =>
    rw [HistoryOracle.query_at_binder pre known.2.1 known.2.2]
    obtain ⟨_,_,hp,hn,rfl,rfl⟩ := RepeatedBinderPorts.requests known.2.2
    rw [hp,hn]
    rfl
  | useGrid j =>
    rw [HistoryOracle.query_at_grid pre known.2.1 known.2.2]
    obtain ⟨hp,hn⟩ := RepeatedGridPorts.labels known.2.2
    rw [hp,hn]
    rfl
  | openCut =>
    obtain ⟨o',k',other⟩ := known.1
    exact False.elim (RefState.open_repeated_disjoint other pre rfl)

theorem choose_of_query (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (hit : query r p n = some c) :
    choose ((Lineage.history sourceInput r.past).lookup p)
      ((Lineage.history sourceInput r.past).lookup n) = some c := by
  obtain ⟨_,loc,_⟩ := (HistoryOracle.query_iff pre).mp hit
  exact (choose_eq_query pre loc).trans hit

end S8S10.PortOrigin.RepeatedLocalDecisions
