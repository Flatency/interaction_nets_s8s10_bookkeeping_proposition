import S8S10.PortOriginLineage

namespace S8S10.PortOrigin.Lineage

/-- A successful decode on both slots recovers one front whose request
    branches are exactly the request marks observed at those slots. -/
private theorem decoded_front {I : Input} {r : RefState} {k : Nat} {ports : Bool → Port}
    (h : ∀ b, atPort I ⟨r⟩ k b = some (ports b)) :
    ∃ q t side, (history I r.past).lookup k = some (.front q (some (t,side))) ∧
      ∀ b, q.branch b = (ports b).request := by
  have first := h false
  cases entry : (history I r.past).lookup k with
  | none => simp [atPort, entry] at first
  | some label =>
    cases label with
    | «syntax» => simp [atPort, entry] at first
    | fork => simp [atPort, entry] at first
    | front q anchor =>
      cases anchor with
      | none => simp [atPort, entry] at first
      | some anchor =>
        obtain ⟨t, side⟩ := anchor
        refine ⟨q,t,side,rfl,?_⟩
        by_cases valid : r.net.nodes.lookup k == some (if side == .binder then Tag.dupPos else .dupNeg)
        · intro b
          have hit := h b
          simp only [atPort, entry, Option.bind_some, valid, guard, pure, bind] at hit
          exact congrArg Port.request (Option.some.inj hit)
        · simp at valid
          simp [atPort, entry, valid, guard, failure] at first

/-- Successful observations with the same ordered positive and negative ports
    give the same optional decision, even across different histories and node
    addresses. The source-row test depends only on the four request branches. -/
theorem answer_eq_of_ports {I : Input} {r u : RefState} {p n p' n' : Nat}
    {positive negative : Bool → Port}
    (hr : ∀ b, atPort I ⟨r⟩ p b = some (positive b) ∧ atPort I ⟨r⟩ n b = some (negative b))
    (hu : ∀ b, atPort I ⟨u⟩ p' b = some (positive b) ∧ atPort I ⟨u⟩ n' b = some (negative b)) :
    answer I r p n = answer I u p' n' := by
  obtain ⟨pr, _, _, hpr, br⟩ := decoded_front fun b => (hr b).1
  obtain ⟨nr, _, _, hnr, cr⟩ := decoded_front fun b => (hr b).2
  obtain ⟨pu, _, _, hpu, bu⟩ := decoded_front fun b => (hu b).1
  obtain ⟨nu, _, _, hnu, cu⟩ := decoded_front fun b => (hu b).2
  have pos (i) := (br i).trans (bu i).symm
  have neg (j) := (cr j).trans (cu j).symm
  simp only [answer, requestsAt, hpr, hnr, hpu, hnu]
  change uniqueChoice I.rows pr nr = uniqueChoice I.rows pu nu
  simp only [uniqueChoice, fits, compatible, pos, neg]

end S8S10.PortOrigin.Lineage
