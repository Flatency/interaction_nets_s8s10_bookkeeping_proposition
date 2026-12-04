import S8S10.CopyChainSource

namespace S8S10.PortOrigin.IdentityBindingRead

open Development (Mark Marked)
open RepeatedEveryPrefix (sourceInput)
open RepeatedLocalHistory (fibre wires shape contractumAt)
open RepeatedHistoryMeeting (Seen probe)

/-- In a copy of the identity, its variable is at the immediately nested
    body address. This decoder is specific to the example. -/
def identityMark (port : Lineage.Port) : Mark :=
  let target := match port.side with
    | .binder => port.target
    | .body => { port.target with origin := port.target.origin ++ [.body] }
  Lineage.inserted port.request target

def identityAt (r : RefState) (node : Nat) (j : Bool) :=
  (Lineage.atPort sourceInput ⟨r⟩ node j).map identityMark

/-- The two saved windows can come from different global states and cuts.
    Each contains the result of instantiating the local redex of this call. -/
theorem seen_part_eq (left : Seen moves i part) (right : Seen moves' i part') :
    part = part' := by
  have saved {ms u} (seen : Seen ms i u) : contractumAt (shape i) [] = some u := by
    obtain ⟨_, _, _, _, _, _, _, _, _, redex, _, out⟩ := CopyChainSource.ordered_event seen
    unfold contractumAt at out ⊢
    rw [redex] at out
    exact out
  exact Option.some.inj ((saved left).symm.trans (saved right))

/-- Fibre traversal tests the full mark and the role of the socket, including
    the body-origin adjustment on a variable. Both tests are local to a node. -/
theorem fibre_eq_of_marks {a b : Lineage.Port} (side : a.side = b.side)
    (mark : identityMark a = identityMark b) (t : Marked) (here : Source.Addr) :
    fibre a here t = fibre b here t := by
  obtain ⟨atgt, sa, au⟩ := a
  obtain ⟨btgt, sb, bu⟩ := b
  change sa = sb at side
  subst sb
  induction t generalizing here with
  | var m k =>
    cases sa with
    | binder => rfl
    | body =>
      change (if true && m == identityMark ⟨atgt, .body, au⟩ then [here] else []) =
        (if true && m == identityMark ⟨btgt, .body, bu⟩ then [here] else [])
      rw [mark]
  | lam m body ih =>
    simp only [fibre, ih]
    cases sa with
    | body => rfl
    | binder =>
      change (if true && m == identityMark ⟨atgt, .binder, au⟩ then [here] else []) ++ _ =
        (if true && m == identityMark ⟨btgt, .binder, bu⟩ then [here] else []) ++ _
      rw [mark]
  | app _ _ _ ihf iha => simp only [fibre, ihf, iha]

private theorem port_side {r : RefState} {id : Nat} {b : Bool} {port : Lineage.Port}
    {side : LamSide}
    (tag : r.net.nodes.lookup id = some (if side == .binder then .dupPos else .dupNeg))
    (found : Lineage.atPort sourceInput ⟨r⟩ id b = some port) : port.side = side := by
  unfold Lineage.atPort at found
  cases h : (Lineage.history sourceInput r.past).lookup id with
  | none => simp [h] at found
  | some lab =>
    cases lab with
    | «syntax» | fork => simp [h] at found
    | front q anchor =>
      cases anchor with
      | none => simp [h] at found
      | some m =>
        obtain ⟨obj, actual⟩ := m
        cases side <;> cases actual <;> simp_all [guard] <;> cases found <;> rfl

private theorem bind_ports {α : Type} {a b : Option Lineage.Port}
    {f g : Lineage.Port → Option α} (mark : a.map identityMark = b.map identityMark)
    (atPorts : ∀ x y, a = some x → b = some y → identityMark x = identityMark y → f x = g y) :
    a.bind f = b.bind g := by
  cases a <;> cases b <;> simp_all

/-- Equal transferred binder and variable marks select equal sets of addresses
    in the saved contractum. The lexical lookup then inspects the same owner
    at each selected variable. The physical tag checks fix the two roles. -/
theorem probe_eq_of_marks (seen : Seen moves i part) (seen' : Seen moves' i part')
    (ptag : r.net.nodes.lookup p = some .dupPos) (ntag : r.net.nodes.lookup n = some .dupNeg)
    (ptag' : r'.net.nodes.lookup p' = some .dupPos) (ntag' : r'.net.nodes.lookup n' = some .dupNeg)
    (pos : identityAt r p j = identityAt r' p' j) (neg : identityAt r n l = identityAt r' n' l) :
    probe part r p n j l = probe part' r' p' n' j l := by
  obtain rfl := seen_part_eq seen seen'
  unfold probe wires
  apply bind_ports pos
  intro a a' ha ha' eqA
  apply bind_ports neg
  intro b b' hb hb' eqB
  have sa := port_side (side := .binder) ptag ha
  have sa' := port_side (side := .binder) ptag' ha'
  have sb := port_side (side := .body) ntag hb
  have sb' := port_side (side := .body) ntag' hb'
  rw [fibre_eq_of_marks (sa.trans sa'.symm) eqA, fibre_eq_of_marks (sb.trans sb'.symm) eqB,
    sa, sa', sb, sb']

end S8S10.PortOrigin.IdentityBindingRead
