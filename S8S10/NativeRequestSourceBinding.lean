import S8S10.LineageRequestOrder

namespace S8S10.PortOrigin.NativeRequestSourceBinding

open Source (Addr binderAt)
open Development (Mark)
open Lineage (Input Label Request BookProperty RequestProperty)

private def checkedUse (I : Input) (locations : List (Location × Addr))
    (owner : Addr) (node slot : Nat) : Option Addr := do
  let sink ← Readback.mate I.net (.port node slot)
  let use ← locations.lookup (.variable sink)
  guard (binderAt I.source use == some owner)
  return use

private theorem checkedUse_binding (hit : checkedUse I locations owner node slot = some use) :
    binderAt I.source use = some owner := by
  unfold checkedUse at hit
  obtain ⟨sink,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  simp only [guard] at hit
  split at hit <;> try contradiction
  cases hit
  exact beq_iff_eq.mp (by assumption)

/-- The original request reader checks lexical binding in the input term.
    This proves the seed condition for the existing transport invariant;
    it does not assume that condition for the input label table. -/
theorem input_binding (I : Input) :
    BookProperty (fun owner uses => ∀ b, binderAt I.source (uses.get b) = some owner)
      (Lineage.inputLabels I) := by
  intro entry mem
  obtain ⟨⟨node,tag⟩,_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨lab,read,rfl⟩ := Option.map_eq_some_iff.mp hit
  cases tag <;> try { cases read }
  all_goals first
    | (obtain ⟨addr,_,rfl⟩ := Option.map_eq_some_iff.mp read; trivial)
    | skip
  let locations := syntaxLocations I.net [] I.root I.source
  change (do
    let .port owner 1 ← Readback.mate I.net (.port node 0) | none
    let addr ← locations.lookup (.lambda owner)
    return Label.fork ⟨⟨addr,[]⟩,⟨← checkedUse I locations addr node 1,
      ← checkedUse I locations addr node 2⟩⟩) = some lab at read
  obtain ⟨e,_,read⟩ := Option.bind_eq_some_iff.mp read
  cases e with
  | pin => cases read
  | port owner aux =>
    cases aux with
    | zero => cases read
    | succ aux =>
      cases aux with
      | succ => cases read
      | zero =>
        obtain ⟨addr,_,read⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨left,atLeft,read⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨right,atRight,read⟩ := Option.bind_eq_some_iff.mp read
        cases read
        intro b
        cases b
        · exact checkedUse_binding atLeft
        · exact checkedUse_binding atRight

/-- Every successfully read request arm retains its original lexical
    binder, for any recorded history and without consulting a current rule.
    This constrains source addresses; it does not erase or compare copy words. -/
theorem request_binding (I : Input) (past : List Frame)
    (hit : (Lineage.history I past).lookup node = some label)
    (read : label.request = some q) (b : Bool) :
    binderAt I.source (q.branch b).origin = some q.binder.origin :=
  Lineage.history_request_property I _ (input_binding I) past hit read b

/-- One successful auxiliary reading supplies the other arm as well. Both
    use addresses are checked against the same original source binder. -/
theorem port_reading (hit : Lineage.atPort I ⟨r⟩ node b = some port) :
    ∃ q, ((Lineage.history I r.past).lookup node).bind Label.request = some q ∧
      port.request = q.branch b ∧
      (∀ c, Lineage.atPort I ⟨r⟩ node c = some ⟨port.target,port.side,q.branch c⟩) ∧
      ∀ c, binderAt I.source (q.branch c).origin = some q.binder.origin := by
  unfold Lineage.atPort at hit
  obtain ⟨label,found,rest⟩ := Option.bind_eq_some_iff.mp hit
  cases label with
  | «syntax» => cases rest
  | fork => cases rest
  | front q anchor =>
    cases anchor with
    | none => cases rest
    | some anchor =>
      obtain ⟨target,side⟩ := anchor
      obtain ⟨passed,checked,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      refine ⟨q,by rw [found]; rfl,rfl,?_,fun c => request_binding I r.past found rfl c⟩
      intro c
      simp only [Lineage.atPort,found]
      change ((guard ((r.net.nodes.lookup node == some
        (if side == .binder then Tag.dupPos else Tag.dupNeg)) = true) : Option Unit).bind
        (fun _ => some (⟨target,side,q.branch c⟩ : Lineage.Port))) = _
      rw [checked]
      rfl


/-- A successful actual auxiliary reading has an original lexical owner.
    The owner is obtained from the recorded request, not a proposed pairing. -/
theorem port_binding (hit : Lineage.atPort I ⟨r⟩ node b = some port) :
    ∃ q, ((Lineage.history I r.past).lookup node).bind Label.request = some q ∧
      port.request = q.branch b ∧ binderAt I.source port.request.origin = some q.binder.origin := by
  obtain ⟨q,read,arm,_,lex⟩ := port_reading hit
  exact ⟨q,read,arm,by rw [arm]; exact lex b⟩

/-- At a current physical contact, two readable arms naming the same
    original use force a common original lexical owner for all four arms.
    The second arm at each endpoint is derived from the real reader.

    The shared-use test compares only input addresses. No current pairing,
    proposed patch, or equality of copy words enters the hypotheses. This
    proves an original-source constraint, not equality of dynamic residuals
    or sufficient context coverage for selecting ANN or COMM. Readability
    and the shared-use test remain explicit domain conditions. -/
theorem contact_common_owner
    (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (left : Lineage.atPort I ⟨r⟩ p i = some ⟨pm,.binder,x⟩)
    (right : Lineage.atPort I ⟨r⟩ n j = some ⟨nm,.body,y⟩)
    (shared : x.origin = y.origin) :
    ActiveAt nativeSignature r.net p n .dupPos .dupNeg ∧
    ∃ (owner : Addr) (ql qr : Request),
      x = ql.branch i ∧ y = qr.branch j ∧
      binderAt I.source x.origin = some owner ∧
      ql.binder.origin = owner ∧ qr.binder.origin = owner ∧
      ∀ b : Bool,
        Lineage.atPort I ⟨r⟩ p b = some ⟨pm,.binder,ql.branch b⟩ ∧
        Lineage.atPort I ⟨r⟩ n b = some ⟨nm,.body,qr.branch b⟩ ∧
        binderAt I.source (ql.branch b).origin = some owner ∧
        binderAt I.source (qr.branch b).origin = some owner := by
  obtain ⟨ql,_,lx,lp,lb⟩ := port_reading left
  obtain ⟨qr,_,ry,rp,rb⟩ := port_reading right
  change x = ql.branch i at lx
  change y = qr.branch j at ry
  have lbound : binderAt I.source x.origin = some ql.binder.origin := by rw [lx]; exact lb i
  have rbound : binderAt I.source y.origin = some qr.binder.origin := by rw [ry]; exact rb j
  have same : ql.binder.origin = qr.binder.origin :=
    Option.some.inj (lbound.symm.trans ((congrArg (binderAt I.source) shared).trans rbound))
  exact ⟨live,ql.binder.origin,ql,qr,lx,ry,lbound,rfl,same.symm,
    fun b => ⟨lp b,rp b,lb b,by rw [same]; exact rb b⟩⟩

/-- A partial, pre-decision observation of one common original variable
    occurrence and its lexical owner. It reads the current ports and source;
    it neither proposes a patch nor consults an oracle. -/
def commonUse (I : Input) (r : RefState) (p n : Nat) (i j : Bool) : Option (Addr × Addr) := do
  let left ← Lineage.atPort I ⟨r⟩ p i
  let right ← Lineage.atPort I ⟨r⟩ n j
  guard (left.side == .binder && right.side == .body)
  guard (left.request.origin == right.request.origin)
  let owner ← binderAt I.source left.request.origin
  return (left.request.origin,owner)

private theorem guard_true {P : Prop} [Decidable P] (hit : (guard P : Option Unit) = some passed) : P := by
  simp only [guard] at hit
  split at hit <;> first | assumption | contradiction

/-- Successful observation at an actual contact supplies a common source
    occurrence and constrains all four real auxiliary reads. Success is not
    asserted for every contact, and the conclusion concerns original source
    addresses only; dynamic residual identity and context coverage remain
    separate obligations. -/
theorem commonUse_sound
    (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (hit : commonUse I r p n i j = some (use,owner)) :
    binderAt I.source use = some owner ∧
    ∃ (pm nm : Mark) (ql qr : Request),
      (ql.branch i).origin = use ∧ (qr.branch j).origin = use ∧
      ql.binder.origin = owner ∧ qr.binder.origin = owner ∧
      ∀ b : Bool,
        Lineage.atPort I ⟨r⟩ p b = some ⟨pm,.binder,ql.branch b⟩ ∧
        Lineage.atPort I ⟨r⟩ n b = some ⟨nm,.body,qr.branch b⟩ ∧
        binderAt I.source (ql.branch b).origin = some owner ∧
        binderAt I.source (qr.branch b).origin = some owner := by
  unfold commonUse at hit
  obtain ⟨left,lh,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨right,rh,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,sides,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,same,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨found,bound,result⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
  have sideEq : left.side = .binder ∧ right.side = .body := by
    simpa only [Bool.and_eq_true,beq_iff_eq] using guard_true sides
  have shared : left.request.origin = right.request.origin := beq_iff_eq.mp (guard_true same)
  obtain ⟨pm,ls,x⟩ := left
  obtain ⟨nm,rs,y⟩ := right
  obtain ⟨rfl,rfl⟩ := sideEq
  obtain ⟨_,old,ql,qr,lx,ry,lex,lo,ro,ports⟩ := contact_common_owner live lh rh shared
  have eq : old = found := Option.some.inj (lex.symm.trans bound)
  rw [eq] at lo ro ports
  exact ⟨bound,pm,nm,ql,qr,congrArg Mark.origin lx.symm,
    (congrArg Mark.origin ry.symm).trans shared.symm,lo,ro,ports⟩

/-- Nonempty on an existing compiler-reachable prefix: the 23 recorded
    steps end at the exposed meeting, before its own pairing is chosen.
    This uses the library's proved reachability and port readings, not a
    hand-built net or a new enumeration of lambda terms. -/
theorem repeated_before_choice (alternate call branch : Bool) :
    Schedule.Steps (RefStep (Lineage.oracle RepeatedMeetings.input)) 23
      RepeatedTrace.initial (RepeatedMeetings.endpoint alternate).ref ∧
    ActiveAt nativeSignature (RepeatedMeetings.endpoint alternate).ref.net
      (RepeatedMeetings.pos alternate call) (RepeatedMeetings.neg alternate call) .dupPos .dupNeg ∧
    ∃ owner, commonUse RepeatedMeetings.input (RepeatedMeetings.endpoint alternate).ref
      (RepeatedMeetings.pos alternate call) (RepeatedMeetings.neg alternate call) branch branch =
      some (RepeatedSource.siteX branch,owner) := by
  have ports := RepeatedMeetings.ports alternate call branch
  obtain ⟨q,_,_,lex⟩ := port_binding ports.1
  refine ⟨RepeatedMeetings.reachable alternate,RepeatedMeetings.active alternate call,q.binder.origin,?_⟩
  unfold commonUse
  rw [ports.1,ports.2]
  change binderAt RepeatedMeetings.input.source (RepeatedSource.siteX branch) = some q.binder.origin at lex
  simp [RepeatedMeetings.expected,guard,lex]

end S8S10.PortOrigin.NativeRequestSourceBinding
