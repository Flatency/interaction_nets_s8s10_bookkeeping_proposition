import S8S10.RepeatedBinderPorts

namespace S8S10.PortOrigin.RepeatedGridPorts

open Development (Mark)
open Lineage (Label Request)
open RepeatedEveryPrefix (sourceInput)
open RepeatedBinderPorts (fBinder xBinder)
open RepeatedSource (siteF siteX)

/-- The two endpoints of the old x-use wire. The fork numbers its branches in
    occurrence order. LAPP puts the argument at socket 1 and function at 2. -/
inductive End where
  | fork | application
  deriving DecidableEq

def End.tag : End → Tag
  | .fork => .dupPos
  | .application => .dupNeg

private def xBody : Mark := ⟨xBinder.origin ++ [.body], []⟩

private def bodyParent (f : Frame) (past : List Frame) : Bool :=
  let book := Lineage.history sourceInput past
  book.lookup f.positiveId == some (.syntax xBody) &&
    match book.lookup f.negativeId with
    | some (.front moving (some (owner, .body))) => moving.binder == fBinder && owner == xBinder
    | _ => false

/-- In the compiled input the old fork branch and the old application socket
    are opposite ends of one wire. The syntax lookup at that socket returns
    the original x occurrence, whose lexical binder is the marked x lambda. -/
theorem input_use_socket (j : Bool) :
    let g := RepeatedTrace.initial.net
    let socket := Endpoint.port 14 (RepeatedTrace.useSlot j)
    Readback.mate g (.port 15 (Trace.slot j)) = some socket ∧
    (syntaxLocations g [] sourceInput.root sourceInput.source).lookup (.variable socket) =
      some (siteX j) ∧
    Source.binderAt sourceInput.source (siteX j) = some xBinder.origin := by
  cases j <;> decide +kernel

/-- Recover the native object's auxiliary socket by following the newborn
    principal into the selected patch. On the crossing side the first two
    boundary pins belong to the moving DUP+, before the old x-fork sockets. -/
def birthUse (e : End) (f : Frame) (past : List Frame) (k : Nat) : Option Bool := do
  guard (f.before.nextId ≤ k)
  let patch ← nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative
  let localId := k - f.before.nextId
  guard (patch.nodes.lookup localId == some e.tag)
  let .pin pin ← Readback.mate patch (.port localId 0) | none
  match e with
  | .fork =>
    guard (f.action.positive == .dupPos && f.action.negative == .dupNeg)
    guard (RepeatedBinderPorts.matches ⟨f.before,past⟩ f.positiveId f.negativeId)
    if pin = 2 then some false else if pin = 3 then some true else none
  | .application =>
    guard (f.action.positive == .lapp && f.action.negative == .dupNeg && bodyParent f past)
    if pin + 1 = RepeatedTrace.useSlot false then some false
    else if pin + 1 = RepeatedTrace.useSlot true then some true else none

/-- A node ID can be recycled. Cross an intervening frame only when the
    very same tagged node was present before it and neither principal fired. -/
def End.kept (e : End) (f : Frame) (k : Nat) : Bool :=
  (f.before.nodes.contains (k,e.tag)) && k != f.positiveId && k != f.negativeId

def traceUse (e : End) (k : Nat) : List Frame → Option Bool
  | [] => none
  | f :: fs => if e.kept f k then traceUse e k fs else birthUse e f fs k

/-- The witness names the producing frame, with an unrestricted suffix of
    unrelated firings. Matching the two ends never assumes their birth order. -/
theorem traceUse_iff : traceUse e k past = some j ↔
    ∃ newer f older, past = newer ++ f :: older ∧
      (∀ g ∈ newer, e.kept g k = true) ∧ e.kept f k = false ∧ birthUse e f older k = some j := by
  induction past with
  | nil =>
    constructor
    · intro h; contradiction
    · rintro ⟨newer,_,_,h,_⟩; cases newer <;> contradiction
  | cons g fs ih =>
    constructor
    · intro h
      rw [traceUse] at h
      split at h
      · obtain ⟨ns,f,os,rfl,hkeep,hstop,hbirth⟩ := ih.mp h
        exact ⟨g :: ns,f,os,rfl,by simpa using And.intro (by assumption : e.kept g k = true) hkeep,
          hstop,hbirth⟩
      · exact ⟨[],g,fs,rfl,by simp, Bool.eq_false_iff.mpr (by assumption),h⟩
    · rintro ⟨ns,f,os,eq,hkeep,hstop,hbirth⟩
      cases ns with
      | nil => cases eq; simpa [traceUse,hstop] using hbirth
      | cons h ns =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        rw [traceUse, if_pos (hkeep g (by simp))]
        exact ih.mpr ⟨ns,f,os,rfl,fun a m => hkeep a (by simp [m]),hstop,hbirth⟩

private def current (r : RefState) (k : Nat) : Option Request := do
  let .front q none ← (Lineage.history sourceInput r.past).lookup k | none
  guard (q.binder == fBinder)
  return q

def positive (r : RefState) (p : Nat) (b : Bool) : Option Mark := (current r p).map (·.branch b)
def negative (r : RefState) (n : Nat) (b : Bool) : Option Mark := (current r n).map (·.branch b)

private instance (r : RefState) (p n : Nat) :
    Decidable (ActiveAt nativeSignature r.net p n .dupPos .dupNeg) := by
  unfold ActiveAt Net.HasWire
  infer_instance

def matchesAt (r : RefState) (p n : Nat) (j : Bool) : Bool :=
  decide (ActiveAt nativeSignature r.net p n .dupPos .dupNeg) &&
    ((current r p).isSome && (current r n).isSome) &&
    (traceUse .fork p r.past == some j && traceUse .application n r.past == some j)

theorem births (hm : matchesAt r p n j = true) :
    traceUse .fork p r.past = some j ∧ traceUse .application n r.past = some j := by
  simp only [matchesAt, Bool.and_eq_true, beq_iff_eq] at hm
  exact hm.2

theorem unique_use (a : matchesAt r p n i = true) (b : matchesAt r p n j = true) : i = j :=
  Option.some.inj ((births a).1.symm.trans (births b).1)

private theorem current_observed (h : (current r k).isSome = true) :
    ∃ q, (Lineage.history sourceInput r.past).lookup k = some (.front q none) ∧ q.binder = fBinder := by
  obtain ⟨q,h⟩ := Option.isSome_iff_exists.mp h
  unfold current at h
  obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp h
  cases l with
  | «syntax» | fork => contradiction
  | front v a =>
    cases a with
    | some _ => contradiction
    | none =>
      by_cases hb : v.binder = fBinder
      · exact ⟨v,hl,hb⟩
      · simp [hb, guard, failure] at h

private def Ordered (o : Source.Addr) (u : Branches Source.Addr) : Prop :=
  o = fBinder.origin → u = ⟨siteF false, siteF true⟩

private instance (o u) : Decidable (Ordered o u) := by unfold Ordered; infer_instance

private theorem input_order : Lineage.BookProperty Ordered (Lineage.inputLabels sourceInput) := by
  unfold Lineage.BookProperty
  decide +kernel

def outerRequest : Request := ⟨fBinder, ⟨siteF false,siteF true⟩⟩

private theorem current_order (h : (current r k).isSome = true) :
    (Lineage.history sourceInput r.past).lookup k = some (.front outerRequest none) := by
  obtain ⟨q,found,binder⟩ := current_observed h
  have order := Lineage.history_request_property sourceInput Ordered input_order r.past found
    (show (Label.front q none).request = some q from rfl)
  have uses := order (congrArg Mark.origin binder)
  have eq : q = outerRequest := by cases q; simp_all [outerRequest]
  simpa [eq] using found

theorem labels (hm : matchesAt r p n j = true) :
    (Lineage.history sourceInput r.past).lookup p = some (.front outerRequest none) ∧
    (Lineage.history sourceInput r.past).lookup n = some (.front outerRequest none) := by
  simp only [matchesAt, Bool.and_eq_true] at hm
  exact ⟨current_order hm.1.2.1, current_order hm.1.2.2⟩

/-- Recognition from the two surviving source labels and the producing sockets. -/
theorem matches_of_origins (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (hp : (Lineage.history sourceInput r.past).lookup p = some (.front outerRequest none))
    (hn : (Lineage.history sourceInput r.past).lookup n = some (.front outerRequest none))
    (left : traceUse .fork p r.past = some j) (right : traceUse .application n r.past = some j) :
    matchesAt r p n j = true := by
  simp [matchesAt,current,live,hp,hn,left,right,outerRequest,guard]

theorem marks (hm : matchesAt r p n j = true) (b : Bool) :
    positive r p b = some ⟨siteF b, []⟩ ∧ negative r n b = some ⟨siteF b, []⟩ := by
  obtain ⟨hp,hn⟩ := labels hm
  cases b <;> simp [positive,negative,current,hp,hn,outerRequest,Request.branch,Branches.get,fBinder,guard,pure]

theorem negative_not_front (hm : matchesAt r p n j = true) (b : Bool) :
    Lineage.atPort sourceInput ⟨r⟩ n b = none := by
  simp [Lineage.atPort, (labels hm).2]

theorem not_binder_cross (hm : matchesAt r p n j = true) :
    RepeatedBinderPorts.matches r p n ≠ true := by
  intro cross
  obtain ⟨_,_,_,hn,_⟩ := RepeatedBinderPorts.requests cross
  rw [(labels hm).2] at hn
  cases hn

private theorem old_comparison :
    Lineage.uniqueChoice RepeatedMeetings.input.rows outerRequest outerRequest = some true := by
  decide +kernel

theorem old_answer (hm : matchesAt r p n j = true) :
    Lineage.answer RepeatedMeetings.input r p n = some true := by
  obtain ⟨hp,hn⟩ := labels hm
  have same : Lineage.history sourceInput r.past = Lineage.history RepeatedMeetings.input r.past :=
    Lineage.history_change_rows RepeatedMeetings.input [] r.past
  rw [same] at hp hn
  simpa only [Lineage.answer, Lineage.requestsAt, hp, hn, Option.bind_some, Label.request]
    using old_comparison

def afterTen (alt : Bool) : RefState :=
  ((Lineage.replay RepeatedMeetings.input ((RepeatedMeetings.script alt).take 10)).getD default).ref

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem original_hits (alt : Bool) :
    matchesAt (afterTen alt) 41 36 true = true ∧ matchesAt (afterTen alt) 40 37 false = true := by
  cases alt <;> decide +kernel

end S8S10.PortOrigin.RepeatedGridPorts
