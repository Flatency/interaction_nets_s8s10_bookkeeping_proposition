import S8S10.LineageSourceHistory

namespace S8S10.PortOrigin.RepeatedBinderPorts

open Development (Mark)
open Lineage (Label Request)
open RepeatedEveryPrefix (sourceInput)
open RepeatedSource (siteF siteX sharedInnerCut)

def fBinder : Mark := ⟨[.fn], []⟩
def xBinder : Mark := ⟨sharedInnerCut ++ [.fn], []⟩

private def frontRequest : Label → Option Request
  | .front q (some (anchor, .binder)) =>
    if q.binder = fBinder ∧ anchor = xBinder then some q else none
  | _ => none

private def forkRequest : Label → Option Request
  | .fork q => if q.binder = xBinder then some q else none
  | _ => none

private def requestAt (select : Label → Option Request) (r : RefState) (k : Nat) :=
  ((Lineage.history sourceInput r.past).lookup k).bind select

private instance (r : RefState) (p n : Nat) :
    Decidable (ActiveAt nativeSignature r.net p n .dupPos .dupNeg) := by
  unfold ActiveAt Net.HasWire
  infer_instance

/-- Recognize the live binder front meeting the original input fork. Only
    the label kind, anchor, side and request binder enter the history test. -/
def «matches» (r : RefState) (p n : Nat) : Bool :=
  decide (ActiveAt nativeSignature r.net p n .dupPos .dupNeg) &&
    (requestAt frontRequest r p).isSome && (requestAt forkRequest r n).isSome

def positive (r : RefState) (p : Nat) (b : Bool) : Option Mark :=
  (requestAt frontRequest r p).map (·.branch b)

def negative (r : RefState) (n : Nat) (b : Bool) : Option Mark :=
  (requestAt forkRequest r n).map (·.branch b)

private theorem front_spec {l : Label} (h : frontRequest l = some q) :
    l = .front q (some (xBinder, .binder)) ∧ q.binder = fBinder := by
  cases l with
  | «syntax» | fork => contradiction
  | front t a =>
    cases a with
    | none => contradiction
    | some a =>
      obtain ⟨m,s⟩ := a
      cases s with
      | body => contradiction
      | binder =>
        simp only [frontRequest] at h
        split at h
        · obtain ⟨hb, rfl⟩ := ‹_ ∧ _›
          cases h
          exact ⟨rfl,hb⟩
        · contradiction

private theorem fork_spec {l : Label} (h : forkRequest l = some q) :
    l = .fork q ∧ q.binder = xBinder := by
  cases l with
  | «syntax» | front => contradiction
  | fork t =>
    simp only [forkRequest] at h
    split at h
    · cases h
      exact ⟨rfl, by assumption⟩
    · contradiction

private theorem observed (hm : «matches» r p n = true) :
    ∃ pos neg,
      (Lineage.history sourceInput r.past).lookup p = some (.front pos (some (xBinder,.binder))) ∧
      (Lineage.history sourceInput r.past).lookup n = some (.fork neg) ∧
      pos.binder = fBinder ∧ neg.binder = xBinder := by
  simp only [«matches», Bool.and_eq_true, Option.isSome_iff_exists] at hm
  obtain ⟨⟨_,pos,hp⟩,neg,hn⟩ := hm
  obtain ⟨lp,hp,fp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨ln,hn,fn'⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨rfl,bp⟩ := front_spec fp
  obtain ⟨rfl,bn⟩ := fork_spec fn'
  exact ⟨pos,neg,hp,hn,bp,bn⟩

private def Ordered (o : Source.Addr) (u : Branches Source.Addr) : Prop :=
  (o = fBinder.origin → u = ⟨siteF false, siteF true⟩) ∧
  (o = xBinder.origin → u = ⟨siteX false, siteX true⟩)

private instance (o u) : Decidable (Ordered o u) := by unfold Ordered; infer_instance

private theorem input_order : Lineage.BookProperty Ordered (Lineage.inputLabels sourceInput) := by
  unfold Lineage.BookProperty
  decide +kernel

theorem f_uses (hit : (Lineage.history sourceInput past).lookup k = some l)
    (req : l.request = some q) (eq : q.binder = fBinder) :
    q.uses = ⟨siteF false, siteF true⟩ :=
  (Lineage.history_request_property sourceInput Ordered input_order past hit req).1
    (congrArg Mark.origin eq)

theorem requests (hm : «matches» r p n = true) :
    ∃ pos neg,
      (Lineage.history sourceInput r.past).lookup p = some (.front pos (some (xBinder,.binder))) ∧
      (Lineage.history sourceInput r.past).lookup n = some (.fork neg) ∧
      pos = ⟨fBinder, ⟨siteF false, siteF true⟩⟩ ∧
      neg = ⟨xBinder, ⟨siteX false, siteX true⟩⟩ := by
  obtain ⟨pos,neg,hp,hn,bp,bn⟩ := observed hm
  have pf := Lineage.history_request_property sourceInput Ordered input_order r.past hp
    (show (Label.front pos (some (xBinder,.binder))).request = some pos from rfl)
  have nf := Lineage.history_request_property sourceInput Ordered input_order r.past hn
    (show (Label.fork neg).request = some neg from rfl)
  have up := pf.1 (congrArg Mark.origin bp)
  have un := nf.2 (congrArg Mark.origin bn)
  exact ⟨pos,neg,hp,hn, by cases pos; simp_all, by cases neg; simp_all⟩

/-- Decode both ordered native slots from the zero-row input history. -/
theorem marks (hm : «matches» r p n = true) (b : Bool) :
    positive r p b = some ⟨siteF b, []⟩ ∧ negative r n b = some ⟨siteX b, []⟩ := by
  obtain ⟨_,_,hp,hn,rfl,rfl⟩ := requests hm
  cases b <;> simp [positive, negative, requestAt, hp, hn, frontRequest, forkRequest,
    Request.branch, Branches.get, fBinder, xBinder]

theorem negative_not_front (hm : «matches» r p n = true) (b : Bool) :
    Lineage.atPort sourceInput ⟨r⟩ n b = none := by
  obtain ⟨_,_,_,hn,_⟩ := observed hm
  simp [Lineage.atPort, hn]

private theorem old_comparison :
    Lineage.uniqueChoice RepeatedMeetings.input.rows
      ⟨fBinder, ⟨siteF false, siteF true⟩⟩ ⟨xBinder, ⟨siteX false, siteX true⟩⟩ =
      some false := by decide +kernel

theorem old_answer (hm : «matches» r p n = true) :
    Lineage.answer RepeatedMeetings.input r p n = some false := by
  obtain ⟨_,_,hp,hn,rfl,rfl⟩ := requests hm
  have same : Lineage.history sourceInput r.past = Lineage.history RepeatedMeetings.input r.past :=
    Lineage.history_change_rows RepeatedMeetings.input [] r.past
  rw [same] at hp hn
  simpa only [Lineage.answer, Lineage.requestsAt, hp, hn, Option.bind_some, Label.request]
    using old_comparison

theorem original_hits :
    «matches» RepeatedTrace.canonical 28 15 = true ∧
    «matches» RepeatedTrace.alternate 32 15 = true := by decide +kernel

end S8S10.PortOrigin.RepeatedBinderPorts
