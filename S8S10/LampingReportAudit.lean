import S8S10.LampingResidualCutReader
import S8S10.LampingRepeatedWindowAudit

namespace S8S10.PortOrigin.LampingReportAudit

open Lamping
open Source (Addr)
open LampingPrefixObservation (Stage)
open LampingContactReadings (Table)
open LampingProjection (address)
open ProducerBindingTransport (Key key)
open LampingSourceTableReader (Window markings)
open FiniteSourceHistory (run initial)

/-- Compare both source routes and every address in each cell, including the
    distinction between an unresolved cell and an empty one. No bit is tested. -/
def routes (prior : List Lambda.Path) (st : Stage) (a b : Addr) (xs : Table)
    (ps : List Addr) (expected : Table) : Bool :=
  decide (∀ side : Bool, prior.map address ++
    (if side then b :: st.rightTail else a :: st.leftTail) = ps) &&
    decide (∀ i j, xs i j = expected i j)

def check (t : Term) (g : Net Tag) (pair : Key) (ps : List Addr) (expected : Table)
    (prior : List Lambda.Path) (old : Stage) : Bool :=
  (LampingJoinedPorts.events g old.before pair).all (fun ev =>
    routes prior old ev.1.1 ev.2.1 (old.cells g pair) ps expected) &&
  ((do
    let st ← LampingForkSourceSquare.forkStage t prior g old.before pair
    let left ← LampingProducerPorts.event g st.before pair.1
    let .fork f ← DynamicBinderPorts.decode g pair.2 | none
    let right ← LampingProducerPorts.binderEvent st.before f.owner
    return routes prior st left.1 right.1 (LampingForkSourceSquare.forkCells g pair st) ps expected) : Option Bool).all id

private theorem at_window (ok : LampingRebasedHistory.auditHistory t g pair fuel (check t g pair ps expected) = true)
    (w : Window t g pair pre post st a b xs) :
    (∀ side, LampingSourceTableReader.script pre post st a b side = ps) ∧ xs = expected := by
  have resolve {st : Stage} {a b xs} (hit : routes (pre ++ post) st a b xs ps expected = true) :
      (∀ side, LampingSourceTableReader.script pre post st a b side = ps) ∧ xs = expected := by
    obtain ⟨script,entries⟩ := Bool.and_eq_true_iff.mp hit
    exact ⟨of_decide_eq_true script,funext fun i => funext fun j => of_decide_eq_true entries i j⟩
  cases w with
  | producers ran found =>
    apply resolve
    have test := (Bool.and_eq_true_iff.mp (LampingRebasedHistory.all_histories ok ran)).1
    simpa only [found,Option.all_some] using test
  | fork built left decoded right =>
    apply resolve
    obtain ⟨old,resume,found⟩ := LampingForkEndpoint.audited_prefix built
    have test := (Bool.and_eq_true_iff.mp (LampingRebasedHistory.all_histories ok resume)).2
    simpa only [found,left,decoded,right,Option.bind_some,Option.bind_eq_bind,Option.all_some,id_eq] using test

/-- A successful audit constrains *all* source scripts, without a bound on
    their length. Where the physical producers have no common-cut sockets,
    it covers the complete three-reader relation, before ANN/COMM selection. -/
theorem exact_at (named : key r p n = some pair) (absent : LampingCommonCut.ports r.initialNet pair = none)
    (ok : LampingRebasedHistory.auditHistory t r.initialNet pair fuel (check t r.initialNet pair ps xs) = true)
    (image : run (initial t) ps = some z) (read : LampingResidualCutReader.combined t r p n ls rows) :
    ls = ps ∧ rows = markings z xs := by
  rcases read with (view | cut) | later
  · obtain ⟨k,pre,post,st,a,b,ys,_,side,u,id_,_,w,_,eq,replay,_,rfl⟩ := view
    cases Option.some.inj (id_.symm.trans named)
    obtain ⟨routes,rfl⟩ := at_window ok w
    obtain rfl : ls = ps := eq.symm.trans (routes side)
    cases Option.some.inj (replay.symm.trans image)
    exact ⟨rfl,rfl⟩
  · obtain ⟨k,_,_,_,id_,pins,_⟩ := cut
    cases Option.some.inj (id_.symm.trans named)
    simp [absent] at pins
  · obtain ⟨k,_,_,_,_,_,id_,pins,_⟩ := later
    cases Option.some.inj (id_.symm.trans named)
    simp [absent] at pins

private def decision (t : Term) (g : Net Tag) (pair : Key) (prior : List Lambda.Path) := do
  let st ← LampingRebasedHistory.resume t [] prior g pair
  BindingChoice.select (st.cells g pair)

/-- A positive witness for each recorded decision. The list of source
    prefixes is supplied by the prover and is only used to find witnesses. -/
def supports (t : Term) (scripts : List (List Lambda.Path)) (c : SourceHistoryJoin.Contact) : Bool :=
  (key c.state c.positive c.negative).any fun pair =>
    LampingCommonCut.query t c.state.initialNet pair == some c.answer ||
      scripts.any fun ps => decision t c.state.initialNet pair ps == some c.answer

theorem supports_sound {t : Term} (ct : t.Closed) (legal : ∀ ps ∈ scripts, LampingContactAudit.Legal t ps)
    (ok : supports t scripts c = true) :
    SourceTableSemantics.Justifies LampingResidualCutReader.combined t c.state c.positive c.negative c.answer := by
  cases name : key c.state c.positive c.negative with
  | none => simp [supports,name] at ok
  | some pair =>
    simp only [supports,name,Option.any_some,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at ok
    rcases ok with cut | ⟨ps,mem,found⟩
    · obtain ⟨moves,rows,read,pick⟩ := (LampingCommonCut.justifies_iff name).mpr cut
      exact ⟨moves,rows,.inl (.inr read),pick⟩
    · obtain ⟨st,built,choice⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨u,view⟩ := (LampingContactAgreement.endpoint_exists ct).mp
        (show LampingRebasedHistory.AtContact t c.state c.positive c.negative _ from
          ⟨pair,[],ps,st,name,legal ps mem,built,rfl⟩)
      obtain ⟨moves,rows,read,pick⟩ := (LampingSourceTableReader.justifies_iff ct).mpr
        ⟨_,u,.inl view,choice⟩
      exact ⟨moves,rows,.inl (.inl read),pick⟩

theorem accepts_trace {t : Term} (ct : t.Closed) (legal : ∀ ps ∈ scripts, LampingContactAudit.Legal t ps)
    (pre : Schedule.Trace (RefFire o) fs r s)
    (ok : (TraceSourceJoin.contacts r.past fs).all (supports t scripts) = true) :
    Schedule.Trace (SourceTableSemantics.Fires LampingResidualCutReader.combined t) fs r s :=
  SourceTableSemantics.realize pre fun c mem => supports_sound ct legal (List.all_eq_true.mp ok c mem)

end S8S10.PortOrigin.LampingReportAudit
