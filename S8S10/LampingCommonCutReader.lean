import S8S10.LampingSourceTableReader
import S8S10.LampingCommonCut

namespace S8S10.PortOrigin.LampingCommonCut

open Lamping
open FiniteSourceHistory (initial step)
open LampingProjection (encode)
open ProducerBindingTransport (key)
open LampingSourceTableReader (markings)

/-- All four native auxiliaries identify the same source beta. On its
    exposed Lamping graph the lexical edges distinguish the two patches. -/
def Choice (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  ∃ cut u, step (initial t) cut = some u ∧
    ∃ g : AG.ActualNet (AG.Boundary (encode t)), ∃ schemas,
      AG.GraphTrace (AG.ActualNet.initial (encode t)) g schemas ∧
      LampingProjection.FirstExposure (encode t) (cut.map LampingProjection.direction) g schemas ∧
      (∀ i, LampingSocketAccess.cutAt r p .dupPos i = some cut ∧
        LampingSocketAccess.cutAt r n .dupNeg i = some cut) ∧
      ∀ e, PreservesBinding (fun i j => ∃ v b,
        LampingSocketAccess.Cell g.net (.inl ()) r p n (initial t) u i j v b) e ↔ e = d

theorem choice_of_query (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (named : key r p n = some pair) (selected : query t r.initialNet pair = some d) :
    Choice t r p n d := by
  obtain ⟨pins,atPins,rest⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨cut,same,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨u,fire,_⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨g,fs,path,exposure,aux,law⟩ := graph_choices ct pre named atPins same fire
  exact ⟨cut,u,fire,g,fs,path,exposure,aux,(law d).mp selected⟩

/-- A single source contraction supplies the marked variable and binder
    in each occupied cell. The step and its four sockets precede selection. -/
def reader : SourceTableSemantics.Reader := fun t r p n ps rows =>
  ∃ pair pins cut u, key r p n = some pair ∧ ports r.initialNet pair = some pins ∧
    pins.commonCut t = some cut ∧ step (initial t) cut = some u ∧
    ps = [cut] ∧ rows = markings u (pins.rows t u)

private theorem select_rows (pins : Ports) (t : Term) (u : Development.Marked) :
    BindingChoice.select (markings u (pins.rows t u)) = BindingChoice.select (pins.rows t u) := by
  apply LampingSourceTableReader.select_bound_rows
  intro i j ws hit w mem
  cases hit
  exact (PropagatedSocket.mem_wires.mp (List.mem_filter.mp mem).1).1

theorem justifies_iff (named : key r p n = some pair) :
    SourceTableSemantics.Justifies reader t r p n d ↔ query t r.initialNet pair = some d := by
  constructor
  · rintro ⟨_,_,⟨other,pins,cut,u,id_,atPins,same,fire,rfl,rfl⟩,sel⟩
    cases Option.some.inj (id_.symm.trans named)
    simpa [query,atPins,same,fire] using (select_rows pins t u).symm.trans sel
  · intro selected
    obtain ⟨pins,atPins,rest⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨cut,same,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨u,fire,sel⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨_,_,⟨pair,pins,cut,u,named,atPins,same,fire,rfl,rfl⟩,(select_rows pins t u).trans sel⟩

end S8S10.PortOrigin.LampingCommonCut

namespace S8S10.PortOrigin.LampingSourceTableReader

abbrev withCommonCut := SourceTableSemantics.union reader LampingCommonCut.reader

/-- The identity of a residual is recovered from the producers and their
    output ports. Every marked table, with its exact source script, then
    transfers across the two native prefixes, even under different oracles. -/
theorem same_tables (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep q) h (refInit A t) s) (same : ProducerBindingTransport.Same r p n s a b) :
    withCommonCut t r p n = withCommonCut t s a b := by
  obtain ⟨pair,named,other⟩ := same
  funext ps rows
  simp only [withCommonCut,SourceTableSemantics.union,reader,LampingCommonCut.reader,named,other,
    RefState.initialNet_of_steps left,RefState.initialNet_of_steps right]

theorem same_answer {t : Term} (ct : t.Closed) (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep q) h (refInit A t) s) (same : ProducerBindingTransport.Same r p n s a b) :
    SourceTableReference.answer withCommonCut r p n = SourceTableReference.answer withCommonCut s a b := by
  apply Option.ext
  intro d
  rw [SourceTableReference.answer_iff (RefState.source_of_steps ct left),
    SourceTableReference.answer_iff (RefState.source_of_steps ct right)]
  unfold SourceTableSemantics.Justifies
  rw [same_tables left right same]

theorem withCommonCut_iff {t : Term} (ct : t.Closed) (named : ProducerBindingTransport.key r p n = some pair) :
    SourceTableSemantics.Justifies withCommonCut t r p n d ↔
      GraphChoice t r p n d ∨ LampingCommonCut.query t r.initialNet pair = some d := by
  rw [graphChoice_iff ct,← LampingCommonCut.justifies_iff named]
  constructor
  · rintro ⟨ps,rows,(window | cut),sel⟩
    · exact .inl ⟨ps,rows,window,sel⟩
    · exact .inr ⟨ps,rows,cut,sel⟩
  · rintro (⟨ps,rows,window,sel⟩ | ⟨ps,rows,cut,sel⟩)
    · exact ⟨ps,rows,.inl window,sel⟩
    · exact ⟨ps,rows,.inr cut,sel⟩

/-- Where no two-event window can exist, the public answer is precisely
    the single-cut source query, including its unresolved case. -/
theorem answer_missing {t : Term} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (named : ProducerBindingTransport.key r p n = some pair) (missing : LampingPrefixSearch.requests r.initialNet pair = none) :
    SourceTableReference.answer withCommonCut r p n = LampingCommonCut.query t r.initialNet pair := by
  have only (d : Bool) : SourceTableSemantics.Justifies withCommonCut t r p n d ↔
      LampingCommonCut.query t r.initialNet pair = some d := by
    rw [withCommonCut_iff ct named]
    apply or_iff_right
    rintro ⟨_,_,view,_⟩
    have need := requests_needed named view
    simp [missing] at need
  have selected (d : Bool) : SourceTableReference.answer withCommonCut r p n = some d ↔
      LampingCommonCut.query t r.initialNet pair = some d := by
    rw [SourceTableReference.answer_iff (RefState.source_of_steps ct pre),only,only]
    exact ⟨And.left,fun yes => ⟨yes,by cases d <;> simp [yes]⟩⟩
  cases q : LampingCommonCut.query t r.initialNet pair with
  | some d => exact (selected d).mpr q
  | none =>
    cases a : SourceTableReference.answer withCommonCut r p n with
    | none => rfl
    | some d => cases q.symm.trans ((selected d).mp a)

end S8S10.PortOrigin.LampingSourceTableReader
