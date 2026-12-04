import S8S10.SourceReportSchedules
import S8S10.ThreeCallsSubdivided

namespace S8S10.PortOrigin.LampingReportResidual

open Lamping.AG (ActualNet Boundary)
open SourceReportSchedules (Reports reader Consistent)
open ThreeCallsIncidence (term seed closed)
open ThreeCallsSecondContact (endpoint positive negative)
open ThreeCallsSubdivided (expected ownerAt variableAt)
open SourceTableSemantics (Fires)
open ProducerScheduleCoverage (events)
open Schedule (Trace)
open LampingProjection (encode)
open LampingBindingLoss (checkpoint Legal Recorded Aligned)

/-- This concrete partial reader computes the source development and all
    four cells before testing the wiring of a patch. -/
def reports : Reports := fun t g k ps rows => SubdividedSourcePorts.report t g k = some (ps,rows)

theorem consistent : Consistent reports := by
  intro t g k d b da db
  obtain ⟨_,_,r,sel⟩ := da
  obtain ⟨_,_,s,pick⟩ := db
  have eq := Option.some.inj (r.symm.trans s)
  cases eq
  exact Option.some.inj (sel.symm.trans pick)

theorem finite : SourceFiniteAgreement.Law SubdividedSourcePorts.reader :=
  SourceReportSchedules.law consistent

/-- A genuine gap on the same program. The partial reader above handles the
    second site but cannot by itself represent an oracle at the earlier site. -/
theorem first_uncovered (e : Bool) :
    ¬ SourceTableSemantics.Justifies SubdividedSourcePorts.reader term
        (ThreeCallsIncidence.site e) (ThreeCallsIncidence.pos e) 11 b := by
  rintro ⟨ps,rows,⟨k,named,found⟩,_⟩
  have gap : ((ProducerBindingTransport.key (ThreeCallsIncidence.site e) (ThreeCallsIncidence.pos e) 11).bind
    (SubdividedSourcePorts.report term (ThreeCallsIncidence.site e).initialNet)).isNone = true := by
    cases e <;> decide +kernel
  simp [named,found] at gap

theorem no_reference (o : Oracle) :
    ¬ ReachableSourceReference.Represents SubdividedSourcePorts.reader ReachableSourceReference.closedInputs o := by
  intro rep
  let s : SourceDecisionView.Site SubdividedSourcePorts.reader ReachableSourceReference.closedInputs :=
    ⟨ThreeCallsIncidence.place false,term,closed,_,_,_,_,ThreeCallsIncidence.strict false _,ThreeCallsIncidence.waiting false⟩
  exact first_uncovered false ((ReachableSourceReference.represents_iff.mp rep s _).mpr rfl)

private def frame (e : Bool) :=
  frameOf (fun _ _ _ => false) (endpoint e) (positive e) (negative e) .dupPos .dupNeg

/-- The ordered principals and charge of the exhibited second event. -/
def token (e : Bool) := ((events (endpoint e).past [frame e]).head (by simp [events]))

/-- Residual recognition precedes the report lookup. From the second
    three-call contact any accepted finite competing prefix has either
    consumed this event or can perform it in one more accepted step. -/
theorem second (e : Bool)
    (other : Trace (Fires SubdividedSourcePorts.reader term) ys (endpoint e) u) :
    ∃ gs w, Trace (Fires SubdividedSourcePorts.reader term) gs u w ∧ gs.length ≤ 1 ∧
      (token e ∈ events (endpoint e).past ys ∨ token e ∈ events u.past gs) ∧
      SourceReportSchedules.queries reports term (endpoint e).initialNet (token e) =
        some (fun ps out => ps = [[]] ∧ out = expected) ∧ BindingChoice.select expected = some false := by
  let m : PortOrigin.Trace.Move := ⟨positive e,negative e,.dupPos,.dupNeg⟩
  have step := NativeCoverageTree.next_fire (o := fun _ _ _ => false) (m := m)
    ((First.mem_moves ..).mpr (ThreeCallsSecondContact.waiting e))
  have fire : Fires (reader reports) term (endpoint e) (frame e) _ :=
    SourceTableSemantics.of_justified step (fun b hit =>
      ⟨[[]],expected,(ThreeCallsSubdivided.exact_at e).mpr ⟨rfl,rfl⟩,ThreeCallsSubdivided.comm.trans hit⟩)
  have wf := reference_compiled_wellFormed closed (ThreeCallsSecondContact.native e).steps
  obtain ⟨gs,w,tail,len,mem⟩ := SourceReportSchedules.carry consistent wf fire other
  refine ⟨gs,w,tail,len,mem _ (.head _),?_,ThreeCallsSubdivided.comm⟩
  obtain ⟨k,named,_⟩ := (ThreeCallsSubdivided.exact_at e).mpr ⟨rfl,rfl⟩
  change (ProducerBindingTransport.key (endpoint e) (positive e) (negative e)).map
    (reports term (endpoint e).initialNet) = _
  rw [named,Option.map_some]
  apply congrArg some
  funext ps out
  apply propext
  have eq := ThreeCallsSubdivided.exact_at (ps := ps) (tbl := out) e
  simpa only [SubdividedSourcePorts.reader,named,Option.some.injEq,exists_eq_left',reports] using eq

/-- One reachable Lamping graph witnesses the distinction. Any legal
    continuation is annotated once for all four cells and both candidate
    owners, including an owner from the wrong dynamic call. -/
theorem graph_observation :
    ∃ (u : Development.Marked) (g : ActualNet (Boundary (encode term))),
      FiniteSourceHistory.step (FiniteSourceHistory.initial term) [] = some u ∧
      Lamping.AG.GraphReachable (ActualNet.initial (encode term)) g ∧
      Lamping.Lambda.Betas (encode term) (encode u.erase) ∧
      ∀ path, Legal g path → ∃ fs, LampingBindingLoss.moves fs = path ∧
        Aligned g (.inl ()) (checkpoint u.erase) fs ∧
        ∀ i j k, Recorded (.inl ()) [(variableAt i j,ownerAt k)] g (checkpoint u.erase) fs ↔ i = k := by
  obtain ⟨u,cut,⟨g,reach,matched⟩,ports⟩ := ThreeCallsSubdivided.graph_binding
  obtain ⟨schemas,tr⟩ := reach
  have ct := (LampingProjection.index_scoped term 0).mpr closed
  obtain ⟨v,beta,_,matchV⟩ := Lamping.AG.initial_trace_soundness _ ct _ schemas tr
  refine ⟨u,g,cut,⟨schemas,tr⟩,matchV.unique matched ▸ beta,?_⟩
  intro path legal
  obtain ⟨fs,moves,align,all⟩ := LampingBindingProbe.continuation closed ⟨schemas,tr⟩ matched legal
  exact ⟨fs,moves,align,fun i j k => (all _ _).trans
    ((LampingProjection.accessBinds_iff _ _ matched).symm.trans (ports g matched i j k).2)⟩

/-- A single upstream binding observation serves every competing native
    prefix from this contact, for the two compiler placements tested. -/
theorem second_correspondence :
    ∃ (m : Development.Marked) (g : ActualNet (Boundary (encode term))),
      FiniteSourceHistory.step (FiniteSourceHistory.initial term) [] = some m ∧
      Lamping.AG.GraphReachable (ActualNet.initial (encode term)) g ∧
      ∀ (e : Bool) {ys u}, Trace (Fires SubdividedSourcePorts.reader term) ys (endpoint e) u →
        ∃ gs w, Trace (Fires SubdividedSourcePorts.reader term) gs u w ∧ gs.length ≤ 1 ∧
          ∃ c ∈ TraceSourceJoin.contacts (endpoint e).past (ys ++ gs),
            HistoryOracle.LiveFan c.state c.positive c.negative ∧
            ProducerBindingTransport.Same (endpoint e) (positive e) (negative e) c.state c.positive c.negative ∧
            c.answer = false ∧
            (∀ ps rows, SubdividedSourcePorts.reader term c.state c.positive c.negative ps rows ↔
              ps = [[]] ∧ rows = expected) ∧
            ∀ path, Legal g path → ∃ fs, LampingBindingLoss.moves fs = path ∧
              Aligned g (.inl ()) (checkpoint m.erase) fs ∧
              ∀ ps rows, SubdividedSourcePorts.reader term c.state c.positive c.negative ps rows →
                ∀ i j k, LampingMarkedWireCheck.Entry rows i j (ThreeCallsSubdivided.use i j,ThreeCallsSubdivided.owner k) ↔
                  Recorded (.inl ()) [(variableAt i j,ownerAt k)] g (checkpoint m.erase) fs := by
  obtain ⟨m,g,cut,reach,_,observe⟩ := graph_observation
  refine ⟨m,g,cut,reach,?_⟩
  intro e ys u other
  obtain ⟨gs,w,tail,len,mem,query,sel⟩ := second e other
  have occurrence : token e ∈ events (endpoint e).past (ys ++ gs) := by
    rw [SourceReportSchedules.events_append consistent other]
    exact List.mem_append.mpr mem
  obtain ⟨c,atC,live,names,read,chosen⟩ := SourceReportSchedules.lookup_contact consistent (other.append tail) occurrence query
  obtain ⟨k,named,_⟩ := (ThreeCallsSubdivided.exact_at e).mpr ⟨rfl,rfl⟩
  have same : ProducerBindingTransport.Same (endpoint e) (positive e) (negative e) c.state c.positive c.negative :=
    ⟨k,named,(Option.some.inj names).symm.trans named⟩
  have tables (ps rows) : SubdividedSourcePorts.reader term c.state c.positive c.negative ps rows ↔
      ps = [[]] ∧ rows = expected := Iff.of_eq (congrFun (congrFun read ps) rows)
  refine ⟨gs,w,tail,len,c,atC,live,same,chosen _ _ _ ⟨rfl,rfl⟩ sel,tables,?_⟩
  intro path legal
  obtain ⟨fs,moves,align,bind⟩ := observe path legal
  refine ⟨fs,moves,align,?_⟩
  intro ps rows atPorts i j k
  obtain ⟨_,rfl⟩ := (tables ps rows).mp atPorts
  exact (ThreeCallsSubdivided.binding i j k).trans (bind i j k).symm

end S8S10.PortOrigin.LampingReportResidual
