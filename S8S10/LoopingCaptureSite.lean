import S8S10.AmbientCaptureReturn

namespace S8S10.PortOrigin.LoopingCaptureSite

open AmbientCaptureReturn (looping)
open FiniteSourceHistory (initial run Reach)
open CaptureBodyReturn (cut other cells domain)
open VariablePortReference (observe?)

def seed := refInit (fun _ => true) looping
def prefix_ := CopyScopeReplay.run (fun _ _ _ => none) 12 seed
def site := prefix_.2
def key := (ProducerBindingTransport.key site 38 34).get (by decide +kernel)

theorem exposed (R : SourceTableSemantics.Reader) :
    Schedule.Trace (SourceTableSemantics.Fires R looping) prefix_.1 seed site ∧
      HistoryOracle.LiveFan site 38 34 ∧ prefix_.1.length = 12 ∧ TraceSourceJoin.contacts [] prefix_.1 = [] :=
  ⟨CopyScopeReplay.trace (q := fun _ _ _ => none) (fun h => by contradiction) 12 _,by decide +kernel,rfl,rfl⟩

theorem named : ProducerBindingTransport.key site 38 34 = some key := (Option.some_get _).symm

private def rq (r : SourceSocketPins.Request) := (r.caller,r.uses)
private def data_ (f : BodyReturnDomain.Focus) := (rq f.row,rq f.col,f.owner,f.body)
private theorem data_inj {f g : BodyReturnDomain.Focus} (h : data_ f = data_ g) : f = g := by
  obtain ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩ := f
  obtain ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩ := g
  simp only [data_,rq,Prod.mk.injEq] at h
  grind

theorem found : MultiOwnerBodyReturn.fromKey looping site.initialNet key = some CaptureBodyReturn.focus := by
  have encoded : (MultiOwnerBodyReturn.fromKey looping site.initialNet key).map data_ =
      some (data_ CaptureBodyReturn.focus) := by decide +kernel
  obtain ⟨f,hit,eq⟩ := Option.map_eq_some_iff.mp encoded
  exact hit.trans (congrArg some (data_inj eq))

private theorem window : MultiOwnerBodyReturn.HasWindow looping CaptureBodyReturn.focus := by
  let r := CompiledForkBeta.stamp other ReferenceExamples.omega
  have start := AmbientCaptureReturn.seeded ReferenceExamples.omega
  exact ⟨[],_,_,congrArg some start,⟨AmbientCaptureReturn.window r⟩⟩

/-- A genuine waiting pair, complete bindings on every reporting history, and
    first reports after arbitrarily many distinct source steps, on a non-WN term. -/
theorem report (n : Nat) : CaptureBodyReturn.reader looping site 38 34
    (List.replicate n other ++ [cut]) cells := by
  obtain ⟨u,first,seen⟩ := AmbientCaptureReturn.arbitrarily_late n
  exact ⟨key,named,⟨_,found,window⟩,domain,u,by simp [MultiOwnerBodyReturn.decode,found,domain],first.runs,seen⟩

theorem exact_rows (read : CaptureBodyReturn.reader looping site 38 34 xs rows) : rows = cells := by
  obtain ⟨k,hk,_,p,u,pins,ran,seen⟩ := read
  rw [named] at hk; cases hk
  simp only [MultiOwnerBodyReturn.decode,found,Option.map_some,Option.some.injEq] at pins
  subst p
  exact AmbientCaptureReturn.all_histories _ ran seen

theorem only_ann : SourceTableSemantics.Justifies CaptureBodyReturn.reader looping site 38 34 d ↔ d = true := by
  constructor
  · rintro ⟨xs,rows,read,choose⟩
    rw [exact_rows read,CaptureBodyReturn.picks] at choose
    exact (Option.some.inj choose).symm
  · rintro rfl; exact ⟨_,_,report 0,CaptureBodyReturn.picks⟩

/-- Replay just the left beta as a complete family. One graph at that
    checkpoint represents the wires of all successful finite continuations. -/
theorem graph :
    ∃ s, run (initial looping) [cut] = some s ∧
    ∃ g : Lamping.AG.ActualNet (Lamping.AG.Boundary (LampingProjection.encode looping)),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (LampingProjection.encode looping)) g ∧
      ∀ {u rows}, Reach s u → observe? domain u = some rows →
        ∀ i j x b, (∃ es, rows i j = some es ∧ (x,b) ∈ es) ↔ domain.contains i j x ∧
          ∃ v a, RepeatedSource.markAt s v = some x ∧ RepeatedSource.markAt s a = some b ∧
            LampingProjection.AccessBinds g.net (.inl ()) v a := by
  obtain ⟨s,first,seen⟩ := AmbientCaptureReturn.arbitrarily_late 0
  have ran : run (initial looping) [cut] = some s := first.runs
  have closed : looping.Closed := by simp [looping,AmbientCaptureReturn.input,CaptureBodyReturn.payload,
    CaptureBodyReturn.obj,ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  have family : RepresentativePortReplay.FamilyScript looping [cut] :=
    CompleteFamilyScript.sound (rounds := [[cut]]) (by decide +kernel)
  exact ⟨s,ran,SurvivingMarkedWires.graph_for_continuations closed family ran
    (SurvivingMarkedWires.protected_of_report ran seen)⟩

/-- Histories with an arbitrary delay before the copy need not go through
    the marked checkpoint. Their reports can still use that same graph. -/
theorem one_graph_for_site :
    ∃ s, run (initial looping) [cut] = some s ∧
    ∃ g : Lamping.AG.ActualNet (Lamping.AG.Boundary (LampingProjection.encode looping)),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (LampingProjection.encode looping)) g ∧
      ∀ xs rows, CaptureBodyReturn.reader looping site 38 34 xs rows →
        ∀ i j x b, (∃ es, rows i j = some es ∧ (x,b) ∈ es) ↔ domain.contains i j x ∧
          ∃ v a, RepeatedSource.markAt s v = some x ∧ RepeatedSource.markAt s a = some b ∧
            LampingProjection.AccessBinds g.net (.inl ()) v a := by
  obtain ⟨s,ran,g,reachable,match_⟩ := graph
  obtain ⟨u,first,seen⟩ := AmbientCaptureReturn.arbitrarily_late 0
  have same : run (initial looping) [cut] = some u := first.runs
  cases Option.some.inj (ran.symm.trans same)
  refine ⟨s,ran,g,reachable,?_⟩
  intro xs rows h
  rw [exact_rows h]
  exact match_ (.refl s) seen

end S8S10.PortOrigin.LoopingCaptureSite
