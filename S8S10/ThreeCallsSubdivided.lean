import S8S10.SubdividedReportExtension
import S8S10.ThreeCallsSecondContact

namespace S8S10.PortOrigin.ThreeCallsSubdivided

open Source (Addr)
open SubdividedSourcePorts (inserted reader report)
open SubdividedReportExtension (supplemented Gap at_gap at_old)
open ThreeCallsIncidence (term site pos seed frames restored)
open ThreeCallsSecondContact (endpoint positive negative)
open Schedule (Steps Trace)
open ProducerBindingTransport (key Same)
open SourceTableSemantics (Justifies Fires)
open FrontCopyFanHistory (compareRequests)

/-- The middle and innermost f in f (f (f I)). The outermost f is not
    in the branch inherited by these residuals. -/
def callUse (i : Bool) : Addr :=
  if i then [.fn,.body,.arg,.arg,.fn] else [.fn,.body,.arg,.fn]
def leaf (j : Bool) : Addr := [.arg,.body,if j then .arg else .fn]
def owner (i : Bool) := inserted (callUse i) [.arg]
def use (i j : Bool) := inserted (callUse i) (leaf j)
def expected : FanJointWitness.Cells := fun i j => some [(use i j,owner i)]

private def observed (e : Bool) := do
  let r := endpoint e
  let k ← key r (positive e) (negative e)
  report term r.initialNet k

set_option maxRecDepth 100000 in
private theorem cell (e i j : Bool) : (observed e).map (fun (ps,tbl) => (ps,tbl i j)) =
    some ([[]],expected i j) := by cases e <;> cases i <;> cases j <;> decide +kernel

theorem exact_at (e : Bool) : reader term (endpoint e) (positive e) (negative e) ps tbl ↔
    ps = [[]] ∧ tbl = expected := by
  have observed_eq : observed e = some ([[]],expected) := by
    cases hit : observed e with
    | none => have := cell e false false; simp [hit] at this
    | some q =>
      obtain ⟨qs,values⟩ := q
      have facts (i j : Bool) := Option.some.inj (by simpa only [hit,Option.map_some] using cell e i j)
      exact congrArg some (Prod.ext (Prod.mk.inj (facts false false)).1
        (funext fun i => funext fun j => (Prod.mk.inj (facts i j)).2))
  change (∃ k, key _ _ _ = some k ∧ report _ _ k = _) ↔ _
  change (key (endpoint e) (positive e) (negative e)).bind _ = _ at observed_eq
  rw [← Option.bind_eq_some_iff,observed_eq,Option.some.injEq,Prod.mk.injEq]
  exact and_congr eq_comm eq_comm

theorem exact_same (e : Bool) (pre : Steps (RefStep o) k (seed e) r)
    (same : Same (endpoint e) (positive e) (negative e) r p n) :
    reader term r p n ps out ↔ ps = [[]] ∧ out = expected := by
  rw [← SubdividedSourcePorts.same_tables (ThreeCallsSecondContact.native e).steps pre same]
  exact exact_at e

theorem binding (i j k : Bool) : LampingMarkedWireCheck.Entry expected i j (use i j,owner k) ↔ i = k := by
  cases i <;> cases j <;> cases k <;> simp [LampingMarkedWireCheck.Entry,expected,owner,inserted,callUse,Lineage.inserted]

theorem comm : BindingChoice.select expected = some false := rfl


theorem gap (e : Bool) : Gap (endpoint e) (positive e) (negative e) :=
  ⟨ThreeCallsSecondContact.missing e,by cases e <;> rfl,by cases e <;> rfl⟩

theorem second_exact (e : Bool) : supplemented term (endpoint e) (positive e) (negative e) ps out ↔
    ps = [[]] ∧ out = expected := (at_gap (gap e)).trans (exact_at e)

theorem chosen (e : Bool) : Justifies supplemented term (endpoint e) (positive e) (negative e) d ↔ d = false := by
  constructor
  · rintro ⟨_,out,yes,sel⟩
    obtain ⟨_,rfl⟩ := (second_exact e).mp yes
    exact Option.some.inj (sel.symm.trans comm)
  · rintro rfl; exact ⟨_,_,(second_exact e).mpr ⟨rfl,rfl⟩,comm⟩

theorem first_choice (e : Bool) : Justifies supplemented term (site e) (pos e) 11 d ↔ d = false := by
  obtain ⟨_,_,atSite,_⟩ := (restored e).2
  exact (show Justifies supplemented term (site e) (pos e) 11 d ↔ _ by simp only [Justifies,at_old atSite]).trans
    ((restored e).1 d)

private def after (e : Bool) := NativeCoverageTree.next (fun _ _ _ => false) (endpoint e)
  ⟨positive e,negative e,.dupPos,.dupNeg⟩

/-- The two COMM events and the intervening lambda copy make one actual
    accepted native prefix. Its end need not be a normal form. -/
theorem across (e : Bool) :
    Trace (Fires supplemented term) (ThreeCallsSecondContact.path e ++
      [frameOf (fun _ _ _ => false) (endpoint e) (positive e) (negative e) .dupPos .dupNeg])
      (seed e) (after e) := by
  have pre := SourceTableSemantics.mono_trace (Q := supplemented) (fun h => Or.inl h) (ThreeCallsSecondContact.strict e)
  let m : PortOrigin.Trace.Move := ⟨positive e,negative e,.dupPos,.dupNeg⟩
  have next := NativeCoverageTree.next_fire (o := fun _ _ _ => false) (m := m)
    ((First.mem_moves ..).mpr (ThreeCallsSecondContact.waiting e))
  exact pre.append (.cons (SourceTableSemantics.of_justified next (fun b bit =>
    (chosen e).mpr (by exact (Option.some.inj bit).symm))) .nil)

/-- Transport the entire supplemented report when a different native
    scheduler exposes the same producer pair. The patch is a conclusion. -/
theorem choice_same (e : Bool) (pre : Steps (RefStep o) k (seed e) r) (live : HistoryOracle.LiveFan r p n)
    (same : Same (endpoint e) (positive e) (negative e) r p n) :
    (∀ ps tbl, supplemented term r p n ps tbl ↔ ps = [[]] ∧ tbl = expected) ∧
      (∀ d, Justifies supplemented term r p n d ↔ d = false) := by
  have eq := SubdividedReportExtension.same_tables ThreeCallsIncidence.closed (ThreeCallsSecondContact.native e).steps pre
    (ThreeCallsSecondContact.waiting e) live same
  exact ⟨fun _ _ => eq ▸ second_exact e,fun _ => by unfold Justifies; rw [← eq]; exact chosen e⟩

def ownerAt (i : Bool) : Addr := if i then [.arg,.arg,.fn] else [.arg,.fn]
def variableAt (i j : Bool) : Addr := ownerAt i ++ [.body,if j then .arg else .fn]

/-- The negative answer for the rival binder is checked in the graph
    itself, independently of whether a port filter would already exclude it. -/
theorem graph_binding :
    ∃ u, FiniteSourceHistory.step (FiniteSourceHistory.initial term) [] = some u ∧
      (∃ g : Lamping.AG.ActualNet (Lamping.AG.Boundary (LampingProjection.encode term)),
        Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (LampingProjection.encode term)) g ∧
        Lamping.AG.Matches g.net (.inl ()) (LampingProjection.encode u.erase)) ∧
      ∀ g : Lamping.AG.ActualNet (Lamping.AG.Boundary (LampingProjection.encode term)),
        Lamping.AG.Matches g.net (.inl ()) (LampingProjection.encode u.erase) → ∀ i j k,
        LampingSourceTableReader.markedPair u (variableAt i j,ownerAt k) = some (use i j,owner k) ∧
        (LampingProjection.AccessBinds g.net (.inl ()) (variableAt i j) (ownerAt k) ↔ i = k) := by
  let after := FiniteSourceHistory.step (FiniteSourceHistory.initial term) []
  let u := after.get (by decide +kernel)
  have fire : FiniteSourceHistory.step (FiniteSourceHistory.initial term) [] = some u := (Option.some_get _).symm
  obtain ⟨g,fs,_,path,matching⟩ := LampingProjection.realize_first ThreeCallsIncidence.closed fire
  refine ⟨u,fire,⟨g,⟨fs,path⟩,matching⟩,?_⟩
  intro target matched i j k
  rw [LampingProjection.accessBinds_iff _ _ matched]
  dsimp only [u,after]
  cases i <;> cases j <;> cases k <;> decide +kernel

/-- Exactly what the two finite obligations now require. The second
    constraint is guarded by the actual earlier choice on its prefix. -/
theorem finite_pair (view : RefState → V) (mode : VisibleTerminalReference.Mode) (fuel : Term → Nat)
    (f : FiniteReferenceSites.Assignment) (e : Bool) :
    FiniteBooleanConstraints.Satisfies (FiniteVisibleReference.holds mode supplemented fuel)
      [VisibleReferenceExamples.firstThree view e,ThreeCallsSecondContact.second view e] f ↔
      f (site e,pos e,11) = false ∧ f (endpoint e,positive e,negative e) = false := by
  have only {s a b} (law : ∀ d, Justifies supplemented term s a b d ↔ d = false) (x : Bool) :
      mode.allows supplemented term s a b x ↔ x = false := by
    cases mode with
    | admitted => exact law x
    | exact =>
      constructor
      · exact fun all => (law _).mp ((all x).mpr rfl)
      · rintro rfl d; exact (law d).trans eq_comm
  have fst : FiniteVisibleReference.holds mode supplemented fuel (VisibleReferenceExamples.firstThree view e) f ↔
      f (site e,pos e,11) = false := by
    change (LampingReferenceTraces.Accepts _ (TraceSourceJoin.contacts [] (frames e)) → _) ↔ _
    rw [(ThreeCallsIncidence.no_earlier_choice e).2]
    exact (imp_iff_right (fun _ bad => (List.not_mem_nil bad).elim)).trans (only (fun _ => first_choice e) _)
  have snd : FiniteVisibleReference.holds mode supplemented fuel (ThreeCallsSecondContact.second view e) f ↔
      (f (site e,pos e,11) = false → f (endpoint e,positive e,negative e) = false) := by
    change (LampingReferenceTraces.Accepts _ (TraceSourceJoin.contacts [] (ThreeCallsSecondContact.path e)) → _) ↔ _
    rw [(ThreeCallsSecondContact.prefix_info e).2,only (fun _ => chosen e)]
    simp [LampingReferenceTraces.Accepts,ThreeCallsSecondContact.first,FiniteReferenceSites.oracle]
  constructor
  · intro both
    have firstBit := fst.mp (both _ (.head _))
    exact ⟨firstBit,snd.mp (both _ (.tail _ (.head _))) firstBit⟩
  · intro ⟨left,right⟩ c mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact fst.mpr left
    · cases List.mem_singleton.mp tail; exact snd.mpr fun _ => right

end S8S10.PortOrigin.ThreeCallsSubdivided
