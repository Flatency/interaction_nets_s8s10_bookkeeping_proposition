import S8S10.OpenHistoryWire

namespace S8S10.PortOrigin.OpenHistoryReplay

open Source (openSource)
open OpenAllHistorySchedules (Read Admits compatible local_exact)
open OpenEncounterHistory (Encounter)
open IdentityOperandCells (mapCells)
open OpenWindowFronts (normalize)
open SourceTableSemantics (Fires)
open SourceTableReference (answer)
open LastSplitDecision (policy)
open OpenPlacementResult (closed)
open Schedule (Trace)

/-- Coherence of the source decisions without a reachability or a native
    oracle premise. Both successful tables may use different beta histories. -/
theorem coherent : SourceTableReference.Coherent Read := by
  rintro t r p n a b _ ⟨xs,ls,⟨rfl,_,pair,plan,key,birth,sx,rfl⟩,l⟩
    ⟨ys,rs,⟨_,_,other,kind,key',birth',sy,rfl⟩,h⟩
  cases Option.some.inj (key'.symm.trans key)
  cases Option.some.inj (birth'.symm.trans birth)
  have same : mapCells normalize (plan.read r.initialNet pair (fun _ => xs)) =
      mapCells normalize (plan.read r.initialNet pair (fun _ => ys)) := by
    cases plan with
    | socket s =>
      apply congrArg (mapCells normalize)
      funext i j
      obtain ⟨left,hl⟩ := Option.isSome_iff_exists.mp (((BindingChoice.select_eq_some_iff ..).mp l).1 i j)
      obtain ⟨right,hr⟩ := Option.isSome_iff_exists.mp (((BindingChoice.select_eq_some_iff ..).mp h).1 i j)
      have eq := SocketHistoryLexical.same_cell (t := openSource) (xs := fun _ => xs) (ys := fun _ => ys)
        (i := i) (j := j) s hl hr
      exact hl.trans ((congrArg some eq).trans hr.symm)
    | column => exact OpenResidualHistories.across sx sy ..
    | front k => exact (OpenWindowFronts.normalized_table sx k.layout ..).trans (OpenWindowFronts.normalized_table sy k.layout ..).symm
  have pick := congrArg BindingChoice.select same
  simpa only [IdentityOperandCells.select_mapCells,l,h,Option.some.injEq] using pick

theorem covered (A : Placement) : SourceTableReference.Covered Read A openSource := by
  intro fs r p n path live
  let site : SourceDecisionView.Site Read (fun B t => B = A ∧ t = openSource) := ⟨A,openSource,⟨rfl,rfl⟩,fs,r,p,n,path,live⟩
  exact ⟨_,(local_exact A site _).mpr rfl⟩

/-- For each completion of the source pairing oracle, lift the physical
    charges and the actual endpoint, and realize every reference prefix. -/
theorem physical_iff (A : Placement) (fallback : Oracle) (cs : List Charge)
    (h : Graph (LocalFanPatch.Node LastSplitDecision.Request)) :
    Trace (Fire (LocalFanPatch.machine policy)) cs (graphOf ((LocalFanPatch.implementation policy).initial A openSource)) h ↔
    ∃ fs r, Trace (RefFire (SourcePrefixReplay.completeWith (answer Read) fallback)) fs (refInit A openSource) r ∧
      cs = fs.map GroupedReferenceProjection.charge ∧ graphOf (LocalFanPatch.decode policy r) = h := by
  have native := SourceDecisionView.exact_iff_traces.mp (local_exact A) (A := A) (t := openSource) ⟨rfl,rfl⟩
  have replay := fun fs r => SourceTableReference.completion_iff (fs := fs) (u := r)
    (fallback := fallback) coherent (covered A) closed
  rw [←LocalFanPatch.init_eq policy closed]
  constructor
  · intro physical
    obtain ⟨fs,r,path,fees,eq⟩ := LocalFanPatch.physical_trace policy (r := refInit A openSource)
      (compileRoot_wellFormed A openSource closed) physical
    exact ⟨fs,r,(replay fs r).mpr ((native fs r).mp path),fees,eq⟩
  · rintro ⟨fs,r,path,rfl,rfl⟩
    exact LocalFanPatch.native_trace policy ((native fs r).mpr ((replay fs r).mp path))

private def eagerRows (c : SourceHistoryJoin.Contact) := do
  let pair ← ProducerBindingTransport.key c.state c.positive c.negative
  let plan ← OpenEncounterHistory.locate c.state.initialNet pair
  let .socket (.eager _ contact) := plan | none
  let rows := plan.read c.state.initialNet pair (fun _ => OpenLocalHistory.staggered)
  let wire (i use : Bool) : Development.Mark × Development.Mark :=
    (⟨Source.innerSite use,[Source.outerSite i]⟩,⟨Source.originalX,[Source.outerSite i]⟩)
  let allCells := [false,true].all fun i => [false,true].all fun j =>
    let expected := match contact with
      | .bodyReturn => [wire i false,wire i true]
      | .argument => [wire i true]
    rows i j == some (if i = j then expected else [])
  return (contact,← BindingChoice.select rows,allCells)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Mark only x x as APP. The two native APP sites choose ANN but preserve
    different wires. Compare their actual marked variable and binder at all
    four auxiliary routes after a source script with disjoint row windows. -/
theorem eager_bindings :
    (OpenPlacementResult.finish (fun p => p == Source.originalX ++ [.body])).map
      (fun z => (TraceSourceJoin.contacts [] z.past.reverse).filterMap eagerRows) =
        some [(.bodyReturn,true,true),(.argument,true,true)] := by decide +kernel

end S8S10.PortOrigin.OpenHistoryReplay
