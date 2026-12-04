import S8S10.OpenPlacementCoverage

namespace S8S10.PortOrigin.OpenFrontSchedules

open Source (Addr openSource)
open FrontCopyFanHistory (compareRequests)
open OpenPlacementResult (closed finish)
open OpenWindowFronts (Front snapshot table normalize)
open OpenPlacementCoverage (reader)
open TraceSourceJoin (contacts)
open ProducerBindingTransport (key)
open OpenLocalHistory (window innerFirst)
open IdentityOperandCells (mapCells)

/-- APP at the application of the inner lambda and at its body x x.
    The other three application sites retain arbitrary annotations. -/
def innerEager (A : Placement) := A Source.innerRedex && A (Source.innerRedex ++ [.fn,.body])

/-- Choose the port layout from the preceding producer of the positive fan.
    Its output slot and the other principal are inspected by the chosen layout. -/
def front : SocketCausality.Tree → Option Front
  | .input _ => none
  | .output a _ _ _ =>
    if a.positive == .lam && a.negative == .dupNeg then some .direct
    else if a == actionOf .dupPos .dupNeg false then some .residual else none

private def reported (c : SourceHistoryJoin.Contact) := (key c.state c.positive c.negative).any fun pair =>
  (front pair.1).any fun k =>
    (BindingChoice.select (LambdaFrontBinding.scan k.layout c.state.initialNet snapshot pair)).isSome

private def test (A : Placement) := !innerEager A || (finish A).any fun z => (contacts [] z.past.reverse).all reported

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : (AffinePlacements.markings openSource).all (fun ps => test (AffinePlacements.place ps)) = true := by
  decide +kernel

private theorem report_at (eager : innerEager A = true) (found : finish A = some z)
    (member : c ∈ contacts [] z.past.reverse) : reported c = true := by
  let ps := (AffinePlacements.appPaths [] openSource).filter A
  obtain ⟨mem,eq⟩ := AffinePlacements.filtered_marking openSource A
  have observed := List.all_eq_true.mp checked ps mem
  have right := congrArg (fun g => RefState.mk g []) eq
  have donor : finish (AffinePlacements.place ps) = some z :=
    (congrArg (ReferenceDriver.finish? compareRequests 40) right).trans found
  have bit (p : Addr) (hp : p ∈ AffinePlacements.appPaths [] openSource) : AffinePlacements.place ps p = A p := by
    simp [AffinePlacements.place,ps,hp]
  have on : innerEager (AffinePlacements.place ps) = true := by
    unfold innerEager
    rw [bit _ (by decide),bit _ (by decide)]
    exact eager
  exact List.all_eq_true.mp (by simpa only [test,on,Bool.not_true,Bool.false_or,donor,Option.any_some] using observed :
    (contacts [] z.past.reverse).all reported = true) _ member

/-- Fix the physical pair and its layout *before* choosing the two scripts.
    Each outer use can be read from its own source development. -/
theorem at_pair (eager : innerEager A = true)
    (pre : Schedule.Steps (RefStep compareRequests) n (refInit A openSource) r)
    (live : HistoryOracle.LiveFan r p q) :
    ∃ pair, ∃ kind : Front, key r p q = some pair ∧ front pair.1 = some kind ∧
      ∀ scripts : Bool → List Addr, (∀ i, (window (scripts i) i).isSome = true) →
        let rows := table kind.layout r.initialNet pair scripts
        mapCells normalize rows = mapCells normalize (LambdaFrontBinding.scan kind.layout r.initialNet snapshot pair) ∧
        BindingChoice.select rows = some (compareRequests r p q) ∧
        (∀ d, PreservesBinding (BindingChoice.binding rows) d ↔ d = compareRequests r p q) ∧
        ∀ xs, scripts = (fun _ => xs) → reader openSource r p q xs rows := by
  obtain ⟨z,found,_⟩ := OpenPlacementResult.certificate A
  have full := LocalTerminalDriver.frames found
  have all := fun c mem => report_at (c := c) eager found mem
  have named (c) (mem : c ∈ contacts [] z.past.reverse) : (key c.state c.positive c.negative).isSome = true := by
    have ok := all c mem
    cases hit : key c.state c.positive c.negative <;> simp_all [reported]
  obtain ⟨c,mem,pair,there,here⟩ := ProducerScheduleCoverage.matches_live closed full
    (ReferenceDriver.sound found).2 named pre live
  obtain ⟨_,old⟩ := TraceSourceJoin.reached (.nil (s := refInit A openSource)) full c mem
  have base := (RefState.initialNet_steps pre).trans (RefState.initialNet_steps old).symm
  have kinds := all c mem
  simp only [reported,there,Option.any_some] at kinds
  obtain ⟨kind,birth,ok⟩ : ∃ k : Front, front pair.1 = some k ∧
      (BindingChoice.select (LambdaFrontBinding.scan k.layout c.state.initialNet snapshot pair)).isSome = true := by
    cases birth : front pair.1 with
    | none => simp [birth] at kinds
    | some k => exact ⟨k,rfl,by simpa only [birth,Option.any_some] using kinds⟩
  obtain ⟨d,sel⟩ := Option.isSome_iff_exists.mp ok
  rw [←base] at sel
  have uniform (xs : List Addr) (seen : OpenLocalHistory.Exposes xs) :
      reader openSource r p q xs (table kind.layout r.initialNet pair (fun _ => xs)) :=
    .inr ⟨rfl,live,pair,here,.inr (.inl ⟨seen,kind,rfl⟩)⟩
  have reference := OpenPlacementCoverage.reader_compatible.agrees closed pre
    (uniform innerFirst OpenLocalHistory.orders_expose.1)
    ((OpenWindowFronts.choice (scripts := fun _ => innerFirst) OpenLocalHistory.orders_expose.1 ..).trans sel)
  refine ⟨pair,kind,here,birth,?_⟩
  intro scripts seen
  have selected := (OpenWindowFronts.choice seen kind.layout r.initialNet pair).trans (sel.trans (congrArg some reference).symm)
  refine ⟨OpenWindowFronts.normalized_table seen ..,selected,((BindingChoice.select_eq_some_iff ..).mp selected).2,?_⟩
  rintro xs rfl
  exact uniform xs seen

/-- Two independently scheduled waiting pairs can have different node IDs.
    The producer pair fixes their common layout. Each execution may then
    choose a different source history for each of its two outer copies. -/
theorem across (eager : innerEager A = true)
    (one : Schedule.Steps (RefStep compareRequests) k (refInit A openSource) r)
    (two : Schedule.Steps (RefStep compareRequests) l (refInit A openSource) u)
    (left : HistoryOracle.LiveFan r p n) (right : HistoryOracle.LiveFan u a b)
    (same : ProducerBindingTransport.Same r p n u a b)
    (ex : ∀ i, (window (xs i) i).isSome = true) (ey : ∀ i, (window (ys i) i).isSome = true) :
    ∃ pair kind, key r p n = some pair ∧ key u a b = some pair ∧ front pair.1 = some kind ∧
      mapCells normalize (table kind.layout r.initialNet pair xs) =
        mapCells normalize (table kind.layout u.initialNet pair ys) ∧
      compareRequests r p n = compareRequests u a b := by
  obtain ⟨pair,hp,hn⟩ := same
  obtain ⟨pk,kind,lk,birth,lrows⟩ := at_pair eager one left
  cases Option.some.inj (lk.symm.trans hp)
  obtain ⟨nk,other,rk,parent,rrows⟩ := at_pair eager two right
  cases Option.some.inj (rk.symm.trans hn)
  cases Option.some.inj (parent.symm.trans birth)
  obtain ⟨lt,ld,_⟩ := lrows xs ex
  obtain ⟨rt,rd,_⟩ := rrows ys ey
  have base := (RefState.initialNet_steps one).trans (RefState.initialNet_steps two).symm
  have eq := lt.trans (by rw [base]; exact rt.symm : _ = mapCells normalize (table _ u.initialNet _ ys))
  have answer := congrArg BindingChoice.select eq
  simp only [IdentityOperandCells.select_mapCells,ld,rd,Option.some.injEq] at answer
  exact ⟨_,_,hp,hn,birth,eq,answer⟩

/-- Inspect one auxiliary binding at the first contact of the all-APP run.
    Both the site and its layout are recovered before running the source script. -/
def firstReading (xs : List Addr) := do
  let z ← finish (fun _ => true)
  let c ← (contacts [] z.past.reverse).head?
  let pair ← key c.state c.positive c.negative
  let kind ← front pair.1
  let rows := table kind.layout c.state.initialNet pair (fun _ => xs)
  let [w] ← rows false false | none
  return (w.1.copies,w.2.copies,← BindingChoice.select rows)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem staggered_first :
    let u := Source.outerSite false
    let x := Source.innerSite false
    firstReading innerFirst = some ([u,x],[u],false) ∧
      firstReading OpenLocalHistory.staggered = some ([u,x,u],[u],false) := by decide +kernel

end S8S10.PortOrigin.OpenFrontSchedules
