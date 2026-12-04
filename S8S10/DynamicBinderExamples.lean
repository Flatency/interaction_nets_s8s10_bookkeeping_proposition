import S8S10.DynamicBinderSearch
import S8S10.DynamicBinderKey
import S8S10.OmegaDynamicSpec
import S8S10.ReferenceIteration

namespace S8S10.PortOrigin.DynamicBinderExamples

open DynamicBinderAncestry (Derives)
open DynamicBinderContact (Description)
open OmegaDynamicSource (call parents spread)
open FrontCopyFanHistory (compareRequests)
open FiniteSourceHistory (initial run)
open Schedule (Steps)

private def description (k : Nat) : Description := ⟨(call k).arg.ports.owner,(call k).fn.ports,(call k).arg.ports⟩

private theorem tracked (ct : t.Closed) (pre : Steps (RefStep o) l (refInit A t) r)
    (hit : OmegaDynamicCoverage.locate r p n = some k) :
    DynamicBinderMeeting.Tracks r p n (description k) := by
  obtain ⟨src,live,hx,hy⟩ := OmegaDynamicCoverage.locate_iff.mp hit
  obtain rfl := Option.some.inj ((RefState.source_of_steps ct pre).symm.trans src)
  obtain ⟨req,obj,inner⟩ := OmegaDynamicCoverage.generated A k
  refine ⟨live,⟨_,hx,?_⟩,⟨_,hy,?_⟩⟩ <;> rw [RefState.initialNet_of_steps pre]
  · exact .binder obj false req
  · exact inner

/-- Every previously recognized Omega generation is in the input-independent
    fragment, with the same source script as a witness. -/
theorem subsumes (ct : t.Closed) (pre : Steps (RefStep o) l (refInit A t) r)
    (hit : OmegaDynamicCoverage.locate r p n = some k) :
    DynamicBinderMeeting.query r p n (List.replicate k []) = some false := by
  have site := tracked ct pre hit
  have src := (OmegaDynamicCoverage.locate_iff.mp hit).1
  let c := call k
  apply (DynamicBinderMeeting.query_iff src).mpr
  refine ⟨⟨_,c.term,site,OmegaDynamicSource.source_history k,?_⟩,rfl⟩
  refine ⟨⟨[],[],⟨c.fn.body,c.arg.term,c.arg.body,c.appMark,rfl,rfl,rfl⟩⟩,?_,?_⟩ <;>
    intro i <;> cases i <;> first | exact ⟨[.fn],rfl,rfl⟩ | exact ⟨[.arg],rfl,rfl⟩

theorem generation_budget (ct : t.Closed) (pre : Steps (RefStep o) l (refInit A t) r)
    (hit : OmegaDynamicCoverage.locate r p n = some k) :
    (DynamicBinderSearch.search r p n fuel).isSome = true ↔ k ≤ fuel := by
  constructor
  · intro ok
    obtain ⟨moves,found⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨bound,choice⟩ := DynamicBinderSearch.sound found
    obtain ⟨⟨d,s,site,legal,c,full⟩,_⟩ :=
      (DynamicBinderMeeting.query_iff (OmegaDynamicCoverage.locate_iff.mp hit).1).mp choice
    obtain rfl : d = description k := Option.some.inj ((DynamicBinderMeeting.locate_iff.mpr site).symm.trans
      (DynamicBinderMeeting.locate_iff.mpr (tracked ct pre hit)))
    simpa [(OmegaDynamicSource.history_unique legal c.window).1] using bound
  · intro budget
    exact DynamicBinderSearch.complete (subsumes ct pre hit) (by simpa using budget)

/-- The discarded argument of the outer lambda makes the inner redex
    change address without changing the dynamic source ports. -/
def source : Term := .app (.lam ReferenceExamples.omega) ReferenceExamples.idTerm
private def start := refInit (fun _ => true) source
private abbrev tick := ReferenceDriver.tick compareRequests
private def state := Nat.repeat tick 11 start

private theorem reached : Steps (RefStep compareRequests) 11 start state := by
  apply ReferenceDriver.repeat_steps
  have all : ∀ k : Fin 11, (ReferenceDriver.next compareRequests (Nat.repeat tick k.val start)).isSome = true := by decide +kernel
  exact fun k h => all ⟨k,h⟩

private def inside : Source.Addr := [.fn,.body]
private def scripts : List (List Source.Addr) := [[inside],[inside,[]],[[],[]]]

/-- Three legal histories expose this second-generation contact: under the
    outer lambda, and at the root after contracting the outer beta in either
    order. All earlier partial oracles are silent on this physical pair. -/
theorem contextual :
    Steps (RefStep compareRequests) 11 start state ∧
    (∀ moves ∈ scripts, DynamicBinderMeeting.query state 22 15 moves = some false) ∧
    ForkChainSpec.query HistoryOracle.witness state 22 15 = none ∧ NestedSpreadTable.query state 22 15 = none ∧
    OmegaDynamicSpec.query ann comm state 22 15 = none ∧
    NestedSpreadReplay.Crosses state 22 15 false
      (fun fallback u a b => (DynamicBinderSpec.query ann comm u a b).getD (fallback u a b)) := by
  have ct : source.Closed := by simp [source,ReferenceExamples.omega,ReferenceExamples.dupTerm,
    ReferenceExamples.idTerm,Term.Closed,Term.Scoped]
  have witnessed (moves) (h : moves ∈ scripts) : DynamicBinderMeeting.query state 22 15 moves = some false := by
    simp only [scripts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel
  have absent : OmegaDynamicSpec.query ann comm state 22 15 = none := by
    rw [OmegaDynamicSpec.query,OmegaSocketSpec.query,SpreadCopyPairingSpec.query,
      SpreadCopyDevelopment.query_agrees ct reached,SpreadCopyCrossing.query_agrees ct reached]
    decide +kernel
  exact ⟨reached,witnessed,by decide +kernel,by decide +kernel,absent,(DynamicBinderSpec.registered ct reached
    ⟨[inside],false,witnessed _ (.head _)⟩).2⟩

private def position (script : List Source.Addr) := do
  let d ← DynamicBinderMeeting.locate state 22 15
  let s ← run (initial source) script
  let c ← DynamicBinderContact.discover s d.target d.rows d.cols
  return (c.cut,c.owner)

theorem relocated :
    position [inside] = some (inside,[]) ∧ position [inside,[]] = some ([],[]) ∧
    position [[],[]] = some ([],[]) ∧ DynamicBinderMeeting.query state 22 15 [] = none ∧
    DynamicBinderMeeting.query state 22 15 [[]] = none := by decide +kernel

theorem contextual_budget : (DynamicBinderSearch.search state 22 15 fuel).isSome = true ↔ 1 ≤ fuel := by
  constructor
  · intro ok
    cases fuel with
    | zero => exact False.elim ((by decide +kernel : (DynamicBinderSearch.search state 22 15 0).isSome ≠ true) ok)
    | succ => omega
  · intro h
    exact DynamicBinderSearch.complete (moves := [inside]) (by decide +kernel : DynamicBinderMeeting.query state 22 15 [inside] = some false)
      (by simpa using h)

namespace Frozen

/-- D ((λz.D) I), with D = λx.x x. The intermediate lambda body and the
    frozen application relay the request on the all-LAPP execution. -/
def program : Term := .app ReferenceExamples.dupTerm
  (.app (.lam ReferenceExamples.dupTerm) ReferenceExamples.idTerm)

private def length (eager later : Bool) : Nat :=
  if eager then (if later then 9 else 3) else (if later then 19 else 8)

def snapshot (eager later : Bool) :=
  Nat.repeat tick (length eager later) (refInit (fun _ => eager) program)

private def pos (eager later : Bool) : Nat :=
  if eager then (if later then 24 else 14) else (if later then 50 else 28)
private def neg (eager later : Bool) : Nat :=
  if later then (if eager then 17 else 37) else 9

theorem reachable (eager later : Bool) : Steps (RefStep compareRequests) (length eager later)
    (refInit (fun _ => eager) program) (snapshot eager later) := by
  apply ReferenceDriver.repeat_steps
  have all : ∀ k : Fin (length eager later), (ReferenceDriver.next compareRequests
      (Nat.repeat tick k.val (refInit (fun _ => eager) program))).isSome = true := by
    cases eager <;> cases later <;> decide +kernel
  exact fun k h => all ⟨k,h⟩

/-- At both generations the producer trees differ. Removing only the
    forwarding steps preserves every source query, including failed ones. -/
theorem across_placements (later : Bool) :
    let eager := snapshot true later
    let lazyNet := snapshot false later
    let p := pos true later
    let n := neg true later
    let a := pos false later
    let b := neg false later
    SocketCausality.atNode eager p .dupPos ≠ SocketCausality.atNode lazyNet a .dupPos ∧
    DynamicBinderMeeting.query eager p n (if later then [[],[.fn]] else []) = some false ∧
    DynamicBinderMeeting.query eager p n = DynamicBinderMeeting.query lazyNet a b ∧
    DynamicBinderSearch.search eager p n = DynamicBinderSearch.search lazyNet a b := by
  dsimp only
  have ct : program.Closed := by simp [program,ReferenceExamples.dupTerm,ReferenceExamples.idTerm,
    Term.Closed,Term.Scoped]
  refine ⟨?_,?_,DynamicBinderKey.queries ct (reachable true later) (reachable false later) ?_ ?_ ?_⟩ <;>
    cases later <;> decide +kernel

end Frozen

end S8S10.PortOrigin.DynamicBinderExamples
