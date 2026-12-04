import S8S10.RepeatedBinderRuns
import S8S10.GroupedThreeUseRuns
import S8S10.SoleFanPhysical
import S8S10.RepeatedCommSourceKeys
import S8S10.LineageRootObservation

namespace S8S10.PortOrigin.FirstCommSeed

open GroupedRequestMachine (Node init erase)
open GroupedReferenceProjection (Framed)
open GroupedThreeUseRuns (sites sites_spec)
open HistoryOracle.RepeatedBinderRuns (afterComm meeting commFrame)
open RepeatedCommSourceKeys (Key encode recognize)

abbrev state := afterComm

/-- Replay a reference frame only if the real physical rule commits its
    recorded action at its two principals in exactly the recorded pre-net. -/
private def fire? (g : Net Node) (f : Frame) : Option (Net Node) := do
  guard (erase g = f.before)
  let s ← (sites g).find? fun s => s.i == f.positiveId && s.j == f.negativeId
  let (c,u) ← s.fire g
  guard (c.commit = some f.action)
  return u

private theorem fires (hit : fire? g f = some u) : Framed g f u := by
  obtain ⟨_,prior,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨s,located,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨c,h⟩,event,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,paid,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have before : erase g = f.before := by
    by_cases h : erase g = f.before
    · exact h
    · simp [guard,h,failure] at prior
  have commit : c.commit = some f.action := by
    by_cases h : c.commit = some f.action
    · exact h
    · simp [guard,h,failure] at paid
  have ids := List.find?_some located
  simp only [Bool.and_eq_true,beq_iff_eq] at ids
  have action := Framed.fire ((sites_spec g s).mp (List.mem_of_find?_eq_some located)) event commit
  obtain ⟨net,i,j,a⟩ := f
  simpa only [before,ids.1,ids.2] using action

private def replay (g : Net Node) : List Frame → Option (Net Node)
  | [] => some g
  | f :: fs => (fire? g f).bind fun u => replay u fs

private theorem replay_sound (hit : replay g fs = some u) : Schedule.Trace Framed fs g u := by
  induction fs generalizing g with
  | nil => cases hit; exact .nil
  | cons f fs ih =>
    obtain ⟨_,edge,tail⟩ := Option.bind_eq_some_iff.mp hit
    exact .cons (fires edge) (ih tail)

private def startNet := init RepeatedTrace.placement RepeatedSource.source
private def checked (alt : Bool) := replay startNet (state alt).past.reverse

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem present (alt : Bool) : (checked alt).isSome := by cases alt <;> decide +kernel

def raw (alt : Bool) := (checked alt).get (present alt)

theorem physical (alt : Bool) :
    Schedule.Trace Framed (state alt).past.reverse (init RepeatedTrace.placement RepeatedSource.source) (raw alt) :=
  replay_sound (Option.some_get (present alt)).symm

theorem erase_raw (alt : Bool) : erase (raw alt) = (state alt).net := by cases alt <;> decide +kernel

private theorem split_last (trace : Schedule.Trace Framed (fs ++ [f]) g h) :
    ∃ u, Schedule.Trace Framed fs g u ∧ Framed u f h := by
  induction fs generalizing g with
  | nil =>
    cases trace with
    | cons edge tail => cases tail; exact ⟨_,.nil,edge⟩
  | cons _ _ ih =>
    cases trace with
    | cons edge tail =>
      obtain ⟨u,pre,last⟩ := ih tail
      exact ⟨u,.cons edge pre,last⟩

theorem physical_comm (alt : Bool) :
    ∃ fs g, Schedule.Trace Framed fs (init RepeatedTrace.placement RepeatedSource.source) g ∧
      SoleFanAncestry.separate fs.reverse = true ∧ Framed g (commFrame alt) (raw alt) ∧
      fs.reverse = (meeting alt).past := by
  have endPast : (state alt).past = commFrame alt :: (meeting alt).past := rfl
  have trace := physical alt
  rw [endPast,List.reverse_cons] at trace
  obtain ⟨g,pre,last⟩ := split_last trace
  have off : SoleFanAncestry.separate (meeting alt).past = true := by cases alt <;> decide +kernel
  exact ⟨_,g,pre,by simpa using off,last,List.reverse_reverse _⟩

/-- Reconstruct the three finite source names from source syntax and native
    history. The reference lookup has no access to the physical records. -/
def keys (alt : Bool) (n : Nat) : Option Key := do
  let l ← (Lineage.history RepeatedEveryPrefix.sourceInput (state alt).past).lookup n
  recognize (← l.request)

private def agrees (alt : Bool) : Nat × Node → Bool
  | (n,.core tag rec) =>
    !(tag == .dupPos || tag == .dupNeg) ||
      ((keys alt n).isSome && (SoleFanPhysical.recordKey rec == (keys alt n).map encode))
  | (_,.manager _ m) => nomatch m

private theorem check (alt : Bool) : (raw alt).nodes.all (agrees alt) = true := by
  cases alt <;> decide +kernel

theorem records (alt : Bool) (n : Nat) (tag : Tag) (rec : GroupedRequestMachine.Record)
    (live : (n,.core tag rec) ∈ (raw alt).nodes) (fan : SoleFanAncestry.Fan tag) :
    SoleFanPhysical.recordKey rec = (keys alt n).map encode := by
  have ok := List.all_eq_true.mp (check alt) _ live
  rcases fan with rfl | rfl <;> exact (by simpa [agrees] using ok : _ ∧ _).2

theorem total (alt : Bool) (n : Nat) (tag : Tag) (rec : GroupedRequestMachine.Record)
    (live : (n,.core tag rec) ∈ (raw alt).nodes) (fan : SoleFanAncestry.Fan tag) :
    (keys alt n).isSome := by
  have ok := List.all_eq_true.mp (check alt) _ live
  rcases fan with rfl | rfl <;> exact (by simpa [agrees] using ok : _ ∧ _).1

/-- Drive demand under h until both dynamic copies of the x fork spread
    through I. The three already-enabled fan pairs can wait throughout. -/
private def suffixMoves (alt : Bool) : List Trace.Move :=
  [⟨3,0,.lam,.nfrcNeg⟩,⟨4,44,.lapp,.nfrcNeg⟩,⟨5,45,.lapp,.app⟩,
   ⟨43,47,.nfrcPos,.app⟩,⟨51,48,.nfrcPos,.app⟩,⟨54,46,.nfrcPos,.nfrcNeg⟩,
   ⟨23,53,.lapp,.nfrcNeg⟩,⟨if alt then 31 else 27,54,.lam,.app⟩,
   ⟨35,55,.lapp,.nfrcNeg⟩,⟨if alt then 27 else 31,39,.lam,.dupNeg⟩,
   ⟨22,50,.lapp,.nfrcNeg⟩,⟨if alt then 30 else 26,62,.lam,.app⟩,
   ⟨34,63,.lapp,.nfrcNeg⟩,⟨if alt then 26 else 30,38,.lam,.dupNeg⟩]

def suffix (alt : Bool) : List Frame :=
  ((Trace.runScript (state alt) (suffixMoves alt)).past.take (suffixMoves alt).length).reverse

private theorem suffix_present (alt : Bool) : (replay (raw alt) (suffix alt)).isSome := by
  cases alt <;> decide +kernel

def afterSpreads (alt : Bool) := (replay (raw alt) (suffix alt)).get (suffix_present alt)

theorem both_spreads (alt : Bool) :
    Schedule.Trace Framed (suffix alt) (raw alt) (afterSpreads alt) ∧
      (suffix alt).length = 14 ∧ SoleFanAncestry.separate (suffix alt).reverse = true := by
  refine ⟨replay_sound (Option.some_get (suffix_present alt)).symm,?_⟩
  cases alt <;> decide +kernel

private def lambdaBase (call : Bool) : Nat := if call then 58 else 66

def descended (alt : Bool) (n : Nat) : Option Key :=
  (SoleFanAncestry.ancestor (suffix alt).reverse n).bind (keys alt)

/-- Both the new binder front and the new body front inherit the *dynamic*
    x fork of the corresponding call, located at its original COMM output. -/
theorem spread_keys (alt call body : Bool) :
    let n := lambdaBase call + (if body then 3 else 2)
    SoleFanAncestry.ancestor (suffix alt).reverse n = some (38 + call.toNat) ∧
      descended alt n = some (.copied call) ∧
      GroupedStackOrder.keyAt (afterSpreads alt) n = some (encode (.copied call)) := by
  cases alt <;> cases call <;> cases body <;> decide +kernel

/-- Read each actual identity body through the new fan fronts. A single
    probing environment naming all four lambdas distinguishes both dynamic
    calls and both uses within each call. -/
theorem local_bindings (alt call branch : Bool) :
    let base := lambdaBase call
    let env := [66,67,58,59]
    let sink := Endpoint.port (base+branch.toNat) 2
    let binder := Term.var (2 * call.toNat + branch.toNat)
    LineageRootObservation.read (erase (afterSpreads alt)) (descended alt) 15
      ⟨env,fun _ => [],sink⟩ = some binder ∧
      GroupedStackOrder.keyedRead (afterSpreads alt) 15 env (fun _ => []) sink = some binder := by
  cases alt <;> cases call <;> cases branch <;> decide +kernel

end S8S10.PortOrigin.FirstCommSeed
