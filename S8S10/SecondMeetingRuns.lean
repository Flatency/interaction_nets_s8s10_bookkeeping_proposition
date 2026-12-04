import S8S10.SecondMeetingBinding
import S8S10.FirstCommSeed

namespace S8S10.PortOrigin.SecondMeetingRuns

open GroupedRequestMachine (Node Record erase eraseTag)
open GroupedReferenceProjection (Framed)
open GroupedThreeUseRuns (sites sites_spec fireAt)
open SecondMeetingBinding (Site)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def before (alt delayed : Bool) : Net Node :=
  if delayed then FirstCommSeed.afterSpreads alt else FirstCommSeed.raw alt

def firstSuffix (alt delayed : Bool) : List Frame :=
  if delayed then FirstCommSeed.suffix alt else []

theorem before_trace (alt delayed : Bool) :
    Schedule.Trace Framed (firstSuffix alt delayed) (FirstCommSeed.raw alt) (before alt delayed) ∧
      SoleFanAncestry.separate (firstSuffix alt delayed).reverse = true := by
  cases delayed
  · exact ⟨.nil,rfl⟩
  · exact ⟨(FirstCommSeed.both_spreads alt).1,(FirstCommSeed.both_spreads alt).2.2⟩

private def commits (g : Net Node) (i j : Nat) (a : Action) : Bool :=
  (fireAt g i j).any fun (cost,_) => cost.commit == some a

private def result (g : Net Node) (i j : Nat) : Net Node :=
  ((fireAt g i j).map Prod.snd).getD g

private theorem checked (ok : commits g i j a = true) :
    Framed g ⟨erase g,i,j,a⟩ (result g i j) := by
  obtain ⟨⟨cost,h⟩,fired,paid⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨s,found,step⟩ := Option.bind_eq_some_iff.mp fired
  have live := (sites_spec g s).mp (List.mem_of_find?_eq_some found)
  have eq := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  simpa only [result,fired,Option.map_some,Option.getD_some,eq.1,eq.2] using
    Framed.fire live step (beq_iff_eq.mp paid)

def annFrame (alt delayed : Bool) (s : Site) : Frame :=
  ⟨erase (before alt delayed),s.pos alt,s.neg alt,actionOf .dupPos .dupNeg true⟩

def after (alt delayed : Bool) (s : Site) : Net Node :=
  result (before alt delayed) (s.pos alt) (s.neg alt)

theorem selected (alt delayed : Bool) (s : Site) :
    Framed (before alt delayed) (annFrame alt delayed s) (after alt delayed s) := by
  apply checked
  cases alt <;> cases delayed <;> cases s with
  | outerIdentity => decide +kernel
  | grid use => cases use <;> decide +kernel

private def fanSites (g : Net Node) : List (Nat × Nat) :=
  ((sites g).filter fun s => eraseTag s.a == .dupPos && eraseTag s.b == .dupNeg).map fun s => (s.i,s.j)

private theorem checkpoint_sites (alt delayed : Bool) :
    fanSites (before alt delayed) =
      ([.grid true,.grid false,.outerIdentity] : List Site).map (fun s => (s.pos alt,s.neg alt)) := by
  cases alt <;> cases delayed <;> decide +kernel

/-- At these checkpoints the two newborn grid fronts and the waiting outer
    identity account for every active physical fan pair. -/
theorem active_sites (alt delayed : Bool) {p n : Record}
    (pair : ActiveAt (cellSignature Record Empty) (before alt delayed) i j (.core .dupPos p) (.core .dupNeg n)) :
    ∃ s : Site, s.pos alt = i ∧ s.neg alt = j := by
  let site : GroupedReferenceProjection.Site := ⟨i,j,.core .dupPos p,.core .dupNeg n⟩
  have present : site ∈ sites (before alt delayed) := (sites_spec _ site).mpr pair
  have found : (i,j) ∈ fanSites (before alt delayed) :=
    List.mem_map_of_mem (f := fun (s : GroupedReferenceProjection.Site) => (s.i,s.j))
      (List.mem_filter.mpr ⟨present,rfl⟩)
  rw [checkpoint_sites] at found
  obtain ⟨s,_,eq⟩ := List.mem_map.mp found
  exact ⟨s,Prod.mk.inj eq⟩

/-- The fronts carrying each dynamically copied x request become a
    principal pair when the previously waiting outer identity annihilates. -/
theorem dynamic_pair_exposed (alt call : Bool) :
    let i := if call then 60 else 68
    ¬ ActiveAt nativeSignature (erase (before alt true)) i (i+1) .dupPos .dupNeg ∧
      ActiveAt nativeSignature (erase (after alt true .outerIdentity)) i (i+1) .dupPos .dupNeg := by
  cases alt <;> cases call <;> decide +kernel

private def betaFrame (g : Net Node) (i j : Nat) : Frame :=
  ⟨erase g,i,j,actionOf .lam .app false⟩

private def afterLeft (alt : Bool) := result (after alt true (.grid false)) 66 64
def afterBetas (alt : Bool) := result (afterLeft alt) 58 56
def betaFrames (alt : Bool) :=
  [betaFrame (after alt true (.grid false)) 66 64,betaFrame (afterLeft alt) 58 56]

/-- Selecting the function-use grid ANN exposes a beta in each dynamic
    call. Both are executed here before any further fan/fan interaction. -/
theorem beta_suffix (alt : Bool) :
    Schedule.Trace Framed (betaFrames alt) (after alt true (.grid false)) (afterBetas alt) ∧
      SoleFanAncestry.separate (betaFrames alt).reverse = true := by
  have left : commits (after alt true (.grid false)) 66 64 (actionOf .lam .app false) = true := by
    cases alt <;> decide +kernel
  have right : commits (afterLeft alt) 58 56 (actionOf .lam .app false) = true := by
    cases alt <;> decide +kernel
  exact ⟨.cons (checked left) (.cons (checked right) .nil),rfl⟩

/-- The two surviving identity bodies resolve to two different lambdas in
    the same environment, after both beta steps following the grid ANN. -/
theorem surviving_binders (alt call : Bool) :
    GroupedStackOrder.keyedRead (afterBetas alt) 25 [67,59] (fun _ => [])
      (.port (if call then 59 else 67) 2) = some (.var call.toNat) := by
  cases alt <;> cases call <;> decide +kernel

/-- Perform a finite list of identified physical steps, threading the actual
    predecessor into each frame. A mismatching charge rejects the script. -/
private def runSites : Net Node → List (Nat × Nat × Action) → Option (List Frame × Net Node)
  | g,[] => some ([],g)
  | g,(i,j,a)::rest => do
    guard (commits g i j a)
    let (fs,h) ← runSites (result g i j) rest
    return (⟨erase g,i,j,a⟩ :: fs,h)

private theorem runSites_sound (run : runSites g script = some (fs,h)) : Schedule.Trace Framed fs g h := by
  induction script generalizing g fs with
  | nil => cases run; exact .nil
  | cons site rest ih =>
    obtain ⟨i,j,a⟩ := site
    obtain ⟨_,ok,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨tail,y⟩,ran,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have fired : commits g i j a = true := by
      cases v : commits g i j a with
      | false => simp [guard,v,failure] at ok
      | true => rfl
    exact .cons (checked fired) (ih ran)

private def garbage := [
  (20,17,actionOf .dupPos .eraNeg false),(9,71,actionOf .lam .eraNeg false),
  (72,73,actionOf .eraPos .eraNeg false),(7,70,actionOf .lam .eraNeg false),
  (71,72,actionOf .eraPos .eraNeg false)]

private theorem finished (alt : Bool) : (runSites (FirstCommSeed.afterSpreads alt) garbage).isSome := by
  cases alt <;> decide +kernel

private def completion (alt : Bool) := (runSites (FirstCommSeed.afterSpreads alt) garbage).get (finished alt)
def saturated (alt : Bool) : Net Node := (completion alt).2

theorem exhausted (alt : Bool) :
    ∃ fs, Schedule.Trace Framed fs (FirstCommSeed.raw alt) (saturated alt) ∧ SoleFanAncestry.separate fs = true := by
  obtain ⟨pre,_,sep⟩ := FirstCommSeed.both_spreads alt
  have tail := runSites_sound (show runSites (FirstCommSeed.afterSpreads alt) garbage =
    some ((completion alt).1,(saturated alt)) from (Option.some_get (finished alt)).symm)
  have off : SoleFanAncestry.separate (completion alt).1 = true := by cases alt <;> decide +kernel
  exact ⟨_,pre.append tail,by
    simp only [SoleFanAncestry.separate,List.all_append,Bool.and_eq_true]
    exact ⟨by simpa [SoleFanAncestry.separate] using sep,off⟩⟩

theorem saturated_sites (alt : Bool) :
    ((sites (saturated alt)).map fun s => (s.i,s.j,eraseTag s.a,eraseTag s.b)) =
      ([.grid true,.grid false,.outerIdentity] : List Site).map fun s =>
        (s.pos alt,s.neg alt,Tag.dupPos,Tag.dupNeg) := by
  cases alt <;> decide +kernel

theorem saturated_stop (alt : Bool) {c q}
    (step : Fire GroupedRequestMachine.machine (graphOf (saturated alt)) c q) :
    c.commit.bind Action.pairing ≠ none := by
  obtain ⟨i,j,a,b,patch,live,rule,rfl⟩ := RepresentativeFire.local_patch step
  have mem := (sites_spec (saturated alt) ⟨i,j,a,b⟩).mpr live
  have labels := List.mem_map_of_mem
    (f := fun (s : GroupedReferenceProjection.Site) => (s.i,s.j,eraseTag s.a,eraseTag s.b)) mem
  rw [saturated_sites] at labels
  obtain ⟨s,_,eq⟩ := List.mem_map.mp labels
  obtain ⟨pos,neg⟩ := Prod.mk.inj (Prod.mk.inj (Prod.mk.inj eq).2).2
  cases a with
  | manager _ m => exact nomatch m
  | core a p => cases b with
    | manager _ m => exact nomatch m
    | core b n =>
      change Tag.dupPos = a at pos
      change Tag.dupNeg = b at neg
      subst a
      subst b
      obtain ⟨d,_,aux⟩ := Option.bind_eq_some_iff.mp rule
      obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp aux
      cases built
      exact Option.noConfusion

end S8S10.PortOrigin.SecondMeetingRuns
