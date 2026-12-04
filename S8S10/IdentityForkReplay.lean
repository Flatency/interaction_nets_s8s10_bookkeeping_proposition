import S8S10.IdentityForkOracle
import S8S10.IdentityForkDelayExample

namespace S8S10.PortOrigin.IdentityForkReplay

open Schedule (Steps Trace)
open IdentityForkOracle (combined combined_answer classified)
open FrontCopyFanHistory (compareRequests)
open GroupedReferenceProjection (charge)

def oracle (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (fallback : Oracle) : Oracle :=
  fun r p n => (combined provide r p n).getD (fallback r p n)

/-- Only occurrences need to be recognized. The coverage check never
    compares an action's chosen bit with either prospective answer. -/
def Covered (past : List Frame) : List Frame → Prop
  | [] => True
  | f :: fs =>
    let r : RefState := ⟨f.before,past⟩
    (f.action.pairing.isSome = true →
      (HistoryOracle.locate r f.positiveId f.negativeId).isSome ∨
      (IdentityForkRecognition.locate r f.positiveId f.negativeId).isSome) ∧ Covered (f :: past) fs

private theorem replay_at (edge : RefFire o r f u) (other : Oracle)
    (agrees : f.action.pairing.isSome = true → other r f.positiveId f.negativeId = o r f.positiveId f.negativeId) :
    RefFire other r f u := by
  cases edge with
  | @fire i j a b rhs live rule =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan
      have eq := agrees rfl
      change other r i j = o r i j at eq
      simpa only [frameOf,eq] using (RefFire.fire (oracle := other) live (eq ▸ rule))
    · exact FixedReference.switch_nonfan (.fire live rule) (by simp [frameOf,actionOf,fan]) other

theorem replay (closed : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (trace : Trace (RefFire compareRequests) fs r u) (covered : Covered r.past fs)
    (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (fallback : Oracle) :
    Trace (RefFire (oracle provide fallback)) fs r u := by
  induction trace generalizing k with
  | nil => exact .nil
  | @cons r f mid fs u edge _ ih =>
    have before : f.before = r.net := by cases edge; rfl
    have past : mid.past = f :: r.past := by cases edge; rfl
    obtain ⟨hit,more⟩ := covered
    rw [before] at hit
    refine .cons (replay_at edge _ ?_) (ih (pre.snoc ⟨_,edge⟩) (past ▸ more))
    intro paired
    have answer := (combined_answer provide closed pre).mpr ⟨hit paired,rfl⟩
    simp only [oracle,answer,Option.getD_some]

theorem covered_of_quiet (quiet : ∀ f ∈ fs, f.action.pairing = none) : Covered past fs := by
  induction fs generalizing past with
  | nil => trivial
  | cons f fs ih => exact ⟨by simp [quiet _ (.head _)],ih (fun g mem => quiet g (.tail _ mem))⟩

/-- Lift the actual quotient schedule and retain the full reference history.
    Every covered crossing is source-selected, and every physical step keeps
    its charge. The ambient read agrees at each finite endpoint. -/
theorem physical (closed : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode r)) target) :
    ∃ fs u, Trace (RefFire compareRequests) fs r u ∧ cs = fs.map charge ∧
      graphOf (FrontCopyReplay.decode u) = target ∧
      (Covered r.past fs → ∀ provide fallback, Trace (RefFire (oracle provide fallback)) fs r u) ∧
      (∀ fuel, AmbientCopyObservation.atFuel (graphOf (FrontCopyReplay.decode u)) fuel =
        AmbientCopyObservation.atFuel target fuel) ∧
      ∀ v, AmbientCopySpec.physical target v ↔ AmbientCopySpec.reference.denotes u v := by
  obtain ⟨fs,u,tr,paid,eq,_,_⟩ := FrontCopyPrefixRead.lift closed pre path
  exact ⟨fs,u,tr,paid,eq,replay closed pre tr,fun _ => congrArg (fun g => AmbientCopyObservation.atFuel g _) eq,
    fun _ => eq ▸ Iff.rfl⟩

/-- A three-use fork supplies an occurrence outside the original finite
    site registry. The diagonal blocks contain respectively one and two
    lexical binding witnesses. -/
theorem three_uses :
    let r := IdentityForkRun.meeting
    IdentityForkRecognition.locate r 10 11 = some ([],IdentityForkRun.origin) ∧
    HistoryOracle.locate r 10 11 = none ∧ IdentityForkOracle.query r 10 11 = some true ∧
    ∀ i j : Bool, ((IdentityForkSourceTable.defaultTable r [] IdentityForkRun.origin i j).map List.length) =
      some (if i = j then (if i then 2 else 1) else 0) := by
  dsimp only
  have recognized := IdentityForkRecognition.at_birth (cut := []) IdentityForkRun.closed
    (Schedule.Trace.cons (IdentityForkRun.beta_fire compareRequests) .nil) (IdentityForkRun.copy_fire compareRequests)
    rfl rfl (by intro e mem; obtain rfl := List.mem_singleton.mp mem; decide)
    IdentityForkRun.copy_wire IdentityForkRun.syntax_location IdentityForkRun.fork IdentityForkRun.owner IdentityForkRun.redex
  change IdentityForkRecognition.locate IdentityForkRun.meeting (IdentityForkRun.beforeCopy.net.nextId+2)
    (IdentityForkRun.beforeCopy.net.nextId+3) = _ at recognized
  rw [IdentityForkRun.base] at recognized
  refine ⟨recognized,IdentityForkRun.outside,
    (classified IdentityForkRun.closed (IdentityForkRun.trace compareRequests).steps recognized).2.2.1,?_⟩
  intro i j
  cases i <;> cases j <;> decide +kernel

/-- The independent right sibling really fires ANN under this source oracle,
    after which the left sibling can commit its own ANN with the same oracle. -/
theorem delayed_two (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (fallback : Oracle) :
    ∃ f u, RefFire (oracle provide fallback) IdentityForkDelayExample.delayed f u ∧
      f.positiveId = 18 ∧ f.negativeId = 19 ∧ f.action = actionOf .dupPos .dupNeg true ∧
      Steps (RefStep (oracle provide fallback)) 6 IdentityForkDelayExample.initial u := by
  let o := oracle provide fallback
  have right := IdentityForkDelayExample.right_birth
  have both := IdentityForkDelayExample.both_reached compareRequests
  have rightBit := (classified IdentityForkDelayExample.closed both right).2.2.2
  have eqRight := (combined_answer provide IdentityForkDelayExample.closed both).mpr
    ⟨Or.inr (Option.isSome_iff_exists.mpr ⟨_,right⟩),rightBit⟩
  have delay := IdentityForkDelayExample.delay o (by simp [o,oracle,eqRight])
  have path := IdentityForkDelayExample.delayed_reached
  have left := IdentityForkDelayExample.delayed_recognized
  have choose : compareRequests IdentityForkDelayExample.both 22 23 = true := rightBit
  obtain ⟨_,before,_⟩ := (IdentityForkDelayExample.birth_reached compareRequests).labels
  have machine := (before.append (IdentityForkDelayExample.delay compareRequests choose)).steps
  have leftBit := (classified IdentityForkDelayExample.closed path left).2.2.2
  have eqLeft := (combined_answer provide IdentityForkDelayExample.closed machine).mpr
    ⟨Or.inr (Option.isSome_iff_exists.mpr ⟨_,left⟩),leftBit⟩
  have answer : o IdentityForkDelayExample.delayed 18 19 = true := by simp [o,oracle,eqLeft]
  have live := IdentityForkDelayExample.delayed_active
  obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl (o _ 18 19))
  have edge := RefFire.fire (oracle := o) live rule
  obtain ⟨fs,start,len⟩ := (IdentityForkDelayExample.birth_reached o).labels
  refine ⟨_,_,edge,rfl,rfl,congrArg (actionOf .dupPos .dupNeg) answer,?_⟩
  have full := ((start.append delay).steps).snoc ⟨_,edge⟩
  simpa only [List.length_append,len] using full

end S8S10.PortOrigin.IdentityForkReplay
