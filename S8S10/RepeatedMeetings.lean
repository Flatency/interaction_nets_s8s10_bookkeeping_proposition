import S8S10.RepeatedTrace
import S8S10.RepeatedSource
import S8S10.PortOriginLineage

namespace S8S10.PortOrigin.RepeatedMeetings

open RepeatedSource (inputI siteF siteX)

def input : Lineage.Input :=
  ⟨RepeatedSource.source, .port 0 0, RepeatedTrace.initial.net,
   RepeatedSource.realRows.filter (fun row => row.origin == inputI)⟩

/-- Each entry selects a positive and negative principal. The replay determines
the patch from the source rows and the current port provenance. -/
def script (alternate : Bool) : List (Nat × Nat) :=
  let prefixMoves := if alternate then RepeatedTrace.alternateMoves else RepeatedTrace.canonicalMoves
  let tail := if alternate then
    [(28,29),(32,15),(40,37),(41,36),(3,0),(4,42),(5,43),(41,45),(49,46),
     (22,48),(30,53),(26,38),(23,51),(31,59),(27,39)]
  else
    [(32,33),(28,15),(41,36),(40,37),(3,0),(4,42),(5,43),(41,45),(49,46),
     (23,51),(27,53),(31,39),(22,48),(26,59),(30,38)]
  prefixMoves.map (fun m => (m.i,m.j)) ++ tail

def endpoint (alternate : Bool) : Lineage.State :=
  (Lineage.replay input (script alternate)).getD default

/-- Local node addresses at the two simultaneously enabled meetings, indexed
by the original f occurrence. The reversed execution allocates in reverse order. -/
def copyBase (alternate call : Bool) : Nat := if alternate == call then 61 else 55
def pos (alternate call : Bool) := copyBase alternate call + 2
def neg (alternate call : Bool) := copyBase alternate call + 3

private instance (g : Net Tag) (i j : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g i j a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

/-- Follow the actual edges at both sides of a residual I and at its principal.
The principal points to the function/argument socket of this call's copied x x. -/
def Geometry (alternate call branch : Bool) : Prop :=
  let g := (endpoint alternate).ref.net
  let copy := copyBase alternate call + branch.toNat
  let k := branch.toNat + 1
  g.nodes.lookup copy = some .lam ∧
  Readback.mate g (.port (pos alternate call) k) = some (.port copy 1) ∧
  Readback.mate g (.port (neg alternate call) k) = some (.port copy 2) ∧
  Readback.mate g (.port copy 0) = some (.port (34 + call.toNat) (RepeatedTrace.useSlot branch))

private instance (alt i j : Bool) : Decidable (Geometry alt i j) := by
  unfold Geometry
  infer_instance

def expected (side : LamSide) (call branch : Bool) : Lineage.Port :=
  ⟨⟨inputI,[siteF call]⟩,side,⟨siteX branch,[siteF call]⟩⟩

def recordedAnswers (s : Lineage.State) : List (Nat × Nat × Bool) :=
  s.ref.past.reverse.filterMap fun f =>
    f.action.pairing.map fun d => (f.positiveId,f.negativeId,d)

/-- These are observations of earlier source-justified fan decisions.
The two forward scripts above carry only node addresses. -/
def earlierAnswers (alternate : Bool) : List (Nat × Nat × Bool) :=
  if alternate then [(28,29,true),(32,15,false),(40,37,true),(41,36,true)]
  else [(32,33,true),(28,15,false),(41,36,true),(40,37,true)]

private def Checked (alt : Bool) : Prop :=
  (Lineage.replay input (script alt)).isSome = true ∧
  (endpoint alt).ref.net.WellFormed nativeSignature [.neg] ∧
  recordedAnswers (endpoint alt) = earlierAnswers alt ∧
  ∀ i : Bool,
    ActiveAt nativeSignature (endpoint alt).ref.net (pos alt i) (neg alt i) .dupPos .dupNeg ∧
    ∀ j : Bool, Geometry alt i j ∧
      Lineage.atPort input (endpoint alt) (pos alt i) j = some (expected .binder i j) ∧
      Lineage.atPort input (endpoint alt) (neg alt i) j = some (expected .body i j)

private instance (alt : Bool) : Decidable (Checked alt) := by
  unfold Checked
  infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked (alt : Bool) : Checked alt := by cases alt <;> decide +kernel

theorem replayed (alt : Bool) : Lineage.replay input (script alt) = some (endpoint alt) := by
  have ok := (checked alt).1
  cases h : Lineage.replay input (script alt) with
  | none => simp [h] at ok
  | some s => simp [endpoint,h]

theorem reachable (alt : Bool) :
    Schedule.Steps (RefStep (Lineage.oracle input)) 23 RepeatedTrace.initial (endpoint alt).ref := by
  have steps := Lineage.replay_sound (replayed alt)
  cases alt <;> exact steps

theorem justified (alt : Bool) :
    Schedule.Steps (Lineage.Justified input) 23 RepeatedTrace.initial (endpoint alt).ref := by
  have steps := Lineage.replay_justified (replayed alt)
  cases alt <;> exact steps

theorem wellFormed (alt : Bool) : (endpoint alt).ref.net.WellFormed nativeSignature [.neg] :=
  (checked alt).2.1

theorem earlier_decisions (alt : Bool) : recordedAnswers (endpoint alt) = earlierAnswers alt :=
  (checked alt).2.2.1

theorem active (alt i : Bool) :
    ActiveAt nativeSignature (endpoint alt).ref.net (pos alt i) (neg alt i) .dupPos .dupNeg :=
  ((checked alt).2.2.2 i).1

theorem geometry (alt i j : Bool) : Geometry alt i j :=
  (((checked alt).2.2.2 i).2 j).1

theorem ports (alt i j : Bool) :
    Lineage.atPort input (endpoint alt) (pos alt i) j = some (expected .binder i j) ∧
    Lineage.atPort input (endpoint alt) (neg alt i) j = some (expected .body i j) :=
  (((checked alt).2.2.2 i).2 j).2

end S8S10.PortOrigin.RepeatedMeetings
