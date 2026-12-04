import S8S10.NativeKeyedReadCore

/-! The semantic action of passing through a same-key fan pair. This module
does not use producer-key equality as a criterion for firing ANN. -/
namespace S8S10.PortOrigin.NativeAnnCorridor

open NativeBalancedFanRead (action rawMove rawRead decode)
open FanContext (Context push)

def slot (b : Bool) : Nat := if b then 2 else 1

theorem enter [DecidableEq K] (key : K) (b : Bool) (j : Nat) (ctx : Context K) :
    action (some (.dupNeg,key)) j (slot b) ctx = (.follow (.port j 0),push key b ctx) := by
  cases b <;> rfl

theorem exit [DecidableEq K] (key : K) (b : Bool) (i : Nat) (ctx : Context K) :
    action (some (.dupPos,key)) i 0 (push key b ctx) = (.follow (.port i (slot b)),ctx) := by
  have atKey : push key b ctx key = b :: ctx key := by simp [push]
  simp only [action,atKey,slot]
  congr 1
  funext k
  change (if k = key then ctx key else push key b ctx k) = ctx k
  by_cases h : k = key <;> simp [h,push]

/-- In the actual reader, a negative auxiliary entered at a retained sink
and its paired principal-principal link contribute exactly two follow
layers. Its continuation is the positive auxiliary of the same branch. -/
theorem raw_cross [DecidableEq K] {key : Nat → Tag → K}
    (entry : Readback.mate g e = some (.port j (slot b)))
    (principal : Readback.mate g (.port j 0) = some (.port i 0))
    (positive : Readback.label g i = some .dupPos)
    (negative : Readback.label g j = some .dupNeg)
    (same : key i .dupPos = key j .dupNeg)
    (fuel : Nat) (env : List Nat) (ctx : Context K) :
    rawRead g key (fuel+2) env ctx e = rawRead g key fuel env ctx (.port i (slot b)) := by
  have first : rawMove g key e ctx = (.follow (.port j 0),push (key j .dupNeg) b ctx) := by
    simpa only [rawMove,entry,negative,Option.map_some] using enter (key j .dupNeg) b j ctx
  have second : rawMove g key (.port j 0) (push (key j .dupNeg) b ctx) =
      (.follow (.port i (slot b)),ctx) := by
    simpa only [rawMove,principal,positive,Option.map_some,same] using exit (key j .dupNeg) b i ctx
  change NativeBalancedFanRead.decode (rawMove g key) fuel.succ.succ env ctx e = _
  simp only [NativeBalancedFanRead.decode.eq_2,first,second]

/-- With one crossed internal auxiliary wire the old traversal crosses
both branches. It still restores the incoming context exactly. -/
theorem raw_cross_two [DecidableEq K] {key : Nat → Tag → K}
    (entry : Readback.mate g e = some (.port j (slot b)))
    (internal : Readback.mate g (.port i (slot b)) = some (.port j (slot !b)))
    (principal : Readback.mate g (.port j 0) = some (.port i 0))
    (positive : Readback.label g i = some .dupPos)
    (negative : Readback.label g j = some .dupNeg)
    (same : key i .dupPos = key j .dupNeg)
    (fuel : Nat) (env : List Nat) (ctx : Context K) :
    rawRead g key (fuel+4) env ctx e = rawRead g key fuel env ctx (.port i (slot !b)) := by
  exact (raw_cross entry principal positive negative same (fuel+2) env ctx).trans
    (raw_cross internal principal positive negative same fuel env ctx)

/-- A concrete installed wire supplies the same *next reader layer* as
continuing at the old fan's exit. This works for a syntax or fan layer;
the latter must have the same retained key. Recursive agreement on the
rest of the net is not a premise or conclusion of this local result. -/
theorem installed_layer [DecidableEq K] {key oldKey : Nat → Tag → K}
    (before : Readback.mate g exitPort = some (.port n s))
    (after : Readback.mate h e = some (.port n s))
    (oldLabel : Readback.label g n = some tag) (newLabel : Readback.label h n = some tag)
    (same : oldKey n tag = key n tag) (ctx : Context K) :
    rawMove g oldKey exitPort ctx = rawMove h key e ctx := by
  simp only [rawMove,before,after,oldLabel,newLabel,Option.map_some,same]

namespace CrossedWitness

def old : Net Tag := ⟨[(1,.dupPos),(2,.dupNeg),(3,.lam)],
  [(.pin 0,.port 2 1),(.port 1 0,.port 2 0),(.port 1 1,.port 2 2),
   (.port 1 2,.port 3 0),(.port 3 1,.port 3 2)]⟩

def new : Net Tag :=
  contract nativeSignature old 1 2 .dupPos .dupNeg
    ((nativeRhs true .dupPos .dupNeg).getD default)

theorem well_formed : old.WellFormed nativeSignature [.neg] := by
  unfold Net.WellFormed
  decide +kernel

theorem active : ActiveAt nativeSignature old 1 2 .dupPos .dupNeg := by
  unfold ActiveAt Net.HasWire
  decide +kernel

theorem installed : Readback.mate new (.pin 0) = some (.port 3 0) := rfl

private def sameKey (_ : Nat) (_ : Tag) : Unit := ()

/-- An actual native ANN eliminates the two old crossings in the open
branch, preserving the root read for every incoming branch stack. -/
theorem reads (ctx : Context Unit) :
    rawRead old sameKey 6 [] ctx (.pin 0) = some (.lam (.var 0)) ∧
    rawRead new sameKey 2 [] ctx (.pin 0) = some (.lam (.var 0)) := by
  refine ⟨?_,rfl⟩
  exact (raw_cross_two (g := old) (key := sameKey) (i := 1) (j := 2) (b := false)
    rfl rfl rfl rfl rfl rfl 2 [] ctx).trans (by rfl)

end CrossedWitness

end S8S10.PortOrigin.NativeAnnCorridor
