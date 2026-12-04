import S8S10.NativeKeyedReadCore
import S8S10.NativeAnnLastWitness
import S8S10.NativeRetainedFanNamesCore
import S8S10.NativeAnnLastTransfer

namespace S8S10.PortOrigin.NativeAnnLastRetained
open NativeAnnLastWitness NativeBalancedFanRead

inductive Checkpoint where | beta | copy | leftBeta | rightBeta | ann
  deriving DecidableEq

def state : Checkpoint → RefState
  | .beta => s1 | .copy => s2 | .leftBeta => s3 | .rightBeta => s4 | .ann => s5

def value : Checkpoint → Term
  | .beta | .copy => afterFirstSource | .leftBeta => afterLeftSource | .rightBeta | .ann => target

/-- This is the original compiled x-binder fork, recovered from the actual
retained producer histories; it is not an assigned constant runtime key. -/
def originKey : LampingReadbackConstruction.ForkKey :=
  .input (.site [.body,.body,.body,.fn] (.fork []))

theorem keys (phase : Phase) :
    NativeRetainedFanNames.labelKey (waiting phase) 14 .dupPos = some originKey ∧
    NativeRetainedFanNames.labelKey (waiting phase) 15 .dupNeg = some originKey := by
  cases phase <;> decide +kernel

/-- The public projection's actual key function is used on every visited node.
The three internal states still fail ordinary readback at every fuel. -/
theorem checkpoints (c : Checkpoint) :
    rawRead (state c).net (NativeRetainedFanNames.labelKey (state c))
      40 [] (fun _ => []) (.pin 0) = some (value c) := by
  cases c <;> decide +kernel

theorem initial_read :
    rawRead s0.net (NativeRetainedFanNames.labelKey s0)
      40 [] (fun _ => []) (.pin 0) = some source := by decide +kernel

/-- Source reductions are independent of the reader and the pairing oracle. -/
theorem source_reduces (c : Checkpoint) : source.Reduces (value c) := by
  cases c
  · exact .step source_first (.refl _)
  · exact .step source_first (.refl _)
  · exact .step source_first (.step source_left (.refl _))
  · exact .step source_first (.step source_left (.step source_right (.refl _)))
  · exact .step source_first (.step source_left (.step source_right (.refl _)))

private theorem conversion_of_reduces (path : Term.Reduces a b) :
    Quot.mk Term.Beta a = Quot.mk Term.Beta b := by
  induction path with
  | refl => rfl
  | step edge _ ih => exact (Quot.sound edge).trans ih

/-- Fixed checkpoints only; no claim about arbitrary admitted native prefixes. -/
theorem checkpoint_conversion (c : Checkpoint) :
    Quot.mk Term.Beta source = Quot.mk Term.Beta (value c) :=
  conversion_of_reduces (source_reduces c)

/-- Instantiate the whole-root transfer with the actual retained producer
keys. Agreement of the contacting pair follows from their recovered
nonempty common origin, not from assigning the same fixture key. -/
theorem ann_root_equiv (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    (∃ k, rawRead s4.net (NativeRetainedFanNames.labelKey s4) k [] ctx (.pin 0) = some t) ↔
    (∃ k, rawRead s5.net (NativeRetainedFanNames.labelKey s5) k [] ctx (.pin 0) = some t) := by
  have pair := keys .bothBetas
  exact NativeAnnLastTransfer.root_equiv (pair.1.trans pair.2.symm) ctx

end S8S10.PortOrigin.NativeAnnLastRetained
