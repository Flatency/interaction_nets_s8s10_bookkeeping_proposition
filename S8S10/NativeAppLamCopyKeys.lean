import S8S10.NativeAppLamCopyPorts
import S8S10.NativeAppCopyKeys
import S8S10.NativeLamCopyKeys

/-! Actual producer inheritance when the negative front born by APP-copy
is consumed by the next LAM-copy. The old positive result front survives
by tag uniqueness, and both new lambda fronts inherit the same producer
key. No public same-key report or stack-head condition is assumed. -/
namespace S8S10.PortOrigin.NativeAppLamCopyKeys

open NativeAppCopyPorts (appCopy)
open NativeLamCopyPorts (lambdaCopy)
open NativeRetainedFanNames (labelKey)

/-- The positive result front born by an actual APP-copy retains its key
through the next LAM-copy. Its distinct tag supplies both survival guards;
this statement does not even require the second copy to use its sibling. -/
theorem result_key_survives (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) :
    labelKey v (fa.before.nextId + 3) .dupPos =
      labelKey u (fa.before.nextId + 3) .dupPos := by
  have away := (NativeAppLamCopyPorts.no_collisions appFire appAct lamFire lamAct wf false).2
  have label := (NativeAppCopyPorts.installed_labels appFire appAct wf false).2.2
  exact NativeRetainedFanNames.labelKey_survives lamFire
    (PassiveReadNormal.label_live label) away.1 away.2

/-- At a closed compiled prefix, the APP result front and the two newborn
lambda fronts all carry the actual moving APP parent's retained key. The
only connection premise names the negative front consumed by LAM-copy.
These are exact Option-key equalities, including the absent-key case. -/
theorem front_keys_of_steps (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (contact : fl.negativeId = fa.before.nextId + 2) :
    labelKey v (fa.before.nextId + 3) .dupPos = labelKey r fa.positiveId .dupPos ∧
    labelKey v (fl.before.nextId + 2) .dupPos = labelKey r fa.positiveId .dupPos ∧
    labelKey v (fl.before.nextId + 3) .dupNeg = labelKey r fa.positiveId .dupPos := by
  obtain ⟨appNeg,appPos⟩ := NativeAppCopyKeys.front_keys_of_steps closed pre appFire appAct
  obtain ⟨lamPos,lamNeg⟩ := NativeLamCopyKeys.front_keys_of_steps closed
    (pre.snoc ⟨fa,appFire⟩) lamFire lamAct
  rw [contact] at lamPos lamNeg
  exact ⟨(result_key_survives appFire appAct lamFire lamAct
      (reference_compiled_wellFormed closed pre)).trans appPos,
    lamPos.trans appNeg,lamNeg.trans appNeg⟩

/-- The positive pop front and the new negative body push front use the
same real producer key after these two actual firings. Neither a selected
branch nor successful evaluation is needed to establish this equality. -/
theorem restoring_pair_of_steps (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (contact : fl.negativeId = fa.before.nextId + 2) :
    labelKey v (fl.before.nextId + 3) .dupNeg =
      labelKey v (fa.before.nextId + 3) .dupPos := by
  obtain ⟨result,_,body⟩ := front_keys_of_steps closed pre appFire appAct lamFire lamAct contact
  exact body.trans result.symm

/-- If the real moving parent has a decoded name, that same name labels
all three fronts. The name premise concerns the actual parent only. -/
theorem front_keys_some_of_steps (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (contact : fl.negativeId = fa.before.nextId + 2)
    (named : labelKey r fa.positiveId .dupPos = some q) :
    labelKey v (fa.before.nextId + 3) .dupPos = some q ∧
    labelKey v (fl.before.nextId + 2) .dupPos = some q ∧
    labelKey v (fl.before.nextId + 3) .dupNeg = some q := by
  simpa only [named] using
    front_keys_of_steps closed pre appFire appAct lamFire lamAct contact

end S8S10.PortOrigin.NativeAppLamCopyKeys
