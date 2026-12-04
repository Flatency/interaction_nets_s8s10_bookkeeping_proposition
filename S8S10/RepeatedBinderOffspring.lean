import S8S10.RepeatedBinderPorts
import S8S10.NativeCommOrigin

namespace S8S10.PortOrigin.RepeatedBinderOffspring

open RepeatedBinderPorts (fBinder xBinder)
open RepeatedEveryPrefix (sourceInput)
open RepeatedSource (siteF siteX)
open RepeatedRecognition (callKey)

def copiedFork (i : Bool) : Lineage.Request :=
  ⟨(callKey i).binder, ⟨siteX false, siteX true⟩⟩

def originalFront : Lineage.Request :=
  ⟨fBinder, ⟨siteF false, siteF true⟩⟩

private theorem comm_inputs (hm : RepeatedBinderPorts.matches r p n = true) :
    ((Lineage.history sourceInput r.past).lookup p).bind Lineage.Label.request = some originalFront ∧
    (Lineage.history sourceInput r.past).lookup n = some (.fork ⟨xBinder, ⟨siteX false, siteX true⟩⟩) := by
  obtain ⟨_,_,hp,hn,rfl,rfl⟩ := RepeatedBinderPorts.requests hm
  exact ⟨by rw [hp]; rfl, hn⟩

-- Preserve the reachable-run interface used by the existing witnesses.
set_option linter.unusedSectionVars false
variable (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
include pre

/-- The COMM patch makes one copy of the original x fork for each f use.
    Its new binder is the parent binder used by that call's later I spread.
    The two unanchored fronts propagate the original f request. -/
theorem offspring (step : RefFire o' r f u)
    (hm : RepeatedBinderPorts.matches r f.positiveId f.negativeId = true)
    (comm : f.action = actionOf .dupPos .dupNeg false) (i : Bool) :
    (Lineage.history sourceInput u.past).lookup (f.before.nextId + i.toNat) =
      some (.fork (copiedFork i)) ∧
    (Lineage.history sourceInput u.past).lookup (f.before.nextId + (2 + i.toNat)) =
      some (.front originalFront none) := by
  obtain ⟨hp,hn⟩ := comm_inputs hm
  have labels := NativeCommOrigin.offspring step comm hp hn i
  cases i <;> exact labels

/-- Read both ordered auxiliary slots of the new fork and front. The fork's
    request marks are precisely the marked uses of x at the inner β event. -/
theorem offspring_branches (step : RefFire o' r f u)
    (hm : RepeatedBinderPorts.matches r f.positiveId f.negativeId = true)
    (comm : f.action = actionOf .dupPos .dupNeg false) (i j : Bool) :
    let branch := fun (id : Nat) (b : Bool) =>
      (((Lineage.history sourceInput u.past).lookup id).bind Lineage.Label.request).map (·.branch b)
    branch (f.before.nextId + i.toNat) j = RepeatedSource.useMark i j ∧
    branch (f.before.nextId + (2 + j.toNat)) i = some ⟨siteF i, []⟩ := by
  obtain ⟨hp,hn⟩ := comm_inputs hm
  have marks := NativeCommOrigin.fork_branches step comm hp hn i j
  have use := (RepeatedSource.dynamic_origins i j).2.1
  dsimp only
  rw [use]
  cases i <;> cases j <;> exact marks

end S8S10.PortOrigin.RepeatedBinderOffspring
