import S8S10.RepeatedBirthPorts
import S8S10.LineageRequestOrder

namespace S8S10.PortOrigin.RepeatedEveryPrefix
open RepeatedRecognition (birthKey callKey Exposes)
open RepeatedMeetings (input expected)

def OrderedKey (key : RepeatedRecognition.CopyKey) (slots : Branches Source.Addr) : Prop :=
  ∀ past n l q, (Lineage.history input past).lookup n = some l →
    l.request = some q → q.binder = key.binder → q.uses = slots

private def Resolved (r : RefState) : Prop :=
  ∀ {p n key slots}, OrderedKey key slots → birthKey r.past p n = some key → ∀ b,
    Lineage.atPort input ⟨r⟩ p b = some (key.port slots .binder b) ∧
    Lineage.atPort input ⟨r⟩ n b = some (key.port slots .body b)

private theorem advance (step : RefFire o r f u) (support : Lineage.Supported input r)
    (before : Resolved r) : Resolved u := by
  have past : u.past = f :: r.past := by cases step; rfl
  have net : f.before = r.net := by cases step; rfl
  intro p n copyKey slots ordered key b
  rw [past, birthKey] at key
  split at key
  · rename_i birth
    exact RepeatedRecognition.ports_at_key_birth step support birth key (ordered _ _) b
  · split at key
    · rename_i alive
      obtain ⟨pm,nm,px,py,nx,ny⟩ := alive
      rw [net] at pm nm
      rw [Lineage.atPort_after_other step pm px py, Lineage.atPort_after_other step nm nx ny]
      exact before ordered key b
    · contradiction

private theorem along (pre : Schedule.Steps (RefStep o) k r u) :
    Lineage.Supported input r → Resolved r → Resolved u := by
  induction pre with
  | nil => exact fun _ h => h
  | cons edge _ ih =>
    obtain ⟨_, step⟩ := edge
    exact fun support h => ih (Lineage.supported_step support step) (advance step support h)

theorem key_ports (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (ordered : OrderedKey key slots) (hit : birthKey r.past p n = some key) (b : Bool) :
    Lineage.atPort input ⟨r⟩ p b = some (key.port slots .binder b) ∧
    Lineage.atPort input ⟨r⟩ n b = some (key.port slots .body b) := by
  have start : Resolved RepeatedTrace.initial := by intro _ _ _ _ _ h; contradiction
  exact along pre (Lineage.supported_initial input) start ordered hit b

/-- Every finite reference prefix exposing the designated call's meeting
    recovers the same four ports. The prefix may use any scheduler or oracle. -/
theorem ports (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (seen : Exposes r p n i) (b : Bool) :
    Lineage.atPort input ⟨r⟩ p b = some (expected .binder i b) ∧
    Lineage.atPort input ⟨r⟩ n b = some (expected .body i b) := by
  have ordered : OrderedKey (callKey i) ⟨RepeatedSource.siteX false, RepeatedSource.siteX true⟩ :=
    fun past _ _ _ hit req eq => RepeatedMeetings.history_request_uses past hit req
      (congrArg Development.Mark.origin eq)
  have h := key_ports pre ordered seen.2 b
  cases b <;> exact h

end S8S10.PortOrigin.RepeatedEveryPrefix
