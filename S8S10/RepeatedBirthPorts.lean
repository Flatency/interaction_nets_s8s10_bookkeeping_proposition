import S8S10.RepeatedRecognition
import S8S10.LineageSquare
import S8S10.NativeLamOrigin

namespace S8S10.PortOrigin.RepeatedRecognition
open Lineage (Request Label)
open RepeatedMeetings (input expected)
open RepeatedSource (siteF siteX)

private theorem parent_data (h : parents past f = some key) :
    ∃ l q, (Lineage.history input past).lookup f.positiveId = some (.syntax key.object) ∧
      (Lineage.history input past).lookup f.negativeId = some l ∧
      l.request = some q ∧ q.binder = key.binder := by
  unfold parents at h
  obtain ⟨lp, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases lp with
  | «syntax» obj =>
    obtain ⟨l, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨l,q,hp,hn,hq,rfl⟩
  | fork | front => contradiction

def CopyKey.port (key : CopyKey) (uses : Branches Source.Addr) (side : LamSide) (b : Bool) :
    Lineage.Port := ⟨key.object, side, (⟨key.binder, uses⟩ : Request).branch b⟩

set_option linter.unusedVariables false in
/-- Only the input-fork ordering invariant is required in addition to the
    two parent marks. The local native RHS determines the sides and slots.
    The support parameter is retained for existing callers. -/
theorem ports_at_key_birth (step : RefFire o r f u) (support : Lineage.Supported input r)
    (birth : atBirth f p n) (key : parents r.past f = some copyKey)
    (ordered : ∀ l q, (Lineage.history input r.past).lookup f.negativeId = some l →
      l.request = some q → q.binder = copyKey.binder →
      q.uses = slots) (b : Bool) :
    Lineage.atPort input ⟨u⟩ p b = some (copyKey.port slots .binder b) ∧
    Lineage.atPort input ⟨u⟩ n b = some (copyKey.port slots .body b) := by
  obtain ⟨l,q,hp,hn,hq,hb⟩ := parent_data key
  have uses := ordered l q hn hq hb
  obtain ⟨ha, ht, rfl, rfl⟩ := atBirth_layout.mp birth
  have binder := NativeLamOrigin.front_port step ha ht hp hn hq .binder b
  have body := NativeLamOrigin.front_port step ha ht hp hn hq .body b
  simpa [CopyKey.port, Request.branch, hb, uses] using And.intro binder body

theorem ports_at_birth (step : RefFire o r f u) (support : Lineage.Supported input r)
    (birth : atBirth f p n) (key : parents r.past f = some (callKey i))
    (ordered : ∀ l q, (Lineage.history input r.past).lookup f.negativeId = some l →
      l.request = some q → q.binder = (callKey i).binder →
      q.uses = ⟨siteX false, siteX true⟩) (b : Bool) :
    Lineage.atPort input ⟨u⟩ p b = some (expected .binder i b) ∧
    Lineage.atPort input ⟨u⟩ n b = some (expected .body i b) := by
  have h := ports_at_key_birth step support birth key ordered b
  cases b <;> exact h

end S8S10.PortOrigin.RepeatedRecognition
