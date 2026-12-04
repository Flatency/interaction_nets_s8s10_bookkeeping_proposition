import S8S10.OpenFirstTerminalTransport
import S8S10.OpenHistoryMeeting

namespace S8S10.PortOrigin.OpenFirstTerminalChoice

open Trace (openStart)
open OpenTerminalChoice (captured)

/-- From every first exposure on this compilation, ANN admits a continuation
    to the wrong closed normal form with no further fan decisions. -/
theorem capture_path (o : Oracle) (pre : Schedule.Steps (RefStep o) n openStart r)
    (first : Trace.NoEarlierFan r) (pair : ActiveAt nativeSignature r.net i j .dupPos .dupNeg)
    (answer : o r i j = true) :
    ∃ k t, Schedule.Steps (RefStep o) (k+1) r t ∧ Schedule.Terminal (RefStep o) t ∧ ReadsRoot t.net captured := by
  obtain ⟨fs,t,allRuns,_,_,read,_⟩ := OpenFirstTerminalTransport.first_choice pre first pair
  obtain ⟨suffix,halt⟩ := allRuns o
  exact ⟨fs.length,t,.cons ⟨_,OpenFirstTerminalTransport.fire_ann pair answer⟩ suffix.steps,halt,read⟩

/-- Global terminal soundness on this source forces COMM at every first
    occurrence, for arbitrary scheduling and history-sensitive fan oracles. -/
theorem sound_requires_comm (o : Oracle)
    (sound : ∀ {k t}, Schedule.Steps (RefStep o) k openStart t → Schedule.Terminal (RefStep o) t →
      ∃ v, ReadsRoot t.net v ∧ Source.openSource.NormalFormOf v)
    (pre : Schedule.Steps (RefStep o) n openStart r) (first : Trace.NoEarlierFan r)
    (pair : ActiveAt nativeSignature r.net i j .dupPos .dupNeg) : o r i j = false := by
  cases answer : o r i j with
  | false => rfl
  | true =>
    obtain ⟨_,t,path,halt,bad⟩ := capture_path o pre first pair answer
    obtain ⟨_,left,_⟩ := pre.labels
    obtain ⟨_,right,_⟩ := path.labels
    obtain ⟨v,read,nf⟩ := sound (left.append right).steps halt
    exact False.elim (OpenTerminalChoice.not_source_nf (read.unique bad ▸ nf))

theorem adequate_requires_comm (base : ReferenceAdequate meaning o)
    (pre : Schedule.Steps (RefStep o) n openStart r) (first : Trace.NoEarlierFan r)
    (pair : ActiveAt nativeSignature r.net i j .dupPos .dupNeg) : o r i j = false :=
  sound_requires_comm o (fun run halt => base.sound (A := Source.openPlace)
    ((no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)) run halt) pre first pair

/-- On every exposed finite source history, terminal soundness alone forces
    the very rule that preserves the bindings reconstructed at all four ports. -/
theorem sound_preserves_sources (o : Oracle)
    (sound : ∀ {k t}, Schedule.Steps (RefStep o) k openStart t → Schedule.Terminal (RefStep o) t →
      ∃ v, ReadsRoot t.net v ∧ Source.openSource.NormalFormOf v)
    (pre : Schedule.Steps (RefStep o) n openStart r) (first : Trace.NoEarlierFan r)
    (pair : ActiveAt nativeSignature r.net i j .dupPos .dupNeg) (seen : OpenLocalHistory.Exposes moves) :
    PreservesBinding (OpenHistoryMeeting.binding moves r i j) (o r i j) :=
  (OpenHistoryMeeting.requires_comm pre first pair seen _).mpr (sound_requires_comm o sound pre first pair)

end S8S10.PortOrigin.OpenFirstTerminalChoice
