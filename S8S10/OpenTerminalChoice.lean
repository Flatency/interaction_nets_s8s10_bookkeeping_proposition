import S8S10.DemandTerminal
import S8S10.PortOriginTrace

namespace S8S10.PortOrigin.OpenTerminalChoice

open Trace (openStart openMeet Move runScript scriptOK)

/-- The variable underneath the inner lambda now refers to the outer
    binder. Both this term and the correct answer are closed beta NFs. -/
def captured : Term := .lam (.app (.var 0) (.lam (.var 1)))
def intended : Term := .lam (.app (.var 0) (.lam (.var 0)))

def afterAnn : RefState :=
  ⟨contract nativeSignature openMeet.net 18 23 .dupPos .dupNeg
    ((nativeRhs true .dupPos .dupNeg).getD default),
   ⟨openMeet.net,18,23,actionOf .dupPos .dupNeg true⟩ :: openMeet.past⟩

private def suffixMoves : List Move :=
  [⟨3,15,.lam,.nfrcNeg⟩, ⟨4,25,.lapp,.nfrcNeg⟩, ⟨5,26,.lapp,.app⟩, ⟨10,19,.lapp,.dupNeg⟩,
   ⟨16,28,.lam,.app⟩, ⟨20,33,.lam,.dupNeg⟩, ⟨21,32,.lam,.dupNeg⟩, ⟨22,13,.dupPos,.eraNeg⟩,
   ⟨24,37,.nfrcPos,.dupNeg⟩, ⟨30,29,.lapp,.app⟩, ⟨34,47,.lam,.app⟩, ⟨36,42,.dupPos,.eraNeg⟩,
   ⟨38,49,.lam,.eraNeg⟩, ⟨40,43,.dupPos,.eraNeg⟩, ⟨44,48,.nfrcPos,.app⟩, ⟨17,56,.lam,.nfrcNeg⟩,
   ⟨31,60,.lapp,.nfrcNeg⟩, ⟨35,61,.lam,.app⟩, ⟨39,50,.lam,.eraNeg⟩, ⟨45,62,.nfrcPos,.nfrcNeg⟩,
   ⟨51,53,.eraPos,.eraNeg⟩, ⟨57,27,.nfrcPos,.nfrcNeg⟩, ⟨59,41,.nfrcPos,.dupNeg⟩,
   ⟨63,54,.eraPos,.eraNeg⟩, ⟨65,52,.nfrcPos,.eraNeg⟩, ⟨66,64,.nfrcPos,.eraNeg⟩]

def finish := runScript afterAnn suffixMoves

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem source_nf : Source.openSource.NormalFormOf intended :=
  Term.normalizeFor_sound (fuel := 6) (by decide +kernel)

private theorem closed : Source.openSource.Closed :=
  (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)

/-- This execution constrains exactly one answer. The five preceding and
    twenty-six following interactions are all checked to be non-fan/fan. -/
theorem capture_path (o : Oracle) (ann : o openMeet 18 23 = true) :
    Schedule.Steps (RefStep o) 32 openStart finish ∧
    Schedule.Terminal (RefStep o) finish ∧ ReadsRoot finish.net captured := by
  have rhs : nativeRhs (o openMeet 18 23) .dupPos .dupNeg = some ((nativeRhs true .dupPos .dupNeg).getD default) := by
    rw [ann]; rfl
  have step := RefFire.fire (oracle := o) Trace.open_active rhs
  simp only [frameOf,ann] at step
  have start := (Trace.open_reachable o).snoc (show RefStep o openMeet afterAnn from ⟨_,step⟩)
  have rest := Trace.script_reachable o afterAnn suffixMoves (by decide +kernel)
  obtain ⟨xs,first,n⟩ := start.labels
  obtain ⟨ys,last,m⟩ := rest.labels
  have run := (first.append last).steps
  rw [List.length_append,n,m] at run
  exact ⟨run,(ReferenceCertificate.stopped_iff o finish).mp (by decide +kernel),
    ⟨8,by decide +kernel⟩⟩

theorem not_source_nf : ¬ Source.openSource.NormalFormOf captured :=
  fun nf => (by decide : intended ≠ captured) (source_nf.unique nf)

/-- Any oracle satisfying just the terminal soundness clause for this
    input must choose COMM at this particular reached occurrence. -/
theorem sound_requires_comm (o : Oracle)
    (sound : ∀ {k r}, Schedule.Steps (RefStep o) k openStart r → Schedule.Terminal (RefStep o) r →
      ∃ v, ReadsRoot r.net v ∧ Source.openSource.NormalFormOf v) :
    o openMeet 18 23 = false := by
  cases answer : o openMeet 18 23 with
  | false => rfl
  | true =>
    obtain ⟨run,halt,bad⟩ := capture_path o answer
    obtain ⟨v,read,nf⟩ := sound run halt
    exact False.elim (not_source_nf (read.unique bad ▸ nf))

theorem adequate_requires_comm (base : ReferenceAdequate meaning o) : o openMeet 18 23 = false :=
  sound_requires_comm o (fun run halt => base.sound (A := Source.openPlace) closed run halt)

end S8S10.PortOrigin.OpenTerminalChoice
