import S8S10.OriginalD0CheckedProgress

/-! For obligation ②, the given physical halt pays for local firing
permissions along the fixed reference policy. It does not pay for
preservation of a source/readback certificate. -/
namespace S8S10.PortOrigin.OriginalD0HaltResidual

open Schedule (Trace Terminal Unlabelled)
open SourceTableSemantics (Fires)
open OriginalD0CheckedProgress (reader reports Remaining Preserves)
open CompleteKeyCheckedProgress (Certificate ReadSound)

/-- Only used under the original theorem's given public physical halt.
The semantic proof need not construct fresh D0 reports for its reference
extension. The oracle is the fixed original policy, not a new choice. -/
def NativeResidual (Nonfront : RefState → Nat → Prop) (A : Placement) (t : Term)
    (Cert : Certificate) : Prop :=
  ∀ {hs r}, Trace (Fires reader t) hs (refInit A t) r → Cert hs r →
    ¬ NoActivePair nativeSignature r.net → Remaining Nonfront r →
    ∃ gs s, gs ≠ [] ∧ Trace (RefFire (CompleteKeyDecisions.fixed reports A t)) gs r s ∧
      (Trace (Fires reader t) gs r s → Cert (hs ++ gs) s)

theorem public_extension (closed : t.Closed)
    (full : Trace (Fires reader t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net)
    (pre : Trace (Fires reader t) hs (refInit A t) r)
    (native : Trace (RefFire (CompleteKeyDecisions.fixed reports A t)) gs r s) :
    Trace (Fires reader t) gs r s := by
  have wf := reference_compiled_wellFormed (A := A) (o := fun _ _ _ => false) closed
    (Schedule.Steps.nil (s := refInit A t))
  exact (SourceAllowedRuns.AgreesFrom.traces
    (CompleteKeyTerminalSchedules.agrees (OriginalD0CheckedProgress.coherent t)
      wf full halt) pre.steps).mp native

theorem residual_progress (closed : t.Closed)
    (full : Trace (Fires reader t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net)
    (extend : NativeResidual Nonfront A t Cert) :
    OriginalD0CheckedProgress.ResidualProgress Nonfront A t Cert := by
  intro hs r pre cert moving remaining
  have active : ¬ NoActivePair nativeSignature r.net := by
    intro stopped
    apply moving
    intro s bare
    obtain ⟨f,⟨⟨oracle,edge⟩,_⟩⟩ := bare
    cases edge with
    | fire hit _ => exact stopped _ _ _ _ hit
  obtain ⟨gs,s,positive,native,next⟩ := extend pre cert active remaining
  have publicRun := public_extension closed full halt pre native
  exact ⟨gs,s,positive,publicRun,next publicRun⟩

theorem ordinary_sound (closed : t.Closed)
    (full : Trace (Fires reader t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net) (ordinary : ReadsRoot z.net v)
    (initial : Cert [] (refInit A t)) (keep : Preserves Nonfront A t Cert)
    (extend : NativeResidual Nonfront A t Cert) (sound : ReadSound reports A t Cert) :
    Quot.mk Term.Beta t = Quot.mk Term.Beta v :=
  OriginalD0CheckedProgress.ordinary_sound closed full halt ordinary initial keep
    (residual_progress closed full halt extend) sound

end S8S10.PortOrigin.OriginalD0HaltResidual
