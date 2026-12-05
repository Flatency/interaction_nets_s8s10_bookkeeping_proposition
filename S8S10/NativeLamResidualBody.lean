import S8S10.NativeLamRequestCut
import S8S10.NativeLamFanBodyRead

/-! Complete ordinary body transfer from the actual residual context after the
first request, without requiring a marked first-prefix or restoring a prior
stack. Existing relational proofs perform all reader induction. -/
namespace S8S10.PortOrigin.NativeLamResidualBody
open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open FanContext (push)

/-- A whole ordinary finite body tree is an immediate non-identity
structural subclass. Its leaf head follows from the actual request push,
independently of what happened to the stack on the earlier prefix. -/
theorem ordinary_body_at_cut
    (cut : NativeLamRequestCut.Cut r f p owners word z)
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (tree : NativeLamBodyTreeRead.BodyTree r f (.port f.positiveId 2))
    (resident : NativeLamIdentityRead.ResidentEnv r.net p.env)
    (hit : rawRead r.net (labelKey r) fuel cut.point.env
      cut.point.cursor.2 cut.point.cursor.1 = some term) :
    ∃ newFuel, rawRead u.net (labelKey u) newFuel cut.point.env
      cut.point.cursor.2 cut.point.cursor.1 = some term := by
  have selected : ∃ tail,
      (push (labelKey r f.negativeId .dupNeg) cut.branch cut.point.cursor.2)
        (labelKey r f.negativeId .dupNeg) = cut.branch::tail := by
    exact ⟨cut.point.cursor.2 (labelKey r f.negativeId .dupNeg),by simp [push]⟩
  have body := NativeLamFanBodyRead.Body.of_tree tree selected
  exact (NativeLamFanBodyRead.iff_readable closed pre edge act body
    (PassiveReadNormal.mate_wire cut.mate) cut.away cut.fresh
    (NativeLamIdentityRead.new_owner_fresh edge act
      (cut.prefixPath.resident_env resident) cut.branch)).mp ⟨fuel,hit⟩

/-- Success of the original old start supplies success at the extracted
cut. A complete ordinary body read then transfers there, including both
application children; no target read or cut-prefix restoration is assumed. -/
theorem ordinary_body_from_path
    (cut : NativeLamRequestCut.Cut r f p owners word z)
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (tree : NativeLamBodyTreeRead.BodyTree r f (.port f.positiveId 2))
    (resident : NativeLamIdentityRead.ResidentEnv r.net p.env)
    (hit : NativeRelationalRead.read (NativeBalancedFanRead.rawMove r.net (labelKey r))
      fuel p = some term) :
    ∃ value oldFuel newFuel,
      rawRead r.net (labelKey r) oldFuel cut.point.env
        cut.point.cursor.2 cut.point.cursor.1 = some value ∧
      rawRead u.net (labelKey u) newFuel cut.point.env
        cut.point.cursor.2 cut.point.cursor.1 = some value := by
  obtain ⟨oldFuel,value,seen⟩ := cut.prefixPath.forget.forget.readable hit
  obtain ⟨newFuel,there⟩ := ordinary_body_at_cut cut closed pre edge act tree resident seen
  exact ⟨value,oldFuel,newFuel,seen,there⟩

end S8S10.PortOrigin.NativeLamResidualBody
