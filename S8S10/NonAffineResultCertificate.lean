import S8S10.AmbientResultCertificate
import S8S10.NonAffinePublicIdentity

namespace S8S10.PortOrigin.NonAffineResultCertificate

open IncompatibleSourceWindows (source closed)
open NonAffineIdentityReadback (identity)
open FiniteSourceHistory (initial run)
open FinitePublicCoverage (audit_of_base)
open FrontCopyFanHistory (compareRequests)
open PublicPrefixReplay (Observers)

/-- Reduce the argument to I, substitute it for the two occurrences of x,
    then contract I I. The certificate is shared by every placement. -/
def betaSteps : List Source.Addr := [[.arg],[],[]]

theorem verify_all (sound : SourceWindowExtension.Sound q) (v : Observers) (A : Placement) :
    AmbientResultCertificate.certify q v 0 15 0 betaSteps A source = some identity := by
  obtain ⟨bound,all⟩ := FiniteCoverageExample.placement_coverage A
  have before : NativeCoverageTree.Covered (PublicPrefixReplay.base v) compareRequests (refInit A source) := by
    intro k r p n pre live
    rw [PublicPrefixReplay.base_eq v FiniteCoverageExample.observers closed pre]
    exact all pre live
  have audit := audit_of_base sound closed (NativeCoverageTree.check_iff.mpr ⟨bound,before⟩)
  obtain ⟨r,done_,_,_,root⟩ := NonAffineIdentityReadback.driver A
  obtain ⟨⟨_,_,path⟩,halt⟩ := ReferenceDriver.sound done_
  have reads : AmbientResultCertificate.readAt r 0 = some identity := by
    simp [AmbientResultCertificate.readAt,(Readback.graphRoot_spec (graphOf r.net) identity).mp root]
  have legal : ∃ u, run (initial source) betaSteps = some u ∧ u.erase = identity := ⟨_,rfl,rfl⟩
  obtain ⟨u,pathβ,erase⟩ := legal
  have verified := AmbientResultCertificate.verify_of_read closed path halt reads pathβ erase rfl
  simp [AmbientResultCertificate.certify,audit,guard,done_,verified]

/-- No supplementary lookup, potential source normal form, or fan answer
    is required to run this instance of the checker. -/
theorem certificate (v : Observers) (A : Placement) :
    AmbientResultCertificate.certify (fun _ _ _ => none) v 0 15 0 betaSteps A source = some identity :=
  verify_all (q := fun _ _ _ => none) (fun _ _ _ hit => by contradiction) v A

end S8S10.PortOrigin.NonAffineResultCertificate
