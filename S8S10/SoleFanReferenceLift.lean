import S8S10.SoleFanPhysical
import S8S10.SoleFanTraceProjection

namespace S8S10.PortOrigin.SoleFanReferenceLift

open GroupedRequestMachine (Node Record erase init machine decorate)
open GroupedRequestOrigins (Label decision localNewborn)
open GroupedReferenceProjection (Framed Site)
open SoleFanAncestry (separate)

def AllSeparate (A : Placement) (t : Term) : Prop :=
  ∀ {fs raw}, Schedule.Trace Framed fs (init A t) raw → separate fs.reverse = true

private theorem has_request {p : Record} (h : SoleFanPhysical.recordKey p = some key) :
    ∃ q, p.bind Label.request = some q := by
  cases found : p.bind Label.request with
  | none => simp [SoleFanPhysical.recordKey,found] at h
  | some q => exact ⟨q,rfl⟩

/-- If a fan pair were enabled, the two actual records would yield a bit
    and appending its physical firing would violate the prefix hypothesis. -/
theorem no_active (all : AllSeparate A t) (pre : Schedule.Trace Framed fs (init A t) raw) :
    ¬ ActiveAt (cellSignature Record Empty) raw i j (.core .dupPos p) (.core .dupNeg n) := by
  intro pair
  have tracks := SoleFanPhysical.record_of_trace pre (all pre)
  obtain ⟨_,_,_,_,left⟩ := tracks i _ p pair.2.1 (.inl rfl)
  obtain ⟨_,_,_,_,right⟩ := tracks j _ n pair.2.2.1 (.inr rfl)
  obtain ⟨x,xp⟩ := has_request left
  obtain ⟨y,yn⟩ := has_request right
  let bit := x.owner == y.owner && x.cut == y.cut
  have choice : decision .dupPos .dupNeg p n = some bit := by simp [decision,xp,yn,bit]
  obtain ⟨rhs,patch⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl bit)
  let born := decorate rhs (fun s _ => localNewborn .dupPos .dupNeg p n rhs s)
  let site : Site := ⟨i,j,.core .dupPos p,.core .dupNeg n⟩
  let f : Frame := ⟨erase raw,i,j,actionOf .dupPos .dupNeg bit⟩
  let target := contract (cellSignature Record Empty) raw i j site.a site.b born
  have fire : Framed raw f target := by
    apply Framed.fire (s := site) (c := ⟨some f.action,managerCount born⟩) pair _ rfl
    simp [Site.fire,site,machine,GroupedRequestMachine.rule,choice,patch,f,born,target]
  have off := all (pre.append (.cons fire .nil))
  simp [separate,f,actionOf] at off

/-- Every oracle replays the same named physical frames throughout the
    supplied reference prefix. Neither closure nor normalization is needed. -/
theorem trace (all : AllSeparate A t) (run : Schedule.Trace (RefFire o) fs (refInit A t) r) :
    ∃ raw, r = ⟨erase raw,fs.reverse⟩ ∧ GroupedRefinement.CoupledPrefix o A t fs raw := by
  have same : (refInit A t).net = erase (init A t) := (GroupedRequestMachine.erase_decorate ..).symm
  obtain ⟨raw,physical,post⟩ := GroupedReferenceReplay.replay_trace run same (by
    intro before f after split mid g refPre pre pos neg p n pair
    exact False.elim (no_active all pre pair))
  have eq : r = ⟨erase raw,fs.reverse⟩ := by simpa [refInit] using post
  exact ⟨raw,eq,physical,eq ▸ run⟩

private theorem frames (run : Schedule.Steps (RefStep o) k s r) :
    ∃ fs, fs.length = k ∧ Schedule.Trace (RefFire o) fs s r := by
  induction run with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons first _ ih =>
    obtain ⟨f,step⟩ := first
    obtain ⟨fs,h,path⟩ := ih
    exact ⟨f::fs,by simp [h],.cons step path⟩

theorem steps (all : AllSeparate A t) (run : Schedule.Steps (RefStep o) k (refInit A t) r) :
    ∃ fs raw, fs.length = k ∧ r = ⟨erase raw,fs.reverse⟩ ∧ GroupedRefinement.CoupledPrefix o A t fs raw := by
  obtain ⟨fs,len,path⟩ := frames run
  obtain ⟨raw,eq,pair⟩ := trace all path
  exact ⟨fs,raw,len,eq,pair⟩

end S8S10.PortOrigin.SoleFanReferenceLift
