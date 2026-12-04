import S8S10.PortHistorySelection
import S8S10.PortHistoryDecoder
import S8S10.CopiedGateSource

namespace S8S10.PortOrigin.PortHistoryCases
open PortHistory
open FiniteSourceHistory (initial run)
open SourceReportSchedules (Reports)
variable {D : Decoder}

def Reading (t : Term) (q : Plan) (xs : List Source.Addr) (w : FanJointWitness.Cells) :=
  ∃ s, ∃ h : History t q xs s, (h.read (sourceRead t)).Emits w

theorem at_key (hit : D g k = some q) : reports sourceRead D t g k xs w ↔ Reading t q xs w := by
  constructor
  · rintro ⟨other,s,key,h,z⟩
    cases Option.some.inj (hit.symm.trans key)
    exact ⟨s,h,z⟩
  · rintro ⟨s,h,z⟩
    exact ⟨q,s,hit,h,z⟩

theorem start : Reading t (.start a) xs w ↔ ∃ s, run (initial t) xs = some s ∧ (a.source t s).Emits w := by
  constructor
  · rintro ⟨s,h,read⟩
    cases h with
    | start _ leg => exact ⟨_,leg,read⟩
  · rintro ⟨s,leg,read⟩
    exact ⟨s,.start a leg,read⟩

theorem two : Reading t (.cross (.start a) side b) xs w ↔ ∃ pre suf s u, xs = pre ++ suf ∧
    run (initial t) pre = some s ∧ run s suf = some u ∧ ((a.source t s).extend (b.source t u) s side).Emits w := by
  constructor
  · rintro ⟨u,h,read⟩
    cases h with
    | cross initial_ side w leg =>
      cases initial_ with
      | start _ first => exact ⟨_,_,_,_,rfl,first,leg,read⟩
  · rintro ⟨pre,suf,s,u,rfl,first,last,read⟩
    exact ⟨u,(History.start a first).cross side b last,read⟩

/-- Exact at every script, even if no patch is selected. -/
theorem operand (hit : GateOperandFront.decode g k = some q) :
    reports sourceRead PortHistoryDecoder.decode t g k xs w ↔ GateOperandSource.reports GateOperandFront.decode t g k xs w := by
  rw [at_key (PortHistoryDecoder.gate hit), start]
  constructor
  · rintro ⟨s,leg,yes⟩; exact ⟨q,s,hit,leg,yes⟩
  · rintro ⟨other,s,id_,leg,yes⟩
    cases Option.some.inj (hit.symm.trans id_); exact ⟨s,leg,yes⟩

theorem child (hit : GateChildOrigin.decode g k = some (side,q)) :
    reports sourceRead PortHistoryDecoder.decode t g k xs w ↔ GateChildOrigin.reports t g k xs w := by
  rw [at_key (PortHistoryDecoder.child hit),two]
  constructor
  · rintro ⟨pre,suf,s,u,eq,l,r,read⟩
    exact ⟨side,q,pre,suf,s,u,hit,eq,l,r,read⟩
  · rintro ⟨b,other,pre,suf,s,u,id_,eq,l,r,read⟩
    cases Option.some.inj (hit.symm.trans id_); exact ⟨pre,suf,s,u,eq,l,r,read⟩

theorem copied (hit : CopiedGateFront.decode g k = some d) :
    reports sourceRead PortHistoryDecoder.decode t g k xs w ↔ CopiedGateSource.reports CopiedGateFront.decode t g k xs w := by
  rcases d with ⟨side,prior,current⟩
  rw [at_key (PortHistoryDecoder.copied hit),two]
  constructor
  · rintro ⟨pre,suf,s,u,eq,l,r,read⟩
    exact ⟨_,pre,suf,s,u,hit,eq,l,r,read⟩
  · rintro ⟨other,pre,suf,s,u,id_,eq,l,r,read⟩
    cases Option.some.inj (hit.symm.trans id_); exact ⟨pre,suf,s,u,eq,l,r,read⟩

/-- At a body window the older sparse reporter omitted some *partial tables*
    while retaining each of their positive cells. They have the same
    off-diagonal counterevidence, including single-cell observations. -/
theorem body_off (hit : GroupedLambdaSockets.fromKey g k = some tk)
    (decoded : PortHistoryDecoder.decode g k = some (.start (.body tk))) :
    PositiveReportSupport.OffDiagonal (reports sourceRead PortHistoryDecoder.decode) t g k ↔
      PositiveReportSupport.OffDiagonal SparseBindingEvidence.allRows t g k := by
  rw [PortHistorySelection.off_iff decoded,SparseBindingEvidence.off_iff hit]
  constructor
  · rintro ⟨ps,s,h,i,j,diff,z,mem⟩
    cases h with
    | start _ leg => exact ⟨i,j,diff,z,_,_,leg,mem⟩
  · rintro ⟨i,j,diff,z,ps,s,leg,mem⟩
    exact ⟨ps,s,.start (.body tk) leg,i,j,diff,z,mem⟩

end S8S10.PortOrigin.PortHistoryCases
