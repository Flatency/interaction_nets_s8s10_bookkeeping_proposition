import S8S10.GeneralIdentityBindings
import S8S10.SingleScheduleAudit

namespace S8S10.PortOrigin.SingleIdentityScheduleAudit

open HistoryOracle (LiveFan)
open ProducerBindingTransport (key Same)
open FrontCopyFanHistory (compareRequests)
open Schedule (Trace Terminal)
open SingleScheduleAudit (ProducerLookup)
open Source (Addr)

theorem locate_eq (base : r.initialNet = u.initialNet) (left : LiveFan r p n) (right : LiveFan u a b)
    (same : Same r p n u a b) : GeneralIdentityBindings.locate r p n = GeneralIdentityBindings.locate u a b := by
  obtain ⟨_,px,nx⟩ := same
  obtain ⟨x,y⟩ := ProducerBindingTransport.key_iff.mp px
  obtain ⟨v,w⟩ := ProducerBindingTransport.key_iff.mp nx
  simp [GeneralIdentityBindings.locate,left,right,x,y,v,w,base,guard]

theorem query_eq (src : r.source? = u.source?) (base : r.initialNet = u.initialNet)
    (left : LiveFan r p n) (right : LiveFan u a b) (same : Same r p n u a b) (moves : List Addr) :
    GeneralIdentityBindings.query r p n moves = GeneralIdentityBindings.query u a b moves := by
  simp only [GeneralIdentityBindings.query,locate_eq base left right same,src]

theorem identityLookup (m : Nat) : ProducerLookup (fun r p n => GeneralIdentityBindings.answer r p n m) where
  named := by
    intro c t src seen
    obtain ⟨_,_,hit⟩ := GeneralIdentityBindings.answer_iff.mp seen
    obtain ⟨⟨_,_,_,found,_,_⟩,_⟩ := (GeneralIdentityBindings.query_iff src).mp hit
    obtain ⟨_,_,_,px,nx,_⟩ := GeneralIdentityBindings.locate_iff.mp found
    simp [key,px,nx]
  stable := by
    intro r u t p n a b src dst base left right same
    apply Option.ext
    intro bit
    simp only [GeneralIdentityBindings.answer_iff,query_eq (src.trans dst.symm) base left right same]
  sound := by
    intro A t k r p n b ct pre _ h
    exact (GeneralIdentityBindings.answer_agrees ct pre h).2

/-- Search for a dynamic binder crossing or frozen grid, then for the two
    fronts of an ordinary copied identity. Both use the same source budget. -/
def lookup (m : Nat) : SourcePrefixReplay.Lookup := fun r p n =>
  FanBindingSearch.answer r p n m <|> GeneralIdentityBindings.answer r p n m

theorem lookup_apply (m : Nat) (r : RefState) (p n : Nat) :
    lookup m r p n = (FanBindingSearch.answer r p n m <|> GeneralIdentityBindings.answer r p n m) := rfl

theorem valid (m : Nat) : ProducerLookup (lookup m) :=
  (SingleScheduleAudit.bindingLookup m).combine (identityLookup m)

theorem sound (m : Nat) : SourceWindowExtension.Sound (lookup m) := (valid m).sound

/-- Either reader supplies one finite source development within the given
    budget. When both succeed at a reachable site they select the same bit. -/
theorem lookup_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    lookup m r p n = some b ↔ ∃ xs : List Addr, xs.length ≤ m ∧
      (FanBindingSearch.Witness r p n xs b ∨ GeneralIdentityBindings.query r p n xs = some b) := by
  constructor
  · intro h
    cases old : FanBindingSearch.answer r p n m with
    | none =>
      have obs : GeneralIdentityBindings.answer r p n m = some b := by
        simpa [lookup,old] using h
      obtain ⟨xs,le,yes⟩ := GeneralIdentityBindings.answer_iff.mp obs
      exact ⟨xs,le,.inr yes⟩
    | some bit =>
      obtain rfl : bit = b := by simpa [lookup,old] using h
      obtain ⟨xs,le,yes⟩ := FanBindingSearch.answer_iff.mp old
      exact ⟨xs,le,.inl yes⟩
  · rintro ⟨xs,le,first|second⟩
    · have h := FanBindingSearch.answer_iff.mpr ⟨xs,le,first⟩
      simp [lookup,h]
    · have h := GeneralIdentityBindings.answer_iff.mpr ⟨xs,le,second⟩
      cases old : FanBindingSearch.answer r p n m with
      | none => simp [lookup,old,h]
      | some bit =>
        obtain ⟨ys,_,w⟩ := FanBindingSearch.answer_iff.mp old
        have earlier : compareRequests r p n = bit := by
          cases bit with
          | false => exact (DynamicBinderSpec.agreement ct pre ⟨ys,false,w⟩).2
          | true => exact (FanBindingSearch.agreement ct pre ⟨ys,w⟩).2
        have eq := earlier.symm.trans (GeneralIdentityBindings.agreement ct pre second).2
        simp [lookup,old,eq]

def check (m : Nat) (fs : List Frame) := SingleScheduleAudit.checkWith (lookup m) fs

theorem check_iff (ct : t.Closed) (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z) :
    check m fs = true ↔ NativeCoverageTree.Covered (lookup m) compareRequests (refInit A t) :=
  SingleScheduleAudit.checkWith_iff (valid m) ct full halt

def audit (m n : Nat) (A : Placement) (t : Term) := SingleScheduleAudit.auditWith (lookup m) n A t

/-- Native fuel bounds all schedules and the same source budget covers
    every live fan. Only one deterministic native run is evaluated. -/
theorem audit_eq (ct : t.Closed) :
    audit m n A t = NativeCoverageTree.check (lookup m) compareRequests n (refInit A t) :=
  SingleScheduleAudit.auditWith_eq (valid m) ct

theorem covered (ct : t.Closed) (passed : audit m n A t = true) :
    NativeCoverageTree.Covered (lookup m) compareRequests (refInit A t) :=
  (NativeCoverageTree.check_iff.mp ((audit_eq ct).symm.trans passed)).2

end S8S10.PortOrigin.SingleIdentityScheduleAudit
