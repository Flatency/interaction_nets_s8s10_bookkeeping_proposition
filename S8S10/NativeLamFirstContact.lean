import S8S10.NativeLamIdentityPorts
import S8S10.NativeRetainedFanNamesCore
import S8S10.NativeLamPathEnvironment
import S8S10.PassiveReadNormal

/-! Exact first-contact types for an external executable-reader entrance
into a real LAM / negative-fan active pair. Principal uniqueness and the
reader's own slot rules leave only a binder or a negative auxiliary push. -/
namespace S8S10.PortOrigin.NativeLamFirstContact

open NativeLamCopyPorts (lambdaCopy)
open NativeBalancedFanRead (rawMove rawRead action)
open NativeOrdinaryComponentRead (classify)
open NativeRetainedFanNames (labelKey)
open FanContext (push)

/-- An exterior endpoint cannot enter either principal of this real active
pair: each principal already has the other principal as its unique mate. -/
theorem external_principals (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (away : e.away f.positiveId f.negativeId) :
    Readback.mate r.net e ≠ some (.port f.positiveId 0) ∧
    Readback.mate r.net e ≠ some (.port f.negativeId 0) := by
  have regular := FanNativeWires.Regular.of_wellFormed wf
  have principal := PassiveReadNormal.mate_wire
    (NativeLamIdentityPorts.old_principal_mate fire act wf)
  constructor
  · intro mate
    have same : e = .port f.negativeId 0 := unique_mate regular.unique
      (PassiveReadNormal.mate_wire mate).symm principal.symm
    rw [same] at away
    exact away.2 rfl
  · intro mate
    have same : e = .port f.positiveId 0 := unique_mate regular.unique
      (PassiveReadNormal.mate_wire mate).symm principal
    rw [same] at away
    exact away.1 rfl

/-- A non-stuck external inspection of a consumed owner is exactly either
its old lambda binder at slot 1, or request auxiliary b+1 with the actual
retained-key push of branch b. In particular it cannot be the old lambda
abstraction. No stack report or successful naming assumption is used. -/
theorem contact_cases (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (away : e.away f.positiveId f.negativeId)
    (mate : Readback.mate r.net e = some (.port owner slot))
    (touching : owner = f.positiveId ∨ owner = f.negativeId)
    (move : rawMove r.net (labelKey r) e ctx = (view,next))
    (nonstuck : view ≠ .stuck) :
    (owner = f.positiveId ∧ slot = 1 ∧ view = .binder f.positiveId ∧ next = ctx) ∨
    ∃ b : Bool, owner = f.negativeId ∧ slot = b.toNat + 1 ∧
      view = .follow (.port f.negativeId 0) ∧
      next = push (labelKey r f.negativeId .dupNeg) b ctx := by
  obtain ⟨lamLabel,negLabel⟩ := NativeLamIdentityPorts.old_labels fire act wf
  obtain ⟨noLam,noNeg⟩ := external_principals fire act wf away
  rcases touching with rfl | rfl
  · cases slot with
    | zero => exact (noLam mate).elim
    | succ slot =>
      cases slot with
      | zero =>
        have equal : (.binder f.positiveId,ctx) = (view,next) := by
          simpa only [rawMove,mate,lamLabel,Option.map_some,action,classify] using move
        exact .inl ⟨rfl,rfl,(congrArg Prod.fst equal).symm,(congrArg Prod.snd equal).symm⟩
      | succ slot =>
        have equal : (.stuck,ctx) = (view,next) := by
          simpa only [rawMove,mate,lamLabel,Option.map_some,action,classify] using move
        exact (nonstuck (congrArg Prod.fst equal).symm).elim
  · cases slot with
    | zero => exact (noNeg mate).elim
    | succ slot =>
      cases slot with
      | zero =>
        have equal : (.follow (.port f.negativeId 0),
            push (labelKey r f.negativeId .dupNeg) false ctx) = (view,next) := by
          simpa only [rawMove,mate,negLabel,Option.map_some,action] using move
        exact .inr ⟨false,rfl,rfl,(congrArg Prod.fst equal).symm,(congrArg Prod.snd equal).symm⟩
      | succ slot =>
        cases slot with
        | zero =>
          have equal : (.follow (.port f.negativeId 0),
              push (labelKey r f.negativeId .dupNeg) true ctx) = (view,next) := by
            simpa only [rawMove,mate,negLabel,Option.map_some,action] using move
          exact .inr ⟨true,rfl,rfl,(congrArg Prod.fst equal).symm,(congrArg Prod.snd equal).symm⟩
        | succ slot =>
          have equal : (.stuck,ctx) = (view,next) := by
            simpa only [rawMove,mate,negLabel,Option.map_some,action,classify] using move
          exact (nonstuck (congrArg Prod.fst equal).symm).elim

/-- Successful reading excludes the binder branch if this old lambda owner
has not entered the lexical environment. Hence the first pair contact is
an actual request auxiliary, with its branch and complete context derived. -/
theorem readable_request_contact (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (away : e.away f.positiveId f.negativeId)
    (mate : Readback.mate r.net e = some (.port owner slot))
    (touching : owner = f.positiveId ∨ owner = f.negativeId)
    (move : rawMove r.net (labelKey r) e ctx = (view,next))
    (hit : rawRead r.net (labelKey r) fuel env ctx e = some term)
    (absent : f.positiveId ∉ env) :
    ∃ b : Bool, owner = f.negativeId ∧ slot = b.toNat + 1 ∧
      view = .follow (.port f.negativeId 0) ∧
      next = push (labelKey r f.negativeId .dupNeg) b ctx := by
  have nonstuck : view ≠ .stuck := by
    intro eq
    subst view
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,move] at hit
      cases hit
  rcases contact_cases fire act wf away mate touching move nonstuck with
    ⟨_,_,binder,_⟩ | request
  · rw [binder] at move
    obtain ⟨i,found,_⟩ := NativeLamPathEnvironment.binder_singleton move hit
    have countOne : env.count f.positiveId = 1 := by
      rw [← NativeLamPathEnvironment.positions_length_count,found]
      rfl
    have countZero : env.count f.positiveId = 0 := List.count_eq_zero.mpr absent
    omega
  · exact request

end S8S10.PortOrigin.NativeLamFirstContact
