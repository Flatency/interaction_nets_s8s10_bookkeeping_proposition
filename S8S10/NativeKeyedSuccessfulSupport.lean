import S8S10.NativeKeyedOwnerTransport
import S8S10.NativeKeyedObservedKeys

namespace S8S10.PortOrigin.NativeKeyedSuccessfulSupport
open NativeBalancedFanRead (rawMove rawRead)
open NativeKeyedObservedKeys (observed)
open NativeKeyedBetaScopeDemand (queried)

/-- Successful strict reads at a fixed cursor visit exactly the same
ordered key and owner footprints, independently of fuel and lexical
lookup environment. The premise is success, not equality of read terms. -/
theorem stable [DecidableEq K] {key : Nat → Tag → K}
    (left : rawRead g key fuel env ctx e = some t)
    (right : rawRead g key more otherEnv ctx e = some u) :
    observed g key fuel ctx e = observed g key more ctx e ∧
      queried (rawMove g key) fuel ctx e = queried (rawMove g key) more ctx e := by
  induction fuel generalizing more env otherEnv ctx e t u with
  | zero => contradiction
  | succ fuel ih =>
    cases more with
    | zero => contradiction
    | succ more =>
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at left right
      cases v with
      | stuck => contradiction
      | binder n => simp only [observed,queried,step,and_self]
      | abstraction n =>
        obtain ⟨a,ha,_⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨b,hb,_⟩ := Option.map_eq_some_iff.mp right
        obtain ⟨keys,owners⟩ := ih ha hb
        simp only [observed,queried,step,keys,owners,and_self]
      | application f a =>
        obtain ⟨fn,lh,rest⟩ := Option.bind_eq_some_iff.mp left
        obtain ⟨arg,rh,_⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨fn',lh',rest'⟩ := Option.bind_eq_some_iff.mp right
        obtain ⟨arg',rh',_⟩ := Option.map_eq_some_iff.mp rest'
        obtain ⟨fk,fo⟩ := ih lh lh'
        obtain ⟨ak,ao⟩ := ih rh rh'
        simp only [observed,queried,step,fk,fo,ak,ao,and_self]
      | follow q =>
        obtain ⟨keys,owners⟩ := ih left right
        simp only [observed,queried,step,keys,owners,and_self]

end S8S10.PortOrigin.NativeKeyedSuccessfulSupport
