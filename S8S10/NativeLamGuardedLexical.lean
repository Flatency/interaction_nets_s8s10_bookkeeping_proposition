import S8S10.NativeLamEventSurvival
import S8S10.NativeLamObservedGeometry
import S8S10.NativeLamPathEnvironment
import S8S10.NativeLamIdentityRead

/-! Lexical consequences of actual guarded reader inspection. Clear
excludes the inspected physical owner, so no guarded abstraction can add
either consumed owner to the lexical word. -/
namespace S8S10.PortOrigin.NativeLamEventSurvival

open NativeBalancedFanRead (rawMove positions)
open NativeRetainedFanNames (labelKey)
open NativeRelationalRead (step read)
open NativeLamIdentityRead (ResidentEnv)

/-- The owner returned by a guarded abstraction is its inspected mate. -/
theorem Clear.abstraction_owner_away (clear : Clear r f e)
    (layer : rawMove r.net (labelKey r) e ctx = (.abstraction owner,next)) :
    owner ≠ f.positiveId ∧ owner ≠ f.negativeId := by
  obtain ⟨_,n,slot,_,mate,_,hp,hn⟩ := clear
  have same := NativeLamObservedGeometry.raw_abstraction_owner mate layer
  rw [same]
  exact ⟨hp,hn⟩

/-- A guarded abstraction also supplies a real resident for its owner. -/
theorem Clear.abstraction_resident (clear : Clear r f e)
    (layer : rawMove r.net (labelKey r) e ctx = (.abstraction owner,next)) :
    ∃ tag, (owner,tag) ∈ r.net.nodes := by
  obtain ⟨_,n,slot,tag,mate,label,_,_⟩ := clear
  have same := NativeLamObservedGeometry.raw_abstraction_owner mate layer
  rw [same]
  exact ⟨tag,PassiveReadNormal.label_live label⟩

/-- Both consumed IDs are absent from the entire entered-owner word,
including abstractions reached through transparent fan hops. -/
theorem Guarded.owners_away (path : Guarded r f target p owners word z) :
    f.positiveId ∉ owners ∧ f.negativeId ∉ owners := by
  induction path with
  | refl => simp
  | follow _ _ _ ih => exact ih
  | lam clear layer _ ih =>
    have away := clear.abstraction_owner_away layer
    constructor
    · simp only [List.mem_append,List.mem_singleton,not_or]
      exact ⟨ih.1,Ne.symm away.1⟩
    · simp only [List.mem_append,List.mem_singleton,not_or]
      exact ⟨ih.2,Ne.symm away.2⟩
  | app_fn _ _ _ ih => exact ih
  | app_arg _ _ _ ih => exact ih

theorem Guarded.positive_env_fresh (path : Guarded r f target p owners word z)
    (initial : f.positiveId ∉ p.env) : f.positiveId ∉ z.env := by
  rw [path.forget.forget.environment]
  simp only [List.mem_append,not_or]
  exact ⟨path.owners_away.1,initial⟩

theorem Guarded.negative_env_fresh (path : Guarded r f target p owners word z)
    (initial : f.negativeId ∉ p.env) : f.negativeId ∉ z.env := by
  rw [path.forget.forget.environment]
  simp only [List.mem_append,not_or]
  exact ⟨path.owners_away.2,initial⟩

/-- Successful whole-start reading supplies successful terminal reading.
A copied-binder terminal would then require its absent owner to occur once,
contradicting the derived lexical freshness. No first-contact case split is
assumed or repeated here. -/
theorem Guarded.positive_binder_impossible (path : Guarded r f target p owners word z)
    (initial : f.positiveId ∉ p.env)
    (hit : read (rawMove r.net (labelKey r)) fuel p = some term)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next)) : False := by
  obtain ⟨remaining,body,seen⟩ := path.forget.forget.readable hit
  obtain ⟨i,found,_⟩ := NativeLamPathEnvironment.binder_singleton terminal seen
  have countOne : z.env.count f.positiveId = 1 := by
    rw [← NativeLamPathEnvironment.positions_length_count,found]
    rfl
  have countZero : z.env.count f.positiveId = 0 :=
    List.count_eq_zero.mpr (path.positive_env_fresh initial)
  omega

/-- Residency of an initial environment extends along all guarded layers. -/
theorem Guarded.resident_env (path : Guarded r f target p owners word z) :
    ResidentEnv r.net p.env → ResidentEnv r.net z.env := by
  induction path with
  | refl => exact id
  | follow _ _ _ ih => exact ih
  | lam clear layer _ ih =>
    intro initial
    apply ih
    intro n member
    rcases List.mem_cons.mp member with rfl | member
    · exact clear.abstraction_resident layer
    · exact initial n member
  | app_fn _ _ _ ih => exact ih
  | app_arg _ _ _ ih => exact ih

/-- On entering the actual old/new copy owners, both direct binder indices
are derived as zero. Old freshness comes from Guarded; new freshness comes
from residency and the actual allocator, rather than an index-equality input. -/
theorem Guarded.enter_owner_positions (path : Guarded r f target p owners word z)
    (initial : f.positiveId ∉ p.env) (resident : ResidentEnv r.net p.env)
    (fire : RefFire o r f u) (act : f.action = NativeLamCopyPorts.lambdaCopy) (b : Bool) :
    positions (f.positiveId :: z.env) f.positiveId = [0] ∧
    positions ((f.before.nextId+b.toNat) :: z.env) (f.before.nextId+b.toNat) = [0] :=
  ⟨NativeLamIdentityEnvironment.head_positions (path.positive_env_fresh initial),
    NativeLamIdentityEnvironment.head_positions
      (NativeLamIdentityRead.new_owner_fresh fire act (path.resident_env resident) b)⟩

end S8S10.PortOrigin.NativeLamEventSurvival
