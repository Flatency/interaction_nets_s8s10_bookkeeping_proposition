import S8S10.NativeCommNonfrontIsolation

/-! Public-record isolation of an actual non-front copy request. This
    applies to every other annotation, including negative fans, without
    assuming successful decoding for all residents or an external key map. -/
namespace S8S10.PortOrigin.NativeLamNonfrontKeys

open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)
open NativeCommNonfrontIsolation (Contains)

private theorem contains_self (q : ForkKey) : Contains q q := by
  cases q <;> first | exact rfl | exact .inl rfl

/-- Syntactic containment of a live non-front request key forces the same
    public producer query. The chronological invariant is instantiated
    with the actual recovered source seed, whose injectivity is proved.
    No separate reachability, well-formedness or resident premise is needed. -/
theorem record_nonfront_unique
    (target : record r req .dupNeg = some tree)
    (decoded : fork tree = some (q,false))
    (other : record r peer kind = some otherTree)
    (readOther : fork otherTree = some (key,front))
    (contains : Contains q key) : req = peer ∧ Tag.dupNeg = kind := by
  unfold record at target other
  cases source : r.source? with
  | none => simp [source] at target
  | some term =>
    simp only [source,Option.bind_some,CompleteMeetingKeys.vertex] at target other
    have inj : TotalProducerHistory.InjectiveOn r.initialNet
        (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) term) :=
      fun _ _ first second => CompiledSiteNames.seed_injective first second
    exact NativeCommNonfrontIsolation.live_nonfront_unique inj target decoded other readOther contains

/-- Every other successful public key excludes the selected non-front
    request, including as a proper subkey. Both fan polarities are covered. -/
theorem other_labelKey_excludes
    (target : record r req .dupNeg = some tree)
    (decoded : fork tree = some (q,false)) (away : peer ≠ req)
    (other : labelKey r peer kind = some key) : ¬ Contains q key := by
  have named : NativeRetainedFanNames.key r peer kind = some key := by
    unfold labelKey at other
    split at other
    · exact other
    · contradiction
  unfold NativeRetainedFanNames.key at named
  obtain ⟨⟨k,front⟩,found,eq⟩ := Option.map_eq_some_iff.mp named
  change k = key at eq
  subst k
  obtain ⟨otherTree,rec,meaning⟩ := Option.bind_eq_some_iff.mp found
  intro contains
  exact away (record_nonfront_unique target decoded rec meaning contains).1.symm

/-- Any different node's actual annotation is distinct from the selected
    request key. An absent annotation is handled without a naming premise. -/
theorem other_labelKey_ne
    (target : record r req .dupNeg = some tree)
    (decoded : fork tree = some (q,false)) (away : peer ≠ req) :
    labelKey r peer kind ≠ some q := by
  intro other
  exact other_labelKey_excludes target decoded away other (contains_self q)

/-- The request key used by the executable reader is exactly the key
    decoded from the specified actual retained producer record. -/
theorem request_labelKey
    (target : record r req .dupNeg = some tree)
    (decoded : fork tree = some (q,false)) : labelKey r req .dupNeg = some q := by
  simp [labelKey,LampingReadbackConstruction.nativeFan,NativeRetainedFanNames.key,target,decoded]

end S8S10.PortOrigin.NativeLamNonfrontKeys
