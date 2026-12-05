import S8S10.NativeCommCopiedDomain

/-! Public source-input provenance excludes consumers while the original
non-front request is still live. No test key assignment or oracle report. -/
namespace S8S10.PortOrigin.NativeCommInputOrigin
open TotalProducerHistory (Tree Seed extract Used)
open CompiledSiteNames (Name)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)

/-- Occurrence of a source name inside an interpreted fork key. -/
def Mentions (name : Name) : ForkKey → Prop
  | .input n => n = name
  | .copy p _ q => Mentions name p ∨ Mentions name q

/-- Occurrence in the complete producer tree, before interpretation erases
parts of the history. -/
def Leaf (name : Name) : Tree Name → Prop
  | .input n => n = name
  | .output _ _ p q => Leaf name p ∨ Leaf name q

/-- Any extracted tree containing an input leaf is either that still-unconsumed
input itself, or witnesses actual historical consumption of the input. -/
theorem leaf_or_used {id : Nat} (hit : extract base g fs id tag = some tree) (leaf : Leaf name tree) :
    tree = .input name ∨ Used base g fs (.input name) := by
  induction fs generalizing id tag tree with
  | nil =>
    obtain ⟨n,rfl,_,_⟩ := TotalProducerHistory.base_input hit
    exact .inl (congrArg Tree.input leaf)
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · rcases ih (TotalProducerHistory.old_input old hit).2 leaf with same | used
      · exact .inl same
      · exact .inr (.inr used)
    · obtain ⟨_,l,r,_,_,hl,hr,rfl⟩ := TotalProducerHistory.born old hit
      rcases leaf with left | right
      · rcases ih hl left with rfl | used
        · exact .inr (.inl (.inl hl))
        · exact .inr (.inr used)
      · rcases ih hr right with rfl | used
        · exact .inr (.inl (.inr hr))
        · exact .inr (.inr used)

/-- Full-tree freshness prevents a different live resident from containing
an input leaf whose own input tree is still available. -/
theorem live_input_unique (inj : TotalProducerHistory.InjectiveOn g base)
    (input : extract base g fs i a = some (.input name))
    (other : extract base g fs j b = some tree) (leaf : Leaf name tree) : i = j ∧ a = b := by
  rcases leaf_or_used other leaf with rfl | used
  · exact TotalProducerHistory.unique inj input other
  · exact False.elim (TotalProducerHistory.fresh inj input used)

/-- Non-front input keys cannot be the result of any native output constructor:
non-front COMM outputs have a copy constructor; ordinary propagation is front. -/
theorem original_of_nonfront (hit : fork tree = some (.input name,false)) : tree = .input name := by
  cases tree with
  | input n =>
    cases n with
    | root => simp [fork] at hit
    | site addr role =>
      cases role <;> simp [fork] at hit
      case fork route => exact congrArg Tree.input hit
  | output a slot l r =>
    cases pair : a.pairing with
    | none =>
      simp only [fork,pair] at hit
      split at hit
      · cases h : fork l with
        | none => simp [h] at hit
        | some v => rcases v with ⟨k,b⟩; simp [h] at hit
      · split at hit
        · cases h : fork r with
          | none => simp [h] at hit
          | some v => rcases v with ⟨k,b⟩; simp [h] at hit
        · contradiction
    | some bit =>
      cases bit
      · cases hl : fork l with
        | none => simp [fork,pair,hl] at hit
        | some v =>
          rcases v with ⟨kl,bl⟩
          cases hr : fork r with
          | none => simp [fork,pair,hl,hr] at hit
          | some w =>
            rcases w with ⟨kr,br⟩
            rcases slot with _ | (_ | (_ | (_ | slot))) <;>
              cases br <;> simp [fork,pair,hl,hr] at hit
      · simp [fork,pair] at hit

/-- An extracted input has never been recreated at a new output slot: its
resident id/tag and name are exactly an initial seed occurrence. -/
theorem input_origin {id : Nat}
    (hit : extract base g fs id tag = some (.input name)) :
    (id,tag) ∈ g.nodes ∧ base id tag = some name := by
  induction fs with
  | nil =>
    obtain ⟨n,eq,live,seed⟩ := TotalProducerHistory.base_input hit
    cases eq
    exact ⟨live,seed⟩
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · exact ih (TotalProducerHistory.old_input old hit).2
    · obtain ⟨_,_,_,_,_,_,_,bad⟩ := TotalProducerHistory.born old hit
      cases bad

/-- In a real compiled prefix the original non-front request is precisely a
resident of the original compileRoot, with its recovered compiler seed name.
This is source provenance, not a freely supplied key annotation. -/
theorem compiled_input_origin (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) steps (refInit A source) r)
    (right : record r neg .dupNeg = some tree)
    (decoded : fork tree = some (.input name,false)) :
    (neg,Tag.dupNeg) ∈ (compileRoot A source).nodes ∧
      CompiledSiteNames.seed (SourcePlacementRecovery.placement r) source neg .dupNeg = some name := by
  have original := original_of_nonfront decoded
  subst tree
  unfold record at right
  rw [RefState.source_of_steps closed pre] at right
  change extract _ r.initialNet r.past neg .dupNeg = some (.input name) at right
  have origin := input_origin right
  simpa only [RefState.initialNet_of_steps pre] using origin

/-- Every source name retained by key decoding is a real producer-tree leaf. -/
theorem fork_leaf (hit : fork tree = some (key,front))
    (mentions : Mentions name key) : Leaf name tree := by
  induction tree generalizing key front with
  | input n =>
    cases n with
    | root => simp [fork] at hit
    | site addr role =>
      cases role <;> simp [fork] at hit
      case fork route =>
        obtain ⟨rfl,rfl⟩ := hit
        exact mentions
  | output a slot l r ihl ihr =>
    change Leaf name l ∨ Leaf name r
    cases pair : a.pairing with
    | none =>
      simp only [fork,pair] at hit
      split at hit
      · obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp hit
        rcases v with ⟨k,b⟩
        cases Prod.mk.inj eq |>.1
        exact .inl (ihl hv mentions)
      · split at hit
        · obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp hit
          rcases v with ⟨k,b⟩
          cases Prod.mk.inj eq |>.1
          exact .inr (ihr hv mentions)
        · contradiction
    | some bit =>
      cases bit
      · cases hl : fork l with
        | none => simp [fork,pair,hl] at hit
        | some v =>
          rcases v with ⟨kl,bl⟩
          cases hr : fork r with
          | none => simp [fork,pair,hl,hr] at hit
          | some w =>
            rcases w with ⟨kr,br⟩
            have left := ihl hl
            have right := ihr hr
            rcases slot with _ | (_ | (_ | (_ | slot))) <;>
              cases br <;> simp [fork,pair,hl,hr] at hit
            all_goals obtain ⟨rfl,rfl⟩ := hit
            all_goals first
              | exact .inl (left mentions)
              | exact .inr (right mentions)
              | exact mentions.elim (fun h => .inl (left h)) (fun h => .inr (right h))
      · simp [fork,pair] at hit

/-- Public producer records share the actual source naming scheme, whose
seed is injective. No test annotation or independent ancestry is supplied. -/
theorem public_input_unique (input : record r i a = some (.input name))
    (other : record r j b = some tree) (leaf : Leaf name tree) : i = j ∧ a = b := by
  unfold record at input other
  cases source : r.source? with
  | none => simp [source] at input
  | some term =>
    simp only [source,Option.bind_some,CompleteMeetingKeys.vertex] at input other
    have inj : TotalProducerHistory.InjectiveOn r.initialNet
        (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) term) :=
      fun _ _ first second => CompiledSiteNames.seed_injective first second
    exact live_input_unique inj input other leaf

/-- A still non-front ORIGINAL request excludes every positive key which
mentions that original name, including nested copy keys. A positive producer
with such a leaf would require its consumption, contradicting freshness. -/
theorem no_positive_mentions (input : record r neg .dupNeg = some tree)
    (decoded : fork tree = some (.input name,false))
    (positive : labelKey r pos .dupPos = some key) : ¬ Mentions name key := by
  have original := original_of_nonfront decoded
  subst tree
  simp only [labelKey,LampingReadbackConstruction.nativeFan,beq_self_eq_true,
    Bool.true_or,ite_true,NativeRetainedFanNames.key] at positive
  obtain ⟨value,found,eq⟩ := Option.map_eq_some_iff.mp positive
  rcases value with ⟨k,front⟩
  change k = key at eq
  subst k
  obtain ⟨other,rec,meaning⟩ := Option.bind_eq_some_iff.mp found
  intro mentioned
  have wrong := (public_input_unique input rec (fork_leaf meaning mentioned)).2
  cases wrong

/-- In particular, neither q nor either copy(p,i,q) is a positive consumer
anywhere while the original negative q still has front=false. -/
theorem no_consumers (input : record r neg .dupNeg = some tree)
    (decoded : fork tree = some (.input name,false)) (p : ForkKey) (f : Frame) :
    NativeCommCopiedDomain.NoRetainedConsumers r f p (.input name) := by
  intro pos _ _ _ member
  rcases member with h | h | h
  · exact no_positive_mentions input decoded h rfl
  · exact no_positive_mentions input decoded h (.inr rfl)
  · exact no_positive_mentions input decoded h (.inr rfl)

/-- The old positive principal's key cannot even contain the live original
request name; distinctness is a consequence rather than a pairing premise. -/
theorem meeting_distinct (left : record r pos .dupPos = some x)
    (right : record r neg .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (.input name,false)) :
    ¬ Mentions name p ∧ p ≠ .input name := by
  have key : labelKey r pos .dupPos = some p := by
    simp [labelKey,LampingReadbackConstruction.nativeFan,NativeRetainedFanNames.key,left,px]
  have absent := no_positive_mentions right qy key
  exact ⟨absent,fun eq => absent (eq ▸ rfl)⟩

/-- Whole-root preservation for real COMM of a still-original source request.
No consumer exclusion or p!=q premise remains: both follow from real source
names, full producer-tree freshness and the recovered front=false input key. -/
theorem root_equiv_original_request (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f u) (act : f.action = CommInstalledPorts.comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (.input name,false))
    (ctx : FanContext.Context (Option ForkKey)) :
    (∃ fuel, NativeBalancedFanRead.rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some term) ↔
    (∃ fuel, NativeBalancedFanRead.rawRead u.net (labelKey u) fuel [] ctx (.pin 0) = some term) :=
  NativeCommCopiedDomain.root_equiv_no_consumers wf fire act left right px qy
    (meeting_distinct left right px qy).2 (no_consumers right qy p f) ctx

end S8S10.PortOrigin.NativeCommInputOrigin
