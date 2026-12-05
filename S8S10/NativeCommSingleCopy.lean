import S8S10.NativeCommInputOrigin
import S8S10.FanChainFrames

namespace S8S10.PortOrigin.NativeCommSingleCopy
open TotalProducerHistory (Tree Seed extract Used)
open CompiledSiteNames (Name)
open LampingReadbackConstruction (ForkKey fork)
open NativeCommInputOrigin
open NativeRetainedFanNames (record labelKey)

/-- A key contains a copy of the named ORIGINAL request along the chosen row.
The outer key is deliberately unrestricted. -/
def HasRow (name : Name) (row : Bool) : ForkKey → Prop
  | .input _ => False
  | .copy p i q => (i = row ∧ q = .input name) ∨ HasRow name row p ∨ HasRow name row q

theorem row_mentions (h : HasRow name row key) : Mentions name key := by
  induction key with
  | input => exact h.elim
  | copy p i q hp hq =>
    rcases h with ⟨_,rfl⟩ | h | h
    · exact .inr rfl
    · exact .inl (hp h)
    · exact .inr (hq h)

/-- A decoded non-front copy with an original inner key was born directly
at a COMM row, rather than inherited through an ordinary propagation. -/
theorem copy_shape (hit : fork tree = some (.copy outer row (.input name),false)) :
    ∃ action slot pos neg front,
      tree = .output action slot pos neg ∧ action.pairing = some false ∧
      (slot = 0 ∨ slot = 1) ∧ (slot == 1) = row ∧
      fork pos = some (outer,front) ∧ neg = .input name := by
  cases tree with
  | input n =>
    cases n with
    | root => simp [fork] at hit
    | site addr role => cases role <;> simp [fork] at hit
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
            all_goals obtain ⟨rfl,rfl,rfl⟩ := hit
            all_goals exact ⟨_,_,_,_,_,rfl,pair,by simp,by simp,hl,original_of_nonfront hr⟩
      · simp [fork,pair] at hit

/-- Decoder outputs either inherit a parent key or are the genuine copy
constructor of a non-front row; no assertion about full-tree equality. -/
theorem output_cases (hit : fork (.output a slot l r) = some (key,front)) :
    (∃ b, fork l = some (key,b)) ∨ (∃ b, fork r = some (key,b)) ∨
      ∃ p q b, fork l = some (p,b) ∧ fork r = some (q,false) ∧
        key = .copy p (slot == 1) q ∧ (slot = 0 ∨ slot = 1) := by
  cases pair : a.pairing with
  | none =>
    simp only [fork,pair] at hit
    split at hit
    · obtain ⟨⟨k,b⟩,h,eq⟩ := Option.map_eq_some_iff.mp hit
      cases (Prod.mk.inj eq).1
      exact .inl ⟨b,h⟩
    · split at hit
      · obtain ⟨⟨k,b⟩,h,eq⟩ := Option.map_eq_some_iff.mp hit
        cases (Prod.mk.inj eq).1
        exact .inr (.inl ⟨b,h⟩)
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
          all_goals obtain ⟨rfl,rfl⟩ := hit
          all_goals first
            | exact .inl ⟨_,rfl⟩
            | exact .inr (.inl ⟨_,rfl⟩)
            | exact .inr (.inr ⟨_,_,_,rfl,rfl,by simp,by simp⟩)
    · simp [fork,pair] at hit

/-- Before the original request is consumed, no live decoded key can already
contain a row copy of it, regardless of polarity. -/
theorem before_row (inj : TotalProducerHistory.InjectiveOn g base)
    (input : extract base g fs i a = some (.input name))
    (other : extract base g fs j b = some tree)
    (decoded : fork tree = some (key,front)) : ¬ HasRow name row key := by
  intro h
  obtain ⟨rfl,rfl⟩ := live_input_unique inj input other (fork_leaf decoded (row_mentions h))
  obtain rfl := Option.some.inj (input.symm.trans other)
  cases name with
  | root => simp [fork] at decoded
  | site addr role =>
    cases role <;> simp [fork] at decoded
    case fork route => obtain ⟨rfl,rfl⟩ := decoded; exact h

/-- A live single-layer non-front row is the unique resident whose decoded
key contains that source/row copy. This is proved from the chronological
extractor, not by assuming injectivity of the folded key decoder. -/
theorem live_row_unique (inj : TotalProducerHistory.InjectiveOn g base)
    {id peer : Nat}
    (target : extract base g fs id tag = some tree)
    (decoded : fork tree = some (.copy outer row (.input name),false))
    (other : extract base g fs peer kind = some otherTree)
    (readOther : fork otherTree = some (key,front))
    (contains : HasRow name row key) : id = peer ∧ tag = kind := by
  induction fs generalizing id peer tag kind tree otherTree key front with
  | nil =>
    obtain ⟨_,rfl,_,_⟩ := TotalProducerHistory.base_input target
    obtain ⟨_,_,_,_,_,bad,_⟩ := copy_shape decoded
    cases bad
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨away,prior⟩ := TotalProducerHistory.old_input old target
      by_cases oldOther : peer < f.before.nextId
      · exact ih prior decoded (TotalProducerHistory.old_input oldOther other).2 readOther contains
      · obtain ⟨_,l,r,_,_,left,right,rfl⟩ := TotalProducerHistory.born oldOther other
        rcases output_cases readOther with ⟨_,same⟩ | ⟨_,same⟩ | ⟨p,q,b,hp,hq,rfl,_⟩
        · exact False.elim (away.1 (ih prior decoded left same contains).1)
        · exact False.elim (away.2 (ih prior decoded right same contains).1)
        · rcases contains with ⟨_,rfl⟩ | h | h
          · have original := original_of_nonfront hq
            subst r
            exact False.elim (before_row inj right prior decoded (.inl ⟨rfl,rfl⟩))
          · exact False.elim (away.1 (ih prior decoded left hp h).1)
          · exact False.elim (away.2 (ih prior decoded right hq h).1)
    · obtain ⟨patch,l,r,rule,atId,left,right,rfl⟩ := TotalProducerHistory.born old target
      obtain ⟨a,s,lp,rn,b,shape,_,slots,rowEq,hp,hr⟩ := copy_shape decoded
      obtain ⟨rfl,rfl,rfl,rfl⟩ := Tree.output.inj shape
      subst r
      by_cases oldOther : peer < f.before.nextId
      · exact False.elim (before_row inj right (TotalProducerHistory.old_input oldOther other).2 readOther contains)
      · obtain ⟨patch',l',r',rule',atPeer,left',right',rfl⟩ := TotalProducerHistory.born oldOther other
        rcases output_cases readOther with ⟨_,same⟩ | ⟨_,same⟩ | ⟨p,q,b',hp',hq',rfl,slots'⟩
        · exact False.elim (before_row inj right left' same contains)
        · exact False.elim (before_row inj right right' same contains)
        · rcases contains with ⟨bit,_⟩ | h | h
          · have sameSlot : id - f.before.nextId = peer - f.before.nextId := by
              rcases slots with h | h <;> rcases slots' with h' | h' <;>
                simp [h,h'] at rowEq bit ⊢ <;> simp_all
            have ids : id = peer := by omega
            subst peer
            obtain rfl := Option.some.inj (rule.symm.trans rule')
            exact ⟨rfl,Option.some.inj (atId.symm.trans atPeer)⟩
          · exact False.elim (before_row inj right left' hp' h)
          · exact False.elim (before_row inj right right' hq' h)

/-- Locate a complete output tree in the real newest-first log, including
every intervening survivor test. This preserves full trees, not folded keys. -/
theorem output_birth {id : Nat}
    (hit : extract base g fs id tag = some (.output a slot l r)) :
    ∃ newer f older, fs = newer ++ f :: older ∧ f.action = a ∧
      id = f.before.nextId + slot ∧
      extract base g older f.positiveId f.action.positive = some l ∧
      extract base g older f.negativeId f.action.negative = some r ∧
      ∀ next ∈ newer, id < next.before.nextId ∧ id ≠ next.positiveId ∧ id ≠ next.negativeId := by
  induction fs with
  | nil =>
    obtain ⟨_,bad,_,_⟩ := TotalProducerHistory.base_input hit
    cases bad
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨away,prior⟩ := TotalProducerHistory.old_input old hit
      obtain ⟨newer,birth,older,eq,act,idx,left,right,kept⟩ := ih prior
      refine ⟨f::newer,birth,older,by simp [eq],act,idx,left,right,?_⟩
      intro next mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨old,away⟩
      · exact kept next mem
    · obtain ⟨_,_,_,_,_,left,right,eq⟩ := TotalProducerHistory.born old hit
      obtain ⟨rfl,rfl,rfl,rfl⟩ := Tree.output.inj eq
      exact ⟨[],f,fs,rfl,rfl,by omega,left,right,by simp⟩

private theorem comm_of_pair (fire : RefFire o r f u)
    (pair : f.action.pairing = some false) : f.action = CommInstalledPorts.comm := by
  cases fire with
  | @fire i j a b patch active rule =>
    change (if a == .dupPos && b == .dupNeg then some (o r i j) else none) = some false at pair
    split at pair
    · have tags : a = .dupPos ∧ b = .dupNeg := by simpa using (by assumption : (a == .dupPos && b == .dupNeg) = true)
      obtain ⟨rfl,rfl⟩ := tags
      have choice := Option.some.inj pair
      simp only [frameOf,choice,CommInstalledPorts.comm]
    · contradiction

/-- For an actual finite run, recover the genuine COMM birth and allocated
negative row, the exact original negative parent, and all later survivor tests.
The run may use any oracle; no public pairing policy is asserted. -/
theorem actual_birth {id : Nat} (run : Schedule.Steps (RefStep o) steps ⟨g,[]⟩ r)
    (hit : extract base g r.past id .dupNeg = some tree)
    (decoded : fork tree = some (.copy outer row (.input name),false)) :
    ∃ newer f older pos front m born,
      r.past = newer ++ f :: older ∧
      Schedule.Steps (RefStep o) m ⟨g,[]⟩ ⟨f.before,older⟩ ∧
      RefFire o ⟨f.before,older⟩ f born ∧ f.action = CommInstalledPorts.comm ∧
      id = f.before.nextId + row.toNat ∧
      born.net.nodes.lookup id = some .dupNeg ∧
      tree = .output CommInstalledPorts.comm row.toNat pos (.input name) ∧
      extract base g older f.positiveId .dupPos = some pos ∧
      extract base g older f.negativeId .dupNeg = some (.input name) ∧
      fork pos = some (outer,front) ∧
      ∀ next ∈ newer, id < next.before.nextId ∧ id ≠ next.positiveId ∧ id ≠ next.negativeId := by
  obtain ⟨a,slot,pos,neg,front,rfl,pair,slots,branch,hpos,rfl⟩ := copy_shape decoded
  have slotEq : slot = row.toNat := by
    rcases slots with rfl | rfl <;> simp at branch <;> subst row <;> rfl
  subst slot
  obtain ⟨newer,f,older,age,act,idx,left,right,kept⟩ := output_birth hit
  obtain ⟨m,born,pre,fire⟩ := refFire_at_history run age
  have comm := comm_of_pair fire (by rw [act]; exact pair)
  have actEq : a = CommInstalledPorts.comm := act.symm.trans comm
  subst a
  have allocated := (CommInstalledPorts.installed_slots fire comm row false).1
  refine ⟨newer,f,older,pos,front,m,born,age,pre,fire,comm,idx,?_,by rw [comm],?_,?_,hpos,kept⟩
  · simpa only [idx] using allocated
  · simpa only [comm,CommInstalledPorts.comm,actionOf] using left
  · simpa only [comm,CommInstalledPorts.comm,actionOf] using right

/-- Source-facing birth statement: the negative parent consumed at the
actual COMM is the original compiler-seeded occurrence, and the present
request has survived every later recorded firing at its allocated row id. -/
theorem compiled_birth {id : Nat} (closed : source.Closed)
    (run : Schedule.Steps (RefStep o) steps (refInit A source) r)
    (hit : record r id .dupNeg = some tree)
    (decoded : fork tree = some (.copy outer row (.input name),false)) :
    ∃ newer f older m born,
      r.past = newer ++ f :: older ∧
      Schedule.Steps (RefStep o) m (refInit A source) ⟨f.before,older⟩ ∧
      RefFire o ⟨f.before,older⟩ f born ∧ f.action = CommInstalledPorts.comm ∧
      id = f.before.nextId + row.toNat ∧ born.net.nodes.lookup id = some .dupNeg ∧
      (f.negativeId,Tag.dupNeg) ∈ (compileRoot A source).nodes ∧
      CompiledSiteNames.seed (SourcePlacementRecovery.placement r) source f.negativeId .dupNeg = some name ∧
      ∀ next ∈ newer, id < next.before.nextId ∧ id ≠ next.positiveId ∧ id ≠ next.negativeId := by
  unfold record at hit
  rw [RefState.source_of_steps closed run] at hit
  change extract _ r.initialNet r.past id .dupNeg = some tree at hit
  rw [RefState.initialNet_of_steps run] at hit
  obtain ⟨newer,f,older,pos,front,m,born,age,pre,fire,act,idx,allocated,_,_,negative,_,kept⟩ :=
    actual_birth run hit decoded
  have sourceOrigin := input_origin negative
  exact ⟨newer,f,older,m,born,age,pre,fire,act,idx,allocated,sourceOrigin.1,sourceOrigin.2,kept⟩

/-- Public records instantiate the chronology theorem with the recovered,
injective compiler seed. The excluded key may have arbitrary outer copies. -/
theorem no_positive_row (target : record r neg .dupNeg = some tree)
    (decoded : fork tree = some (.copy outer row (.input name),false))
    (positive : labelKey r pos .dupPos = some key) : ¬ HasRow name row key := by
  simp only [labelKey,LampingReadbackConstruction.nativeFan,beq_self_eq_true,
    Bool.true_or,ite_true,NativeRetainedFanNames.key] at positive
  obtain ⟨⟨k,front⟩,found,eq⟩ := Option.map_eq_some_iff.mp positive
  change k = key at eq
  subst k
  obtain ⟨other,rec,meaning⟩ := Option.bind_eq_some_iff.mp found
  unfold record at target rec
  cases source : r.source? with
  | none => simp [source] at target
  | some term =>
    simp only [source,Option.bind_some,CompleteMeetingKeys.vertex] at target rec
    have inj : TotalProducerHistory.InjectiveOn r.initialNet
        (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) term) :=
      fun _ _ first second => CompiledSiteNames.seed_injective first second
    intro h
    have wrong := (live_row_unique inj target decoded rec meaning h).2
    cases wrong

theorem no_consumers (target : record r neg .dupNeg = some tree)
    (decoded : fork tree = some (.copy outer row (.input name),false))
    (p : ForkKey) (f : Frame) :
    NativeCommCopiedDomain.NoRetainedConsumers r f p (.copy outer row (.input name)) := by
  intro pos _ _ _ member
  rcases member with h | h | h
  · exact no_positive_row target decoded h (.inl ⟨rfl,rfl⟩)
  · exact no_positive_row target decoded h (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  · exact no_positive_row target decoded h (.inr (.inr (.inl ⟨rfl,rfl⟩)))

theorem meeting_distinct (left : record r pos .dupPos = some x)
    (right : record r neg .dupNeg = some y)
    (px : fork x = some (p,front))
    (qy : fork y = some (.copy outer row (.input name),false)) :
    ¬ HasRow name row p ∧ p ≠ .copy outer row (.input name) := by
  have key : labelKey r pos .dupPos = some p := by
    simp [labelKey,LampingReadbackConstruction.nativeFan,NativeRetainedFanNames.key,left,px]
  have absent := no_positive_row right qy key
  exact ⟨absent,fun eq => absent (eq ▸ .inl ⟨rfl,rfl⟩)⟩

/-- Actual whole-root COMM preservation for a copied request whose inner key
is an original source input. Consumer exclusion and p!=q follow from history;
no claimed equality of read results or physical scope is assumed. -/
theorem root_equiv_single_copy (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f u) (act : f.action = CommInstalledPorts.comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front))
    (qy : fork y = some (.copy outer row (.input name),false))
    (ctx : FanContext.Context (Option ForkKey)) :
    (∃ fuel, NativeBalancedFanRead.rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some term) ↔
    (∃ fuel, NativeBalancedFanRead.rawRead u.net (labelKey u) fuel [] ctx (.pin 0) = some term) :=
  NativeCommCopiedDomain.root_equiv_no_consumers wf fire act left right px qy
    (meeting_distinct left right px qy).2 (no_consumers right qy p f) ctx

end S8S10.PortOrigin.NativeCommSingleCopy
