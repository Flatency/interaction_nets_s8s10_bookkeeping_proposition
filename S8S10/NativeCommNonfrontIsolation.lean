import S8S10.NativeCommSingleCopy

namespace S8S10.PortOrigin.NativeCommNonfrontIsolation
open TotalProducerHistory (Tree Seed extract)
open CompiledSiteNames (Name)
open LampingReadbackConstruction (ForkKey fork)
open NativeRetainedFanNames (record labelKey)
open NativeCommInputOrigin (Mentions original_of_nonfront fork_leaf live_input_unique)

/-- Reflexive syntactic containment of one decoded key in another. It does
not identify their full producer trees. -/
def Contains (needle : ForkKey) : ForkKey → Prop
  | .input n => .input n = needle
  | .copy p i q => .copy p i q = needle ∨ Contains needle p ∨ Contains needle q

private theorem contains_self (q : ForkKey) : Contains q q := by
  cases q <;> first | exact rfl | exact .inl rfl

private theorem contains_trans (h : Contains a b) (k : Contains b c) : Contains a c := by
  induction c with
  | input => exact k ▸ h
  | copy p i q hp hq =>
    rcases k with rfl | k | k
    · exact h
    · exact .inr (.inl (hp k))
    · exact .inr (.inr (hq k))

private def weight : ForkKey → Nat
  | .input _ => 1
  | .copy p _ q => weight p + weight q + 1

private theorem contains_weight (h : Contains a b) : weight a ≤ weight b := by
  induction b with
  | input => exact h ▸ Nat.le_refl _
  | copy p i q hp hq =>
    rcases h with rfl | h | h
    · exact Nat.le_refl _
    · have bound := hp h; simp only [weight]; omega
    · have bound := hq h; simp only [weight]; omega

private theorem no_right_cycle : ¬ Contains (.copy a i b) b := by
  intro h
  have bound := contains_weight h
  simp only [weight] at bound
  omega

private theorem contains_input (h : Contains (.input name) key) : Mentions name key := by
  induction key with
  | input n => exact ForkKey.input.inj h
  | copy p i q hp hq =>
    rcases h with bad | h | h
    · cases bad
    · exact .inl (hp h)
    · exact .inr (hq h)

/-- Exhaustive inverse decoder for a non-front copy. Only a pairing=false
output in row 0/1 can produce it; its negative parent has the exact inner
key with front=false. Ordinary propagation and columns always set front=true. -/
theorem copy_shape (hit : fork tree = some (.copy outer row inner,false)) :
    ∃ action slot pos neg front,
      tree = .output action slot pos neg ∧ action.pairing = some false ∧
      (slot = 0 ∨ slot = 1) ∧ (slot == 1) = row ∧
      fork pos = some (outer,front) ∧ fork neg = some (inner,false) := by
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
            all_goals exact ⟨_,_,_,_,_,rfl,pair,by simp,by simp,hl,hr⟩
      · simp [fork,pair] at hit


/-- Simultaneous chronological invariant for ALL decoded non-front keys.
The inner-key uniqueness is applied in the birth frame's OLD prefix. No
injectivity of the folded decoder or equality of full trees is assumed. -/
theorem live_nonfront_unique (inj : TotalProducerHistory.InjectiveOn g base)
    {id peer : Nat}
    (target : extract base g fs id tag = some tree)
    (decoded : fork tree = some (q,false))
    (other : extract base g fs peer kind = some otherTree)
    (readOther : fork otherTree = some (key,front))
    (contains : Contains q key) : id = peer ∧ tag = kind := by
  induction fs generalizing id peer tag kind tree otherTree q key front with
  | nil =>
    obtain ⟨name,rfl,_,_⟩ := TotalProducerHistory.base_input target
    have inputKey : q = .input name := by
      cases name with
      | root => simp [fork] at decoded
      | site addr role =>
        cases role <;> simp [fork] at decoded
        case fork route => exact decoded.symm
    subst q
    exact live_input_unique inj target other (fork_leaf readOther (contains_input contains))
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨away,prior⟩ := TotalProducerHistory.old_input old target
      by_cases oldOther : peer < f.before.nextId
      · exact ih prior decoded (TotalProducerHistory.old_input oldOther other).2 readOther contains
      · obtain ⟨_,l,r,_,_,left,right,rfl⟩ := TotalProducerHistory.born oldOther other
        rcases NativeCommSingleCopy.output_cases readOther with
          ⟨_,same⟩ | ⟨_,same⟩ | ⟨p,n,b,hp,hn,rfl,_⟩
        · exact False.elim (away.1 (ih prior decoded left same contains).1)
        · exact False.elim (away.2 (ih prior decoded right same contains).1)
        · rcases contains with eq | h | h
          · have inner : Contains n q := eq ▸ .inr (.inr (contains_self n))
            have sameId := (ih right hn prior decoded inner).1
            exact False.elim (away.2 sameId.symm)
          · exact False.elim (away.1 (ih prior decoded left hp h).1)
          · exact False.elim (away.2 (ih prior decoded right hn h).1)
    · obtain ⟨patch,l,r,rule,atId,left,right,rfl⟩ := TotalProducerHistory.born old target
      cases q with
      | input name =>
        have impossible := original_of_nonfront decoded
        cases impossible
      | copy outer row inner =>
        obtain ⟨a,s,lp,rn,b,shape,_,slots,rowEq,hp,hn⟩ := copy_shape decoded
        obtain ⟨rfl,rfl,rfl,rfl⟩ := Tree.output.inj shape
        have before : ∀ {j c t k b}, extract base g fs j c = some t →
            fork t = some (k,b) → ¬ Contains (.copy outer row inner) k := by
          intro j c t k b hit dec occurs
          have innerOccurs : Contains inner k :=
            contains_trans (show Contains inner (.copy outer row inner) from .inr (.inr (contains_self inner))) occurs
          obtain ⟨rfl,rfl⟩ := ih right hn hit dec innerOccurs
          have sameTree := Option.some.inj (right.symm.trans hit)
          rw [← sameTree] at dec
          have sameKey := (Prod.mk.inj (Option.some.inj (hn.symm.trans dec))).1
          exact no_right_cycle (sameKey ▸ occurs)
        by_cases oldOther : peer < f.before.nextId
        · exact False.elim (before (TotalProducerHistory.old_input oldOther other).2 readOther contains)
        · obtain ⟨patch',l',r',rule',atPeer,left',right',rfl⟩ := TotalProducerHistory.born oldOther other
          rcases NativeCommSingleCopy.output_cases readOther with
            ⟨_,same⟩ | ⟨_,same⟩ | ⟨p,n,b',hp',hn',rfl,slots'⟩
          · exact False.elim (before left' same contains)
          · exact False.elim (before right' same contains)
          · rcases contains with eq | h | h
            · have bit := (ForkKey.copy.inj eq).2.1
              have sameSlot : id - f.before.nextId = peer - f.before.nextId := by
                rcases slots with h | h <;> rcases slots' with h' | h' <;>
                  simp [h,h'] at rowEq bit ⊢ <;> simp_all
              have ids : id = peer := by omega
              subst peer
              obtain rfl := Option.some.inj (rule.symm.trans rule')
              exact ⟨rfl,Option.some.inj (atId.symm.trans atPeer)⟩
            · exact False.elim (before left' hp' h)
            · exact False.elim (before right' hn' h)

/-- These are ALL non-front decoder cases. ForkKey has only input/copy;
input must be a genuine compiler fork name, and copy must be a non-front row. -/
theorem nonfront_cases (hit : fork tree = some (q,false)) :
    (∃ addr route, tree = .input (.site addr (.fork route)) ∧
      q = .input (.site addr (.fork route))) ∨
    (∃ a slot pos neg outer inner front,
      tree = .output a slot pos neg ∧ a.pairing = some false ∧
      (slot = 0 ∨ slot = 1) ∧ fork pos = some (outer,front) ∧
      fork neg = some (inner,false) ∧ q = .copy outer (slot == 1) inner) := by
  cases q with
  | input name =>
    have original := original_of_nonfront hit
    subst tree
    cases name with
    | root => simp [fork] at hit
    | site addr role =>
      cases role <;> simp [fork] at hit
      case fork route => exact .inl ⟨addr,route,rfl,rfl⟩
  | copy outer row inner =>
    obtain ⟨a,slot,pos,neg,front,treeEq,pair,slots,branch,left,right⟩ := copy_shape hit
    exact .inr ⟨a,slot,pos,neg,outer,inner,front,treeEq,pair,slots,left,right,by rw [branch]⟩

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
negative row, the exact negative parent and its non-front inner key, and all later survivor tests.
The run may use any oracle; no public pairing policy is asserted. -/
theorem actual_birth {id : Nat} (run : Schedule.Steps (RefStep o) steps ⟨g,[]⟩ r)
    (hit : extract base g r.past id .dupNeg = some tree)
    (decoded : fork tree = some (.copy outer row inner,false)) :
    ∃ newer f older pos neg front m born,
      r.past = newer ++ f :: older ∧
      Schedule.Steps (RefStep o) m ⟨g,[]⟩ ⟨f.before,older⟩ ∧
      RefFire o ⟨f.before,older⟩ f born ∧ f.action = CommInstalledPorts.comm ∧
      id = f.before.nextId + row.toNat ∧
      born.net.nodes.lookup id = some .dupNeg ∧
      tree = .output CommInstalledPorts.comm row.toNat pos neg ∧
      extract base g older f.positiveId .dupPos = some pos ∧
      extract base g older f.negativeId .dupNeg = some neg ∧
      fork pos = some (outer,front) ∧ fork neg = some (inner,false) ∧
      ∀ next ∈ newer, id < next.before.nextId ∧ id ≠ next.positiveId ∧ id ≠ next.negativeId := by
  obtain ⟨a,slot,pos,neg,front,rfl,pair,slots,branch,hpos,hneg⟩ := copy_shape decoded
  have slotEq : slot = row.toNat := by
    rcases slots with rfl | rfl <;> simp at branch <;> subst row <;> rfl
  subst slot
  obtain ⟨newer,f,older,age,act,idx,left,right,kept⟩ := NativeCommSingleCopy.output_birth hit
  obtain ⟨m,born,pre,fire⟩ := refFire_at_history run age
  have comm := comm_of_pair fire (by rw [act]; exact pair)
  have actEq : a = CommInstalledPorts.comm := act.symm.trans comm
  subst a
  have allocated := (CommInstalledPorts.installed_slots fire comm row false).1
  refine ⟨newer,f,older,pos,neg,front,m,born,age,pre,fire,comm,idx,?_,by rw [comm],?_,?_,hpos,hneg,kept⟩
  · simpa only [idx] using allocated
  · simpa only [comm,CommInstalledPorts.comm,actionOf] using left
  · simpa only [comm,CommInstalledPorts.comm,actionOf] using right

/-- Source-facing version of actual_birth: BOTH parent records are the
public recovered records at the real birth pre-state. The inner key's
non-front condition is asserted there, before it is consumed by this COMM. -/
theorem compiled_birth {id : Nat} (closed : source.Closed)
    (run : Schedule.Steps (RefStep o) steps (refInit A source) r)
    (hit : record r id .dupNeg = some tree)
    (decoded : fork tree = some (.copy outer row inner,false)) :
    ∃ newer f older pos neg front m born,
      r.past = newer ++ f :: older ∧
      Schedule.Steps (RefStep o) m (refInit A source) ⟨f.before,older⟩ ∧
      RefFire o ⟨f.before,older⟩ f born ∧ f.action = CommInstalledPorts.comm ∧
      id = f.before.nextId + row.toNat ∧ born.net.nodes.lookup id = some .dupNeg ∧
      tree = .output CommInstalledPorts.comm row.toNat pos neg ∧
      record ⟨f.before,older⟩ f.positiveId .dupPos = some pos ∧
      record ⟨f.before,older⟩ f.negativeId .dupNeg = some neg ∧
      fork pos = some (outer,front) ∧ fork neg = some (inner,false) ∧
      ∀ next ∈ newer, id < next.before.nextId ∧ id ≠ next.positiveId ∧ id ≠ next.negativeId := by
  unfold record at hit
  rw [RefState.source_of_steps closed run] at hit
  change extract _ r.initialNet r.past id .dupNeg = some tree at hit
  rw [RefState.initialNet_of_steps run] at hit
  obtain ⟨newer,f,older,pos,neg,front,m,born,age,pre,fire,act,idx,allocated,shape,left,right,px,qy,kept⟩ :=
    actual_birth run hit decoded
  have publicRecord {j tag t}
      (found : extract (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) source)
        (compileRoot A source) older j tag = some t) : record ⟨f.before,older⟩ j tag = some t := by
    simpa only [record,RefState.source_of_steps closed pre,Option.bind_some,CompleteMeetingKeys.vertex,
      SourcePlacementRecovery.placement,RefState.initialNet_of_steps pre,RefState.initialNet_of_steps run] using found
  exact ⟨newer,f,older,pos,neg,front,m,born,age,pre,fire,act,idx,allocated,shape,
    publicRecord left,publicRecord right,px,qy,kept⟩

/-- Under the proved live invariant, key containment forces full-tree equality
as a CONSEQUENCE of resident equality, not as an assumption on the decoder. -/
theorem live_nonfront_exact (inj : TotalProducerHistory.InjectiveOn g base)
    {id peer : Nat}
    (target : extract base g fs id tag = some tree)
    (decoded : fork tree = some (q,false))
    (other : extract base g fs peer kind = some otherTree)
    (readOther : fork otherTree = some (key,front))
    (contains : Contains q key) :
    id = peer ∧ tag = kind ∧ tree = otherTree ∧ key = q ∧ front = false := by
  obtain ⟨rfl,rfl⟩ := live_nonfront_unique inj target decoded other readOther contains
  have same := Option.some.inj (target.symm.trans other)
  subst otherTree
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (decoded.symm.trans readOther))
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Every actual negative non-front public record excludes its key, and every
key containing it, from ALL positive public annotations. -/
theorem no_positive_contains (target : record r neg .dupNeg = some tree)
    (decoded : fork tree = some (q,false))
    (positive : labelKey r pos .dupPos = some key) : ¬ Contains q key := by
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
    have wrong := (live_nonfront_unique inj target decoded rec meaning h).2
    cases wrong

theorem no_consumers (target : record r neg .dupNeg = some tree)
    (decoded : fork tree = some (q,false)) (p : ForkKey) (f : Frame) :
    NativeCommCopiedDomain.NoRetainedConsumers r f p q := by
  intro pos _ _ _ member
  rcases member with h | h | h
  · exact no_positive_contains target decoded h (contains_self q)
  · exact no_positive_contains target decoded h (.inr (.inr (contains_self q)))
  · exact no_positive_contains target decoded h (.inr (.inr (contains_self q)))

theorem meeting_distinct (left : record r pos .dupPos = some x)
    (right : record r neg .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,false)) :
    ¬ Contains q p ∧ p ≠ q := by
  have key : labelKey r pos .dupPos = some p := by
    simp [labelKey,LampingReadbackConstruction.nativeFan,NativeRetainedFanNames.key,left,px]
  have absent := no_positive_contains right qy key
  exact ⟨absent,fun eq => absent (eq ▸ contains_self q)⟩

/-- ALL front=false actual COMM firings with successfully decoded public
records preserve finite whole-root keyed readback. Distinctness and exclusion
are derived from history; auxiliary matching and feedback are unrestricted. -/
theorem root_equiv_nonfront (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f u) (act : f.action = CommInstalledPorts.comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,false))
    (ctx : FanContext.Context (Option ForkKey)) :
    (∃ fuel, NativeBalancedFanRead.rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some term) ↔
    (∃ fuel, NativeBalancedFanRead.rawRead u.net (labelKey u) fuel [] ctx (.pin 0) = some term) :=
  NativeCommCopiedDomain.root_equiv_no_consumers wf fire act left right px qy
    (meeting_distinct left right px qy).2 (no_consumers right qy p f) ctx

end S8S10.PortOrigin.NativeCommNonfrontIsolation
