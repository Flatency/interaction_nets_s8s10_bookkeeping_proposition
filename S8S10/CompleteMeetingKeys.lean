import S8S10.CompiledSiteNames
import S8S10.TotalProducerHistory
import S8S10.BilateralPortAncestry

namespace S8S10.PortOrigin.CompleteMeetingKeys

open TotalProducerHistory (Tree)
open CompiledSiteNames (Name)
open SourcePlacementRecovery (placement fromGraph)
open HistoryOracle (LiveFan)
open BilateralPortAncestry (Origin origin grid)
open SourceForkRequests (lookup)
open Schedule (Steps)

abbrev Key := Tree Name × Tree Name

/-- Leaves are source syntax positions, binder-tree routes, erasers or the
    distinguished root. Descendants use the earlier action and its output
    slot. Neither a runtime identifier nor the current pairing is in a key. -/
def vertex (t : Term) (r : RefState) := TotalProducerHistory.extract (CompiledSiteNames.seed (placement r) t) r.initialNet r.past

def key (t : Term) (r : RefState) (p n : Nat) : Option Key := do
  return (← vertex t r p .dupPos, ← vertex t r n .dupNeg)

theorem key_iff : key t r p n = some k ↔ vertex t r p .dupPos = some k.1 ∧ vertex t r n .dupNeg = some k.2 := by
  rcases k with ⟨u,v⟩
  cases a : vertex t r p .dupPos <;> cases b : vertex t r n .dupNeg <;> simp [key,a,b]

theorem resident (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    (i,a) ∈ r.net.nodes ↔ ∃ tree, vertex t r i a = some tree := by
  have seed : TotalProducerHistory.Total r.initialNet (CompiledSiteNames.seed (placement r) t) := by
    intro id tag mem
    exact CompiledSiteNames.seed_total (SourcePlacementRecovery.compile_recovered ct pre ▸ mem)
  have fromStart : Steps (RefStep o) k ⟨r.initialNet,[]⟩ r := by
    rw [RefState.initialNet_of_steps pre]; exact pre
  exact TotalProducerHistory.resident_iff seed fromStart

theorem total (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (live : LiveFan r p n) :
    ∃ id, key t r p n = some id := by
  obtain ⟨a,ha⟩ := (resident ct pre).mp live.2.1
  obtain ⟨b,hb⟩ := (resident ct pre).mp live.2.2.1
  exact ⟨(a,b),key_iff.mpr ⟨ha,hb⟩⟩

theorem unique (first : key t r p n = some k) (second : key t r i j = some k) : p = i ∧ n = j := by
  have inj : TotalProducerHistory.InjectiveOn r.initialNet (CompiledSiteNames.seed (placement r) t) :=
    fun _ _ a b => CompiledSiteNames.seed_injective a b
  exact ⟨(TotalProducerHistory.unique inj (key_iff.mp first).1 (key_iff.mp second).1).1,
    (TotalProducerHistory.unique inj (key_iff.mp first).2 (key_iff.mp second).2).1⟩

/-- Evaluate the partial previous naming convention on the complete tree.
    It can still decline to name an administrative leaf. -/
def legacy (A : Placement) (t : Term) (g : Net Tag) : Tree Name → Option SocketCausality.Tree
  | .input name => (CompiledSiteNames.resolve A t name).bind fun (id,tag) => SocketCausality.extract g [] id tag
  | .output a slot p n => return .output a slot (← legacy A t g p) (← legacy A t g n)

theorem legacy_eq {id : Nat} (hit : TotalProducerHistory.extract (CompiledSiteNames.seed A t) g fs id tag = some tree) :
    SocketCausality.extract g fs id tag = legacy A t g tree := by
  induction fs generalizing id tag tree with
  | nil =>
    obtain ⟨name,rfl,_,seed⟩ := TotalProducerHistory.base_input hit
    simp [legacy,CompiledSiteNames.seed_resolves seed]
  | cons f fs ih =>
    by_cases older : id < f.before.nextId
    · obtain ⟨⟨hp,hn⟩,old⟩ := TotalProducerHistory.old_input older hit
      simpa [SocketCausality.extract,older,hp,hn] using ih old
    · obtain ⟨patch,p,n,born,slot,hp,hn,rfl⟩ := TotalProducerHistory.born older hit
      simp only [SocketCausality.extract,if_neg older]
      change (TotalProducerHistory.rhs f.action >>= _) = _
      simp [legacy,born,slot,guard,ih hp,ih hn]

def oldKey (A : Placement) (t : Term) (g : Net Tag) (k : Key) : Option ProducerBindingTransport.Key := do
  return (← legacy A t g k.1, ← legacy A t g k.2)

theorem old_key_eq (hit : key t r p n = some k) :
    ProducerBindingTransport.key r p n = oldKey (placement r) t r.initialNet k := by
  obtain ⟨pos,neg⟩ := key_iff.mp hit
  simp only [ProducerBindingTransport.key,SocketCausality.atNode,oldKey,legacy_eq pos,legacy_eq neg]

/-- Read BOTH parents for a crossing and only the moving fan for a spread.
    This interpreter never needs the previous partial key. -/
def ancestry (A : Placement) (t : Term) : Tree Name → Option Origin
  | .input name => (CompiledSiteNames.resolve A t name).bind fun (id,_) => (lookup A t id).map Origin.fork
  | .output a slot p n =>
    match a.pairing with
    | some true => none
    | some false => do grid (← ancestry A t p) (← ancestry A t n) slot
    | none =>
      if a.positive = .dupPos then (ancestry A t p).map (.spread a slot)
      else if a.negative = .dupNeg then (ancestry A t n).map (.spread a slot)
      else none

theorem ancestry_eq {id : Nat} (hit : TotalProducerHistory.extract (CompiledSiteNames.seed A t) g fs id tag = some tree) :
    origin (lookup A t) fs id = ancestry A t tree := by
  induction fs generalizing id tag tree with
  | nil =>
    obtain ⟨name,rfl,_,seed⟩ := TotalProducerHistory.base_input hit
    simp [origin,ancestry,CompiledSiteNames.seed_resolves seed]
  | cons f fs ih =>
    by_cases older : id < f.before.nextId
    · obtain ⟨apart,old⟩ := TotalProducerHistory.old_input older hit
      simpa only [origin,if_pos older,if_neg (not_or_intro apart.1 apart.2)] using ih old
    · obtain ⟨_,p,n,_,_,hp,hn,rfl⟩ := TotalProducerHistory.born older hit
      cases choice : f.action.pairing with
      | none => simp only [origin,if_neg older,ancestry,choice,ih hp,ih hn]
      | some b => cases b <;> simp only [origin,if_neg older,ancestry,choice,ih hp,ih hn]

private theorem recovered (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    Steps (RefStep o) k (refInit (placement r) t) r := by
  unfold refInit
  rw [SourcePlacementRecovery.compile_recovered ct pre,RefState.initialNet_of_steps pre]
  exact pre

/-- Every waiting pair has a unique name at that state and the name yields
    two ancestries ending at source binder partitions, for *all* placements
    and all past choices. The current rule is not part of the name. -/
theorem pair (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (live : LiveFan r p n) :
    ∃ nm pos neg, key t r p n = some nm ∧
      ancestry (placement r) t nm.1 = some pos ∧ ancestry (placement r) t nm.2 = some neg ∧
      (∀ w ∈ pos.leaves ++ neg.leaves, SourceForkRequests.Truth t w) ∧
      ∀ i j, key t r i j = some nm → i = p ∧ j = n := by
  obtain ⟨nm,id⟩ := total ct pre live
  obtain ⟨pos,hp,_,pt⟩ := BilateralPortAncestry.live ct (recovered ct pre) live.2.1 (.inl rfl)
  obtain ⟨neg,hn,_,nt⟩ := BilateralPortAncestry.live ct (recovered ct pre) live.2.2.1 (.inr rfl)
  exact ⟨nm,pos,neg,id,(ancestry_eq (key_iff.mp id).1).symm.trans hp,
    (ancestry_eq (key_iff.mp id).2).symm.trans hn,
    fun w mem => (List.mem_append.mp mem).elim (fun m => (pt w m).2) (fun m => (nt w m).2),
    fun _ _ other => unique other id⟩

/-- Same complete producer name across two runs entails the same two
    full fan ancestries even if a passive ancestor of the old decoder was
    unnamed. No correspondence of node ids, times or four bindings is supplied. -/
theorem across (pre : Steps (RefStep o) k (refInit A t) r)
    (alt : Steps (RefStep b) l (refInit A t) u)
    (one : key t r p n = some nm) (two : key t u i j = some nm) :
    origin (lookup (placement r) t) r.past p = origin (lookup (placement u) t) u.past i ∧
    origin (lookup (placement r) t) r.past n = origin (lookup (placement u) t) u.past j := by
  have same : placement r = placement u := congrArg fromGraph
    ((RefState.initialNet_of_steps pre).trans (RefState.initialNet_of_steps alt).symm)
  obtain ⟨rp,rn⟩ := key_iff.mp one
  obtain ⟨up,un⟩ := key_iff.mp two
  exact ⟨(ancestry_eq rp).trans (same ▸ (ancestry_eq up).symm),(ancestry_eq rn).trans (same ▸ (ancestry_eq un).symm)⟩

/-- Once the waiting pair fires, no later pair on that execution can carry
    its name. Both ANN and COMM are included. -/
theorem once (pre : Steps (RefStep o) k (refInit A t) r) (fire : RefFire o r f u)
    (fan : f.action.pairing.isSome) (id : key t r f.positiveId f.negativeId = some nm)
    (tail : Schedule.Trace (RefFire o) fs u z) : key t z i j ≠ some nm := by
  obtain ⟨before,trace,_⟩ := pre.labels
  have appended := (trace.append (.cons fire tail)).steps
  have seed : z.initialNet = r.initialNet :=
    (RefState.initialNet_of_steps appended).trans (RefState.initialNet_of_steps pre).symm
  have log : z.past = fs.reverse ++ f :: r.past := by
    rw [FixedReference.past_of_trace tail]; cases fire; rfl
  have pos : f.action.positive = .dupPos := by
    cases fire with
    | @fire _ _ a b _ _ _ =>
      change (if a == .dupPos && b == .dupNeg then some _ else none).isSome at fan
      split at fan
      · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (by assumption)).1
      · contradiction
  have hit := (key_iff.mp id).1
  have used : TotalProducerHistory.Touches (CompiledSiteNames.seed (placement r) t) r.initialNet r.past f nm.1 :=
    .inl (pos ▸ hit)
  have inj : TotalProducerHistory.InjectiveOn r.initialNet (CompiledSiteNames.seed (placement r) t) :=
    fun _ _ a b => CompiledSiteNames.seed_injective a b
  intro again
  have impossible := (key_iff.mp again).1
  unfold vertex at impossible
  rw [show placement z = placement r from congrArg fromGraph seed,seed,log] at impossible
  exact TotalProducerHistory.consumed inj used fs.reverse impossible

end S8S10.PortOrigin.CompleteMeetingKeys
