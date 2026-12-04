import S8S10.FanExchangeGraph
import S8S10.LineageWaiting

namespace S8S10.PortOrigin.TotalProducerHistory

/-- An input name belongs to the source naming scheme. The descendants name
    both consumed parents and the actual local output slot of their interaction. -/
inductive Tree (α : Type) where
  | input (name : α)
  | output (action : Action) (slot : Nat) (positive negative : Tree α)
  deriving Repr, DecidableEq

abbrev Seed (α : Type) := Nat → Tag → Option α
def Total (g : Net Tag) (base : Seed α) : Prop :=
  ∀ {i a}, (i,a) ∈ g.nodes → ∃ x, base i a = some x

def InjectiveOn (g : Net Tag) (base : Seed α) : Prop :=
  ∀ {i j a b x}, (i,a) ∈ g.nodes → (j,b) ∈ g.nodes → base i a = some x → base j b = some x → i = j ∧ a = b

def rhs (a : Action) := nativeRhs (a.pairing.getD false) a.positive a.negative

/-- Read newest-first frames. The seed is read only on declared cells of the
    initial net. A frame rejects either consumed principal on the survivor branch. -/
def extract (base : Seed α) (g : Net Tag) : List Frame → Nat → Tag → Option (Tree α)
  | [],i,a => if (i,a) ∈ g.nodes then (base i a).map Tree.input else none
  | f :: fs,i,a =>
    if i < f.before.nextId then do
      guard (i != f.positiveId && i != f.negativeId)
      extract base g fs i a
    else do
      let slot := i - f.before.nextId
      let patch ← rhs f.action
      guard (patch.nodes.lookup slot == some a)
      return .output f.action slot (← extract base g fs f.positiveId f.action.positive)
        (← extract base g fs f.negativeId f.action.negative)

theorem base_input (hit : extract base g [] i a = some t) :
    ∃ x, t = .input x ∧ (i,a) ∈ g.nodes ∧ base i a = some x := by
  simp only [extract] at hit
  split at hit
  · obtain ⟨x,atX,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨x,rfl,by assumption,atX⟩
  · contradiction

theorem old_input (old : i < f.before.nextId) (hit : extract base g (f::fs) i a = some t) :
    (i ≠ f.positiveId ∧ i ≠ f.negativeId) ∧ extract base g fs i a = some t := by
  simp only [extract,if_pos old,guard] at hit
  split at hit <;> try contradiction
  exact ⟨by simpa using (by assumption : (i != f.positiveId && i != f.negativeId) = true),hit⟩

theorem born (fresh : ¬ i < f.before.nextId) (hit : extract base g (f::fs) i a = some t) :
    ∃ patch x y, rhs f.action = some patch ∧ patch.nodes.lookup (i-f.before.nextId) = some a ∧
      extract base g fs f.positiveId f.action.positive = some x ∧ extract base g fs f.negativeId f.action.negative = some y ∧
      t = .output f.action (i-f.before.nextId) x y := by
  simp only [extract,if_neg fresh] at hit
  obtain ⟨patch,hr,rest⟩ := Option.bind_eq_some_iff.mp hit
  simp only [guard] at rest
  split at rest <;> try contradiction
  change (extract base g fs f.positiveId f.action.positive >>= fun x =>
    extract base g fs f.negativeId f.action.negative >>= fun y =>
      some (.output f.action (i-f.before.nextId) x y)) = some t at rest
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨patch,x,y,hr,beq_iff_eq.mp (by assumption),hx,hy,(Option.some.inj rest).symm⟩

private theorem patch_lookup (rule : nativeRhs d a b = some k) (mem : (slot,tag) ∈ k.nodes) :
    k.nodes.lookup slot = some tag := by
  have all : (nativeRhs d a b).all (fun h => h.nodes.all fun v => h.nodes.lookup v.1 == some v.2) = true := by
    cases d <;> cases a <;> cases b <;> decide +kernel
  rw [rule] at all
  exact beq_iff_eq.mp (List.all_eq_true.mp all _ mem)

def Complete (base : Seed α) (g : Net Tag) (r : RefState) : Prop :=
  ∀ {i a}, (i,a) ∈ r.net.nodes → ∃ t, extract base g r.past i a = some t

theorem complete_step (before : Complete base g r) (edge : RefFire o r f u) : Complete base g u := by
  cases edge with
  | @fire p n a b k active rule =>
    let f := frameOf o r p n a b
    have patch : rhs f.action = some k := (Lineage.actual_patch a b (o r p n)).trans rule
    intro i tag mem
    rcases FanExchangeGraph.contract_member.mp mem with ⟨live,hp,hn⟩ | ⟨slot,atSlot,rfl⟩
    · obtain ⟨t,hit⟩ := before live
      refine ⟨t,?_⟩
      simp only [extract,frameOf,if_pos (Net.lt_nextId_of_mem live)]
      simp [hp,hn,guard,hit]
    · obtain ⟨x,left⟩ := before active.2.1
      obtain ⟨y,right⟩ := before active.2.2.1
      have fresh : ¬ r.net.nextId+slot < f.before.nextId := by change ¬ _ < r.net.nextId; omega
      change ∃ t, extract base g (f :: r.past) (r.net.nextId+slot) tag = some t
      simp only [extract,if_neg fresh,patch]
      change ∃ t, (do
        guard (k.nodes.lookup (r.net.nextId+slot-r.net.nextId) == some tag)
        return Tree.output f.action (r.net.nextId+slot-r.net.nextId) (← extract base g r.past p a)
          (← extract base g r.past n b)) = some t
      simp [patch_lookup rule atSlot,left,right,guard]

theorem complete_steps (before : Complete base g r) (run : Schedule.Steps (RefStep o) n r u) :
    Complete base g u := by
  induction run with
  | nil => exact before
  | cons step _ ih => obtain ⟨_,edge⟩ := step; exact ih (complete_step before edge)

/-- Every resident on every finite run has a tree. This holds for all native
    tags and every history-dependent oracle. -/
theorem total (seed : Total g base) (run : Schedule.Steps (RefStep o) n ⟨g,[]⟩ r)
    (live : (i,a) ∈ r.net.nodes) : ∃ t, extract base g r.past i a = some t := by
  apply complete_steps (r := ⟨g,[]⟩) _ run live
  intro j b resident
  obtain ⟨x,hit⟩ := seed resident
  exact ⟨.input x,by simp [extract,resident,hit]⟩

/-- A frame used a node with this complete producer tree as a principal.
    The result of the current interaction is not part of the test. -/
def Touches (base : Seed α) (g : Net Tag) (past : List Frame) (f : Frame) (t : Tree α) : Prop :=
  extract base g past f.positiveId f.action.positive = some t ∨
  extract base g past f.negativeId f.action.negative = some t

/-- Earlier frames are retained in reverse chronological order. -/
def Used (base : Seed α) (g : Net Tag) : List Frame → Tree α → Prop
  | [], _ => False
  | f :: fs, t => Touches base g fs f t ∨ Used base g fs t

variable {id : Nat}

/-- Any extracted output witnesses consumption of its parents, even when
    the original interaction is far behind the current observation. -/
theorem used_parents (hit : extract base g fs id tag = some (.output a slot x y)) :
    Used base g fs x ∧ Used base g fs y := by
  induction fs with
  | nil =>
    obtain ⟨_,eq,_,_⟩ := base_input hit
    contradiction
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨left,right⟩ := ih (old_input old hit).2
      exact ⟨.inr left,.inr right⟩
    · obtain ⟨_,_,_,_,_,px,ny,eq⟩ := born old hit
      cases eq
      exact ⟨.inl (.inl px),.inl (.inr ny)⟩

theorem used_output (hit : extract base g fs id tag = some (.output a slot x y)) :
    Used base g fs x := (used_parents hit).1

private theorem used_before_child (h : Used base g fs (.output a slot x y)) : Used base g fs x := by
  induction fs with
  | nil => exact h.elim
  | cons f fs ih =>
    rcases h with (positive | negative) | old
    · exact .inr (used_output positive)
    · exact .inr (used_output negative)
    · exact .inr (ih old)

private def Unique (base : Seed α) (g : Net Tag) (fs : List Frame) : Prop :=
  ∀ {i j a b t}, extract base g fs i a = some t → extract base g fs j b = some t → i = j ∧ a = b

private def Available (base : Seed α) (g : Net Tag) (fs : List Frame) : Prop :=
  ∀ {i a t}, extract base g fs i a = some t → ¬ Used base g fs t

/-- Each output names its parent trees and native RHS slot. A fresh output
    cannot coincide with a former output: its positive parent would already
    have been consumed. Distinct seed names on the initial net establish the input case. -/
private theorem linear (base : Seed α) (g : Net Tag) (inj : InjectiveOn g base) (fs : List Frame) : Unique base g fs ∧ Available base g fs := by
  induction fs with
  | nil =>
    constructor
    · intro i j a b t first second
      obtain ⟨x,eq,m,left⟩ := base_input first
      obtain ⟨y,eq',m',right⟩ := base_input second
      cases eq.symm.trans eq'
      exact inj m m' left right
    · exact fun _ _ => False.elim ‹False›
  | cons f fs ih =>
    obtain ⟨unique,available⟩ := ih
    constructor
    · intro i j a b t hi hj
      by_cases pi : i < f.before.nextId <;> by_cases pj : j < f.before.nextId
      · exact unique (old_input pi hi).2 (old_input pj hj).2
      · obtain ⟨_,_,_,_,_,parent,_,rfl⟩ := born pj hj
        exact False.elim (available parent (used_output (old_input pi hi).2))
      · obtain ⟨_,_,_,_,_,parent,_,rfl⟩ := born pi hi
        exact False.elim (available parent (used_output (old_input pj hj).2))
      · obtain ⟨rhs,_,_,rule,tagI,_,_,eq⟩ := born pi hi
        obtain ⟨rhs',_,_,rule',tagJ,_,_,eq'⟩ := born pj hj
        have slot := (Tree.output.inj (eq.symm.trans eq')).2.1
        obtain rfl := Option.some.inj (rule.symm.trans rule')
        obtain rfl : i = j := by omega
        exact ⟨rfl,Option.some.inj (tagI.symm.trans tagJ)⟩
    · intro i a t hit used
      by_cases old : i < f.before.nextId
      · obtain ⟨away,prior⟩ := old_input old hit
        rcases used with (left | right) | earlier
        · exact away.1 (unique prior left).1
        · exact away.2 (unique prior right).1
        · exact available prior earlier
      · obtain ⟨_,_,_,_,_,parent,_,rfl⟩ := born old hit
        rcases used with (left | right) | earlier
        · exact available parent (used_output left)
        · exact available parent (used_output right)
        · exact available parent (used_before_child earlier)

theorem fresh (inj : InjectiveOn g base) (hit : extract base g fs id tag = some t) : ¬ Used base g fs t :=
  (linear base g inj fs).2 hit

theorem unique (inj : InjectiveOn g base) (left : extract base g fs i a = some t) (right : extract base g fs j b = some t) :
    i = j ∧ a = b := (linear base g inj fs).1 left right

theorem used_append (before : Used base g fs t) (later : List Frame) : Used base g (later ++ fs) t := by
  induction later with
  | nil => exact before
  | cons f hs ih => exact Or.inr ih

/-- Once either principal fires, no continuation can expose any node
    bearing its old tree, even if a later allocation reuses its handle. -/
theorem consumed (inj : InjectiveOn g base) (h : Touches base g fs f t) (later : List Frame) :
    extract base g (later ++ f :: fs) id tag ≠ some t :=
  fun hit => fresh inj hit (used_append (show Used base g (f :: fs) t from .inl h) later)

/-- Every leaf that lacks an interpretation propagates failure to its
    ancestors. All other nodes retain their native action, slot and polarity. -/
def Tree.map? (name : α → Option β) : Tree α → Option (Tree β)
  | .input x => (name x).map Tree.input
  | .output a k x y => do return .output a k (← x.map? name) (← y.map? name)

/-- A partial interpretation of seed names commutes with decoding the
    entire history, for every query and even on a non-executable frame list. -/
theorem extract_map? (name : α → Option β) (base : Seed α) (g : Net Tag) (fs : List Frame) (i : Nat) (a : Tag) :
    extract (fun j b => (base j b).bind name) g fs i a =
      (extract base g fs i a).bind (Tree.map? name) := by
  induction fs generalizing i a with
  | nil =>
    by_cases mem : (i,a) ∈ g.nodes
    · cases hit : base i a <;> simp [extract,mem,hit,Tree.map?]
    · simp [extract,mem]
  | cons f fs ih =>
    by_cases old : i < f.before.nextId
    · simp only [extract,if_pos old,guard]
      split <;> first | exact ih i a | rfl
    · cases rule : rhs f.action with
      | none => simp [extract,old,rule]
      | some patch =>
        by_cases lab : patch.nodes.lookup (i-f.before.nextId) = some a
        · cases left : extract base g fs f.positiveId f.action.positive <;>
            cases right : extract base g fs f.negativeId f.action.negative <;>
            simp [extract,old,rule,lab,ih,left,right,Tree.map?,guard]
          all_goals split <;> simp_all
        · simp [extract,old,rule,lab,guard]; rfl

private def Supported (base : Seed α) (g : Net Tag) (r : RefState) : Prop :=
  ∀ {i a t}, extract base g r.past i a = some t → (i,a) ∈ r.net.nodes

private theorem supported_step (before : Supported base g r) (edge : RefFire o r f u) : Supported base g u := by
  cases edge with
  | @fire p n a b k active rule =>
    let f := frameOf o r p n a b
    have patch : rhs f.action = some k := (Lineage.actual_patch a b (o r p n)).trans rule
    intro i tag tree hit
    change extract base g (f :: r.past) i tag = some tree at hit
    apply FanExchangeGraph.contract_member.mpr
    by_cases old : i < f.before.nextId
    · obtain ⟨away,prior⟩ := old_input old hit
      exact .inl ⟨before prior,away⟩
    · obtain ⟨_,_,_,other,atSlot,_⟩ := born old hit
      cases Option.some.inj (other.symm.trans patch)
      obtain ⟨l,r,table,_⟩ := List.lookup_eq_some_iff.mp atSlot
      have found : (i-f.before.nextId,tag) ∈ k.nodes := by rw [table]; simp
      exact .inr ⟨_,found,Nat.add_sub_of_le (Nat.le_of_not_gt old) |>.symm⟩

/-- A successful extraction on a legal history always identifies a
    resident in the actual current net, including its native tag. -/
theorem resident (run : Schedule.Steps (RefStep o) n ⟨g,[]⟩ r) (hit : extract base g r.past i a = some tree) :
    (i,a) ∈ r.net.nodes := by
  have extend {v w} {k : Nat} (steps : Schedule.Steps (RefStep o) k v w) (start : Supported base g v) :
      Supported base g w := by
    induction steps with
    | nil => exact start
    | cons first rest ih => obtain ⟨_,edge⟩ := first; exact ih (supported_step start edge)
  exact extend run (fun first => (base_input first).choose_spec.2.1) hit

theorem resident_iff (seed : Total g base) (run : Schedule.Steps (RefStep o) n ⟨g,[]⟩ r) :
    (i,a) ∈ r.net.nodes ↔ ∃ tree, extract base g r.past i a = some tree :=
  ⟨total seed run,fun ⟨_,hit⟩ => resident run hit⟩

end S8S10.PortOrigin.TotalProducerHistory
