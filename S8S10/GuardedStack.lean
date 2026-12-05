import Lean

namespace S8S10.PortOrigin.GuardedStack

/-- A fixed branch path replaces an input prefix and preserves the whole
remaining tail. `none` in a summary means empty domain. -/
structure PrefixMap where
  take : List Bool
  put : List Bool
  deriving DecidableEq, Repr

def Denotes (s : Option PrefixMap) (before after : List Bool) : Prop :=
  ∃ m, s = some m ∧ ∃ tail, before = m.take ++ tail ∧ after = m.put ++ tail

/-- Match the produced prefix of the first path against the required
prefix of the second, absorbing unmatched bits into the relevant frontier. -/
def overlap (take put : List Bool) : List Bool → List Bool → Option PrefixMap
  | [], need => some ⟨take ++ need,put⟩
  | b :: more, [] => some ⟨take,put ++ b :: more⟩
  | b :: more, c :: need => if b = c then overlap take put more need else none

theorem overlap_spec (u y v x s t : List Bool) :
    Denotes (overlap u y v x) s t ↔
      ∃ a b, s = u ++ a ∧ v ++ a = x ++ b ∧ t = y ++ b := by
  induction v generalizing x with
  | nil =>
    simp only [overlap,Denotes,Option.some.injEq,exists_eq_left',List.nil_append]
    constructor
    · rintro ⟨b,h,k⟩
      exact ⟨x++b,b,by simpa only [List.append_assoc] using h,rfl,k⟩
    · rintro ⟨a,b,h,rfl,k⟩
      exact ⟨b,by simpa only [List.append_assoc] using h,k⟩
  | cons c more ih =>
    cases x with
    | nil =>
      simp only [overlap,Denotes,Option.some.injEq,exists_eq_left',List.nil_append]
      constructor
      · rintro ⟨a,h,k⟩
        exact ⟨a,(c::more)++a,h,rfl,by simpa only [List.append_assoc] using k⟩
      · rintro ⟨a,b,h,hb,k⟩
        subst b
        exact ⟨a,h,by simpa only [List.append_assoc] using k⟩
    | cons d need =>
      by_cases same : c = d
      · subst d
        simpa only [overlap,if_pos rfl,List.cons_append,List.cons.injEq,true_and] using ih need
      · rw [overlap,if_neg same]
        constructor
        · rintro ⟨m,e,_⟩
          cases e
        · rintro ⟨a,b,_,eq,_⟩
          exact (same (List.cons.inj eq).1).elim

/-- First follow `p`, then follow `q`. -/
def compose (p q : Option PrefixMap) : Option PrefixMap := do
  let a ← p
  let b ← q
  overlap a.take b.put a.put b.take

theorem compose_spec (p q : Option PrefixMap) (s t : List Bool) :
    Denotes (compose p q) s t ↔ ∃ middle, Denotes p s middle ∧ Denotes q middle t := by
  cases p with
  | none => simp [compose,Denotes]
  | some a =>
    cases q with
    | none => simp [compose,Denotes]
    | some b =>
      change Denotes (overlap a.take b.put a.put b.take) s t ↔ _
      rw [overlap_spec]
      constructor
      · rintro ⟨x,y,h,eq,k⟩
        exact ⟨a.put++x,⟨a,rfl,x,h,rfl⟩,⟨b,rfl,y,eq,k⟩⟩
      · rintro ⟨middle,⟨p,hp,x,h,j⟩,⟨q,hq,y,l,k⟩⟩
        cases hp
        cases hq
        exact ⟨x,y,h,j.symm.trans l,k⟩

inductive Op where
  | idle
  | push (b : Bool)
  | pop (b : Bool)
  deriving DecidableEq, Repr

def Op.summary : Op → PrefixMap
  | .idle => ⟨[],[]⟩
  | .push b => ⟨[],[b]⟩
  | .pop b => ⟨[b],[]⟩

def summarize : List Op → Option PrefixMap
  | [] => some ⟨[],[]⟩
  | op :: rest => compose (some op.summary) (summarize rest)

/-- Operational relation on a fixed sequence of guarded branch operations. -/
inductive Runs : List Op → List Bool → List Bool → Prop where
  | nil : Runs [] s s
  | idle : Runs rest s t → Runs (.idle :: rest) s t
  | push : Runs rest (b::s) t → Runs (.push b :: rest) s t
  | pop : Runs rest s t → Runs (.pop b :: rest) (b::s) t

theorem summarize_spec (w : List Op) (s t : List Bool) :
    Denotes (summarize w) s t ↔ Runs w s t := by
  induction w generalizing s with
  | nil =>
    constructor
    · rintro ⟨m,h,tail,e,f⟩
      cases h
      simp only [List.nil_append] at e f
      subst s
      subst t
      exact .nil
    · intro h
      cases h
      exact ⟨_,rfl,_,rfl,rfl⟩
  | cons op rest ih =>
    rw [summarize,compose_spec]
    simp only [ih]
    cases op with
    | idle =>
      constructor
      · rintro ⟨_,⟨_,e,tail,rfl,rfl⟩,walk⟩
        cases e
        exact .idle walk
      · intro walk
        cases walk with
        | idle go => exact ⟨s,⟨_,rfl,s,rfl,rfl⟩,go⟩
    | push b =>
      constructor
      · rintro ⟨_,⟨_,e,tail,rfl,rfl⟩,walk⟩
        cases e
        exact .push walk
      · intro walk
        cases walk with
        | push go => exact ⟨b::s,⟨_,rfl,s,rfl,rfl⟩,go⟩
    | pop b =>
      constructor
      · rintro ⟨_,⟨_,e,tail,rfl,rfl⟩,walk⟩
        cases e
        exact .pop walk
      · intro walk
        cases walk with
        | pop go => exact ⟨_,⟨_,rfl,_,rfl,rfl⟩,go⟩

theorem restored_head (b : Bool) :
    summarize [.pop b,.push b] = some ⟨[b],[b]⟩ := rfl

theorem rejected_cross (a b : Bool) (h : a ≠ b) :
    summarize [.push a,.pop b] = none := by simp [summarize,compose,Op.summary,overlap,h]

/-- Exact equality of the represented partial maps determines the normal
form, including its domain. The shortest accepted input has empty tail. -/
theorem extensional (p q : Option PrefixMap)
    (same : ∀ s t, Denotes p s t ↔ Denotes q s t) : p = q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some y =>
      obtain ⟨m,e,_⟩ := (same y.take y.put).mpr ⟨y,rfl,[],by simp,by simp⟩
      cases e
  | some x =>
    cases q with
    | none =>
      obtain ⟨m,e,_⟩ := (same x.take x.put).mp ⟨x,rfl,[],by simp,by simp⟩
      cases e
    | some y =>
      obtain ⟨_,e,a,eq,out⟩ := (same x.take x.put).mp ⟨x,rfl,[],by simp,by simp⟩
      cases e
      obtain ⟨_,e,b,rev,_⟩ := (same y.take y.put).mpr ⟨y,rfl,[],by simp,by simp⟩
      cases e
      have la := congrArg List.length eq
      have lb := congrArg List.length rev
      simp only [List.length_append] at la lb
      have ea : a = [] := List.length_eq_zero_iff.mp (by omega)
      subst a
      simp only [List.append_nil] at eq out
      cases x
      cases y
      cases eq
      cases out
      rfl

theorem Runs.append (left : Runs xs s u) (right : Runs ys u t) :
    Runs (xs ++ ys) s t := by
  induction left with
  | nil => exact right
  | idle _ ih => exact .idle (ih right)
  | push _ ih => exact .push (ih right)
  | pop _ ih => exact .pop (ih right)

theorem Runs.split (xs ys : List Op) (walk : Runs (xs ++ ys) s t) :
    ∃ u, Runs xs s u ∧ Runs ys u t := by
  induction xs generalizing s with
  | nil => exact ⟨s,.nil,walk⟩
  | cons op xs ih =>
    cases op with
    | idle =>
      cases walk with
      | idle tail =>
        obtain ⟨u,left,right⟩ := ih tail
        exact ⟨u,.idle left,right⟩
    | push b =>
      cases walk with
      | push tail =>
        obtain ⟨u,left,right⟩ := ih tail
        exact ⟨u,.push left,right⟩
    | pop b =>
      cases walk with
      | pop tail =>
        obtain ⟨u,left,right⟩ := ih tail
        exact ⟨u,.pop left,right⟩

theorem summarize_append (xs ys : List Op) :
    summarize (xs ++ ys) = compose (summarize xs) (summarize ys) := by
  apply extensional
  intro s t
  simp only [compose_spec,summarize_spec]
  exact ⟨Runs.split xs ys,fun ⟨_,left,right⟩ => left.append right⟩

theorem compose_assoc (a b c : Option PrefixMap) :
    compose (compose a b) c = compose a (compose b c) := by
  apply extensional
  intro s t
  simp only [compose_spec]
  exact ⟨fun ⟨_,⟨v,l,m⟩,r⟩ => ⟨v,l,_,m,r⟩,
    fun ⟨_,l,w,m,r⟩ => ⟨w,⟨_,l,m⟩,r⟩⟩

end S8S10.PortOrigin.GuardedStack
