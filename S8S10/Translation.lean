import S8S10.Interaction

namespace S8S10

/-- Untyped terms with de Bruijn indices, zero denoting the nearest binder. -/
inductive Term where
  | var (index : Nat)
  | lam (body : Term)
  | app (fn arg : Term)
  deriving DecidableEq, Repr

namespace Term

def Scoped (depth : Nat) : Term → Prop
  | .var i => i < depth
  | .lam b => b.Scoped (depth + 1)
  | .app f a => f.Scoped depth ∧ a.Scoped depth

abbrev Closed (t : Term) := t.Scoped 0

def liftRename (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

def rename (ρ : Nat → Nat) : Term → Term
  | .var i => .var (ρ i)
  | .lam b => .lam (b.rename (liftRename ρ))
  | .app f a => .app (f.rename ρ) (a.rename ρ)

def liftSubst (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i+1 => (σ i).rename Nat.succ

def substitute (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .lam b => .lam (b.substitute (liftSubst σ))
  | .app f a => .app (f.substitute σ) (a.substitute σ)

def instantiate (b a : Term) : Term :=
  b.substitute (fun | 0 => a | i+1 => .var i)

/-- Full contextual beta reduction, independent of interaction nets and placement. -/
inductive Beta : Term → Term → Prop
  | contract (b a) : Beta (.app (.lam b) a) (b.instantiate a)
  | body : Beta b b' → Beta (.lam b) (.lam b')
  | fn : Beta f f' → Beta (.app f a) (.app f' a)
  | arg : Beta a a' → Beta (.app f a) (.app f a')

inductive Reduces : Term → Term → Prop
  | refl (t) : Reduces t t
  | step : Beta s t → Reduces t u → Reduces s u

def isLam : Term → Bool
  | .lam _ => true
  | _ => false

def normal : Term → Bool
  | .var _ => true
  | .lam b => b.normal
  | .app f a => !f.isLam && f.normal && a.normal

def NormalFormOf (source result : Term) : Prop :=
  source.Reduces result ∧ result.normal = true

/-- The leftmost outermost reference step enters lambda bodies and neutral arguments. -/
def nextBeta : Term → Option Term
  | .var _ => none
  | .lam b => b.nextBeta.map .lam
  | .app f a =>
    match f with
    | .lam b => some (b.instantiate a)
    | _ => match f.nextBeta with
      | some f' => some (.app f' a)
      | none => a.nextBeta.map (.app f)

theorem scoped_rename {m n : Nat} {t : Term} (ht : t.Scoped m)
    (hρ : ∀ i, i < m → ρ i < n) : (t.rename ρ).Scoped n := by
  induction t generalizing m n ρ with
  | var i => exact hρ i ht
  | lam b ih =>
    apply ih ht
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (hρ _ (Nat.lt_of_succ_lt_succ hi))
  | app f a ihf iha => exact ⟨ihf ht.1 hρ, iha ht.2 hρ⟩

theorem scoped_substitute {m n : Nat} {t : Term} (ht : t.Scoped m)
    (hσ : ∀ i, i < m → (σ i : Term).Scoped n) : (t.substitute σ).Scoped n := by
  induction t generalizing m n σ with
  | var i => exact hσ i ht
  | lam b ih =>
    apply ih ht
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i =>
      apply scoped_rename (hσ i (Nat.lt_of_succ_lt_succ hi))
      exact fun _ => Nat.succ_lt_succ
  | app f a ihf iha => exact ⟨ihf ht.1 hσ, iha ht.2 hσ⟩

theorem scoped_instantiate {b a : Term} (hb : b.Scoped (n+1)) (ha : a.Scoped n) :
    (b.instantiate a).Scoped n := by
  apply scoped_substitute hb
  intro i hi
  cases i with
  | zero => exact ha
  | succ i => exact Nat.lt_of_succ_lt_succ hi

theorem Beta.scoped (h : Beta t u) (ht : t.Scoped n) : u.Scoped n := by
  induction h generalizing n with
  | contract _ _ => exact scoped_instantiate ht.1 ht.2
  | body _ ih => exact ih ht
  | fn _ ih => exact ⟨ih ht.1, ht.2⟩
  | arg _ ih => exact ⟨ht.1, ih ht.2⟩

theorem Reduces.scoped (h : Reduces t u) (ht : t.Scoped n) : u.Scoped n := by
  induction h with
  | refl => exact ht
  | step h _ ih => exact ih (h.scoped ht)

theorem normal_iff_no_beta (t : Term) : t.normal = true ↔ ∀ u, ¬ Beta t u := by
  induction t with
  | var i =>
    constructor
    · intro _ _ h; cases h
    · intro _; rfl
  | lam b ih =>
    constructor
    · intro h _ s; cases s with | body q => exact ih.mp h _ q
    · intro h; exact ih.mpr (fun _ q => h _ (.body q))
  | app f a ihf iha =>
    simp only [normal, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨hl, hf⟩, ha⟩ _ s
      cases s with
      | contract => cases hl
      | fn q => exact ihf.mp hf _ q
      | arg q => exact iha.mp ha _ q
    · intro h
      refine ⟨⟨?_, ihf.mpr (fun _ q => h _ (.fn q))⟩, iha.mpr (fun _ q => h _ (.arg q))⟩
      cases f with
      | var => rfl
      | app => rfl
      | lam b => exact False.elim (h _ (.contract b a))

theorem nextBeta_sound {t u : Term} (h : t.nextBeta = some u) : Beta t u := by
  induction t generalizing u with
  | var i => cases h
  | lam b ih =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .body (ih hv)
  | app f a ihf iha =>
    cases f with
    | lam b => cases h; exact .contract b a
    | var i =>
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .arg (iha hv)
    | app g b =>
      change (match (g.app b).nextBeta with
        | some v => some (v.app a)
        | none => a.nextBeta.map ((g.app b).app)) = some u at h
      split at h
      next v hv => cases h; exact .fn (ihf hv)
      next =>
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .arg (iha hv)

theorem nextBeta_none_iff (t : Term) : t.nextBeta = none ↔ t.normal = true := by
  induction t with
  | var => simp [nextBeta, normal]
  | lam b ih => simpa only [nextBeta, normal, Option.map_eq_none_iff] using ih
  | app f a hf ha =>
    cases f with
    | lam b => simp [nextBeta, normal, isLam]
    | var i => simpa [nextBeta, normal, isLam] using ha
    | app g b =>
      change (match (g.app b).nextBeta with
        | some v => some (v.app a)
        | none => a.nextBeta.map ((g.app b).app)) = none ↔
          (true && (g.app b).normal && a.normal) = true
      cases hv : (g.app b).nextBeta with
      | none => simp [hf.mp hv, ha]
      | some v =>
        have hn : (g.app b).normal ≠ true := by
          intro h
          have h' := hf.mpr h
          simp [hv] at h'
        simp [hn]

/-- Bound the number of source beta contractions. A result is returned only after
the independent full normality check succeeds, including at fuel zero. -/
def normalizeFor : Nat → Term → Option Term
  | 0, t => if t.normal then some t else none
  | fuel+1, t => match t.nextBeta with
    | none => some t
    | some u => normalizeFor fuel u

theorem normalizeFor_sound {fuel : Nat} {t u : Term} (h : normalizeFor fuel t = some u) :
    NormalFormOf t u := by
  induction fuel generalizing t with
  | zero =>
    simp only [normalizeFor] at h
    split at h
    next hn => cases h; exact ⟨.refl _, hn⟩
    next => cases h
  | succ fuel ih =>
    simp only [normalizeFor] at h
    split at h
    next hn => cases h; exact ⟨.refl _, (nextBeta_none_iff _).mp hn⟩
    next v hv =>
      obtain ⟨steps, hn⟩ := ih h
      exact ⟨.step (nextBeta_sound hv) steps, hn⟩

end Term

inductive Branch where
  | body | fn | arg
  deriving DecidableEq, Repr

/-- The path is read from the root to this syntactic occurrence. -/
abbrev Placement := List Branch → Bool

/-- False selects LAPP; true selects the native, immediately active APP geometry. -/
def allLAPP : Placement := fun _ => false

namespace Compiler

structure Builder where
  next : Nat
  nodes : List (Nat × Tag)
  wires : List Wire

def Builder.cell (s : Builder) (tag : Tag) : Builder :=
  { s with next := s.next+1, nodes := (s.next,tag) :: s.nodes }

def Builder.link (s : Builder) (a b : Endpoint) : Builder :=
  { s with wires := (a,b) :: s.wires }

/-- Source binder uses are ordered by left-to-right occurrence. For at least
two uses, split at floor(n/2), as in Machine.tree. Every internal branch is a
physical negative DUP and all its ports are wired. -/
def bindTreeAux : (fuel : Nat) → Builder → Endpoint → (uses : List Endpoint) →
    uses.length ≤ fuel → Builder
  | _, s, source, [], _ => (s.cell .eraNeg).link source (.port s.next 0)
  | _, s, source, [a], _ => s.link source a
  | fuel+1, s, source, a :: b :: rest, h =>
    let xs := a :: b :: rest
    let mid := xs.length / 2
    let fork := s.next
    let s' := (s.cell .dupNeg).link source (.port fork 0)
    have leftBound : (xs.take mid).length ≤ fuel := by
      simp [xs,mid] at h ⊢; omega
    have rightBound : (xs.drop mid).length ≤ fuel := by
      simp [xs,mid] at h ⊢; omega
    let left := bindTreeAux fuel s' (.port fork 1) (xs.take mid) leftBound
    bindTreeAux fuel left (.port fork 2) (xs.drop mid) rightBound

def bindTree (s : Builder) (source : Endpoint) (uses : List Endpoint) : Builder :=
  bindTreeAux uses.length s source uses (Nat.le_refl _)
/-- An open occurrence records a source index and the real negative socket
where the variable is consumed. An enclosing lambda discharges exactly index 0. -/
abbrev Uses := List (Nat × Endpoint)

def binderSinks (xs : Uses) : List Endpoint :=
  xs.filterMap (fun | (0,p) => some p | _ => none)

def outerUses (xs : Uses) : Uses :=
  xs.filterMap (fun | (i+1,p) => some (i,p) | _ => none)

def emit (place : Placement) (path : List Branch) (sink : Endpoint)
    (s : Builder) : Term → Builder × Uses
  | .var i => (s, [(i,sink)])
  | .lam b =>
    let id := s.next
    let s' := (s.cell .lam).link sink (.port id 0)
    let (body, uses) := emit place (path ++ [.body]) (.port id 2) s' b
    (bindTree body (.port id 1) (binderSinks uses), outerUses uses)
  | .app f a =>
    let id := s.next
    let active := place path
    let s' := (s.cell (if active then .app else .lapp)).link sink (.port id (if active then 2 else 0))
    let (fn, fu) := emit place (path ++ [.fn]) (.port id (if active then 0 else 2)) s' f
    let (arg, au) := emit place (path ++ [.arg]) (.port id 1) fn a
    (arg, fu ++ au)

theorem outerUses_scoped (xs : Uses) (depth : Nat) :
    (∀ x ∈ outerUses xs, x.1 < depth) ↔ ∀ x ∈ xs, x.1 < depth+1 := by
  induction xs with
  | nil => simp [outerUses]
  | cons x xs ih =>
    rcases x with ⟨i,p⟩
    cases i with
    | zero => simpa [outerUses] using ih
    | succ i => simpa [outerUses] using and_congr_right (fun _ => ih)

theorem emit_scoped (t : Term) (d : Nat) (place : Placement) (path : List Branch)
    (sink : Endpoint) (s : Builder) :
    (∀ x ∈ (emit place path sink s t).2, x.1 < d) ↔ t.Scoped d := by
  induction t generalizing d path sink s with
  | var i => simp [emit, Term.Scoped]
  | lam b ih => exact (outerUses_scoped ..).trans (ih ..)
  | app f a hf ha =>
    simp only [emit, List.mem_append, or_imp, forall_and, Term.Scoped]
    exact and_congr (hf ..) (ha ..)

end Compiler

/-- A single external output pin 0 is connected to auxiliary 1 of the root NFRC−.
Node 0 is the root demand. Closed terms discharge every lexical socket. -/
def rootFragment (place : Placement) (t : Term) : Compiler.Builder × Compiler.Uses :=
  Compiler.emit place [] (.port 0 0) ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ t

def compileRoot (place : Placement) (t : Term) : Net Tag :=
  let s := (rootFragment place t).1
  ⟨s.nodes.reverse, s.wires.reverse⟩

def frozenRoot (t : Term) : Net Tag := compileRoot allLAPP t

theorem no_unresolved_iff_closed (place : Placement) (t : Term) :
    (rootFragment place t).2 = [] ↔ t.Closed := by
  unfold Term.Closed
  rw [← Compiler.emit_scoped t 0 place [] (.port 0 0)
    ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩]
  change _ ↔ ∀ x ∈ (rootFragment place t).2, x.1 < 0
  constructor
  · intro h x hx; simp [h] at hx
  · intro h
    cases he : (rootFragment place t).2 with
    | nil => rfl
    | cons x xs => exact False.elim (Nat.not_lt_zero _ (h x (by simp [he])))

end S8S10
