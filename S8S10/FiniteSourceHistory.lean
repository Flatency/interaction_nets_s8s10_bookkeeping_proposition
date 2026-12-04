import S8S10.RepeatedSource

namespace S8S10.PortOrigin.FiniteSourceHistory

open Source (Addr)
open Development (Marked)

/-- Select a redex by its address in the current marked tree. -/
def step (s : Marked) (p : Addr) : Option Marked :=
  (RepeatedSource.stepAt s p).map Subtype.val

theorem step_beta (h : step s p = some u) : s.erase.Beta u.erase := by
  unfold step at h
  cases e : RepeatedSource.stepAt s p with
  | none => simp [e] at h
  | some v =>
    simp [e] at h
    exact h ▸ v.property

theorem step_body (m b p) :
    step (.lam m b) (.body :: p) = (step b p).map (.lam m) := by
  unfold step
  cases e : RepeatedSource.stepAt b p <;> simp [RepeatedSource.stepAt, e]

theorem step_fn (m f a p) :
    step (.app m f a) (.fn :: p) = (step f p).map (.app m · a) := by
  unfold step
  cases f <;> cases e : RepeatedSource.stepAt _ p <;> simp [RepeatedSource.stepAt, e]
  cases p <;> simp [RepeatedSource.stepAt] at e

theorem step_arg (m f a p) :
    step (.app m f a) (.arg :: p) = (step a p).map (.app m f) := by
  unfold step
  cases f <;> cases e : RepeatedSource.stepAt a p <;> simp [RepeatedSource.stepAt, e]

/-- Every ordinary contextual beta step lifts from any marking of its input. -/
theorem lift_beta (s : Marked) {v : Term} (h : s.erase.Beta v) :
    ∃ p u, step s p = some u ∧ u.erase = v := by
  induction s generalizing v with
  | var m k => cases h
  | lam m b ih =>
    cases h with
    | body h =>
      obtain ⟨p, u, hp, rfl⟩ := ih h
      exact ⟨.body :: p, .lam m u, by simp [step_body, hp], rfl⟩
  | app m f a ihf iha =>
    generalize he : (Marked.app m f a).erase = orig at h
    cases h with
    | contract b arg =>
      cases f <;> simp [Marked.erase] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨[], _, rfl, Development.erase_inst ..⟩
    | fn h =>
      simp only [Marked.erase, Term.app.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨p, u, hp, rfl⟩ := ihf h
      exact ⟨.fn :: p, .app m u a, by simp [step_fn, hp], rfl⟩
    | arg h =>
      simp only [Marked.erase, Term.app.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨p, u, hp, rfl⟩ := iha h
      exact ⟨.arg :: p, .app m f u, by simp [step_arg, hp], rfl⟩
    | body h => cases he

/-- All node addresses, including descendants of redexes and lambda bodies. -/
def addresses : Marked → List Addr
  | .var _ _ => [[]]
  | .lam _ b => [] :: (addresses b).map (.body :: ·)
  | .app _ f a => [] :: ((addresses f).map (.fn :: ·) ++ (addresses a).map (.arg :: ·))

private theorem mem_addresses_of_step (h : step s p = some u) : p ∈ addresses s := by
  induction s generalizing p u with
  | var m k =>
    cases p with
    | nil => simp [addresses]
    | cons b p => cases b <;> simp [step, RepeatedSource.stepAt] at h
  | lam m b ih =>
    cases p with
    | nil => simp [addresses]
    | cons dir p =>
      cases dir <;> first | simp [step, RepeatedSource.stepAt] at h; done | skip
      rw [step_body, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, _⟩ := h
      simp [addresses, ih hv]
  | app m f a ihf iha =>
    cases p with
    | nil => simp [addresses]
    | cons dir p =>
      cases dir with
      | body => cases f <;> simp [step, RepeatedSource.stepAt] at h
      | fn =>
        rw [step_fn, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, _⟩ := h
        simp [addresses, ihf hv]
      | arg =>
        rw [step_arg, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, _⟩ := h
        simp [addresses, iha hv]

/-- Enumerate precisely the addresses at which a marked beta step succeeds. -/
def redexAddresses (s : Marked) : List Addr :=
  (addresses s).filter fun p => (step s p).isSome

theorem mem_redexAddresses : p ∈ redexAddresses s ↔ ∃ u, step s p = some u := by
  simp only [redexAddresses, List.mem_filter, Option.isSome_iff_exists]
  exact ⟨And.right, fun ⟨u, h⟩ => ⟨mem_addresses_of_step h, u, h⟩⟩

def successors (s : Marked) : List Marked := (addresses s).filterMap (step s)

theorem mem_successors : u ∈ successors s ↔ ∃ p, step s p = some u := by
  simp only [successors, List.mem_filterMap]
  exact ⟨fun ⟨p, _, h⟩ => ⟨p, h⟩, fun ⟨p, h⟩ => ⟨p, mem_addresses_of_step h, h⟩⟩

/-- Arbitrary finite histories, with the next address selected in the current tree. -/
inductive Reach : Marked → Marked → Prop
  | refl (s) : Reach s s
  | cons {s u t p} : step s p = some u → Reach u t → Reach s t

/-- Replay a list of current-term addresses, rejecting the first illegal step. -/
def run (s : Marked) : List Addr → Option Marked
  | [] => some s
  | p :: ps => (step s p).bind fun u => run u ps

theorem reach_of_run (h : run s ps = some t) : Reach s t := by
  induction ps generalizing s with
  | nil =>
    simp [run] at h
    exact h ▸ Reach.refl s
  | cons p ps ih =>
    cases hs : step s p with
    | none => simp [run, hs] at h
    | some u => exact .cons hs (ih (by simpa [run, hs] using h))

theorem Reach.exists_run (r : Reach s t) : ∃ ps, run s ps = some t := by
  induction r with
  | refl => exact ⟨[], rfl⟩
  | @cons s u t p hs _ ih =>
    obtain ⟨ps, hps⟩ := ih
    exact ⟨p :: ps, by simp [run, hs, hps]⟩

/-- Start before any contraction, with every node carrying its input address. -/
def initial (src : Term) : Marked := Development.run src []

theorem initial_erase (src : Term) : (initial src).erase = src := by
  unfold initial Development.run
  generalize ([] : Addr) = p
  induction src generalizing p with
  | var => rfl
  | lam b ih => exact congrArg Term.lam (ih (p ++ [.body]))
  | app f a ihf iha =>
    cases f <;> exact congr (congrArg Term.app (ihf (p ++ [.fn]))) (iha (p ++ [.arg]))

theorem Reach.erase (h : Reach s t) : s.erase.Reduces t.erase := by
  induction h with
  | refl => exact .refl _
  | cons hs _ ih => exact .step (step_beta hs) ih

theorem lift_reduces (s : Marked) (h : s.erase.Reduces v) :
    ∃ t, Reach s t ∧ t.erase = v := by
  generalize he : s.erase = src at h
  induction h generalizing s with
  | refl => exact ⟨s, .refl _, he⟩
  | step hb _ ih =>
    obtain ⟨p, u, hstep, hu⟩ := lift_beta s (he ▸ hb)
    obtain ⟨t, ht, htv⟩ := ih u hu
    exact ⟨t, .cons hstep ht, htv⟩

/-- A successful check validates every node and requires all frontier nodes to
be terminal. Its certificate therefore applies to histories of any length. -/
def check (accept : Marked → Bool) : Nat → Marked → Bool
  | 0, s => accept s && (successors s).isEmpty
  | n+1, s => accept s && (successors s).all (check accept n)

theorem check_sound {accept : Marked → Bool} {fuel : Nat} {s t : Marked}
    (h : check accept fuel s = true) (r : Reach s t) : accept t = true := by
  induction fuel generalizing s t with
  | zero =>
    simp only [check, Bool.and_eq_true, List.isEmpty_iff] at h
    cases r with
    | refl => exact h.1
    | cons hs _ =>
      have hm := mem_successors.mpr ⟨_, hs⟩
      simp [h.2] at hm
  | succ n ih =>
    simp only [check, Bool.and_eq_true, List.all_eq_true] at h
    cases r with
    | refl => exact h.1
    | cons hs rest => exact ih (h.2 _ (mem_successors.mpr ⟨_, hs⟩)) rest

end S8S10.PortOrigin.FiniteSourceHistory
