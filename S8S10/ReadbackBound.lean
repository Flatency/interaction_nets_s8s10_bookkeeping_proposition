import S8S10.Readback

namespace S8S10.Readback

/-- Ignore lexical lookup, retaining all dependency edges of one read. -/
private def round (g : Net Tag) (doneAt : Endpoint → Bool) (e : Endpoint) : Bool :=
  match view g e with
  | .stuck => false
  | .binder _ => true
  | .abstraction n => doneAt (.port n 2)
  | .application f a => doneAt f && doneAt a
  | .follow p => doneAt p

private def shape (g : Net Tag) : Nat → Endpoint → Bool
  | 0 => fun _ => false
  | n+1 => round g (shape g n)

private theorem shape_of_read (read : readAt g n env e = some t) : shape g n e = true := by
  induction n generalizing env e t with
  | zero => contradiction
  | succ n ih =>
    cases hv : view g e <;> simp only [readAt,hv] at read <;> simp only [shape,round,hv]
    case stuck => contradiction
    case abstraction =>
      obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp read
      exact ih hv
    case application =>
      obtain ⟨f,hf,arg⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨a,ha,_⟩ := Option.map_eq_some_iff.mp arg
      simp [ih hf,ih ha]
    case follow => exact ih read

/-- Enough structural depth suffices whenever the actual environment makes
    the read successful. This keeps the same lexical variable indices. -/
private theorem read_of_shape (small : shape g k e = true) (read : readAt g n env e = some t) :
    readAt g k env e = some t := by
  induction k generalizing n e env t with
  | zero => cases small
  | succ k ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases hv : view g e <;> simp only [shape,round,hv] at small <;> simp only [readAt,hv] at read ⊢
      case stuck => contradiction
      case binder => exact read
      case abstraction =>
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp read
        exact Option.map_eq_some_iff.mpr ⟨_,ih small hb,rfl⟩
      case application =>
        obtain ⟨sf,sa⟩ := (by simpa only [Bool.and_eq_true] using small :
          shape g k _ = true ∧ shape g k _ = true)
        obtain ⟨f,hf,arg⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp arg
        exact Option.bind_eq_some_iff.mpr ⟨_,ih sf hf,Option.map_eq_some_iff.mpr ⟨_,ih sa ha,rfl⟩⟩
      case follow => exact ih small read

private def endpoints (g : Net Tag) := g.wires.flatMap (fun w => [w.1,w.2])

private theorem outside_mate (outside : e ∉ endpoints g) : mate g e = none := by
  unfold mate
  have empty : (g.wires.filterMap fun (a,b) =>
      if a = e then some b else if b = e then some a else none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨a,b⟩ mem
    have ha : a ≠ e := fun eq => outside (List.mem_flatMap.mpr ⟨_,mem,by simp [eq]⟩)
    have hb : b ≠ e := fun eq => outside (List.mem_flatMap.mpr ⟨_,mem,by simp [eq]⟩)
    simp [ha,hb]
  rw [empty]
  rfl

private theorem shape_endpoint (doneAt : shape g k e = true) : e ∈ endpoints g := by
  apply Classical.byContradiction
  intro absent
  cases k with
  | zero => contradiction
  | succ k => simp [shape,round,view,outside_mate absent] at doneAt

private theorem shape_next (yes : shape g k e = true) : shape g (k+1) e = true := by
  induction k generalizing e with
  | zero => cases yes
  | succ k ih =>
    change round g (shape g k) e = true at yes
    change round g (shape g (k+1)) e = true
    cases hv : view g e <;> simp only [round,hv] at yes ⊢
    case stuck => contradiction
    case abstraction => exact ih yes
    case application =>
      simp only [Bool.and_eq_true] at yes ⊢
      exact yes.imp ih ih
    case follow => exact ih yes

private theorem count_mono (points : List Endpoint) (p q : Endpoint → Bool)
    (mono : ∀ e, p e = true → q e = true) : points.countP p ≤ points.countP q := by
  induction points with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases hp : p e <;> cases hq : q e <;> simp [hp,hq] <;>
      first | omega | exact False.elim (by simpa [hq] using mono e hp)

private theorem count_grows (points : List Endpoint) (p q : Endpoint → Bool)
    (mono : ∀ e, p e = true → q e = true) (mem : e ∈ points)
    (old : p e = false) (newly : q e = true) : points.countP p < points.countP q := by
  induction points with
  | nil => contradiction
  | cons h tl ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · have le := count_mono tl p q mono
      simp [old,newly]; omega
    · have lt := ih rest
      cases hp : p h <;> cases hq : q h <;> simp [hp,hq] <;>
        first | omega | exact False.elim (by simpa [hq] using mono h hp)

private theorem progress (g : Net Tag) (n : Nat) :
    shape g n = shape g (n+1) ∨ n+1 ≤ (endpoints g).countP (shape g (n+1)) := by
  induction n with
  | zero =>
    by_cases fixed : shape g 0 = shape g 1
    · exact .inl fixed
    · apply Or.inr
      apply List.countP_pos_iff.mpr
      apply Classical.byContradiction
      intro missing
      apply fixed
      funext e
      cases h : shape g 1 e with
      | false => rfl
      | true => exact False.elim (missing ⟨e,shape_endpoint h,h⟩)
  | succ n ih =>
    rcases ih with fixed | amount
    · exact Or.inl (congrArg (round g) fixed)
    · by_cases fixed : shape g (n+1) = shape g (n+2)
      · exact .inl fixed
      · apply Or.inr
        have diff : ∃ e, shape g (n+1) e = false ∧ shape g (n+2) e = true := by
          apply Classical.byContradiction
          intro same
          apply fixed
          funext e
          cases h : shape g (n+1) e <;> cases j : shape g (n+2) e <;>
            first | rfl | exact False.elim (same ⟨e,h,j⟩) |
              exact False.elim (by simpa [j] using shape_next h)
        obtain ⟨e,no,yes⟩ := diff
        have inc := count_grows (endpoints g) (shape g (n+1)) (shape g (n+2))
          (fun _ => shape_next) (shape_endpoint yes) no yes
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt amount inc)

private theorem enough (g : Net Tag) (k : Nat) (h : shape g k e = true) :
    shape g (endpoints g).length e = true := by
  let bound := (endpoints g).length
  have stable : shape g bound = shape g (bound+1) := by
    rcases progress g bound with fixed | large
    · exact fixed
    · have le := List.countP_le_length (p := shape g (bound+1)) (l := endpoints g)
      change bound + 1 ≤ _ at large
      change _ ≤ bound at le
      omega
  by_cases small : k ≤ bound
  · obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le small
    change shape g bound e = true
    rw [eq]
    have up (x : Nat) : shape g (k+x) e = true := by
      induction x with
      | zero => exact h
      | succ x ih => exact shape_next ih
    exact up d
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge small)
    have fixed (d : Nat) : shape g (bound+d) = shape g bound := by
      induction d with
      | zero => rfl
      | succ d ih => exact (congrArg (round g) ih).trans stable.symm
    exact fixed d ▸ h

/-- A fuel bound that depends only on the number of wires; their order,
    orientation, node names, and the lexical environment do not enter it. -/
def fuelBound (g : Net Tag) := 2 * g.wires.length

theorem fuelBound_presentation (p : Presentation g h) : fuelBound g = fuelBound h := by
  cases p with
  | rename => simp [fuelBound,Net.renameNodes]
  | order _ wires => exact congrArg (2 * ·) wires.length_eq
  | flip _ _ _ wires => simp [fuelBound,wires]

theorem readAt_bound (read : readAt g n env e = some t) : readAt g (fuelBound g) env e = some t := by
  have size : (endpoints g).length = fuelBound g := by
    unfold endpoints fuelBound
    generalize g.wires = wires
    induction wires with
    | nil => rfl
    | cons w ws ih => simp [ih]; omega
  rw [← size]
  exact read_of_shape (enough g _ (shape_of_read read)) read

theorem readsRoot_iff_bound : ReadsRoot g t ↔ readAt g (fuelBound g) [] (.pin 0) = some t :=
  ⟨fun ⟨_,read⟩ => readAt_bound read,fun read => ⟨_,read⟩⟩

/-- Use a representative to compute the quotient's existing binding-sensitive
    root observation with no externally supplied traversal depth. -/
def graphRoot? : Graph Tag → Option Term :=
  Quot.lift (fun g => readAt g (fuelBound g) [] (.pin 0)) (fun g h p => by
    change readAt g (fuelBound g) [] (.pin 0) = readAt h (fuelBound h) [] (.pin 0)
    rw [readAt_presentation p,fuelBound_presentation p])

theorem graphRoot_spec (g : Graph Tag) (t : Term) :
    GraphReadsRoot g t ↔ graphRoot? g = some t := by
  induction g using Quot.ind with
  | _ raw => exact readsRoot_iff_bound

end S8S10.Readback
