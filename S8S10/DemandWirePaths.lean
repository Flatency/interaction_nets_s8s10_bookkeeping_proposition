import S8S10.ContractColorExtension
import S8S10.DemandTransparentRead
import S8S10.PassiveReadNormal

namespace S8S10.DemandWirePaths

open FanNativeWires (Regular)
open ContractColorExtension (Mono)

def Unary (tag : Tag) : Prop := tag = .frc ∨ tag = .nfrcNeg ∨ tag = .nfrcPos

/-- One crossing inside a resident unary node, in either direction. -/
inductive Across (g : Net Tag) : Endpoint → Endpoint → Prop where
  | out (live : (n,t) ∈ g.nodes) (tag : Unary t) : Across g (.port n 0) (.port n 1)
  | back (live : (n,t) ∈ g.nodes) (tag : Unary t) : Across g (.port n 1) (.port n 0)

theorem Across.symm (h : Across g u v) : Across g v u := by
  cases h with
  | out live tag => exact .back live tag
  | back live tag => exact .out live tag

theorem Across.unique (h : Across g u v) (k : Across g u w) : v = w := by
  cases h <;> cases k <;> rfl

def Visible (g : Net Tag) (e : Endpoint) : Prop := ∀ f, ¬ Across g e f

theorem visible_pin (g : Net Tag) (n : Nat) : Visible g (.pin n) := fun _ h => nomatch h

theorem visible_port (reg : Regular g) (live : (n,t) ∈ g.nodes) (ordinary : ¬ Unary t) (s : Nat) :
    Visible g (.port n s) := by
  intro _ h
  cases h with
  | out mem tag | back mem tag =>
    exact ordinary (reg.tag_eq live mem ▸ tag)

/-- At least one physical wire. Each internal crossing passes through a unary node. -/
inductive Path (g : Net Tag) : Endpoint → Endpoint → Prop where
  | wire : g.HasWire x y → Path g x y
  | hop : g.HasWire x p → Across g p q → Path g q y → Path g x y

theorem Path.snoc (path : Path g x p) (a : Across g p q) (w : g.HasWire q y) : Path g x y := by
  induction path with
  | wire first => exact .hop first a (.wire w)
  | hop first cross _ ih => exact .hop first cross (ih a)

theorem Path.symm (path : Path g x y) : Path g y x := by
  induction path with
  | wire w => exact .wire w.symm
  | hop w a _ ih => exact ih.snoc a.symm w.symm

private def Sized (g : Net Tag) : Nat → Endpoint → Endpoint → Prop
  | 0, x, y => g.HasWire x y
  | k+1, x, y => ∃ p q, g.HasWire x p ∧ Across g p q ∧ Sized g k q y

private theorem size_exists (path : Path g x y) : ∃ k, Sized g k x y := by
  induction path with
  | wire w => exact ⟨0,w⟩
  | hop w a _ ih =>
    obtain ⟨k,tail⟩ := ih
    exact ⟨k+1,_,_,w,a,tail⟩

private theorem split_last (h : Sized g (k+1) x y) :
    ∃ s p, Sized g k x s ∧ Across g s p ∧ g.HasWire p y := by
  induction k generalizing x with
  | zero =>
    obtain ⟨p,q,w,a,last⟩ := h
    exact ⟨p,q,w,a,last⟩
  | succ k ih =>
    obtain ⟨p,q,w,a,tail⟩ := h
    obtain ⟨s,r,front,b,last⟩ := ih tail
    exact ⟨s,r,⟨p,q,w,a,front⟩,b,last⟩

/-- In an alternating path with equal ends the first and last physical
    wires coincide. Removing them forces the adjacent unary crossings to
    coincide as well, until one physical wire or unary joins itself. -/
theorem Path.distinct (reg : Regular g) (path : Path g x y) : x ≠ y := by
  rintro rfl
  obtain ⟨k,h⟩ := size_exists path
  clear path
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    cases k with
    | zero => exact ContractWirePath.no_loop reg.unique h
    | succ k =>
      obtain ⟨p,q,w,a,tail⟩ := h
      cases k with
      | zero =>
        have eq := unique_mate reg.unique w (show g.HasWire q x from tail).symm
        subst q
        cases a
      | succ k =>
        obtain ⟨s,r,inside,b,last⟩ := split_last tail
        obtain rfl := unique_mate reg.unique w last.symm
        obtain rfl := a.unique b.symm
        exact ih k (by omega) inside

/-- General undirected connectivity. It allows backtracking, and includes an empty walk. -/
inductive Walk (g : Net Tag) : Endpoint → Endpoint → Prop where
  | refl (x) : Walk g x x
  | step : (g.HasWire x p ∨ Across g x p) → Walk g p y → Walk g x y

theorem Path.walk (p : Path g x y) : Walk g x y := by
  induction p with
  | wire w => exact .step (.inl w) (.refl _)
  | hop w across _ tail => exact .step (.inl w) (.step (.inr across) tail)

def Cut (g : Net Tag) (color : Endpoint → Bool) : Prop :=
  Mono color g.wires ∧ ∀ n t, (n,t) ∈ g.nodes → Unary t → color (.port n 0) = color (.port n 1)

theorem walk_iff_cuts : Walk g x y ↔ ∀ color, Cut g color → color x = color y := by
  constructor
  · intro path color cut
    induction path with
    | refl => rfl
    | step edge _ ih =>
      apply Eq.trans _ ih
      rcases edge with (w|w)|across
      · exact cut.1 _ _ w
      · exact (cut.1 _ _ w).symm
      · cases across with
        | out live tag => exact cut.2 _ _ live tag
        | back live tag => exact (cut.2 _ _ live tag).symm
  · intro all
    classical
    let color (e : Endpoint) := decide (Walk g e y)
    have same {a b} (edge : g.HasWire a b ∨ Across g a b) : color a = color b := by
      have rev : g.HasWire b a ∨ Across g b a := edge.imp Or.symm Across.symm
      exact Bool.eq_iff_iff.mpr (by
        simp only [color,decide_eq_true_eq]
        exact ⟨Walk.step rev,Walk.step edge⟩)
    have eq := all color ⟨fun _ _ w => same (.inl (.inl w)),fun _ _ l t => same (.inr (.out l t))⟩
    exact of_decide_eq_true (eq.trans (by simp [color,Walk.refl]))

private theorem normal (reg : Regular g) (last : Visible g y) (h : Walk g x y) :
    x = y ∨ Path g x y ∨ ∃ z, Across g x z ∧ Path g z y := by
  induction h with
  | refl => exact .inl rfl
  | @step x p y e _ ih =>
    rcases e with w|a
    · rcases ih last with rfl|path|⟨z,az,path⟩
      · exact .inr (.inl (.wire w))
      · cases path with
        | wire v => exact .inl (unique_mate reg.unique w.symm v)
        | hop v across rest =>
          obtain rfl := unique_mate reg.unique w.symm v
          exact .inr (.inr ⟨_,across,rest⟩)
      · exact .inr (.inl (.hop w az path))
    · rcases ih last with rfl|path|⟨z,az,path⟩
      · exact False.elim (last _ a.symm)
      · exact .inr (.inr ⟨_,a,path⟩)
      · obtain rfl := a.symm.unique az
        exact .inr (.inl path)

/-- In a regular net a walk between distinct visible endpoints normalizes to
    a finite traversal that alternates physical wire and unary crossings. -/
theorem path_iff_walk (reg : Regular g) (left : Visible g x) (right : Visible g y) (distinct : x ≠ y) :
    Path g x y ↔ Walk g x y := by
  refine ⟨Path.walk,fun h => ?_⟩
  rcases (normal reg right h).resolve_left distinct with path|⟨_,cross,_⟩
  · exact path
  · exact False.elim (left _ cross)

theorem path_iff_cuts (reg : Regular g) (left : Visible g x) (right : Visible g y) (distinct : x ≠ y) :
    Path g x y ↔ ∀ color, Cut g color → color x = color y :=
  (path_iff_walk reg left right distinct).trans walk_iff_cuts

private def demandLabel : Option Tag → Bool
  | some .frc | some .nfrcNeg | some .nfrcPos => true
  | _ => false

/-- Compute the opposite port when the physical mate is on a unary. -/
def cross? (g : Net Tag) : Endpoint → Option Endpoint
  | .port n 0 => if demandLabel (Readback.label g n) then some (.port n 1) else none
  | .port n 1 => if demandLabel (Readback.label g n) then some (.port n 0) else none
  | _ => none

theorem cross_iff (reg : Regular g) : cross? g x = some y ↔ Across g x y := by
  constructor
  · intro hit
    have tag {n : Nat} (d : demandLabel (Readback.label g n) = true) :
        ∃ t, (n,t) ∈ g.nodes ∧ Unary t := by
      cases l : Readback.label g n with
      | none => simp [l,demandLabel] at d
      | some t =>
        refine ⟨t,PassiveReadNormal.label_live l,?_⟩
        cases t <;> simp_all [demandLabel,Unary]
    cases x with
    | pin => contradiction
    | port n k =>
      rcases k with _|_|k <;> simp only [cross?] at hit
      all_goals try contradiction
      all_goals split at hit <;> try contradiction
      all_goals
        obtain ⟨t,live,unary⟩ := tag (by assumption)
        cases hit
        first | exact .out live unary | exact .back live unary
  · intro cross
    cases cross with
    | out live unary | back live unary =>
      rcases unary with rfl|rfl|rfl <;>
        simp [cross?,ReadbackSockets.label_of_mem reg live,demandLabel]

theorem cross_none_iff (reg : Regular g) : cross? g x = none ↔ Visible g x := by
  constructor
  · intro h y a
    rw [← cross_iff reg,h] at a
    contradiction
  · intro h
    cases eq : cross? g x with
    | none => rfl
    | some y => exact False.elim (h y ((cross_iff reg).mp eq))

/-- Follow at most `fuel` physical wires and stop at the first visible mate. -/
def head? (g : Net Tag) : Nat → Endpoint → Option Endpoint
  | 0, _ => none
  | k+1, x => do
    let p ← Readback.mate g x
    match cross? g p with
    | none => some p
    | some q => head? g k q

theorem head_sound (reg : Regular g) (hit : head? g k x = some y) : Path g x y ∧ Visible g y := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ih =>
    cases w : Readback.mate g x with
    | none => simp [head?,w] at hit
    | some p =>
      have wire := PassiveReadNormal.mate_wire w
      cases a : cross? g p with
      | none =>
        obtain rfl : p = y := by simpa [head?,w,a] using hit
        exact ⟨.wire wire,(cross_none_iff reg).mp a⟩
      | some q =>
        have ⟨tail,visible⟩ := ih (x := q) (by simpa [head?,w,a] using hit)
        exact ⟨.hop wire ((cross_iff reg).mp a) tail,visible⟩

theorem head_complete (reg : Regular g) (path : Path g x y) (last : Visible g y) :
    ∃ k, head? g k x = some y := by
  induction path with
  | wire w =>
    exact ⟨1,by simp [head?,ReadbackSockets.mate_of_wire reg w,(cross_none_iff reg).mpr last]⟩
  | hop w a _ ih =>
    obtain ⟨k,h⟩ := ih last
    exact ⟨k+1,by simp [head?,ReadbackSockets.mate_of_wire reg w,(cross_iff reg).mpr a,h]⟩

theorem head_mono (hit : head? g k x = some y) (bound : k ≤ m) : head? g m x = some y := by
  induction k generalizing m x with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    cases w : Readback.mate g x with
    | none => simp [head?,w] at hit
    | some p =>
      cases a : cross? g p with
      | none => simpa [head?,w,a] using hit
      | some q =>
        simp [head?,w,a] at hit ⊢
        exact ih hit (by omega)

theorem Path.unique_visible (reg : Regular g) (p : Path g x y) (q : Path g x z)
    (hy : Visible g y) (hz : Visible g z) : y = z := by
  obtain ⟨i,hi⟩ := head_complete reg p hy
  obtain ⟨j,hj⟩ := head_complete reg q hz
  exact Option.some.inj ((head_mono hi (Nat.le_max_left i j)).symm.trans
    (head_mono hj (Nat.le_max_right i j)))

theorem head_iff_cuts (reg : Regular g) (left : Visible g x) (right : Visible g y) (distinct : x ≠ y) :
    (∃ k, head? g k x = some y) ↔ ∀ color, Cut g color → color x = color y :=
  (Iff.intro (fun ⟨_,h⟩ => (head_sound reg h).1) (fun p => head_complete reg p right)).trans
    (path_iff_cuts reg left right distinct)

theorem view_of_hop (reg : Regular g) (wire : g.HasWire x p) (across : Across g p q) :
    DemandTransparentRead.view g x = .follow q := by
  have matched := ReadbackSockets.mate_of_wire reg wire
  cases across with
  | out live tag | back live tag =>
    rcases tag with rfl|rfl|rfl <;>
      simp only [DemandTransparentRead.view,Readback.view,matched,ReadbackSockets.label_of_mem reg live] <;> rfl

/-- Each unary adds exactly one fuel step before a read from its opposite port. -/
theorem reads_hop_iff (reg : Regular g) (wire : g.HasWire x p) (across : Across g p q) :
    DemandTransparentRead.ReadsAt g env x v ↔ DemandTransparentRead.ReadsAt g env q v := by
  have view := view_of_hop reg wire across
  constructor
  · rintro ⟨k,hit⟩
    cases k with
    | zero => contradiction
    | succ k => exact ⟨k,by simpa only [DemandTransparentRead.readAt,view] using hit⟩
  · rintro ⟨k,hit⟩
    exact ⟨k+1,by simpa only [DemandTransparentRead.readAt,view] using hit⟩

/-- Readback at the initial sink is equivalent to readback at the sink of the
    final physical wire. The binder environment is preserved along the path. -/
theorem Path.last_wire (reg : Regular g) (path : Path g x y) :
    ∃ s, g.HasWire s y ∧ ∀ env v,
      DemandTransparentRead.ReadsAt g env x v ↔ DemandTransparentRead.ReadsAt g env s v := by
  induction path with
  | wire w => exact ⟨_,w,fun _ _ => Iff.rfl⟩
  | hop w across _ ih =>
    obtain ⟨s,last,transport⟩ := ih
    exact ⟨s,last,fun env v => (reads_hop_iff reg w across).trans (transport env v)⟩

end S8S10.DemandWirePaths
