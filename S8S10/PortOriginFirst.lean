import S8S10.PortOriginTrace
import S8S10.PortOriginRelation

namespace S8S10.PortOrigin.First

open Trace (Move)

/-- Only a wire between two principals can enable a move. Both stored wire
orientations are allowed, and the labels determine the positive/negative order. -/
private def directions : Wire → List (Nat × Nat)
  | (.port i 0, .port j 0) => [(i,j),(j,i)]
  | _ => []

private theorem mem_directions (w : Wire) (i j : Nat) :
    (i,j) ∈ directions w ↔ w = (.port i 0, .port j 0) ∨ w = (.port j 0, .port i 0) := by
  obtain ⟨a,b⟩ := w
  cases a with
  | pin => simp [directions]
  | port x k => cases b with
    | pin => cases k <;> simp [directions]
    | port y l => cases k <;> cases l <;> simp [directions, Prod.ext_iff, eq_comm, and_comm]

private def tags (g : Net Tag) (id : Nat) (p : Polarity) : List Tag :=
  g.nodes.filterMap fun (k,a) => if k == id && a.principal == p then some a else none

private theorem mem_tags : a ∈ tags g i p ↔ (i,a) ∈ g.nodes ∧ a.principal = p := by
  simp only [tags, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k,b⟩, mem, h⟩
    split at h <;> simp_all
  · rintro ⟨mem, sign⟩
    exact ⟨(i,a), mem, by simp [sign]⟩

def moves (g : Net Tag) : List Move :=
  (g.wires.flatMap directions).flatMap fun (i,j) =>
    if i == j then [] else
      (tags g i .pos).flatMap fun a => (tags g j .neg).map fun b => ⟨i,j,a,b⟩

theorem mem_moves (g : Net Tag) (m : Move) :
    m ∈ moves g ↔ ActiveAt nativeSignature g m.i m.j m.a m.b := by
  obtain ⟨i,j,a,b⟩ := m
  simp only [moves, List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,y⟩, ⟨w, hw, dir⟩, acts⟩
    split at acts
    · contradiction
    next ne =>
      obtain ⟨u, hu, row⟩ := List.mem_flatMap.mp acts
      obtain ⟨v, hv, eq⟩ := List.mem_map.mp row
      cases eq
      obtain ⟨hu, su⟩ := mem_tags.mp hu
      obtain ⟨hv, sv⟩ := mem_tags.mp hv
      refine ⟨by simpa using ne, hu, hv, su, sv, ?_⟩
      rcases (mem_directions ..).mp dir with rfl | rfl
      · exact Or.inl hw
      · exact Or.inr hw
  · rintro ⟨ne, ha, hb, sa, sb, wire⟩
    refine ⟨(i,j), ?_, ?_⟩
    · rcases wire with hw | hw
      · exact ⟨_,hw,(mem_directions ..).mpr (Or.inl rfl)⟩
      · exact ⟨_,hw,(mem_directions ..).mpr (Or.inr rfl)⟩
    · simp only [beq_iff_eq, ne, ↓reduceIte, List.mem_flatMap, List.mem_map]
      exact ⟨a,mem_tags.mpr ⟨ha,sa⟩,b,mem_tags.mpr ⟨hb,sb⟩,rfl⟩

private def isFan (m : Move) := m.a == .dupPos && m.b == .dupNeg

private theorem patch_off (m : Move) (off : isFan m = false) (d : Bool) :
    nativeRhs d m.a m.b = nativeRhs false m.a m.b ∧
    actionOf m.a m.b d = actionOf m.a m.b false := by
  have notBoth : ¬ (m.a = .dupPos ∧ m.b = .dupNeg) := by simpa [isFan] using off
  cases d with
  | false => exact ⟨rfl,rfl⟩
  | true => exact ⟨(oracle_irrelevant_off_fans _ _ notBoth).symm, by simp [actionOf, notBoth]⟩

private theorem covers (r : RefState) (o : Oracle) (clean : ∀ m ∈ moves r.net, isFan m = false) :
    ∀ u, RefStep o r u ↔ ∃ m ∈ moves r.net, u = m.fire r := by
  intro u
  constructor
  · rintro ⟨_,step⟩
    cases step with
    | @fire i j a b rhs active choice =>
      let m : Move := ⟨i,j,a,b⟩
      have mem := (mem_moves r.net m).mpr active
      obtain ⟨patch, action⟩ := patch_off m (clean _ mem) (o r i j)
      change nativeRhs (o r i j) m.a m.b = some rhs at choice
      rw [patch] at choice
      refine ⟨m,mem,?_⟩
      simp only [Move.fire, frameOf, m] at *
      rw [choice, action]
      rfl
  · rintro ⟨m,mem,rfl⟩
    have active := (mem_moves ..).mp mem
    obtain ⟨patch, action⟩ := patch_off m (clean _ mem) (o r m.i m.j)
    have present := nativeRhs_total m.a m.b active.2.2.2.1 active.2.2.2.2.1 false
    cases h : nativeRhs false m.a m.b with
    | none => simp [h] at present
    | some rhs =>
      have hit := RefFire.fire (oracle := o) active (patch.trans h)
      simp only [Move.fire, h, Option.getD_some, frameOf, action] at *
      exact ⟨_,hit⟩

/-- A finite first-meeting tree. Every interior state is live and fan-free.
Every available step under the supplied oracle must enter a certified subtree. -/
inductive Certified (o : Oracle) (goal : RefState → Nat → Nat → Prop) : Nat → RefState → Prop
  | meeting {r d} (existsFan : ∃ i j, ActiveAt nativeSignature r.net i j .dupPos .dupNeg)
      (every : ∀ i j, ActiveAt nativeSignature r.net i j .dupPos .dupNeg → goal r i j) :
      Certified o goal d r
  | advance {r d} (noFan : ∀ i j, ¬ ActiveAt nativeSignature r.net i j .dupPos .dupNeg)
      (live : ∃ u, RefStep o r u) (all : ∀ u, RefStep o r u → Certified o goal d u) :
      Certified o goal (d+1) r

def check (goal : RefState → Nat → Nat → Bool) (d : Nat) (r : RefState) : Bool :=
  let ms := moves r.net
  let fs := ms.filter isFan
  if fs.isEmpty then
    match d with
    | 0 => false
    | k+1 => !ms.isEmpty && ms.all fun m => check goal k (m.fire r)
  else fs.all fun m => goal r m.i m.j

private theorem activeFan_of_mem {r : RefState} {m : Move}
    (h : m ∈ (moves r.net).filter isFan) :
    ActiveAt nativeSignature r.net m.i m.j .dupPos .dupNeg := by
  obtain ⟨hm, hf⟩ := List.mem_filter.mp h
  obtain ⟨pos,neg⟩ : m.a = .dupPos ∧ m.b = .dupNeg := by simpa [isFan] using hf
  simpa [pos,neg] using (mem_moves ..).mp hm

private theorem mem_of_activeFan {r : RefState} {i j : Nat}
    (active : ActiveAt nativeSignature r.net i j .dupPos .dupNeg) :
    ⟨i,j,.dupPos,.dupNeg⟩ ∈ (moves r.net).filter isFan :=
  List.mem_filter.mpr ⟨(mem_moves ..).mpr active,rfl⟩

theorem check_sound {goal : RefState → Nat → Nat → Bool} {d r}
    (checked : check goal d r = true) (o : Oracle) :
    Certified o (fun s i j => goal s i j = true) d r := by
  induction d using Nat.strongRecOn generalizing r with
  | ind d ih =>
    rw [check.eq_def] at checked
    dsimp only at checked
    split at checked
    next empty =>
      have noFans := List.isEmpty_iff.mp empty
      have clean (m) (hm : m ∈ moves r.net) : isFan m = false := by
        cases hv : isFan m with
        | false => rfl
        | true =>
          have impossible := List.mem_filter.mpr ⟨hm,hv⟩
          rw [noFans] at impossible
          contradiction
      cases d with
      | zero => contradiction
      | succ k =>
        obtain ⟨live, children⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp (by
          simpa only [Bool.not_eq_true'] using live))
        apply Certified.advance
        · intro i j active
          have impossible := mem_of_activeFan active
          rw [noFans] at impossible
          contradiction
        · exact ⟨m.fire r, (covers r o clean _).mpr ⟨m,hm,rfl⟩⟩
        · intro u step
          obtain ⟨v,hv,rfl⟩ := (covers r o clean _).mp step
          exact ih k (Nat.lt_succ_self _) ((List.all_eq_true.mp children) v hv)
    next present =>
      have nonempty := fun eq => present (List.isEmpty_iff.mpr eq)
      obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ nonempty
      apply Certified.meeting ⟨m.i,m.j,activeFan_of_mem hm⟩
      intro i j active
      exact (List.all_eq_true.mp checked) _ (mem_of_activeFan active)

/-- A prefix ending at the first enabled fan excludes fan-enabled states from
its proper prefix; every selected move itself is an ordinary reference step. -/
def Before (o : Oracle) (r u : RefState) : Prop :=
  (∀ i j, ¬ ActiveAt nativeSignature r.net i j .dupPos .dupNeg) ∧ RefStep o r u

private theorem rewind {r u : RefState} (step : RefStep o r u) (h : Trace.NoEarlierFan u) :
    Trace.NoEarlierFan r ∧ ∀ i j, ¬ ActiveAt nativeSignature r.net i j .dupPos .dupNeg := by
  obtain ⟨_,edge⟩ := step
  cases edge with
  | fire _ _ =>
    exact ⟨fun f hf => h f (List.mem_cons_of_mem _ hf), h _ (List.mem_cons_self ..)⟩

theorem before_of_history (path : Schedule.Steps (RefStep o) n r t)
    (h : Trace.NoEarlierFan t) : Schedule.Steps (Before o) n r t := by
  suffices paired : Trace.NoEarlierFan r ∧ Schedule.Steps (Before o) n r t from paired.2
  induction path with
  | nil => exact ⟨h,.nil⟩
  | cons edge _ ih =>
    obtain ⟨childClean, tail⟩ := ih h
    obtain ⟨prior, now⟩ := rewind edge childClean
    exact ⟨prior,.cons ⟨now,edge⟩ tail⟩

theorem Certified.at_first {o goal d r} (cert : Certified o goal d r)
    (pre : Schedule.Steps (Before o) n r t)
    (active : ActiveAt nativeSignature t.net i j .dupPos .dupNeg) :
    n ≤ d ∧ goal t i j := by
  induction pre generalizing d with
  | nil =>
    cases cert with
    | meeting _ every => exact ⟨Nat.zero_le _, every _ _ active⟩
    | advance noFan _ _ => exact False.elim (noFan _ _ active)
  | cons edge _ ih =>
    cases cert with
    | meeting existsFan _ =>
      obtain ⟨p,q,hit⟩ := existsFan
      exact False.elim (edge.1 p q hit)
    | advance _ _ next =>
      obtain ⟨bound,good⟩ := ih (next _ edge.2) active
      exact ⟨Nat.succ_le_succ bound,good⟩

def openOrigins : Origins :=
  ⟨⟨⟨Source.originalY,.binder,.useSite (Source.outerSite false)⟩,
    ⟨Source.originalY,.binder,.useSite (Source.outerSite true)⟩⟩,
   ⟨⟨Source.originalZ,.body,.useSite (Source.innerSite false)⟩,
    ⟨Source.originalZ,.body,.useSite (Source.innerSite true)⟩⟩⟩

def openGoal (r : RefState) (i j : Nat) : Bool :=
  decode Trace.openStart.net (.port 0 0) Source.openSource r i j == some openOrigins

/-- Count concrete schedule histories at each first encounter, stopping at the
first enabled fan pair. Different histories can produce the same pair of IDs. -/
def firstDepths (budget : Nat) (r : RefState) : List Nat :=
  let ms := moves r.net
  if ms.any isFan then [r.past.length] else
    match budget with
    | 0 => []
    | k+1 => ms.flatMap fun m => firstDepths k (m.fire r)

def openHistogram : List (Nat × Nat) :=
  let depths := firstDepths 11 Trace.openStart
  (List.range 12).filterMap fun d =>
    let count := depths.count d
    if count == 0 then none else some (d,count)

#guard openHistogram == [(5,10),(6,34),(7,67),(8,116),(9,148),(10,92),(11,92)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem open_certificate : check openGoal 11 Trace.openStart = true := by
  decide +kernel

theorem open_all (o : Oracle) :
    Certified o (fun r i j => openGoal r i j = true) 11 Trace.openStart :=
  check_sound open_certificate o

theorem open_first (o : Oracle) (pre : Schedule.Steps (Before o) n Trace.openStart r)
    (active : ActiveAt nativeSignature r.net i j .dupPos .dupNeg) :
    n ≤ 11 ∧ decode Trace.openStart.net (.port 0 0) Source.openSource r i j = some openOrigins := by
  obtain ⟨bound,good⟩ := (open_all o).at_first pre active
  exact ⟨bound, by simpa [openGoal] using good⟩

end S8S10.PortOrigin.First
