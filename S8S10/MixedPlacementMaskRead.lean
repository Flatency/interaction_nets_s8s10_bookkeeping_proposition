import S8S10.NativeReferenceCoverage
import S8S10.NativeBetaReadableDevelopment
import S8S10.AffineSchedules

/-!
# Mixed-Placement Scoped Readback Refutation (`T5`) & Per-Key `maskRead` Upgrade

Establishes the exact readback hierarchy on mixed/eager placements and resolves the general-placement
scoped-readback obligation (`O3`):
1. **Per-Key Masked Stack Readback (`maskRead`) & Prefix-Width Bridge**:
   Generalizes binary stack readback (`useStack : Nat → Bool`) to arbitrary per-lambda key masks
   `mask : Nat → Option ForkKey → Bool`, proving `maskRead_reachable_of_prefix` and
   `maskRead_terminal_normal` (every reachable terminal `maskRead` term is normal).
2. **GoI Reversibility & Unconditional 26/26-Rule `allTrue` Basin**:
   Proves `scanStep_backward_deterministic`, `scanWalk_root_unique`, and
   `step_allTrue_stackRead_all_26_unconditional`: all 26 native S8S10 rules preserve
   `stackReadWith (fun _ => true)` under `KeyFaithfulFrame`, closing `O2 + O3` for all future traces
   from any `allTrue`-readable checkpoint (including nets with active `.dupPos` fans) and all closed
   affine terms.
3. **Universal `BoxScopedNet` (`boxScopedNet_refInit`), `PrePushRef`, & `BoxScopedBalancedNet` Closure**:
   Proves `boxScopedNet_refInit` unconditionally for all placements `A` and closed terms `t`, and
   `boxScopedBalancedNet_trace_o2_o3_closure` upgrading any reachable `BoxScopedBalancedNet` into
   the `allTrue` basin.
4. **Constructive Refutation of Scalar `withScopes` on Mixed Placements (`T5`) & 4-Tier Hierarchy**:
   - Exhibits the closed, strongly-normalizing UTLC counterexample
     `T5 := λa. λb. λc. c ((λf. f (f b)) (λy. b (λz. (a (z z)) y)))`
     whose 24-step fan-pairing-free, oracle-independent halt `zT5` on `A = fun _ => true`
     satisfies `Halt D (fun _ => true) T5 fsT5 zT5` for every `D : Reports`, yet
     `T5_no_scoped_reading : ∀ v, ¬ reading.denotes (retained zT5) v`, yielding:
     - `upstream_contract_unsatisfiable : ∀ D, ¬ Contract D (reading.observe retained)`,
     - `upstream_O3_refuted` (disproves `NativeReferenceCoverage.contract_iff`'s `O3` clause for every `D`),
     - `not_universal_scoped_readback_closure : ¬ UniversalScopedReadbackClosure`,
     - AND `T5_maskRead_succeeds : maskReadWith maskT5 zT5 T5_nf ∧ maskRead zT5 T5_nf ∧ T5.NormalFormOf T5_nf`.
   - Exhibits `T3 := λx. (λf. f (f x)) (λg. x (λy. (y y) g))` strictly separating binary `stackRead`
     from scalar `withScopes` (succeeds at width `3`) and per-key `maskRead`
     (`readback_hierarchy_strict_separations`).
5. **Unbounded Active-`.dupPos` Multi-Step Witnesses**:
   Structural induction families `dupLinearBody_active_dupPos_three_step_closure` and
   `selfAppLinearTower_unbounded_active_dupPos_closure`.
-/

namespace S8S10.PortOrigin.MixedPlacementMaskRead

open S8S10
open S8S10.Schedule (Trace Steps Terminal)
open S8S10.FanNativeWires (Regular Grid route)
open S8S10.PortOrigin.NativeOrdinaryComponentRead (classify native_view)
open S8S10.DemandTransparentRead (readAt view)
open S8S10.PortOrigin.RootComponentProjection (RawSocket Visible)
open S8S10.PortOrigin.NativeCopyReadTrace (beta lambdaCopy)
open S8S10.PortOrigin.NativeBalancedFanRead (action rawMove rawRead positions decode)
open S8S10.PortOrigin.NativeRetainedFanNames (labelKey record key)
open S8S10.PortOrigin.LampingReadbackConstruction (ForkKey fork nativeFan)
open S8S10.PortOrigin.LampingPublicCriterion (retained)
open S8S10.PortOrigin.ScopedReferenceReading (reading projects)
open S8S10.PortOrigin.NativeReferenceCoverage (keyedRead remainingScopes frontier)
open S8S10.PortOrigin.CompleteKeySpecification (Halt Contract)
open S8S10.PortOrigin.CompleteKeyReference (Reports reader)

/-! ============================================================================
    PART 0 — Per-Key Masked Stack Readback (`FanStack`, `stackEqOn`,
             `rawMaskRead`, `maskRead`, `stackRead`), Upstream Prefix-Width
             Lamping Simulation (`maskRead_reachable_of_prefix`), Terminal
             Normality, `labelKey` Evolution, and Generic Wire Infrastructure
    ============================================================================ -/

section Part0MaskStackEnvironment

/-- Finite fan-stack map associating each active producer key `K` with its bit stack `List Bool`. -/
abbrev FanStack (K : Type) := List (K × List Bool)

def lGet [DecidableEq K] (ls : FanStack K) (k : K) : List Bool :=
  match ls.lookup k with
  | some bs => bs
  | none => []

def lSet [DecidableEq K] (ls : FanStack K) (k : K) (bs : List Bool) : FanStack K :=
  let rest := ls.filter (fun p => p.1 != k)
  if bs.isEmpty then rest else (k, bs) :: rest

def lPush [DecidableEq K] (k : K) (b : Bool) (ls : FanStack K) : FanStack K :=
  lSet ls k (b :: lGet ls k)

def lPop [DecidableEq K] (k : K) (ls : FanStack K) : Option (Bool × FanStack K) :=
  match lGet ls k with
  | [] => none
  | b :: tl => some (b, lSet ls k tl)

/-- Pointwise stack equality restricted to keys selected by `keep : K → Bool`. -/
def stackEqOn [DecidableEq K] (keep : K → Bool) (s₁ s₂ : FanStack K) : Bool :=
  s₁.all (fun p => !keep p.1 || lGet s₁ p.1 == lGet s₂ p.1) &&
  s₂.all (fun p => !keep p.1 || lGet s₁ p.1 == lGet s₂ p.1)

/-- Full pointwise stack equality across all keys (`stackEqOn (fun _ => true)`). -/
def stackEq [DecidableEq K] (s₁ s₂ : FanStack K) : Bool :=
  stackEqOn (fun _ => true) s₁ s₂

private theorem lookup_filter_ne [DecidableEq K] (ls : FanStack K) {k l : K} (hne : l ≠ k) :
    (ls.filter (fun p => p.1 != k)).lookup l = ls.lookup l := by
  induction ls with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, bs⟩
    by_cases hak : a = k
    · subst hak
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.lookup, beq_eq_false_iff_ne.mpr hne, ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr hak, ↓reduceIte, List.lookup]
      by_cases hla : l = a
      · subst hla; simp
      · simp [beq_eq_false_iff_ne.mpr hla, ih]

private theorem lookup_filter_eq [DecidableEq K] (ls : FanStack K) (k : K) :
    (ls.filter (fun p => p.1 != k)).lookup k = none := by
  induction ls with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, bs⟩
    by_cases hak : a = k
    · subst hak; simp [ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr hak, ↓reduceIte, List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm hak), ih]

theorem lGet_nil [DecidableEq K] (k : K) : lGet ([] : FanStack K) k = [] := rfl

theorem lGet_lSet [DecidableEq K] (ls : FanStack K) (k l : K) (bs : List Bool) :
    lGet (lSet ls k bs) l = if l = k then bs else lGet ls l := by
  unfold lGet lSet
  cases bs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    by_cases hlk : l = k
    · subst hlk; simp [lookup_filter_eq]
    · rw [lookup_filter_ne ls hlk]; simp [hlk]
  | cons b tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.lookup]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp only [beq_eq_false_iff_ne.mpr hlk, hlk, ↓reduceIte, lookup_filter_ne ls hlk]

theorem lGet_lPush [DecidableEq K] (ls : FanStack K) (k l : K) (b : Bool) :
    lGet (lPush k b ls) l = if l = k then b :: lGet ls k else lGet ls l := by
  unfold lPush; exact lGet_lSet ls k l (b :: lGet ls k)

theorem lPop_eq_some_iff [DecidableEq K] {ls ls' : FanStack K} {k : K} {b : Bool} :
    lPop k ls = some (b, ls') ↔ ∃ tail, lGet ls k = b :: tail ∧ ls' = lSet ls k tail := by
  unfold lPop
  cases h : lGet ls k with
  | nil => simp
  | cons b0 tl =>
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨tl, rfl, rfl⟩
    · rintro ⟨_, hEq, rfl⟩; cases hEq; exact ⟨rfl, rfl⟩

theorem lPop_eq_none_iff [DecidableEq K] {ls : FanStack K} {k : K} :
    lPop k ls = none ↔ lGet ls k = [] := by
  unfold lPop; cases lGet ls k <;> simp

private theorem mem_of_lookup_some [DecidableEq K] {ls : FanStack K} {k : K} {bs : List Bool}
    (h : ls.lookup k = some bs) : (k, bs) ∈ ls := by
  induction ls with
  | nil => cases h
  | cons p tl ih =>
    rcases p with ⟨a, v⟩
    simp only [List.lookup] at h
    by_cases hka : k = a
    · subst hka; simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · simp only [beq_eq_false_iff_ne.mpr hka] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Exact semantic characterization of per-key masked equality `stackEqOn`. -/
theorem stackEqOn_iff [DecidableEq K] (keep : K → Bool) (s₁ s₂ : FanStack K) :
    stackEqOn keep s₁ s₂ = true ↔ ∀ k, keep k = true → lGet s₁ k = lGet s₂ k := by
  unfold stackEqOn
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩ k hk
    cases hl1 : s₁.lookup k with
    | some v =>
      rcases h1 (k, v) (mem_of_lookup_some hl1) with hf | heq
      · rw [hk] at hf; cases hf
      · exact heq
    | none =>
      cases hl2 : s₂.lookup k with
      | some v =>
        rcases h2 (k, v) (mem_of_lookup_some hl2) with hf | heq
        · rw [hk] at hf; cases hf
        · exact heq
      | none => simp [lGet, hl1, hl2]
  · intro hall
    constructor <;> intro p _
    · cases hk : keep p.1
      · exact .inl rfl
      · exact .inr (hall p.1 hk)
    · cases hk : keep p.1
      · exact .inl rfl
      · exact .inr (hall p.1 hk)

theorem stackEq_iff [DecidableEq K] (s₁ s₂ : FanStack K) :
    stackEq s₁ s₂ = true ↔ ∀ k, lGet s₁ k = lGet s₂ k := by
  simpa [stackEq] using stackEqOn_iff (fun _ => true) s₁ s₂

theorem stackEqOn_refl [DecidableEq K] (keep : K → Bool) (s : FanStack K) :
    stackEqOn keep s s = true :=
  (stackEqOn_iff keep s s).mpr (fun _ _ => rfl)

theorem stackEqOn_symm [DecidableEq K] {keep : K → Bool} {s₁ s₂ : FanStack K}
    (h : stackEqOn keep s₁ s₂ = true) : stackEqOn keep s₂ s₁ = true :=
  (stackEqOn_iff keep s₂ s₁).mpr (fun k hk => ((stackEqOn_iff keep s₁ s₂).mp h k hk).symm)

theorem stackEqOn_trans [DecidableEq K] {keep : K → Bool} {s₁ s₂ s₃ : FanStack K}
    (h1 : stackEqOn keep s₁ s₂ = true) (h2 : stackEqOn keep s₂ s₃ = true) :
    stackEqOn keep s₁ s₃ = true :=
  (stackEqOn_iff keep s₁ s₃).mpr (fun k hk =>
    ((stackEqOn_iff keep s₁ s₂).mp h1 k hk).trans ((stackEqOn_iff keep s₂ s₃).mp h2 k hk))

theorem stackEqOn_of_stackEq [DecidableEq K] (keep : K → Bool) {s₁ s₂ : FanStack K}
    (h : stackEq s₁ s₂ = true) : stackEqOn keep s₁ s₂ = true :=
  (stackEqOn_iff keep s₁ s₂).mpr (fun k _ => (stackEq_iff s₁ s₂).mp h k)

theorem stackEq_refl [DecidableEq K] (s : FanStack K) : stackEq s s = true :=
  stackEqOn_refl _ s

theorem stackEq_symm [DecidableEq K] {s₁ s₂ : FanStack K} (h : stackEq s₁ s₂ = true) :
    stackEq s₂ s₁ = true :=
  stackEqOn_symm h

theorem stackEq_trans [DecidableEq K] {s₁ s₂ s₃ : FanStack K}
    (h1 : stackEq s₁ s₂ = true) (h2 : stackEq s₂ s₃ = true) : stackEq s₁ s₃ = true :=
  stackEqOn_trans h1 h2

/-- Per-key masked binder lookup: matches physical lambda node `n` AND exact equality on all keys
    `k` with `mask n k = true`. Specializes to flat `positions` when `mask n = fun _ => false` and
    full stack matching when `mask n = fun _ => true`! -/
def maskPositions [DecidableEq K] (mask : Nat → K → Bool) (env : List (Nat × FanStack K))
    (n : Nat) (st : FanStack K) : List Nat :=
  env.zipIdx.filterMap fun ((x, xst), i) =>
    if x == n && stackEqOn (mask n) xst st then some i else none

/-- Single scanner step on raw net `g` using finite `FanStack K`. -/
def stackMove [DecidableEq K] (g : Net Tag) (keyFn : Nat → Tag → K)
    (e : Endpoint) (st : FanStack K) : Readback.View × FanStack K :=
  match Readback.mate g e with
  | some (.port n s) =>
    match Readback.label g n with
    | some .dupNeg =>
      if s == 1 then (.follow (.port n 0), lPush (keyFn n .dupNeg) false st)
      else if s == 2 then (.follow (.port n 0), lPush (keyFn n .dupNeg) true st)
      else (.stuck, st)
    | some .dupPos =>
      if s == 0 then
        match lPop (keyFn n .dupPos) st with
        | none => (.stuck, st)
        | some (b, st') => (.follow (.port n (if b then 2 else 1)), st')
      else (.stuck, st)
    | lab => (classify lab n s, st)
  | _ => (.stuck, st)

/-- Per-key masked raw readback on net `g` with binder environment `List (Nat × FanStack K)`. -/
def rawMaskRead [DecidableEq K] (mask : Nat → K → Bool) (g : Net Tag) (keyFn : Nat → Tag → K) :
    Nat → List (Nat × FanStack K) → FanStack K → Endpoint → Option Term
  | 0, _, _, _ => none
  | fuel + 1, env, st, e =>
    let (v, next) := stackMove g keyFn e st
    match v with
    | .stuck => none
    | .binder n => match maskPositions mask env n next with | [i] => some (.var i) | _ => none
    | .abstraction n => (rawMaskRead mask g keyFn fuel ((n, next) :: env) next (.port n 2)).map .lam
    | .application f a =>
      (rawMaskRead mask g keyFn fuel env next f).bind fun fn =>
        (rawMaskRead mask g keyFn fuel env next a).map (.app fn)
    | .follow p => rawMaskRead mask g keyFn fuel env next p

/-- Per-key masked readback of `RefState` with explicit mask `mask : Nat → Option ForkKey → Bool`. -/
def maskReadWith (mask : Nat → Option ForkKey → Bool) (r : RefState) (v : Term) : Prop :=
  ∃ fuel, rawMaskRead mask r.net (labelKey r) fuel [] [] (.pin 0) = some v

/-- Per-key masked readback (`∃ mask, maskReadWith mask r v`). -/
def maskRead (r : RefState) (v : Term) : Prop :=
  ∃ mask : Nat → Option ForkKey → Bool, maskReadWith mask r v

/-- Binary-flag specialization matching `35U`'s `rawStackRead` / `stackReadWith` / `stackRead`. -/
abbrev rawStackRead [DecidableEq K] (useStack : Nat → Bool) (g : Net Tag) (keyFn : Nat → Tag → K) :=
  rawMaskRead (fun m _ => useStack m) g keyFn

def stackReadWith (useStack : Nat → Bool) (r : RefState) (v : Term) : Prop :=
  maskReadWith (fun m _ => useStack m) r v

def stackRead (r : RefState) (v : Term) : Prop :=
  ∃ useStack : Nat → Bool, stackReadWith useStack r v

theorem maskRead_of_stackReadWith {u : Nat → Bool} {r : RefState} {v : Term}
    (h : stackReadWith u r v) : maskRead r v :=
  ⟨fun m _ => u m, h⟩

theorem maskRead_of_stackRead {r : RefState} {v : Term} (h : stackRead r v) : maskRead r v :=
  let ⟨_, hu⟩ := h; maskRead_of_stackReadWith hu

theorem stackRead_of_stackReadWith {u : Nat → Bool} {r : RefState} {v : Term}
    (h : stackReadWith u r v) : stackRead r v :=
  ⟨u, h⟩

theorem rawMaskRead_succ [DecidableEq K] (mask : Nat → K → Bool) (g : Net Tag)
    (keyFn : Nat → Tag → K) (k : Nat) (env : List (Nat × FanStack K)) (st : FanStack K) (e : Endpoint) :
    rawMaskRead mask g keyFn (k + 1) env st e =
      let (v, next) := stackMove g keyFn e st
      match v with
      | .stuck => none
      | .binder n => match maskPositions mask env n next with | [i] => some (.var i) | _ => none
      | .abstraction n => (rawMaskRead mask g keyFn k ((n, next) :: env) next (.port n 2)).map .lam
      | .application f a => (rawMaskRead mask g keyFn k env next f).bind fun fn =>
          (rawMaskRead mask g keyFn k env next a).map (.app fn)
      | .follow p => rawMaskRead mask g keyFn k env next p := rfl

theorem rawMaskRead_mono [DecidableEq K] {mask : Nat → K → Bool} {g : Net Tag}
    {keyFn : Nat → Tag → K} {k m : Nat} {env : List (Nat × FanStack K)} {st : FanStack K}
    {e : Endpoint} {v : Term}
    (hit : rawMaskRead mask g keyFn k env st e = some v) (hle : k ≤ m) :
    rawMaskRead mask g keyFn m env st e = some v := by
  induction k generalizing m env st e v with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hsm : k ≤ m := Nat.le_of_succ_le_succ hle
    rw [rawMaskRead_succ] at hit ⊢
    dsimp only at hit ⊢
    cases hm : stackMove g keyFn e st with
    | mk layer next =>
      rw [hm] at hit; dsimp only at hit ⊢
      cases layer with
      | stuck => cases hit
      | binder n => exact hit
      | abstraction n =>
        dsimp only at hit ⊢
        obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
        rw [ih hB hsm]; rfl
      | application f a =>
        dsimp only at hit ⊢
        obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
        rw [ih hF hsm, ih hA hsm]; rfl
      | follow p => exact ih hit hsm

theorem mem_maskPositions [DecidableEq K] {mask : Nat → K → Bool} {env : List (Nat × FanStack K)}
    {n : Nat} {st : FanStack K} {j : Nat} :
    j ∈ maskPositions mask env n st ↔
      ∃ xst, env[j]? = some (n, xst) ∧ stackEqOn (mask n) xst st = true := by
  unfold maskPositions
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨x, xst⟩, i⟩, hIn, hCh⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hCh
    split at hCh <;> try contradiction
    cases Option.some.inj hCh
    rename_i hCond
    rcases hCond with ⟨rfl, hEq⟩
    exact ⟨xst, List.mk_mem_zipIdx_iff_getElem?.mp hIn, hEq⟩
  · rintro ⟨xst, hAt, hEq⟩
    exact ⟨((n, xst), j), List.mk_mem_zipIdx_iff_getElem?.mpr hAt, by simp [hEq]⟩

theorem maskPositions_nodup [DecidableEq K] (mask : Nat → K → Bool) (env : List (Nat × FanStack K))
    (n : Nat) (st : FanStack K) : (maskPositions mask env n st).Nodup := by
  have sub : (maskPositions mask env n st).Sublist (env.zipIdx.map Prod.snd) := by
    unfold maskPositions
    generalize env.zipIdx = pairs
    induction pairs with
    | nil => exact .slnil
    | cons p ps ih =>
      obtain ⟨⟨x, xst⟩, i⟩ := p
      by_cases h : (x == n && stackEqOn (mask n) xst st) = true
      · simpa only [List.filterMap_cons, h, ↓reduceIte, List.map_cons] using List.Sublist.cons₂ i ih
      · simpa only [List.filterMap_cons, h, ↓reduceIte, List.map_cons] using List.Sublist.cons i ih
  exact (by simp [List.zipIdx_map_snd, List.nodup_range'] : (env.zipIdx.map Prod.snd).Nodup).sublist sub

theorem maskPositions_false_eq_positions [DecidableEq K] (env : List (Nat × FanStack K))
    (n : Nat) (st : FanStack K) :
    maskPositions (fun _ _ => false) env n st = positions (env.map Prod.fst) n := by
  unfold maskPositions positions
  have hEq : ∀ (k : Nat) (xs : List (Nat × FanStack K)),
      (xs.zipIdx k).filterMap (fun ((x, xst), i) => if x == n && stackEqOn (fun _ => false) xst st then some i else none) =
      ((xs.map Prod.fst).zipIdx k).filterMap (fun (x, i) => if x = n then some i else none) := by
    intro k xs
    induction xs generalizing k with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨a, ast⟩
      have hTrue : stackEqOn (fun _ => false) ast st = true := (stackEqOn_iff _ _ _).mpr (fun _ h => by cases h)
      simp only [List.map_cons, List.zipIdx_cons, List.filterMap_cons, hTrue, Bool.and_true]
      by_cases h : a = n
      · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact congrArg (k :: ·) (ih (k + 1))
      · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte, h]; exact ih (k + 1)
  exact hEq 0 env

theorem maskPositions_ext [DecidableEq K] {m₁ m₂ : Nat → K → Bool}
    (hExt : ∀ n k, m₁ n k = m₂ n k) (env : List (Nat × FanStack K)) (n : Nat) (st : FanStack K) :
    maskPositions m₁ env n st = maskPositions m₂ env n st := by
  have hF : m₁ n = m₂ n := funext (hExt n)
  unfold maskPositions; rw [hF]

theorem rawMaskRead_ext [DecidableEq K] {m₁ m₂ : Nat → K → Bool}
    (hExt : ∀ n k, m₁ n k = m₂ n k) {g : Net Tag} {keyFn : Nat → Tag → K}
    {fuel : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {e : Endpoint} :
    rawMaskRead m₁ g keyFn fuel env st e = rawMaskRead m₂ g keyFn fuel env st e := by
  induction fuel generalizing env st e with
  | zero => rfl
  | succ k ih =>
    rw [rawMaskRead_succ, rawMaskRead_succ]
    cases stackMove g keyFn e st with
    | mk layer next =>
      cases layer with
      | stuck => rfl
      | binder n => simp only [maskPositions_ext hExt]
      | abstraction n => exact congrArg (Option.map Term.lam) (ih (env := (n, next) :: env))
      | application f a => simp only [ih]
      | follow p => exact ih

private def EnvStackEq [DecidableEq K] (env₁ env₂ : List (Nat × FanStack K)) : Prop :=
  env₁.length = env₂.length ∧
  ∀ j : Nat, match env₁[j]?, env₂[j]? with
    | some (n₁, s₁), some (n₂, s₂) => n₁ = n₂ ∧ stackEq s₁ s₂ = true
    | none, none => True
    | _, _ => False

private theorem envStackEq_refl [DecidableEq K] (env : List (Nat × FanStack K)) : EnvStackEq env env := by
  refine ⟨rfl, fun j => ?_⟩
  cases env[j]? with
  | none => trivial
  | some p => exact ⟨rfl, stackEq_refl p.2⟩

private theorem envStackEq_cons [DecidableEq K] {env₁ env₂ : List (Nat × FanStack K)}
    {n : Nat} {s₁ s₂ : FanStack K}
    (hE : EnvStackEq env₁ env₂) (hS : stackEq s₁ s₂ = true) :
    EnvStackEq ((n, s₁) :: env₁) ((n, s₂) :: env₂) := by
  refine ⟨by simp [hE.1], fun j => ?_⟩
  cases j with
  | zero => exact ⟨rfl, hS⟩
  | succ j' => exact hE.2 j'

private theorem maskPositions_congr [DecidableEq K] (mask : Nat → K → Bool)
    {env₁ env₂ : List (Nat × FanStack K)} {n : Nat} {st₁ st₂ : FanStack K}
    (hE : EnvStackEq env₁ env₂) (hS : stackEq st₁ st₂ = true) :
    maskPositions mask env₁ n st₁ = maskPositions mask env₂ n st₂ := by
  unfold maskPositions
  have hEq : ∀ (k : Nat) (xs ys : List (Nat × FanStack K)),
      xs.length = ys.length →
      (∀ j : Nat, match xs[j]?, ys[j]? with
        | some (n₁, s₁), some (n₂, s₂) => n₁ = n₂ ∧ stackEq s₁ s₂ = true
        | none, none => True
        | _, _ => False) →
      (xs.zipIdx k).filterMap (fun ((x, xst), i) => if x == n && stackEqOn (mask n) xst st₁ then some i else none) =
      (ys.zipIdx k).filterMap (fun ((x, xst), i) => if x == n && stackEqOn (mask n) xst st₂ then some i else none) := by
    intro k xs
    induction xs generalizing k with
    | nil => intro ys hl _; cases ys with | nil => rfl | cons _ _ => cases hl
    | cons a xs ih =>
      intro ys hl hall
      cases ys with
      | nil => cases hl
      | cons b ys =>
        rcases a with ⟨n₁, s₁⟩; rcases b with ⟨n₂, s₂⟩
        obtain ⟨rfl, hs12⟩ := hall 0
        have hTail := ih (k + 1) ys (Nat.succ.inj hl) (fun j => hall (j + 1))
        have hB : stackEqOn (mask n) s₁ st₁ = stackEqOn (mask n) s₂ st₂ := by
          have hs12' := stackEqOn_of_stackEq (mask n) hs12
          have hS' := stackEqOn_of_stackEq (mask n) hS
          cases h1 : stackEqOn (mask n) s₁ st₁ with
          | true => exact (stackEqOn_trans (stackEqOn_symm hs12') (stackEqOn_trans h1 hS')).symm
          | false =>
            cases h2 : stackEqOn (mask n) s₂ st₂ with
            | false => rfl
            | true =>
              have := stackEqOn_trans hs12' (stackEqOn_trans h2 (stackEqOn_symm hS'))
              rw [this] at h1; cases h1
        simp only [List.zipIdx_cons, List.filterMap_cons, hB, hTail]
  exact hEq 0 env₁ env₂ hE.1 hE.2

theorem stackMove_congr [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    {e : Endpoint} {st₁ st₂ : FanStack K} (hS : stackEq st₁ st₂ = true) :
    (stackMove g keyFn e st₁).1 = (stackMove g keyFn e st₂).1 ∧
    stackEq (stackMove g keyFn e st₁).2 (stackMove g keyFn e st₂).2 = true := by
  unfold stackMove
  cases Readback.mate g e with
  | none => exact ⟨rfl, hS⟩
  | some ep =>
    cases ep with
    | pin _ => exact ⟨rfl, hS⟩
    | port n s =>
      dsimp only
      cases Readback.label g n with
      | none => exact ⟨rfl, hS⟩
      | some tag =>
        cases tag with
        | dupNeg =>
          by_cases hs1 : s = 1
          · subst hs1; simp only [beq_self_eq_true, ↓reduceIte]
            refine ⟨trivial, (stackEq_iff _ _).mpr fun l => ?_⟩
            rw [lGet_lPush, lGet_lPush]; split <;> simp [(stackEq_iff _ _).mp hS]
          · by_cases hs2 : s = 2
            · subst hs2
              simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
              refine ⟨trivial, (stackEq_iff _ _).mpr fun l => ?_⟩
              rw [lGet_lPush, lGet_lPush]; split <;> simp [(stackEq_iff _ _).mp hS]
            · simp only [beq_eq_false_iff_ne.mpr hs1, beq_eq_false_iff_ne.mpr hs2, Bool.false_eq_true, ↓reduceIte]
              exact ⟨trivial, hS⟩
        | dupPos =>
          by_cases hs0 : s = 0
          · subst hs0; simp only [beq_self_eq_true, ↓reduceIte]
            have hEqK : lGet st₁ (keyFn n .dupPos) = lGet st₂ (keyFn n .dupPos) := (stackEq_iff _ _).mp hS _
            unfold lPop; rw [hEqK]
            cases lGet st₂ (keyFn n .dupPos) with
            | nil => exact ⟨rfl, hS⟩
            | cons b tl =>
              refine ⟨rfl, (stackEq_iff _ _).mpr fun l => ?_⟩
              rw [lGet_lSet, lGet_lSet]; split <;> simp [(stackEq_iff _ _).mp hS]
          · simp only [beq_eq_false_iff_ne.mpr hs0, Bool.false_eq_true, ↓reduceIte]
            exact ⟨trivial, hS⟩
        | eraPos | eraNeg | frc | nfrcPos | nfrcNeg | lam | app | lapp => exact ⟨rfl, hS⟩

theorem rawMaskRead_congr [DecidableEq K] {mask : Nat → K → Bool} {g : Net Tag}
    {keyFn : Nat → Tag → K} {fuel : Nat} {env₁ env₂ : List (Nat × FanStack K)}
    {st₁ st₂ : FanStack K} {e : Endpoint}
    (hE : EnvStackEq env₁ env₂) (hS : stackEq st₁ st₂ = true) :
    rawMaskRead mask g keyFn fuel env₁ st₁ e = rawMaskRead mask g keyFn fuel env₂ st₂ e := by
  induction fuel generalizing env₁ env₂ st₁ st₂ e with
  | zero => rfl
  | succ k ih =>
    rw [rawMaskRead_succ, rawMaskRead_succ]
    obtain ⟨hV, hSt⟩ := stackMove_congr (g := g) (keyFn := keyFn) (e := e) hS
    cases hm1 : stackMove g keyFn e st₁ with
    | mk v1 n1 =>
      cases hm2 : stackMove g keyFn e st₂ with
      | mk v2 n2 =>
        rw [hm1, hm2] at hV hSt; dsimp only at hV hSt ⊢
        subst hV
        cases v1 with
        | stuck => rfl
        | binder n => dsimp only; rw [maskPositions_congr mask hE hSt]
        | abstraction n => exact congrArg (Option.map Term.lam) (ih (envStackEq_cons hE hSt) hSt)
        | application f a => dsimp only; rw [ih hE hSt, ih hE hSt]
        | follow p => exact ih hE hSt

private theorem stackMove_of_wire [DecidableEq K] {g : Net Tag} (reg : Regular g)
    (keyFn : Nat → Tag → K) {s : Endpoint} {i slot : Nat} {t : Tag}
    (w : g.HasWire s (.port i slot)) (m : (i, t) ∈ g.nodes) (st : FanStack K) :
    stackMove g keyFn s st =
      match t with
      | .dupNeg =>
        if slot == 1 then (.follow (.port i 0), lPush (keyFn i .dupNeg) false st)
        else if slot == 2 then (.follow (.port i 0), lPush (keyFn i .dupNeg) true st)
        else (.stuck, st)
      | .dupPos =>
        if slot == 0 then
          match lPop (keyFn i .dupPos) st with
          | none => (.stuck, st)
          | some (b, st') => (.follow (.port i (if b then 2 else 1)), st')
        else (.stuck, st)
      | _ => (classify (some t) i slot, st) := by
  simp only [stackMove, ReadbackSockets.mate_of_wire reg w, ReadbackSockets.label_of_mem reg m]
  cases t <;> rfl

theorem rawStackRead_of_rawRead [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    {fuel : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {e : Endpoint} {v : Term}
    (hit : rawRead g keyFn fuel (env.map Prod.fst) (lGet st) e = some v) :
    rawStackRead (fun _ => false) g keyFn fuel env st e = some v := by
  induction fuel generalizing env st e v with
  | zero => cases hit
  | succ k ih =>
    unfold rawStackRead
    rw [rawMaskRead_succ]
    change (let (v0, next) := rawMove g keyFn e (lGet st)
      match v0 with
      | .stuck => none
      | .binder n => match positions (env.map Prod.fst) n with | [i] => some (.var i) | _ => none
      | .abstraction n => (rawRead g keyFn k (n :: env.map Prod.fst) next (.port n 2)).map .lam
      | .application f a => (rawRead g keyFn k (env.map Prod.fst) next f).bind fun fn =>
          (rawRead g keyFn k (env.map Prod.fst) next a).map (.app fn)
      | .follow p => rawRead g keyFn k (env.map Prod.fst) next p) = some v at hit
    unfold rawMove at hit; unfold stackMove
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit ⊢
        cases hlab : Readback.label g n with
        | none => simp only [hlab, Option.map_none] at hit ⊢; rcases s with _ | _ | _ | _ <;> simp [action, classify] at hit
        | some tag =>
          simp only [hlab, Option.map_some] at hit ⊢
          cases tag with
          | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> simp [action, classify] at hit
          | frc | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · simp only [action, classify] at hit ⊢; exact ih hit
            · rcases s1 with _ | _
              · simp only [action, classify] at hit ⊢; exact ih hit
              · simp [action, classify] at hit
          | lam =>
            rcases s with _ | s1
            · simp only [action, classify] at hit ⊢
              obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hit
              exact congrArg (Option.map Term.lam) (ih (env := (n, st) :: env) hb)
            · rcases s1 with _ | _
              · simp only [action, classify] at hit ⊢
                rw [maskPositions_false_eq_positions]; exact hit
              · simp [action, classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp [action, classify] at hit
              · rcases s2 with _ | _
                · simp only [action, classify] at hit ⊢
                  obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                  have h1 : rawMaskRead (fun _ _ => false) g keyFn k env st (.port n 0) = some fn := ih hF
                  have h2 : rawMaskRead (fun _ _ => false) g keyFn k env st (.port n 1) = some arg := ih hA
                  rw [h1, h2]; rfl
                · simp [action, classify] at hit
          | lapp =>
            rcases s with _ | _
            · simp only [action, classify] at hit ⊢
              obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
              have h1 : rawMaskRead (fun _ _ => false) g keyFn k env st (.port n 2) = some fn := ih hF
              have h2 : rawMaskRead (fun _ _ => false) g keyFn k env st (.port n 1) = some arg := ih hA
              rw [h1, h2]; rfl
            · simp [action, classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp only [action] at hit; simp only [beq_self_eq_true, ↓reduceIte]
                have hPush : FanContext.push (keyFn n .dupNeg) false (lGet st) = lGet (lPush (keyFn n .dupNeg) false st) := by
                  funext l; by_cases h : l = keyFn n .dupNeg <;> simp [FanContext.push, lGet_lPush, h]
                rw [hPush] at hit; exact ih hit
              · rcases s2 with _ | _
                · simp only [action] at hit
                  simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                  have hPush : FanContext.push (keyFn n .dupNeg) true (lGet st) = lGet (lPush (keyFn n .dupNeg) true st) := by
                    funext l; by_cases h : l = keyFn n .dupNeg <;> simp [FanContext.push, lGet_lPush, h]
                  rw [hPush] at hit; exact ih hit
                · simp [action, classify] at hit
          | dupPos =>
            rcases s with _ | _
            · simp only [action] at hit; simp only [beq_self_eq_true, ↓reduceIte, lPop]
              cases hTop : lGet st (keyFn n .dupPos) with
              | nil => simp [hTop] at hit
              | cons b tl =>
                simp only [hTop] at hit ⊢
                have hSet : (fun l => if l = keyFn n .dupPos then tl else lGet st l) = lGet (lSet st (keyFn n .dupPos) tl) := by
                  funext l; simp [lGet_lSet]
                change rawRead g keyFn k (env.map Prod.fst) (fun l => if l = keyFn n .dupPos then tl else lGet st l)
                  (.port n (if b then 2 else 1)) = some v at hit
                rw [hSet] at hit; exact ih hit
            · simp [action, classify] at hit

theorem stackRead_of_keyedRead {r : RefState} {v : Term} (hk : keyedRead r v) :
    stackReadWith (fun _ => false) r v :=
  let ⟨fuel, hit⟩ := hk; ⟨fuel, rawStackRead_of_rawRead (env := []) (st := []) hit⟩

/-! ### 0.1 Exact Upstream Lamping Prefix-Width Simulation (`maskRead_reachable_of_prefix`) -/

section LampingPrefixWidthSimulation

open Lamping Lamping.AG Lamping.AG.Readback
open LampingReadbackConstruction (Component)
open NativeOrdinaryComponentRead (socket)
open NativeTerminalSemanticCorrespondence (withScopes)
open NativeTerminalScopeBound (fanWidth)

private def compKeys (c : Component K) : List (Option K) :=
  c.rows.map (fun r => r.label.map Prod.snd)

private theorem compLevel_eq [DecidableEq K] (c : Component K) (k : K) :
    NativeBalancedFanRead.level c k = (compKeys c).idxOf (some k) := rfl

private theorem at_index_comp {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α} (mem : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y; simp
    · have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      simpa [List.idxOf_cons, beq_eq_false_iff_ne.mpr eq] using ih tail

private theorem same_compLevel [DecidableEq K] {c : Component K} {k l : K}
    (left : some k ∈ compKeys c) (right : some l ∈ compKeys c)
    (eq : NativeBalancedFanRead.level c k = NativeBalancedFanRead.level c l) : k = l := by
  have one := at_index_comp left
  have two := at_index_comp right
  change (compKeys c)[NativeBalancedFanRead.level c k]? = _ at one
  change (compKeys c)[NativeBalancedFanRead.level c l]? = _ at two
  rw [eq] at one
  exact Option.some.inj (Option.some.inj (one.symm.trans two))

private theorem word_empty_inj {u v : List Bool}
    (h : NativeBalancedFanRead.word .empty u = NativeBalancedFanRead.word .empty v) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons b _ => cases b <;> cases h
  | cons b u ih =>
    cases v with
    | nil => cases b <;> cases h
    | cons c v =>
      cases b <;> cases c <;> simp only [NativeBalancedFanRead.word] at h
      · exact congrArg (false :: ·) (ih (Level.o.inj h))
      · cases h
      · cases h
      · exact congrArg (true :: ·) (ih (Level.star.inj h))

def compFanKey [DecidableEq K] (c : Component K) (ok : c.checked = true) (k : K) : Prop :=
  ∃ n : c.Node, ((c.asNet ok).label n).sort = .op .fan ∧
    c.rows[n.val].label.map Prod.snd = some k

private theorem compFanKey_mem [DecidableEq K] {c : Component K} {ok : c.checked = true} {k : K}
    (h : compFanKey c ok k) : some k ∈ compKeys c := by
  obtain ⟨n, _, hLab⟩ := h
  exact List.mem_map.mpr ⟨c.rows[n.val], List.getElem_mem n.val.isLt, hLab⟩

private theorem fanWidth_gt_of_fan [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (n : c.Node) (hSort : ((c.asNet ok).label n).sort = .op .fan) :
    ((c.asNet ok).label n).index < fanWidth (c.asNet ok) := by
  have bound : ∀ (xs : List Nat) (i : Nat), i ∈ xs → i ≤ xs.foldr max 0 := by
    intro xs i hi
    induction xs with
    | nil => cases hi
    | cons x xs ih =>
      rcases List.mem_cons.mp hi with rfl | tl
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih tl) (Nat.le_max_right ..)
  have hLe : ((c.asNet ok).label n).index + 1 ≤ fanWidth (c.asNet ok) := by
    apply bound
    exact List.mem_map.mpr ⟨n, Lamping.Graph.FiniteNames.complete _, by simp [hSort]⟩
  omega

theorem compFanKey_lt_fanWidth [DecidableEq K] {c : Component K} {ok : c.checked = true} {k : K}
    (h : compFanKey c ok k) : NativeBalancedFanRead.level c k < fanWidth (c.asNet ok) := by
  obtain ⟨n, hSort, hLab⟩ := h
  have hIdx : ((c.asNet ok).label n).index = NativeBalancedFanRead.level c k := by
    have hSort' : Component.kind (Component.tag c.rows[n.val.val]) = .op .fan := hSort
    have hLab' : c.rows[n.val.val].label.map Prod.snd = some k := hLab
    change (if Component.kind (Component.tag c.rows[n.val.val]) = .op .fan then
      (compKeys c).idxOf (c.rows[n.val.val].label.map Prod.snd) else 0) = _
    simp only [hSort', ↓reduceIte, hLab', compLevel_eq]
  rw [← hIdx]
  exact fanWidth_gt_of_fan c ok n hSort

private def StrongCoherent [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (st : FanStack K) (data : ContextData) : Prop :=
  (∀ k, compFanKey c ok k → data.get (NativeBalancedFanRead.level c k) = NativeBalancedFanRead.word .empty (lGet st k)) ∧
  (∀ k, ¬ compFanKey c ok k → lGet st k = []) ∧
  (∀ j, (∀ k, compFanKey c ok k → NativeBalancedFanRead.level c k ≠ j) → data.get j = .empty)

private theorem put_at_data (a : ContextData) (i j : Nat) (x : Level) :
    (a.put i x).get j = if j = i then x else a.get j := by
  rw [← ContextData.denote_get, ContextData.denote_put]
  by_cases low : j < i
  · simp [Context.replace_low _ _ low, Nat.ne_of_lt low]
  · by_cases eq : j = i
    · subst j; simp [Context.replace]
    · have diff : j - i = (j - i - 1) + 1 := by omega
      rw [Context.replace_high _ _ (by omega), diff, Context.cons_succ]
      simp only [Context.tail, if_neg eq, show i + 1 + (j - i - 1) = j by omega, ContextData.denote_get]

private theorem strongCoherent_nil [DecidableEq K] (c : Component K) (ok : c.checked = true) :
    StrongCoherent c ok [] [] :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem strongCoherent_set [DecidableEq K] {c : Component K} {ok : c.checked = true}
    {st : FanStack K} {data : ContextData} {k : K}
    (h : StrongCoherent c ok st data) (hk : compFanKey c ok k) (bs : List Bool) :
    StrongCoherent c ok (lSet st k bs)
      (data.put (NativeBalancedFanRead.level c k) (NativeBalancedFanRead.word .empty bs)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rw [put_at_data, lGet_lSet]
    by_cases eq : l = k
    · subst l; simp
    · have diff : NativeBalancedFanRead.level c l ≠ NativeBalancedFanRead.level c k :=
        fun same => eq (same_compLevel (compFanKey_mem hl) (compFanKey_mem hk) same)
      rw [if_neg diff, if_neg eq, h.1 l hl]
  · intro l hnl
    rw [lGet_lSet]
    have ne : l ≠ k := fun eq => hnl (eq ▸ hk)
    rw [if_neg ne]; exact h.2.1 l hnl
  · intro j hj
    rw [put_at_data, if_neg (Ne.symm (hj k hk))]
    exact h.2.2 j hj

/-- General per-cutoff bridge: `shellEqual width d₁ d₂ = true ↔ stackEqOn keep s₁ s₂ = true`
    whenever `keep k = true ↔ level c k < width` on all live fan keys `compFanKey c ok k`! -/
private theorem shellEqual_iff_stackEqOn [DecidableEq K] {c : Component K} {ok : c.checked = true}
    {width : Nat} {keep : K → Bool}
    (hCompat : ∀ k, compFanKey c ok k → (keep k = true ↔ NativeBalancedFanRead.level c k < width))
    {s₁ s₂ : FanStack K} {d₁ d₂ : ContextData}
    (h1 : StrongCoherent c ok s₁ d₁) (h2 : StrongCoherent c ok s₂ d₂) :
    shellEqual width d₁ d₂ = true ↔ stackEqOn keep s₁ s₂ = true := by
  unfold shellEqual
  rw [List.all_eq_true, stackEqOn_iff]
  constructor
  · intro hAll k hk
    by_cases hfk : compFanKey c ok k
    · have hLt : NativeBalancedFanRead.level c k < width := (hCompat k hfk).mp hk
      have hEq := decide_eq_true_eq.mp (hAll (NativeBalancedFanRead.level c k) (List.mem_range.mpr hLt))
      rw [h1.1 k hfk, h2.1 k hfk] at hEq
      exact word_empty_inj hEq
    · rw [h1.2.1 k hfk, h2.2.1 k hfk]
  · intro hEq j hj
    rw [decide_eq_true_eq]
    have hjLt : j < width := List.mem_range.mp hj
    by_cases hex : ∃ k, compFanKey c ok k ∧ NativeBalancedFanRead.level c k = j
    · obtain ⟨k, hfk, rfl⟩ := hex
      rw [h1.1 k hfk, h2.1 k hfk, hEq k ((hCompat k hfk).mpr hjLt)]
    · rw [h1.2.2 j (fun k hfk eq => hex ⟨k, hfk, eq⟩), h2.2.2 j (fun k hfk eq => hex ⟨k, hfk, eq⟩)]

private theorem executeControl_lam_none (i : Nat) (port : Port (.op .lam)) (a : ContextData) :
    executeControl i (.op .lam) port a = none := by
  rcases port with ⟨⟩ | b
  · rfl
  · cases b <;> rfl

private theorem executeControl_eq_of_lam (i j : Nat) {k : Kind} (port : Port k) (a : ContextData)
    (h : k = .op .lam) : executeControl i k port a = executeControl j k port a := by
  subst h; rw [executeControl_lam_none, executeControl_lam_none]

theorem scanOne_withScopes_next {N B W : Type} [Lamping.Graph.FiniteNames N]
    [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g0 : Lamping.Graph.Net AG.signature N B W} {w : N → Nat} {e next : AG.Endpoint g0} {a out : ContextData}
    (h : scanOne g0 e a = .next next out) :
    scanOne (withScopes g0 w) e a = .next next out := by
  unfold scanOne at h ⊢
  have hW : (withScopes g0 w).wire e = g0.wire e := rfl
  rw [hW]
  cases hw : g0.wire e with
  | inr target => rw [hw] at h; cases target with | inl _ => cases h | inr _ => cases h; rfl
  | inl p =>
    rcases p with ⟨n, port⟩; rw [hw] at h; dsimp only at h ⊢
    cases hpk : portKind (g0.label n).sort port with
    | some _ => rw [hpk] at h; cases h
    | none =>
      rw [hpk] at h
      have hpkW : portKind ((withScopes g0 w).label n).sort port = none := hpk
      rw [hpkW]; dsimp only at h ⊢
      have hExecEq : executeControl ((withScopes g0 w).label n).index ((withScopes g0 w).label n).sort port a =
          executeControl (g0.label n).index (g0.label n).sort port a := by
        by_cases hLam : (g0.label n).sort = .op .lam
        · exact executeControl_eq_of_lam _ _ port a hLam
        · have hIdx : ((withScopes g0 w).label n).index = (g0.label n).index := by simp [withScopes, hLam]
          rw [hIdx]; rfl
      rw [hExecEq]
      cases hEx : executeControl (g0.label n).index (g0.label n).sort port a with
      | none => rw [hEx] at h; cases h
      | some pr => rw [hEx] at h; cases h; rfl

theorem scanOne_withScopes_terminal {N B W : Type} [Lamping.Graph.FiniteNames N]
    [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g0 : Lamping.Graph.Net AG.signature N B W} {w : N → Nat} {e : AG.Endpoint g0}
    {arr : Σ n : N, Port (g0.label n).sort} {role : AccessKind} {a out : ContextData}
    (h : scanOne g0 e a = .terminal arr role out) :
    scanOne (withScopes g0 w) e a = .terminal arr role out := by
  unfold scanOne at h ⊢
  have hW : (withScopes g0 w).wire e = g0.wire e := rfl
  rw [hW]
  cases hw : g0.wire e with
  | inr target => rw [hw] at h; cases target <;> cases h
  | inl p =>
    rcases p with ⟨n, port⟩; rw [hw] at h; dsimp only at h ⊢
    cases hpk : portKind (g0.label n).sort port with
    | some r =>
      rw [hpk] at h
      have hpkW : portKind ((withScopes g0 w).label n).sort port = some r := hpk
      rw [hpkW]; cases h; rfl
    | none =>
      rw [hpk] at h
      cases hExec : executeControl (g0.label n).index (g0.label n).sort port a with
      | none => rw [hExec] at h; cases h
      | some pair => rw [hExec] at h; cases h

private def compMaskMove [DecidableEq K] (c : Component K) (e : S8S10.Endpoint) (st : FanStack K) :
    S8S10.Readback.View × FanStack K :=
  match c.neighbor e with
  | some (.port n s) =>
    match c.rows[n]?.bind (·.label) with
    | some (.dupNeg, k) =>
      if s == 1 then (.follow (.port n 0), lPush k false st)
      else if s == 2 then (.follow (.port n 0), lPush k true st)
      else (.stuck, st)
    | some (.dupPos, k) =>
      if s == 0 then
        match lPop k st with
        | none => (.stuck, st)
        | some (b, st') => (.follow (.port n (if b then 2 else 1)), st')
      else (.stuck, st)
    | lab => (classify (lab.map Prod.fst) n s, st)
  | _ => (.stuck, st)

private def compMaskRead [DecidableEq K] (mask : Nat → K → Bool) (c : Component K) :
    Nat → List (Nat × FanStack K) → FanStack K → S8S10.Endpoint → Option Term
  | 0, _, _, _ => none
  | fuel + 1, env, st, e =>
    let (v, next) := compMaskMove c e st
    match v with
    | .stuck => none
    | .binder n => match maskPositions mask env n next with | [i] => some (.var i) | _ => none
    | .abstraction n => (compMaskRead mask c fuel ((n, next) :: env) next (.port n 2)).map .lam
    | .application f a =>
      (compMaskRead mask c fuel env next f).bind fun fn =>
        (compMaskRead mask c fuel env next a).map (.app fn)
    | .follow p => compMaskRead mask c fuel env next p

private theorem rawMaskRead_eq_compMaskRead [DecidableEq K] {g : Net Tag} {pol : Polarity}
    (wf : g.WellFormed nativeSignature [pol]) (mask : Nat → K → Bool)
    (keyFn : Nat → Tag → K) (fuel : Nat) (env : List (Nat × FanStack K))
    (st : FanStack K) {e : S8S10.Endpoint} (vis : Visible g e) :
    compMaskRead (fun m k => ((RootComponentProjection.names g)[m]?.map (fun x => mask x k)).getD false)
      (RootComponentProjection.part g keyFn) fuel
      (env.map fun (x, xst) => (RootComponentProjection.index (RootComponentProjection.names g) x, xst))
      st (renameEndpoint (RootComponentProjection.index (RootComponentProjection.names g)) e) =
      rawMaskRead mask g keyFn fuel env st e := by
  let idx := RootComponentProjection.index (RootComponentProjection.names g)
  let m' : Nat → K → Bool := fun m k => ((RootComponentProjection.names g)[m]?.map (fun x => mask x k)).getD false
  induction fuel generalizing env st e with
  | zero => rfl
  | succ k ih =>
    rw [rawMaskRead_succ]
    unfold compMaskRead compMaskMove stackMove
    rw [RootComponentProjection.neighbor wf keyFn vis]
    cases hm : Readback.mate g e with
    | none => simp only [Option.map_none]
    | some ep =>
      cases ep with
      | pin _ => simp only [Option.map_some, renameEndpoint]
      | port n s =>
        obtain ⟨hIn, _⟩ := RootComponentProjection.target_visible wf vis hm
        simp only [Option.map_some, renameEndpoint,
          RootComponentProjection.row_at keyFn hIn, Option.bind_some,
          RootComponentProjection.row, RootComponentProjection.label_mark]
        cases hlab : Readback.label g n with
        | none => simp only [Option.map_none]; rcases s with _ | _ | _ | _ <;> rfl
        | some tag =>
          simp only [Option.map_some]
          cases tag with
          | dupNeg =>
            by_cases hs1 : s = 1
            · subst hs1; simp only [beq_self_eq_true, ↓reduceIte]; exact ih env _ (e := .port n 0) ⟨hIn, by decide⟩
            · by_cases hs2 : s = 2
              · subst hs2; simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                exact ih env _ (e := .port n 0) ⟨hIn, by decide⟩
              · simp [beq_eq_false_iff_ne.mpr hs1, beq_eq_false_iff_ne.mpr hs2]
          | dupPos =>
            by_cases hs0 : s = 0
            · subst hs0; simp only [beq_self_eq_true, ↓reduceIte]
              cases lPop (keyFn n .dupPos) st with
              | none => rfl
              | some pair =>
                rcases pair with ⟨b, st'⟩; dsimp only
                exact ih env st' (e := .port n (if b then 2 else 1)) ⟨hIn, by cases b <;> decide⟩
            · simp [beq_eq_false_iff_ne.mpr hs0]
          | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> rfl
          | frc | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · exact ih env st (e := .port n 1) ⟨hIn, by decide⟩
            · rcases s1 with _ | _
              · exact ih env st (e := .port n 0) ⟨hIn, by decide⟩
              · rfl
          | lam =>
            rcases s with _ | s1
            · simp only [classify]
              exact congrArg (Option.map Term.lam) (ih ((n, st) :: env) st (e := .port n 2) ⟨hIn, by decide⟩)
            · rcases s1 with _ | _
              · simp only [Option.map_some, classify]
                have hM : m' (idx n) = mask n := by
                  funext key; simp only [m', idx, RootComponentProjection.row_name hIn, Option.map_some, Option.getD_some]
                have hPosEq : maskPositions m' (env.map fun (x, xst) => (idx x, xst)) (idx n) st =
                    maskPositions mask env n st := by
                  unfold maskPositions; rw [hM, List.zipIdx_map, List.filterMap_map]
                  apply congrArg (fun f => env.zipIdx.filterMap f)
                  funext ⟨⟨x, xst⟩, i⟩
                  have hinj := RootComponentProjection.index_injective (RootComponentProjection.names g)
                  have hEq : (idx x == idx n) = (x == n) := by
                    by_cases h : x = n
                    · subst h; simp
                    · simp [idx, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (fun eq => h (hinj eq))]
                  change (if (idx x == idx n && stackEqOn (mask n) xst st) = true then some i else none) = _
                  rw [hEq]
                change (match maskPositions m' (env.map fun (x, xst) => (idx x, xst)) (idx n) st with
                  | [i] => some (Term.var i) | _ => none) = _
                rw [hPosEq]
              · rfl
          | app =>
            rcases s with _ | s1
            · rfl
            · rcases s1 with _ | s2
              · rfl
              · rcases s2 with _ | _
                · simp only [Option.map_some, classify]
                  have h0 := ih env st (e := .port n 0) ⟨hIn, by decide⟩
                  have h1 := ih env st (e := .port n 1) ⟨hIn, by decide⟩
                  dsimp only [renameEndpoint] at h0 h1; rw [h0, h1]
                · rfl
          | lapp =>
            rcases s with _ | _
            · simp only [Option.map_some, classify]
              have h2 := ih env st (e := .port n 2) ⟨hIn, by decide⟩
              have h1 := ih env st (e := .port n 1) ⟨hIn, by decide⟩
              dsimp only [renameEndpoint] at h2 h1; rw [h2, h1]
            · rfl

private inductive ScopedEffect [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (e : c.End) (a : ContextData) (st : FanStack K) : S8S10.Readback.View × FanStack K → Prop where
  | stuck : ScopedEffect c ok e a st (.stuck, st)
  | syntaxCell {v} (old : NativeOrdinaryComponentRead.Instruction c ok e a v)
      (syntaxOnly : ∀ p, v ≠ .follow p) : ScopedEffect c ok e a st (v, st)
  | hop (next : c.End) (out : ContextData) (state : FanStack K)
      (run : scanOne (c.asNet ok) e a = .next next out) (valid : StrongCoherent c ok state out) :
      ScopedEffect c ok e a st (.follow (c.physical next), state)

private theorem label_at_comp [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (i : Fin c.rows.length) :
    ∃ key, c.rows[i].label = some (Component.tag c.rows[i], key) := by
  obtain ⟨⟨tag, key⟩, lab⟩ := Option.isSome_iff_exists.mp
    ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1) _ (List.getElem_mem i.isLt))
  change c.rows[i].label = some (tag, key) at lab
  exact ⟨key, by simp only [Component.tag, lab, Option.map_some, Option.getD_some]⟩

private theorem scoped_effect [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (e : c.End) (a : ContextData) (st : FanStack K) (valid : StrongCoherent c ok st a) :
    ScopedEffect c ok e a st (compMaskMove c (c.physical e) st) := by
  unfold compMaskMove
  rw [c.physical_wire ok e]
  cases arrived : (c.asNet ok).wire e with
  | inr target =>
    cases target with
    | inl b => cases b; exact .stuck
    | inr z =>
      obtain ⟨v, b⟩ := z
      obtain ⟨key, lab⟩ := label_at_comp c ok v.val
      change ScopedEffect c ok e a st (match c.rows[v.val.val]?.bind (·.label) with
        | some (.dupNeg, k) => _
        | some (.dupPos, k) => _
        | lab => (classify (lab.map Prod.fst) v.val.val (if b then 1 else 0), st))
      rw [List.getElem?_eq_getElem v.val.isLt, Option.bind_some]
      have lab' : c.rows[v.val.val].label = some (Component.tag c.rows[v.val], key) := lab
      rw [lab']
      have hDem : Component.demand (Component.tag c.rows[v.val]) = true := v.property
      cases ht : Component.tag c.rows[v.val] <;> rw [ht] at hDem <;> try cases hDem
      all_goals
        cases b
        · exact ScopedEffect.hop (c := c) (ok := ok) (e := e) (a := a) (st := st)
            (.inr (.inr (v, true))) a st (by simp only [scanOne, arrived]; rfl) valid
        · exact ScopedEffect.hop (c := c) (ok := ok) (e := e) (a := a) (st := st)
            (.inr (.inr (v, false))) a st (by simp only [scanOne, arrived]; rfl) valid
  | inl endpoint =>
    obtain ⟨n, p⟩ := endpoint
    obtain ⟨key, lab⟩ := label_at_comp c ok n.val
    change ScopedEffect c ok e a st (match c.rows[n.val.val]?.bind (·.label) with
      | some (.dupNeg, k) => _
      | some (.dupPos, k) => _
      | lab => (classify (lab.map Prod.fst) n.val.val (Component.slot (Component.tag c.rows[n.val]) p), st))
    rw [List.getElem?_eq_getElem n.val.isLt, Option.bind_some]
    have lab' : c.rows[n.val.val].label = some (Component.tag c.rows[n.val], key) := lab
    rw [lab']
    have regular : Component.demand (Component.tag c.rows[n.val]) = false := n.property
    have zeroLam : Component.tag c.rows[n.val] = .lam → ((c.asNet ok).label n).index = 0 := fun lam => by
      change (if Component.kind (Component.tag c.rows[n.val]) = .op .fan then _ else 0) = 0
      rw [lam]; rfl
    have hNodeEff : ∀ (tag : Tag) (hSort : ((c.asNet ok).label n).sort = Component.kind tag)
        (hReg : Component.demand tag = false) (hZero : tag = .lam → ((c.asNet ok).label n).index = 0)
        (hCoords : ∀ q : Port (Component.kind tag), c.physical (socket c ok n hSort q) = .port n.val.val (Component.slot tag q))
        (hFanIdx : (tag = .dupNeg ∨ tag = .dupPos) →
          compFanKey c ok key ∧ ((c.asNet ok).label n).index = NativeBalancedFanRead.level c key)
        (q : Port (Component.kind tag)) (hWire : (c.asNet ok).wire e = socket c ok n hSort q),
        ScopedEffect c ok e a st (match some (tag, key) with
          | some (.dupNeg, k) =>
            if Component.slot tag q == 1 then (.follow (.port n.val.val 0), lPush k false st)
            else if Component.slot tag q == 2 then (.follow (.port n.val.val 0), lPush k true st)
            else (.stuck, st)
          | some (.dupPos, k) =>
            if Component.slot tag q == 0 then
              match lPop k st with
              | none => (.stuck, st)
              | some (b, st') => (.follow (.port n.val.val (if b then 2 else 1)), st')
            else (.stuck, st)
          | lab => (classify (lab.map Prod.fst) n.val.val (Component.slot tag q), st)) := by
      intro tag hSort hReg hZero hCoords hFanIdx q hWire
      have nat := NativeOrdinaryComponentRead.node_instruction c ok e a n tag hSort hReg hZero hCoords q hWire
      have crs := NativeOrdinaryComponentRead.scan_node c ok e a n _ hSort q hWire
      cases tag with
      | frc | nfrcPos | nfrcNeg => cases hReg
      | eraPos | eraNeg => exact .stuck
      | lam | app | lapp =>
        apply ScopedEffect.syntaxCell nat
        rcases q with ⟨⟩ | b
        · intro _ no; cases no
        · cases b <;> intro _ no <;> cases no
      | dupNeg =>
        obtain ⟨hFK, hIdx⟩ := hFanIdx (.inl rfl)
        rw [hIdx] at crs
        rcases q with ⟨⟩ | b
        · exact .stuck
        · have step : scanOne (c.asNet ok) e a =
              .next (socket c ok n hSort (.inl ()))
                (a.put (NativeBalancedFanRead.level c key) (NativeBalancedFanRead.word .empty (b :: lGet st key))) := by
            rw [crs]; cases b <;> simp only [Component.kind, portKind, executeControl, valid.1 key hFK, NativeBalancedFanRead.word]
          have hop := ScopedEffect.hop (c := c) (ok := ok) (e := e) (a := a) (st := st)
            (socket c ok n hSort (.inl ())) _ (lPush key b st) step
            (strongCoherent_set valid hFK (b :: lGet st key))
          rw [hCoords (.inl ())] at hop
          cases b <;> exact hop
      | dupPos =>
        obtain ⟨hFK, hIdx⟩ := hFanIdx (.inr rfl)
        rw [hIdx] at crs
        rcases q with ⟨⟩ | b
        · cases hTop : lGet st key with
          | nil =>
            simpa [Component.slot, Component.kind, portNumber, lPop, hTop] using
              (ScopedEffect.stuck (c := c) (ok := ok) (e := e) (a := a) (st := st))
          | cons b tail =>
            have step : scanOne (c.asNet ok) e a =
                .next (socket c ok n hSort (.inr b))
                  (a.put (NativeBalancedFanRead.level c key) (NativeBalancedFanRead.word .empty tail)) := by
              rw [crs]; cases b <;> simp only [Component.kind, portKind, executeControl, valid.1 key hFK, hTop,
                NativeBalancedFanRead.word, fanO, fanStar]
            have hop := ScopedEffect.hop (c := c) (ok := ok) (e := e) (a := a) (st := st)
              (socket c ok n hSort (.inr b)) _ (lSet st key tail) step
              (strongCoherent_set valid hFK tail)
            rw [hCoords (.inr b)] at hop
            cases b <;> simpa only [Component.slot, Component.kind, portNumber, lPop, hTop] using hop
        · cases b <;> exact .stuck
    exact hNodeEff (Component.tag c.rows[n.val]) rfl regular zeroLam (fun _ => rfl) (fun hF => by
      have hFanSort : ((c.asNet ok).label n).sort = .op .fan := by
        change Component.kind (Component.tag c.rows[n.val]) = .op .fan
        rcases hF with h | h <;> rw [h] <;> rfl
      have hLab' : c.rows[n.val.val].label.map Prod.snd = some key := by
        change Option.map Prod.snd c.rows[n.val].label = some key; rw [lab]; rfl
      refine ⟨⟨n, hFanSort, hLab'⟩, ?_⟩
      change (if Component.kind (Component.tag c.rows[n.val.val]) = .op .fan then
        (compKeys c).idxOf (c.rows[n.val.val].label.map Prod.snd) else 0) = _
      have hSort' : Component.kind (Component.tag c.rows[n.val.val]) = .op .fan := hFanSort
      simp only [hSort', ↓reduceIte, hLab', compLevel_eq]) p arrived

private def PrefixFrames [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (w : c.Node → Nat) (frames : List (BinderFrame (withScopes (c.asNet ok) w)))
    (env : List (Nat × FanStack K)) (path : List c.End) : Prop :=
  frames.length = env.length ∧
  ∀ j : Nat, match frames[j]?, env[j]? with
    | some f, some (x, xst) =>
      f.node.val.val = x ∧
      f.index = w f.node ∧
      StrongCoherent c ok xst f.seam ∧
      ∃ xs, path = f.stem ++ f.bodyDeparture :: xs
    | none, none => True
    | _, _ => False

private theorem prefixFrames_extend [DecidableEq K] {c : Component K} {ok : c.checked = true}
    {w : c.Node → Nat} {frames : List (BinderFrame (withScopes (c.asNet ok) w))}
    {env : List (Nat × FanStack K)} {path : List c.End}
    (h : PrefixFrames c ok w frames env path) (e : c.End) :
    PrefixFrames c ok w frames env (path ++ [e]) := by
  refine ⟨h.1, fun j => ?_⟩
  have hj := h.2 j
  cases h1 : frames[j]? with
  | none => cases h2 : env[j]? with | none => trivial | some _ => rw [h1, h2] at hj; exact hj
  | some f =>
    cases h2 : env[j]? with
    | none => rw [h1, h2] at hj; exact hj
    | some p =>
      rw [h1, h2] at hj
      rcases hj with ⟨hNode, hIdx, hCoh, xs, hPath⟩
      exact ⟨hNode, hIdx, hCoh,
        @List.append (AG.Endpoint (withScopes (c.asNet ok) w)) xs [e],
        by simp only [hPath, List.append_eq, List.append_assoc, List.cons_append]⟩

private theorem prefix_candidates_at [DecidableEq K] {c : Component K} {ok : c.checked = true}
    {mask : Nat → K → Bool} {w : c.Node → Nat}
    (hCompat : ∀ (n : c.Node) (k : K), compFanKey c ok k →
      (mask n.val.val k = true ↔ NativeBalancedFanRead.level c k < w n))
    {frames : List (BinderFrame (withScopes (c.asNet ok) w))}
    {env : List (Nat × FanStack K)} {path : List c.End}
    {n : c.Node} {idx : Nat} {st : FanStack K} {out : ContextData}
    (hF : PrefixFrames c ok w frames env path)
    (hOut : StrongCoherent c ok st out)
    (hPos : maskPositions mask env n.val.val st = [idx]) :
    binderCandidates (withScopes (c.asNet ok) w) frames n path out = [idx] := by
  let g := withScopes (c.asNet ok) w
  have runs (j : Nat) : j ∈ binderCandidates g frames n path out ↔ j ∈ maskPositions mask env n.val.val st := by
    rw [mem_binderCandidates, mem_maskPositions]
    constructor
    · rintro ⟨f, hIn, hEqN, hShell, _⟩
      have hAtF : frames[j]? = some f := List.mk_mem_zipIdx_iff_getElem?.mp hIn
      have hj := hF.2 j; rw [hAtF] at hj
      cases hAtE : env[j]? with
      | none => rw [hAtE] at hj; exact hj.elim
      | some p =>
        rcases p with ⟨x, xst⟩; rw [hAtE] at hj
        rcases hj with ⟨hNode, hIdx, hCoh, _⟩
        have hEqX : x = n.val.val := hNode.symm.trans (congrArg (fun m : c.Node => m.val.val) hEqN)
        subst hEqX
        refine ⟨xst, rfl, ?_⟩
        rw [hIdx, hEqN] at hShell
        have hShB : shellEqual (w n) f.seam out = true := by
          unfold shellEqual; rw [List.all_eq_true]
          intro k hk
          have hSk := hShell k (List.mem_range.mp hk)
          rw [ContextData.denote_get, ContextData.denote_get] at hSk
          exact decide_eq_true hSk
        exact (shellEqual_iff_stackEqOn (hCompat n) hCoh hOut).mp hShB
    · rintro ⟨xst, hAtE, hMatch⟩
      have hj := hF.2 j; rw [hAtE] at hj
      cases hAtF : frames[j]? with
      | none => rw [hAtF] at hj; exact hj.elim
      | some f =>
        rw [hAtF] at hj
        rcases hj with ⟨hNode, hIdx, hCoh, hPath⟩
        have hFN : f.node = n := Subtype.ext (Fin.ext hNode)
        refine ⟨f, List.mk_mem_zipIdx_iff_getElem?.mpr hAtF, hFN, ?_, hPath⟩
        intro k hk
        rw [hIdx, hFN] at hk
        have hShB := (shellEqual_iff_stackEqOn (hCompat n) hCoh hOut).mpr hMatch
        unfold shellEqual at hShB
        rw [ContextData.denote_get, ContextData.denote_get]
        exact decide_eq_true_eq.mp (List.all_eq_true.mp hShB k (List.mem_range.mpr hk))
  have existsAt : idx ∈ binderCandidates g frames n path out := (runs idx).mpr (by simp [hPos])
  have only (j : Nat) (hIn : j ∈ binderCandidates g frames n path out) : j = idx := by
    have hMem := (runs j).mp hIn; simpa [hPos] using hMem
  exact UniqueSourceUse.only_one (FramedPath.binderCandidates_nodup g frames n path out) existsAt only

private theorem prefix_simulation [DecidableEq K] (mask : Nat → K → Bool) (c : Component K)
    (ok : c.checked = true) (w : c.Node → Nat)
    (hCompat : ∀ (n : c.Node) (k : K), compFanKey c ok k →
      (mask n.val.val k = true ↔ NativeBalancedFanRead.level c k < w n))
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K)
    (e : c.End) (t : Term)
    (read : compMaskRead mask c fuel env st (c.physical e) = some t)
    (context : ContextData) (valid : StrongCoherent c ok st context)
    (stem : List c.End) (frames : List (BinderFrame (withScopes (c.asNet ok) w)))
    (known : PrefixFrames c ok w frames env (stem ++ [e]))
    (rest : List (ReadbackTask (withScopes (c.asNet ok) w)))
    (values : List Lambda.Term) :
    ∃ k, MachineSteps (withScopes (c.asNet ok) w) k
      ⟨.read e context stem frames :: rest, values⟩
      ⟨rest, LampingProjection.encode t :: values⟩ := by
  let g := withScopes (c.asNet ok) w
  induction fuel generalizing env st e t context stem frames rest values with
  | zero => contradiction
  | succ fuel ih =>
    let path := stem ++ [e]
    simp only [compMaskRead] at read
    generalize layer : compMaskMove c (c.physical e) st = description at read
    have actual := scoped_effect c ok e context st valid
    rw [layer] at actual
    cases actual with
    | stuck => contradiction
    | hop next out nextSt run after =>
      have runW : scanOne g e context = .next next out := scanOne_withScopes_next run
      obtain ⟨_, tail⟩ := ih env nextSt next _ read out after path frames (prefixFrames_extend known _) rest values
      exact ⟨_, .cons (by simp only [machineStep]; change (match scanOne g e context with | _ => _) = _; rw [runW]) tail⟩
    | syntaxCell native noHop =>
      cases native with
      | stuck => contradiction
      | follow => exact (noHop _ rfl).elim
      | binder n p reached =>
        have reachedW : scanOne g e context = .terminal ⟨n, p⟩ .var context := scanOne_withScopes_terminal reached
        change (match maskPositions mask env n.val.val st with | [i] => some (.var i) | _ => none) = some t at read
        split at read <;> try contradiction
        rename_i i taken; cases Option.some.inj read
        have only := prefix_candidates_at hCompat known valid taken
        exact ⟨1, .cons (by simp only [machineStep]; change (match scanOne g e context with | _ => _) = _; rw [reachedW]; simp only [only]; rfl) (.refl _)⟩
      | lam n p h reached _ bodyEq =>
        have reachedW : scanOne g e context = .terminal ⟨n, p⟩ .lam context := scanOne_withScopes_terminal reached
        obtain ⟨body, inside, rfl⟩ := Option.map_eq_some_iff.mp read
        let dep : c.End := socket c ok n h lamBody
        let frame : BinderFrame g := ⟨n, (g.label n).index, path, dep, context⟩
        have hFrameIdx : frame.index = w n := by simp [frame, g, withScopes, h]
        have nextFrames : PrefixFrames c ok w (frame :: frames) ((n.val.val, st) :: env) (path ++ [dep]) := by
          refine ⟨by simp [known.1], fun j => ?_⟩
          cases j with
          | zero => exact ⟨rfl, hFrameIdx, valid, [], rfl⟩
          | succ j' => exact (prefixFrames_extend known dep).2 j'
        obtain ⟨_, child⟩ := ih _ st dep body (by simpa only [dep, bodyEq] using inside)
          context valid path (frame :: frames) nextFrames (.buildLam :: rest) values
        have hSortW : ((withScopes (c.asNet ok) w).label n).sort = .op .lam := h
        exact ⟨_, .cons (by simp only [machineStep]; change (match scanOne g e context with | _ => _) = _; rw [reachedW]; simp only [dif_pos hSortW]; rfl)
          (child.append (.cons rfl (.refl _)))⟩
      | app n p h reached =>
        have reachedW : scanOne g e context = .terminal ⟨n, p⟩ .app context := scanOne_withScopes_terminal reached
        obtain ⟨fn, found, part⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨arg, seen, rfl⟩ := Option.map_eq_some_iff.mp part
        let left : AG.Endpoint g := socket c ok n h (.inl ())
        let right : AG.Endpoint g := socket c ok n h appArg
        obtain ⟨_, fnRun⟩ := ih _ st left _ found context valid path frames (prefixFrames_extend known _)
          (.read right context path frames :: .buildApp :: rest) values
        obtain ⟨_, argRun⟩ := ih _ st right _ seen context valid path frames (prefixFrames_extend known _)
          (.buildApp :: rest) (LampingProjection.encode fn :: values)
        have hSortW : ((withScopes (c.asNet ok) w).label n).sort = .op .app := h
        exact ⟨_, .cons (by simp only [machineStep]; change (match scanOne g e context with | _ => _) = _; rw [reachedW]; simp only [dif_pos hSortW]; rfl)
          (fnRun.append (argRun.append (.cons rfl (.refl _))))⟩

/-- **Exact Upstream Prefix-Width Simulation Bridge (`maskRead_reachable_of_prefix`)**:
    For ANY reachable `RefState r` and ANY per-key `mask` compatible with a per-lambda prefix
    cutoff `w : c.Node → Nat` on `c := componentOf (retained r)`, `maskReadWith mask r v`
    directly simulates Lamping's actual Flatency machine at widths `w`, yielding
    `ScopedReferenceReading.reading.denotes (retained r) v`!
    Strictly generalizes `35U`'s `stackRead_reachable` to ALL intermediate widths (e.g. `T3`)! -/
theorem maskRead_reachable_of_prefix {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r : RefState}
    {mask : Nat → Option ForkKey → Bool}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r)
    (hm : maskReadWith mask r v)
    (hPrefix : ∀ (ok : (LampingReadbackConstruction.componentOf (retained r)).checked = true),
      ∃ w : (LampingReadbackConstruction.componentOf (retained r)).Node → Nat,
        ∀ (n : (LampingReadbackConstruction.componentOf (retained r)).Node) (k : Option ForkKey),
          compFanKey (LampingReadbackConstruction.componentOf (retained r)) ok k →
          ((((RootComponentProjection.names r.net)[n.val.val]?.map (fun x => mask x k)).getD false) = true ↔
            NativeBalancedFanRead.level (LampingReadbackConstruction.componentOf (retained r)) k < w n)) :
    ScopedReferenceReading.reading.denotes (retained r) v := by
  obtain ⟨fuel, hit⟩ := hm
  let m' : Nat → Option ForkKey → Bool :=
    fun m k => ((RootComponentProjection.names r.net)[m]?.map (fun x => mask x k)).getD false
  have hWf := reference_compiled_wellFormed ct pre
  have hComp : compMaskRead m' (RootComponentProjection.part r.net (labelKey r)) fuel [] [] (.pin 0) = some v := by
    have hEq := rawMaskRead_eq_compMaskRead hWf mask (labelKey r) fuel [] [] (e := .pin 0) rfl
    simpa [m', renameEndpoint] using hEq.trans hit
  have hAcc := NativePrefixPublicRead.accepts ct pre
  obtain ⟨net, hTr⟩ := Option.isSome_iff_exists.mp hAcc
  have hTr' := hTr
  unfold LampingReadbackConstruction.translate at hTr'; dsimp only at hTr'
  split at hTr' <;> try contradiction
  unfold LampingReadbackConstruction.Component.translate at hTr'
  split at hTr' <;> try contradiction
  obtain rfl := Option.some.inj hTr'
  have ok : (LampingReadbackConstruction.componentOf (retained r)).checked = true := by assumption
  have hComp' : compMaskRead m' (LampingReadbackConstruction.componentOf (retained r)) fuel [] [] (.pin 0) = some v := by
    simpa only [NativePrefixPublicRead.component_eq] using hComp
  let c := LampingReadbackConstruction.componentOf (retained r)
  obtain ⟨w, hCompat⟩ := hPrefix ok
  obtain ⟨n, prog⟩ := prefix_simulation m' c ok w hCompat fuel [] [] (.inr (.inl ())) v hComp'
    [] (strongCoherent_nil c ok) [] [] ⟨rfl, fun j => by cases j <;> trivial⟩ [] []
  have hRun : readbackFuel (withScopes (c.asNet ok) w) () (n + 1) = .done (LampingProjection.encode v) :=
    (prog.fuel_more 1).trans rfl
  have hSem := (NativeTerminalSemanticCorrespondence.scoped_component c ok w (LampingProjection.encode v)).mp
    ⟨n + 1, hRun⟩
  exact (NativeTerminalScopeBound.read_iff (retained r)).mpr
    ((NativeTerminalScopeSearch.retained_result_iff (retained r)).mpr
      ⟨ExecutableNet.ofNet (c.asNet ok), hTr, w, hSem⟩)

/-- Immediate corollary: every `stackRead r v` (for any `useStack : Nat → Bool`, including `fun _ => true`)
    unconditionally delivers `ScopedReferenceReading.reading.denotes (retained r) v`! -/
theorem stackRead_reachable {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r)
    (hs : stackRead r v) : ScopedReferenceReading.reading.denotes (retained r) v := by
  obtain ⟨u, hu⟩ := hs
  refine maskRead_reachable_of_prefix ct pre hu fun ok => ?_
  let c := LampingReadbackConstruction.componentOf (retained r)
  refine ⟨fun n => if ((RootComponentProjection.names r.net)[n.val.val]?.map u).getD false then fanWidth (c.asNet ok) else 0, ?_⟩
  intro n k hfk
  cases hU : ((RootComponentProjection.names r.net)[n.val.val]?.map u).getD false with
  | false => simp [hU]
  | true => simpa [c, hU] using compFanKey_lt_fanWidth hfk

end LampingPrefixWidthSimulation

/-! ### 0.2 `ReadsRoot ↔ stackRead` & Universal Terminal Normality (`maskRead_terminal_normal`) -/

section MaskReadBridge

private def termSize : Term → Nat
  | .var _ => 1
  | .lam b => termSize b + 1
  | .app f a => termSize f + termSize a + 1

private theorem readAt_equal_size {g : Net Tag} {k j : Nat} {env other : List Nat}
    {e : Endpoint} {t s : Term}
    (left : readAt g k env e = some t) (right : readAt g j other e = some s) :
    termSize t = termSize s := by
  induction k generalizing j env other e t s with
  | zero => contradiction
  | succ k ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      cases layer : view g e <;> simp only [readAt, layer] at left right
      case stuck => contradiction
      case binder =>
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp right; rfl
      case abstraction =>
        obtain ⟨_, first, rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨_, last, rfl⟩ := Option.map_eq_some_iff.mp right
        exact congrArg (· + 1) (ih first last)
      case application =>
        obtain ⟨_, f, part⟩ := Option.bind_eq_some_iff.mp left
        obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.mp part
        obtain ⟨_, otherF, part'⟩ := Option.bind_eq_some_iff.mp right
        obtain ⟨_, otherA, rfl⟩ := Option.map_eq_some_iff.mp part'
        simp only [termSize, ih f otherF, ih a otherA]
      case follow => exact ih left right

private def OlderRead (g : Net Tag) (env : List Nat) (t : Term) : Prop :=
  ∀ n ∈ env, ∃ fuel parents body, readAt g fuel parents (.port n 2) = some body ∧
    termSize t ≤ termSize body

private theorem olderRead_mono {g : Net Tag} {env : List Nat} {s t : Term}
    (old : OlderRead g env t) (hle : termSize s ≤ termSize t) : OlderRead g env s := by
  intro n hn
  obtain ⟨k, parents, body, hit, le⟩ := old n hn
  exact ⟨k, parents, body, hit, Nat.le_trans hle le⟩

private theorem positions_nodup (env : List Nat) (n : Nat) : (positions env n).Nodup := by
  have sub : (positions env n).Sublist (env.zipIdx.map Prod.snd) := by
    unfold positions; generalize env.zipIdx = pairs
    induction pairs with
    | nil => exact .slnil
    | cons p ps ih =>
      obtain ⟨x, i⟩ := p
      by_cases eq : x = n
      · simpa only [List.filterMap_cons, eq, if_pos rfl, List.map_cons] using List.Sublist.cons₂ i ih
      · simpa only [List.filterMap_cons, if_neg eq, List.map_cons] using List.Sublist.cons i ih
  exact (by simp [List.zipIdx_map_snd, List.nodup_range'] : (env.zipIdx.map Prod.snd).Nodup).sublist sub

private theorem positions_eq_singleton_of_finIdxOf {env : List Nat} {n : Nat} {idx : Fin env.length}
    (hnd : env.Nodup) (hfound : env.finIdxOf? n = some idx) :
    positions env n = [idx.val] := by
  have hAt : env[idx.val]? = some n :=
    (List.getElem?_eq_getElem idx.isLt).trans (congrArg some (List.finIdxOf?_eq_some_iff.mp hfound).1)
  have hMem : idx.val ∈ positions env n := NativeBalancedFanRead.mem_positions.mpr hAt
  refine UniqueSourceUse.only_one (positions_nodup env n) hMem ?_
  intro j hj
  have hAtJ : env[j]? = some n := NativeBalancedFanRead.mem_positions.mp hj
  exact (List.getElem?_inj idx.isLt hnd (hAt.trans hAtJ.symm)).symm

private theorem readAt_to_rawRead [DecidableEq K] {g : Net Tag} (keyFn : Nat → Tag → K)
    {fuel : Nat} {env : List Nat} {e : Endpoint} {v : Term}
    (hit : readAt g fuel env e = some v) (hnd : env.Nodup) (hold : OlderRead g env v)
    (st : FanContext.Context K) :
    rawRead g keyFn fuel env st e = some v := by
  induction fuel generalizing env e v st with
  | zero => contradiction
  | succ k ih =>
    change (let (v0, next) := rawMove g keyFn e st
      match v0 with
      | .stuck => none
      | .binder n => match positions env n with | [i] => some (.var i) | _ => none
      | .abstraction n => (rawRead g keyFn k (n :: env) next (.port n 2)).map .lam
      | .application f a => (rawRead g keyFn k env next f).bind fun fn =>
          (rawRead g keyFn k env next a).map (.app fn)
      | .follow p => rawRead g keyFn k env next p) = some v
    unfold rawMove; rw [readAt, native_view] at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit ⊢
        cases hlab : Readback.label g n with
        | none => simp only [hlab] at hit ⊢; rcases s with _ | _ | _ | s <;> simp [classify] at hit
        | some tag =>
          simp only [hlab, Option.map_some] at hit ⊢
          cases tag with
          | dupPos | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> simp [classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp only [classify] at hit; simp only [action]; exact ih hit hnd hold _
              · rcases s2 with _ | _
                · simp only [classify] at hit; simp only [action]; exact ih hit hnd hold _
                · simp [classify] at hit
          | frc | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · simp only [classify] at hit; simp only [action, classify]; exact ih hit hnd hold st
            · rcases s1 with _ | _
              · simp only [classify] at hit; simp only [action, classify]; exact ih hit hnd hold st
              · simp [classify] at hit
          | lam =>
            rcases s with _ | s1
            · simp only [classify] at hit; simp only [action, classify, Option.map_some]
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hFresh : n ∉ env := by
                intro hmem; obtain ⟨j, other, old, prev, hle⟩ := hold n hmem
                have hEqSz := readAt_equal_size hBody prev
                change termSize body + 1 ≤ termSize old at hle; omega
              have hOld' : OlderRead g (n :: env) body := by
                intro m hm; rcases List.mem_cons.mp hm with hmn | htl
                · subst hmn; exact ⟨k, m :: env, body, hBody, Nat.le_refl _⟩
                · exact olderRead_mono hold (by change termSize body ≤ termSize body + 1; omega) m htl
              rw [ih hBody (List.nodup_cons.mpr ⟨hFresh, hnd⟩) hOld' st]; rfl
            · rcases s1 with _ | _
              · simp only [classify] at hit; simp only [action, classify, Option.map_some]
                obtain ⟨idx, hfound, rfl⟩ := Option.map_eq_some_iff.mp hit
                rw [positions_eq_singleton_of_finIdxOf hnd hfound]
              · simp [classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit; simp only [action, classify, Option.map_some]
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  rw [ih hFn hnd (olderRead_mono hold (by simp [termSize]; omega)) st,
                      ih hArg hnd (olderRead_mono hold (by simp [termSize]; omega)) st]; rfl
                · simp [classify] at hit
          | lapp =>
            rcases s with _ | _
            · simp only [classify] at hit; simp only [action, classify, Option.map_some]
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              rw [ih hFn hnd (olderRead_mono hold (by simp [termSize]; omega)) st,
                  ih hArg hnd (olderRead_mono hold (by simp [termSize]; omega)) st]; rfl
            · simp [classify] at hit

theorem readsRoot_implies_keyedRead {r : RefState} {v : Term}
    (h : DemandTransparentRead.ReadsRoot r.net v) : keyedRead r v :=
  let ⟨fuel, hit⟩ := h
  ⟨fuel, readAt_to_rawRead (labelKey r) hit List.nodup_nil (fun _ hm => nomatch hm) (fun _ => [])⟩

theorem readsRoot_implies_stackRead {r : RefState} {v : Term}
    (h : DemandTransparentRead.ReadsRoot r.net v) : stackReadWith (fun _ => false) r v :=
  stackRead_of_keyedRead (readsRoot_implies_keyedRead h)

def noRootDupPos (g : Net Tag) : Bool :=
  (RootComponentProjection.names g).all fun i => Readback.label g i != some .dupPos

private theorem color_along {g : Net Tag} (c : DemandPhase.Coloring g) {u v : Endpoint}
    (w : g.HasWire u v) : c.color u = c.color v :=
  w.elim (c.wires _ _) (fun m => (c.wires _ _ m).symm)

private theorem mask_cold_principal_impossible [DecidableEq K] {mask : Nat → K → Bool} {g : Net Tag}
    (keyFn : Nat → Tag → K) (c : DemandPhase.Coloring g)
    (passive : ∀ i j, ¬ g.HasWire (.port i 0) (.port j 0)) (noFrc : ∀ n, (n, Tag.frc) ∉ g.nodes)
    {fuel : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {i : Nat} {v : Term}
    (cold : c.color (.port i 0) = false) (envHot : DemandTransparentTerminal.HotEnv c (env.map Prod.fst))
    (hit : rawMaskRead mask g keyFn fuel env st (.port i 0) = some v) : False := by
  induction fuel generalizing env st i v with
  | zero => cases hit
  | succ k ih =>
    rw [rawMaskRead_succ] at hit; unfold stackMove at hit
    cases hm : Readback.mate g (.port i 0) with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit
        have hWire : g.HasWire (.port i 0) (.port n s) := PassiveReadNormal.mate_wire hm
        have hColdS : c.color (.port n s) = false := (color_along c hWire).symm.trans cold
        cases hlab : Readback.label g n with
        | none => simp only [hlab] at hit; rcases s with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          have hLive : (n, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
          simp only [hlab] at hit
          cases tag with
          | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> simp [classify] at hit
          | frc => exact noFrc n hLive
          | nfrcPos =>
            rcases s with _ | s1
            · exact passive i n hWire
            · rcases s1 with _ | _
              · exact Bool.false_ne_true (hColdS.symm.trans (c.ports n .nfrcPos hLive 1))
              · simp [classify] at hit
          | nfrcNeg =>
            rcases s with _ | s1
            · exact passive i n hWire
            · rcases s1 with _ | _
              · exact Bool.false_ne_true (hColdS.symm.trans (c.ports n .nfrcNeg hLive 1))
              · simp [classify] at hit
          | lapp =>
            rcases s with _ | _
            · exact passive i n hWire
            · simp [classify] at hit
          | lam =>
            rcases s with _ | s1
            · exact passive i n hWire
            · rcases s1 with _ | _
              · simp only [classify] at hit
                cases hp : maskPositions mask env n st with
                | nil => simp [hp] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil =>
                    obtain ⟨xst, hAt, _⟩ := mem_maskPositions.mp (by rw [hp]; exact List.mem_cons_self)
                    have hInMap : n ∈ env.map Prod.fst := List.mem_map.mpr ⟨(n, xst), List.mem_of_getElem? hAt, rfl⟩
                    exact Bool.false_ne_true (hColdS.symm.trans (envHot n hInMap))
              · simp [classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit
                  obtain ⟨fn, hFn, _⟩ := Option.bind_eq_some_iff.mp hit
                  have hNode : c.nodePhase n = false := (c.ports n .app hLive 2).symm.trans hColdS
                  exact ih ((c.ports n .app hLive 0).trans hNode) envHot hFn
                · simp [classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp at hit
            · rcases s1 with _ | s2
              · simp only [beq_self_eq_true, ↓reduceIte] at hit
                exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 1).symm.trans hColdS)) envHot hit
              · rcases s2 with _ | _
                · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                  exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 2).symm.trans hColdS)) envHot hit
                · simp at hit
          | dupPos =>
            rcases s with _ | _
            · exact passive i n hWire
            · simp at hit

private theorem mask_neutral_of_principal [DecidableEq K] {mask : Nat → K → Bool} {g : Net Tag}
    (keyFn : Nat → Tag → K) (c : DemandPhase.Coloring g)
    (passive : ∀ i j, ¬ g.HasWire (.port i 0) (.port j 0)) (noFrc : ∀ n, (n, Tag.frc) ∉ g.nodes)
    {fuel : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {i : Nat} {v : Term}
    (envHot : DemandTransparentTerminal.HotEnv c (env.map Prod.fst))
    (hit : rawMaskRead mask g keyFn fuel env st (.port i 0) = some v) :
    v.isLam = false := by
  induction fuel generalizing env st i v with
  | zero => cases hit
  | succ k ih =>
    rw [rawMaskRead_succ] at hit; unfold stackMove at hit
    cases hm : Readback.mate g (.port i 0) with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit
        have hWire : g.HasWire (.port i 0) (.port n s) := PassiveReadNormal.mate_wire hm
        cases hlab : Readback.label g n with
        | none => simp only [hlab] at hit; rcases s with _ | _ | _ | _ <;> simp [classify] at hit
        | some tN =>
          have hLive : (n, tN) ∈ g.nodes := PassiveReadNormal.label_live hlab
          simp only [hlab] at hit
          cases tN with
          | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> simp [classify] at hit
          | frc => exact (noFrc n hLive).elim
          | nfrcPos =>
            rcases s with _ | s1
            · exact (passive i n hWire).elim
            · rcases s1 with _ | _
              · simp only [classify] at hit
                exact (mask_cold_principal_impossible keyFn c passive noFrc (c.ports n .nfrcPos hLive 0) envHot hit).elim
              · simp [classify] at hit
          | nfrcNeg =>
            rcases s with _ | s1
            · exact (passive i n hWire).elim
            · rcases s1 with _ | _
              · simp only [classify] at hit
                exact (mask_cold_principal_impossible keyFn c passive noFrc (c.ports n .nfrcNeg hLive 0) envHot hit).elim
              · simp [classify] at hit
          | lapp =>
            rcases s with _ | _
            · exact (passive i n hWire).elim
            · simp [classify] at hit
          | lam =>
            rcases s with _ | s1
            · exact (passive i n hWire).elim
            · rcases s1 with _ | _
              · simp only [classify] at hit
                cases hp : maskPositions mask env n st with
                | nil => simp [hp] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil => simp [hp] at hit; subst hit; rfl
              · simp [classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit
                  obtain ⟨fn, _, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, _, rfl⟩ := Option.map_eq_some_iff.mp hRest; rfl
                · simp [classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp at hit
            · rcases s1 with _ | s2
              · simp only [beq_self_eq_true, ↓reduceIte] at hit; exact ih envHot hit
              · rcases s2 with _ | _
                · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                  exact ih envHot hit
                · simp at hit
          | dupPos =>
            rcases s with _ | _
            · exact (passive i n hWire).elim
            · simp at hit

private theorem mask_normal_of_hot [DecidableEq K] {mask : Nat → K → Bool} {g : Net Tag}
    (keyFn : Nat → Tag → K) (c : DemandPhase.Coloring g)
    (passive : ∀ i j, ¬ g.HasWire (.port i 0) (.port j 0)) (noFrc : ∀ n, (n, Tag.frc) ∉ g.nodes)
    {fuel : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {e : Endpoint} {v : Term}
    (hot : c.color e = true) (envHot : DemandTransparentTerminal.HotEnv c (env.map Prod.fst))
    (hit : rawMaskRead mask g keyFn fuel env st e = some v) : v.normal = true := by
  induction fuel generalizing env st e v with
  | zero => cases hit
  | succ k ih =>
    rw [rawMaskRead_succ] at hit; unfold stackMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit
        have hWire : g.HasWire e (.port n s) := PassiveReadNormal.mate_wire hm
        have hHotS : c.color (.port n s) = true := (color_along c hWire).symm.trans hot
        cases hlab : Readback.label g n with
        | none => simp only [hlab] at hit; rcases s with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          have hLive : (n, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
          simp only [hlab] at hit
          cases tag with
          | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> simp [classify] at hit
          | frc => exact (noFrc n hLive).elim
          | nfrcPos =>
            rcases s with _ | s1
            · exact (Bool.false_ne_true ((c.ports n .nfrcPos hLive 0).symm.trans hHotS)).elim
            · rcases s1 with _ | _
              · simp only [classify] at hit
                exact (mask_cold_principal_impossible keyFn c passive noFrc (c.ports n .nfrcPos hLive 0) envHot hit).elim
              · simp [classify] at hit
          | nfrcNeg =>
            rcases s with _ | s1
            · exact (Bool.false_ne_true ((c.ports n .nfrcNeg hLive 0).symm.trans hHotS)).elim
            · rcases s1 with _ | _
              · simp only [classify] at hit
                exact (mask_cold_principal_impossible keyFn c passive noFrc (c.ports n .nfrcNeg hLive 0) envHot hit).elim
              · simp [classify] at hit
          | lapp =>
            rcases s with _ | _
            · exact (Bool.false_ne_true (((c.ports n .lapp hLive 0).trans (c.allowed n .lapp hLive rfl)).symm.trans hHotS)).elim
            · simp [classify] at hit
          | lam =>
            rcases s with _ | s1
            · simp only [classify] at hit
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hNode : c.nodePhase n = true := (c.ports n .lam hLive 0).symm.trans hHotS
              have hEnv' : DemandTransparentTerminal.HotEnv c (((n, st) :: env).map Prod.fst) := by
                intro m hm; rcases List.mem_cons.mp hm with rfl | htl
                · exact (c.ports m .lam hLive 1).trans hNode
                · exact envHot m htl
              simpa [Term.normal] using ih ((c.ports n .lam hLive 2).trans hNode) hEnv' hBody
            · rcases s1 with _ | _
              · simp only [classify] at hit
                cases hp : maskPositions mask env n st with
                | nil => simp [hp] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil => simp [hp] at hit; subst hit; rfl
              · simp [classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  have hNode : c.nodePhase n = true := (c.ports n .app hLive 2).symm.trans hHotS
                  have hNotLam := mask_neutral_of_principal keyFn c passive noFrc envHot hFn
                  simp [Term.normal, hNotLam, ih ((c.ports n .app hLive 0).trans hNode) envHot hFn,
                    ih ((c.ports n .app hLive 1).trans hNode) envHot hArg]
                · simp [classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp at hit
            · rcases s1 with _ | s2
              · simp only [beq_self_eq_true, ↓reduceIte] at hit
                exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 1).symm.trans hHotS)) envHot hit
              · rcases s2 with _ | _
                · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                  exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 2).symm.trans hHotS)) envHot hit
                · simp at hit
          | dupPos =>
            rcases s with _ | _
            · simp only [beq_self_eq_true, ↓reduceIte] at hit
              cases hPop : lPop (keyFn n .dupPos) st with
              | none => simp [hPop] at hit
              | some pair =>
                rcases pair with ⟨b, st'⟩; simp only [hPop] at hit
                have hNode : c.nodePhase n = true := (c.ports n .dupPos hLive 0).symm.trans hHotS
                cases b with
                | false => exact ih ((c.ports n .dupPos hLive 1).trans hNode) envHot hit
                | true => exact ih ((c.ports n .dupPos hLive 2).trans hNode) envHot hit
            · simp at hit

/-- At ANY reachable whole-net halt `r` (even `T5`, where upstream `withScopes` fails!),
    `maskRead r v` unconditionally certifies `v.normal = true`. -/
theorem maskRead_terminal_normal {A : Placement} {t v : Term} {o : Oracle} {k : Nat} {r : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (stop : Terminal (RefStep o) r) (hm : maskRead r v) : v.normal = true := by
  obtain ⟨mask, fuel, hit⟩ := hm
  obtain ⟨phase⟩ := DemandPhase.reachable ct pre
  have hPassive := DemandTransparentTerminal.passive_of_terminal
    (reference_compiled_wellFormed ct pre) ((ref_terminal_iff o r).mp stop)
  exact mask_normal_of_hot (labelKey r) phase hPassive
    (DemandTransparentTerminal.reachable_no_frc pre) phase.pin
    (by simp [DemandTransparentTerminal.HotEnv]) hit

theorem stackRead_terminal_normal {A : Placement} {t v : Term} {o : Oracle} {k : Nat} {r : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (stop : Terminal (RefStep o) r) (hs : stackRead r v) : v.normal = true :=
  maskRead_terminal_normal ct pre stop (maskRead_of_stackRead hs)

end MaskReadBridge

/-! ### 0.3 Shared Net Helpers, `labelKey` Evolution, `KeyFaithfulFrame`, & Pendant-Plug Engine -/

section KeyAndWireInfra

private theorem other_unique {g : Net Tag} (reg : Regular g) {x y z : Endpoint}
    (w : g.HasWire x y) (v : g.HasWire x z) : y = z :=
  Option.some.inj ((ReadbackSockets.mate_of_wire reg w).symm.trans (ReadbackSockets.mate_of_wire reg v))

private theorem tag_eq_of_mem {g : Net Tag} (reg : Regular g) {i : Nat} {t₁ t₂ : Tag}
    (h₁ : (i, t₁) ∈ g.nodes) (h₂ : (i, t₂) ∈ g.nodes) : t₁ = t₂ :=
  Option.some.inj ((ReadbackSockets.label_of_mem reg h₁).symm.trans (ReadbackSockets.label_of_mem reg h₂))

private theorem aux_of {g : Net Tag} (reg : Regular g) {i k : Nat} {t : Tag} {s : Endpoint}
    (node : (i, t) ∈ g.nodes) (w : g.HasWire s (.port i k)) (nz : k ≠ 0) :
    ∃ b : Bool, k = b.toNat + 1 := by
  have le := FanNativeWires.slot_of_wire reg node w.symm
  have width : t.aux.length ≤ 2 := by cases t <;> decide
  by_cases one : k = 1
  · exact ⟨false, one⟩
  · exact ⟨true, by change k = 2; omega⟩

private theorem aux_unary {g : Net Tag} (reg : Regular g) {i k : Nat} {t : Tag} {s : Endpoint}
    (node : (i, t) ∈ g.nodes) (w : g.HasWire s (.port i k))
    (hlen : t.aux.length = 1) (nz : k ≠ 0) : k = 1 := by
  have le := FanNativeWires.slot_of_wire reg node w.symm; omega

private theorem refFire_source_eq {o : Oracle} {r s : RefState} {f : Frame}
    (fire : RefFire o r f s) : s.source? = r.source? := by
  unfold RefState.source?; rw [fire.initialNet_eq]

private theorem refFire_placement_eq {o : Oracle} {r s : RefState} {f : Frame}
    (fire : RefFire o r f s) :
    SourcePlacementRecovery.placement s = SourcePlacementRecovery.placement r := by
  unfold SourcePlacementRecovery.placement; rw [fire.initialNet_eq]

private theorem extract_surviving {α : Type} (base : TotalProducerHistory.Seed α) (g : Net Tag)
    (f : Frame) (fs : List Frame) (i : Nat) (tag : Tag)
    (hlt : i < f.before.nextId) (hp : i ≠ f.positiveId) (hn : i ≠ f.negativeId) :
    TotalProducerHistory.extract base g (f :: fs) i tag =
      TotalProducerHistory.extract base g fs i tag := by
  have hne : (i != f.positiveId && i != f.negativeId) = true := by simp [hp, hn]
  rw [TotalProducerHistory.extract, if_pos hlt]
  change (if (i != f.positiveId && i != f.negativeId) = true then some () else none) >>=
    (fun _ => TotalProducerHistory.extract base g fs i tag) = _
  rw [if_pos hne]; rfl

private theorem extract_born {α : Type} (base : TotalProducerHistory.Seed α) (g : Net Tag)
    (f : Frame) (fs : List Frame) (slot : Nat) (tag : Tag) (rhs : Net Tag)
    (trP trN : TotalProducerHistory.Tree α)
    (hRhs : TotalProducerHistory.rhs f.action = some rhs)
    (hLook : rhs.nodes.lookup slot = some tag)
    (hTrP : TotalProducerHistory.extract base g fs f.positiveId f.action.positive = some trP)
    (hTrN : TotalProducerHistory.extract base g fs f.negativeId f.action.negative = some trN) :
    TotalProducerHistory.extract base g (f :: fs) (f.before.nextId + slot) tag =
      some (.output f.action slot trP trN) := by
  have hNotLt : ¬ f.before.nextId + slot < f.before.nextId := by omega
  have hSub : f.before.nextId + slot - f.before.nextId = slot := by omega
  rw [TotalProducerHistory.extract, if_neg hNotLt]
  change (TotalProducerHistory.rhs f.action >>= fun patch =>
    (if (patch.nodes.lookup (f.before.nextId + slot - f.before.nextId) == some tag) = true
      then some () else none) >>= fun _ =>
      TotalProducerHistory.extract base g fs f.positiveId f.action.positive >>= fun x =>
        TotalProducerHistory.extract base g fs f.negativeId f.action.negative >>= fun y =>
          some (TotalProducerHistory.Tree.output f.action (f.before.nextId + slot - f.before.nextId) x y)) = _
  rw [hSub, hRhs]
  change (if (rhs.nodes.lookup slot == some tag) = true then some () else none) >>= (fun _ =>
    TotalProducerHistory.extract base g fs f.positiveId f.action.positive >>= fun x =>
      TotalProducerHistory.extract base g fs f.negativeId f.action.negative >>= fun y =>
        some (TotalProducerHistory.Tree.output f.action slot x y)) = _
  rw [hLook, beq_self_eq_true, if_pos rfl]
  change (TotalProducerHistory.extract base g fs f.positiveId f.action.positive >>= fun x =>
    TotalProducerHistory.extract base g fs f.negativeId f.action.negative >>= fun y =>
      some (TotalProducerHistory.Tree.output f.action slot x y)) = _
  rw [hTrP, hTrN]; rfl

theorem labelKey_surviving {o : Oracle} {r s : RefState} {f : Frame}
    (fire : RefFire o r f s) {i : Nat} {tag : Tag}
    (hlt : i < r.net.nextId) (hp : i ≠ f.positiveId) (hn : i ≠ f.negativeId) :
    labelKey s i tag = labelKey r i tag := by
  have hBefore : f.before = r.net := by cases fire; rfl
  have hPast : s.past = f :: r.past := by cases fire; rfl
  have hRec : record s i tag = record r i tag := by
    unfold record; rw [refFire_source_eq fire]; congr 1; funext src
    unfold CompleteMeetingKeys.vertex
    rw [refFire_placement_eq fire, fire.initialNet_eq, hPast]
    exact extract_surviving _ _ _ _ _ _ (hBefore ▸ hlt) hp hn
  unfold labelKey key; rw [hRec]

private theorem oracle_irrelevant_off_fans (a b : Tag) (h : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    nativeRhs false a b = nativeRhs true a b := by
  cases a <;> cases b <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim

private theorem born_vertex {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r : RefState} {p n slot : Nat} {a b tag : Tag} {rhs : Net Tag}
    (pre : Steps (RefStep o) k (refInit A t) r)
    (cut : ActiveAt nativeSignature r.net p n a b)
    (rule : nativeRhs (o r p n) a b = some rhs)
    (hLook : rhs.nodes.lookup slot = some tag) :
    ∃ trP trN,
      CompleteMeetingKeys.vertex t r p a = some trP ∧
      CompleteMeetingKeys.vertex t r n b = some trN ∧
      CompleteMeetingKeys.vertex t
        ⟨contract nativeSignature r.net p n a b rhs, frameOf o r p n a b :: r.past⟩
        (r.net.nextId + slot) tag =
        some (.output (frameOf o r p n a b).action slot trP trN) := by
  have hPl := refFire_placement_eq (RefFire.fire cut rule)
  have hInit := (RefFire.fire cut rule).initialNet_eq
  obtain ⟨trP, hTrP⟩ := (CompleteMeetingKeys.resident ct pre).mp cut.2.1
  obtain ⟨trN, hTrN⟩ := (CompleteMeetingKeys.resident ct pre).mp cut.2.2.1
  have hRhs : TotalProducerHistory.rhs (frameOf o r p n a b).action = some rhs := by
    unfold TotalProducerHistory.rhs frameOf actionOf
    by_cases hFan : a = .dupPos ∧ b = .dupNeg
    · rcases hFan with ⟨rfl, rfl⟩; simpa using rule
    · have hNe : (a == .dupPos && b == .dupNeg) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases ha : a = .dupPos
        · exact .inr (fun hb => hFan ⟨ha, hb⟩)
        · exact .inl ha
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
      cases hBit : o r p n
      · simpa [hBit] using rule
      · rw [oracle_irrelevant_off_fans a b hFan]; simpa [hBit] using rule
  refine ⟨trP, trN, hTrP, hTrN, ?_⟩
  unfold CompleteMeetingKeys.vertex at hTrP hTrN ⊢
  rw [hPl, hInit]
  exact extract_born _ _ (frameOf o r p n a b) r.past slot tag rhs trP trN hRhs hLook hTrP hTrN

theorem labelKey_negFan_born {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r s : RefState} {f : Frame}
    (pre : Steps (RefStep o) k (refInit A t) r) (fire : RefFire o r f s)
    {a tag : Tag} {slot : Nat} {rhs : Net Tag}
    (hPos : f.action.positive = a) (hNotDupPos : a ≠ .dupPos)
    (hNeg : f.action.negative = .dupNeg) (hFan : nativeFan tag = true)
    (hRule : nativeRhs false a .dupNeg = some rhs) (hLook : rhs.nodes.lookup slot = some tag) :
    labelKey s (r.net.nextId + slot) tag = labelKey r f.negativeId .dupNeg := by
  have hSrcR : r.source? = some t := RefState.source_of_steps ct pre
  have hSrcS : s.source? = some t := (refFire_source_eq fire).trans hSrcR
  cases fire with
  | @fire p n a' b' rhs' cut rule =>
    have ha : a' = a := hPos; have hb : b' = .dupNeg := hNeg; subst a'; subst b'
    have hRhsEq : rhs' = rhs := by
      have r0 : nativeRhs false a .dupNeg = some rhs' := by
        cases hBit : o r p n
        · simpa [hBit] using rule
        · rw [oracle_irrelevant_off_fans a .dupNeg (fun h => hNotDupPos h.1)]; simpa [hBit] using rule
      exact Option.some.inj (r0.symm.trans hRule)
    subst rhs'
    obtain ⟨trP, trN, _, hTrN, hVtx⟩ := born_vertex ct pre cut rule hLook
    have hPair : (frameOf o r p n a .dupNeg).action.pairing = none := by simp [frameOf, actionOf, hNotDupPos]
    unfold labelKey key record; rw [hSrcS, hSrcR, hFan]
    simp only [nativeFan, beq_self_eq_true, Bool.or_true, ↓reduceIte, Option.bind_some]; rw [hVtx]
    change Option.map Prod.fst (fork (.output (frameOf o r p n a .dupNeg).action slot trP trN)) =
      Option.map Prod.fst ((CompleteMeetingKeys.vertex t r n .dupNeg).bind fork)
    rw [hTrN]; simp only [Option.bind_some, fork, frameOf, actionOf, hNotDupPos, ↓reduceIte]
    cases fork trN <;> simp [hNotDupPos]

theorem labelKey_posFan_born {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r s : RefState} {f : Frame}
    (pre : Steps (RefStep o) k (refInit A t) r) (fire : RefFire o r f s)
    {b tag : Tag} {slot : Nat} {rhs : Net Tag}
    (hPos : f.action.positive = .dupPos) (hNeg : f.action.negative = b) (hNotDupNeg : b ≠ .dupNeg)
    (hFan : nativeFan tag = true) (hRule : nativeRhs false .dupPos b = some rhs)
    (hLook : rhs.nodes.lookup slot = some tag) :
    labelKey s (r.net.nextId + slot) tag = labelKey r f.positiveId .dupPos := by
  have hSrcR : r.source? = some t := RefState.source_of_steps ct pre
  have hSrcS : s.source? = some t := (refFire_source_eq fire).trans hSrcR
  cases fire with
  | @fire p n a' b' rhs' cut rule =>
    have ha : a' = .dupPos := hPos; have hb : b' = b := hNeg; subst a'; subst b'
    have hRhsEq : rhs' = rhs := by
      have r0 : nativeRhs false .dupPos b = some rhs' := by
        cases hBit : o r p n
        · simpa [hBit] using rule
        · rw [oracle_irrelevant_off_fans .dupPos b (fun h => hNotDupNeg h.2)]; simpa [hBit] using rule
      exact Option.some.inj (r0.symm.trans hRule)
    subst rhs'
    obtain ⟨trP, trN, hTrP, _, hVtx⟩ := born_vertex ct pre cut rule hLook
    have hPair : (frameOf o r p n .dupPos b).action.pairing = none := by simp [frameOf, actionOf, hNotDupNeg]
    unfold labelKey key record; rw [hSrcS, hSrcR, hFan]
    simp only [nativeFan, beq_self_eq_true, Bool.true_or, ↓reduceIte, Option.bind_some]; rw [hVtx]
    change Option.map Prod.fst (fork (.output (frameOf o r p n .dupPos b).action slot trP trN)) =
      Option.map Prod.fst ((CompleteMeetingKeys.vertex t r p .dupPos).bind fork)
    rw [hTrP]; simp only [Option.bind_some, fork, frameOf, actionOf, ↓reduceIte]
    cases fork trP <;> simp [hNotDupNeg]

theorem labelKey_comm_front {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r s : RefState} {f : Frame}
    (pre : Steps (RefStep o) k (refInit A t) r) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.dupPos, .dupNeg, some false⟩)
    (hNegSome : (labelKey r f.negativeId .dupNeg).isSome = true) (j : Bool) :
    labelKey s (r.net.nextId + (2 + j.toNat)) .dupPos = labelKey r f.positiveId .dupPos := by
  have hSrcR : r.source? = some t := RefState.source_of_steps ct pre
  have hSrcS : s.source? = some t := (refFire_source_eq fire).trans hSrcR
  cases fire with
  | @fire p n a' b' rhs' cut rule =>
    have ha : a' = .dupPos := congrArg Action.positive hAct
    have hb : b' = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    have hBit : o r p n = false := by
      have hp := congrArg Action.pairing hAct; simpa [frameOf, actionOf] using hp
    have hRhs : nativeRhs false .dupPos .dupNeg = some rhs' := by simpa [hBit] using rule
    have hLook : rhs'.nodes.lookup (2 + j.toNat) = some .dupPos := by
      have hPatch : rhs' = (nativeRhs false .dupPos .dupNeg).getD ⟨[], []⟩ := by rw [hRhs]; rfl
      rw [hPatch]; cases j <;> decide
    obtain ⟨trP, trN, hTrP, hTrN, hVtx⟩ := born_vertex ct pre cut rule hLook
    unfold labelKey key record at hNegSome ⊢
    rw [hSrcR] at hNegSome; rw [hSrcS, hSrcR]
    simp only [nativeFan, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, Option.bind_some] at hNegSome ⊢
    change (Option.map Prod.fst ((CompleteMeetingKeys.vertex t r n .dupNeg).bind fork)).isSome = true at hNegSome
    rw [hTrN] at hNegSome; simp only [Option.bind_some] at hNegSome
    cases hFN : fork trN with
    | none => simp [hFN] at hNegSome
    | some fnPair =>
      rw [hVtx]
      change Option.map Prod.fst (fork (.output (frameOf o r p n .dupPos .dupNeg).action (2 + j.toNat) trP trN)) =
        Option.map Prod.fst ((CompleteMeetingKeys.vertex t r p .dupPos).bind fork)
      rw [hTrP]
      have hPair : (frameOf o r p n .dupPos .dupNeg).action.pairing = some false := by simp [frameOf, actionOf, hBit]
      simp only [Option.bind_some, fork, hPair, hFN]
      cases fork trP with
      | none => simp
      | some fpPair => cases j <;> simp

/-- Valid fan commutation (`COMM`, `pairing = some false`): distinct present keys, and each
    created `.dupNeg` copy either keeps `kN` or ensures neither `kN` nor its fresh copy key
    matches any `.dupPos` in `r.net`. -/
def isValidFanComm (r : RefState) (f : Frame) : Bool :=
  if f.action == ⟨.dupPos, .dupNeg, some false⟩ then
    let kP := labelKey r f.positiveId .dupPos
    let kN := labelKey r f.negativeId .dupNeg
    let s : RefState := ⟨contract nativeSignature r.net f.positiveId f.negativeId .dupPos .dupNeg
      ((nativeRhs false .dupPos .dupNeg).getD ⟨[], []⟩), f :: r.past⟩
    let k0 := labelKey s (r.net.nextId + 0) .dupNeg
    let k1 := labelKey s (r.net.nextId + 1) .dupNeg
    let noPos (k : Option ForkKey) : Bool :=
      r.net.nodes.all fun (i, t) => t != .dupPos || labelKey r i .dupPos != k
    kP.isSome && kN.isSome && kP != kN &&
      (k0 == kN || (noPos kN && noPos k0)) &&
      (k1 == kN || (noPos kN && noPos k1))
  else false

def KeyFaithfulFrame (r : RefState) (f : Frame) : Prop :=
  f.action.positive = .dupPos → f.action.negative = .dupNeg →
    (f.action.pairing = some true ∧ labelKey r f.positiveId .dupPos = labelKey r f.negativeId .dupNeg) ∨
    isValidFanComm r f = true

def keyOracle : Oracle := fun r i j => labelKey r i .dupPos == labelKey r j .dupNeg

def KeyFaithfulTrace (o : Oracle) : List Frame → RefState → RefState → Prop
  | [], r, z => r = z
  | f :: fs, r, z => ∃ mid, RefFire o r f mid ∧ KeyFaithfulFrame r f ∧ KeyFaithfulTrace o fs mid z

def KeyFaithfulReports (D : Reports) : Prop :=
  ∀ {A t fs z}, t.Closed → Halt D A t fs z → ∃ o, KeyFaithfulTrace o fs (refInit A t) z

theorem keyFaithfulFrame_of_non_fan_pair {r : RefState} {f : Frame}
    (h : ¬ (f.action.positive = .dupPos ∧ f.action.negative = .dupNeg)) :
    KeyFaithfulFrame r f :=
  fun hp hn => (h ⟨hp, hn⟩).elim

open ContractWire

private def pOuterWire (w : Wire) : Link := (.outer w.1, .outer w.2)

private theorem pOuter_leave (ws : List Wire) : (ws.map pOuterWire).filterMap leave = ws := by
  induction ws with
  | nil => rfl
  | cons a ws ih => simp [pOuterWire, leave, ih, -List.filterMap_map]

private theorem deg_pOuter (k : Nat) (ws : List Wire) :
    FanNativeWires.deg (.socket k) (ws.map pOuterWire) = 0 := by
  induction ws with
  | nil => rfl
  | cons a ws ih => simp [FanNativeWires.deg, pOuterWire, ih]

private theorem map_relink_plugAll_pOuter (ps : List FanNativeWires.Plug) (ws : List Wire) :
    (ws.map pOuterWire).map (FanNativeWires.relink (FanNativeWires.plugAll ps)) = ws.map pOuterWire := by
  have hPlug : ∀ (e : Endpoint), FanNativeWires.plugAll ps (.outer e) = .outer e := by
    intro e; unfold FanNativeWires.plugAll; generalize ps = qs
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.foldl_cons, FanNativeWires.plugSub, FanNativeWires.replace, reduceCtorEq, ↓reduceIte]; exact ih
  simp only [List.map_map]; apply List.map_congr_left
  intro ⟨u, v⟩ _; simp [pOuterWire, FanNativeWires.relink, hPlug]

private theorem frame_deg_le_one {g : Net Tag} {p n : Nat} {a b : Tag}
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n a b) (k : Nat) :
    FanNativeWires.deg (.socket k) (g.wires.filterMap (both (oldEnd p n a.aux.length))) ≤ 1 := by
  let wA := a.aux.length
  let src := if k < wA then Endpoint.port p (k + 1) else .port n (k - wA + 1)
  have once (l : List Endpoint) (nd : l.Nodup) : l.count src ≤ 1 := by
    induction l with
    | nil => simp
    | cons e es ih =>
      obtain ⟨skip, tail⟩ := List.nodup_cons.mp nd
      by_cases eq : e = src
      · subst e; simp [List.count_eq_zero.mpr skip]
      · simpa [List.count_cons, eq] using ih tail
  apply Nat.le_trans (FanNativeWires.deg_both _ _ src _ ?_) (once _ reg.unique)
  intro e mem eq
  cases e with
  | pin => simp [oldEnd] at eq
  | port i s =>
    by_cases ip : i = p
    · subst i
      have hW : ∃ d, g.HasWire (.port p s) d := by
        obtain ⟨⟨u, v⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
        rcases List.mem_cons.mp hmem with rfl | h2
        · exact ⟨v, .inl mw⟩
        · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
      obtain ⟨d, edge⟩ := hW
      have hle : s ≤ wA := FanNativeWires.slot_of_wire reg cut.2.1 edge
      simp only [oldEnd, beq_self_eq_true, ↓reduceIte] at eq
      by_cases hs : s = 0
      · simp [hs] at eq
      · simp only [beq_eq_false_iff_ne.mpr hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Joint.socket.injEq] at eq
        have hk : k < wA := by omega
        simp [src, hk]; omega
    · by_cases ineg : i = n
      · subst i
        simp only [oldEnd, beq_eq_false_iff_ne.mpr ip, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at eq
        by_cases hs : s = 0
        · simp [hs] at eq
        · simp only [beq_eq_false_iff_ne.mpr hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Joint.socket.injEq] at eq
          have hk : ¬ k < wA := by omega
          simp [src, hk]; omega
      · simp [oldEnd, ip, ineg] at eq

private theorem pendant_wire_iff {g : Net Tag} {p n : Nat} {a b : Tag} {rhs : Net Tag}
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n a b)
    (ps : List FanNativeWires.Plug) (intern : List Wire)
    (hIds : ps.map Prod.fst = List.range (a.aux.length + b.aux.length))
    (hCong : FanNativeWires.Cong
      (rhs.wires.map (fun w => (newEnd g.nextId w.1, newEnd g.nextId w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire))
    (rt : Endpoint → Option Endpoint)
    (hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (oldEnd p n a.aux.length e).map (FanNativeWires.plugAll ps) = (rt e).map Joint.outer)
    (u v : Endpoint) :
    (contract nativeSignature g p n a b rhs).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ rt e = some u ∧ rt d = some v) ∨
      ((u, v) ∈ intern ∨ (v, u) ∈ intern) := by
  let frame := g.wires.filterMap (both (oldEnd p n a.aux.length))
  let holes := List.range (a.aux.length + b.aux.length)
  have hUniq : (ps.map Prod.fst).Nodup := by rw [hIds]; exact List.nodup_range
  have hOrder : FanNativeWires.Cong
      (frame ++ rhs.wires.map (fun w => (newEnd g.nextId w.1, newEnd g.nextId w.2)))
      ((frame ++ intern.map pOuterWire) ++ ps.map FanNativeWires.linkPlug) := by
    have p1 : FanNativeWires.Cong
        (rhs.wires.map (fun w => (newEnd g.nextId w.1, newEnd g.nextId w.2)))
        (intern.map pOuterWire ++ ps.map FanNativeWires.linkPlug) :=
      hCong.trans (List.perm_append_comm.map FanNativeWires.pack)
    simpa only [FanNativeWires.Cong, List.map_append, List.append_assoc] using p1.append_left (frame.map FanNativeWires.pack)
  have hDeg : ∀ k, FanNativeWires.deg (.socket k) (frame ++ intern.map pOuterWire) ≤ 1 := by
    intro k
    have hAdd : ∀ (us vs : List Link),
        FanNativeWires.deg (.socket k) (us ++ vs) =
          FanNativeWires.deg (.socket k) us + FanNativeWires.deg (.socket k) vs := by
      intro us vs; induction us with
      | nil => simp [FanNativeWires.deg]
      | cons x xs ih => simp only [List.cons_append, FanNativeWires.deg, ih]; omega
    rw [hAdd, deg_pOuter, Nat.add_zero]; exact frame_deg_le_one reg cut k
  have hSF := FanNativeWires.simple_fold ps hUniq (frame ++ intern.map pOuterWire) hDeg
  rw [hIds] at hSF
  have hFold := (FanNativeWires.fold_cong hOrder holes).trans hSF
  have hFrameMap : frame.map (FanNativeWires.relink (FanNativeWires.plugAll ps)) =
      (g.wires.filterMap (FanNativeWires.routedEdge rt)).map pOuterWire := by
    simp only [frame, List.map_filterMap]
    have hCon : ∀ {f h : Wire → Option Link} {ws : List Wire},
        (∀ w ∈ ws, f w = h w) → ws.filterMap f = ws.filterMap h := by
      intro f h ws eq; induction ws with
      | nil => rfl
      | cons w ws ih => simp only [List.filterMap_cons, eq w List.mem_cons_self, ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))]
    apply hCon; intro ⟨e, d⟩ hw
    have he := hRt e (FanNativeWires.end_of_wire (.inl hw))
    have hd := hRt d (FanNativeWires.end_of_wire (.inr hw))
    cases oe : oldEnd p n a.aux.length e <;> cases od : oldEnd p n a.aux.length d <;>
      cases re : rt e <;> cases rd : rt d <;>
      simp_all [both, FanNativeWires.routedEdge, FanNativeWires.relink, pOuterWire]
  rw [List.map_append, map_relink_plugAll_pOuter, hFrameMap, ← List.map_append] at hFold
  let mdl := g.wires.filterMap (FanNativeWires.routedEdge rt) ++ intern
  have hHas : (contract nativeSignature g p n a b rhs).HasWire u v ↔ ((u, v) ∈ mdl ∨ (v, u) ∈ mdl) := by
    unfold Net.HasWire contract; dsimp only
    rw [← FanNativeWires.remote_mem, ← pOuter_leave mdl, ← FanNativeWires.remote_mem]
    exact (FanNativeWires.remote_cong hFold _).mem_iff
  rw [hHas]; simp only [mdl, List.mem_append, List.mem_filterMap, FanNativeWires.routedEdge]
  constructor
  · rintro ((⟨⟨e, d⟩, hw, hEq⟩ | hIn) | (⟨⟨e, d⟩, hw, hEq⟩ | hIn))
    · cases he : rt e <;> cases hd : rt d <;> simp [he, hd] at hEq
      rcases hEq with ⟨rfl, rfl⟩; exact .inl ⟨e, d, .inl hw, he, hd⟩
    · exact .inr (.inl hIn)
    · cases he : rt e <;> cases hd : rt d <;> simp [he, hd] at hEq
      rcases hEq with ⟨rfl, rfl⟩; exact .inl ⟨d, e, .inr hw, hd, he⟩
    · exact .inr (.inr hIn)
  · rintro (⟨e, d, hw, he, hd⟩ | hIn)
    · rcases hw with m | m
      · exact .inl (.inl ⟨(e, d), m, by simp [he, hd]⟩)
      · exact .inr (.inl ⟨(d, e), m, by simp [he, hd]⟩)
    · rcases hIn with m | m
      · exact .inl (.inr m)
      · exact .inr (.inr m)

end KeyAndWireInfra

end Part0MaskStackEnvironment

/-! ============================================================================
    PART 1 — GoI Path Reversibility (`ScanStep` / `ScanWalk`), Unconditional
             `allTrue` `BETA` & `LAM × DUP-`, and 26/26 `allTrue` `O2/O3` Closure
    ============================================================================ -/

section Part1GoIReversibilityAndAll26

open NativeCopyReadTrace (beta lambdaCopy)
open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading projects)
open NativeReferenceCoverage (remainingScopes)

/-! ### 1.1 Shared Surviving-Node Dispatchers & Polarity Helpers for `rawMaskRead` -/

section SurvivingDispatch

private theorem wellFormed_wire_opp_pol {g : Net Tag} {pol : Polarity}
    (wf : g.WellFormed nativeSignature [pol]) {i j s₁ s₂ : Nat} {t₁ t₂ : Tag}
    (hw : g.HasWire (.port i s₁) (.port j s₂))
    (m₁ : (i, t₁) ∈ g.nodes) (m₂ : (j, t₂) ∈ g.nodes)
    {p₁ p₂ : Polarity}
    (hp₁ : t₁.ports[s₁]? = some p₁)
    (hp₂ : t₂.ports[s₂]? = some p₂) :
    p₁.flip = p₂ := by
  have reg := Regular.of_wellFormed wf
  have hPolar := wf
  simp only [Net.WellFormed, Net.wellFormedB, Bool.and_eq_true] at hPolar
  have hCheck : ∀ u v, (u, v) ∈ g.wires →
      (match (g.portList nativeSignature [pol]).lookup u,
            (g.portList nativeSignature [pol]).lookup v with
      | some a, some b => a.flip == b
      | _, _ => false) = true := fun u v mem => List.all_eq_true.mp hPolar.2 (u, v) mem
  have hLook : ∀ {k s : Nat} {t : Tag} {p : Polarity},
      (k, t) ∈ g.nodes → t.ports[s]? = some p →
      (g.portList nativeSignature [pol]).lookup (.port k s) = some p := by
    intro k s t p mk hp
    have hNodup : ((g.portList nativeSignature [pol]).map Prod.fst).Nodup := by
      have hPerm := ContractInventory.declared_ends wf
      exact hPerm.nodup_iff.mp reg.unique
    have hMem : (Endpoint.port k s, p) ∈ g.portList nativeSignature [pol] := by
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(k, t), mk, ?_⟩)
      exact List.mem_map.mpr ⟨(p, s), List.mem_zipIdx_iff_getElem?.mpr hp, rfl⟩
    exact List.lookup_eq_some_iff.mpr (by
      obtain ⟨l₁, l₂, hEq⟩ := List.append_of_mem hMem
      refine ⟨l₁, l₂, hEq, ?_⟩
      intro x hx
      rw [bne_iff_ne]; intro hK
      rw [hEq, List.map_append, List.map_cons, List.nodup_append] at hNodup
      exact hNodup.2.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ List.mem_cons_self hK.symm)
  have h1 := hLook m₁ hp₁
  have h2 := hLook m₂ hp₂
  rcases hw with m | m
  · have hc := hCheck _ _ m; rw [h1, h2] at hc; exact beq_iff_eq.mp hc
  · have hc := hCheck _ _ m; rw [h2, h1] at hc
    have hFlip := beq_iff_eq.mp hc; cases p₁ <;> cases p₂ <;> cases hFlip <;> rfl

private theorem mask_surviving_dispatch [DecidableEq K]
    {m₁ m₂ : Nat → K → Bool} {g₁ g₂ : Net Tag} {keyFn₁ keyFn₂ : Nat → Tag → K}
    (reg₁ : Regular g₁) (reg₂ : Regular g₂)
    {e₁ e₂ : Endpoint} {i slot : Nat} {tag : Tag}
    (w₁ : g₁.HasWire e₁ (.port i slot)) (w₂ : g₂.HasWire e₂ (.port i slot))
    (live₁ : (i, tag) ∈ g₁.nodes) (live₂ : (i, tag) ∈ g₂.nodes)
    (hKey : keyFn₂ i tag = keyFn₁ i tag)
    {k₁ k₂ : Nat} {env₁ env₂ : List (Nat × FanStack K)} {st₁ st₂ : FanStack K} {u : Term}
    (hit : rawMaskRead m₁ g₁ keyFn₁ (k₁ + 1) env₁ st₁ e₁ = some u)
    (hFollow : ∀ sNext, (tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
      ((slot = 0 ∧ sNext = 1) ∨ (slot = 1 ∧ sNext = 0)) →
      rawMaskRead m₁ g₁ keyFn₁ k₁ env₁ st₁ (.port i sNext) = some u →
      rawMaskRead m₂ g₂ keyFn₂ k₂ env₂ st₂ (.port i sNext) = some u)
    (hLam : tag = .lam → slot = 0 → ∀ body,
      rawMaskRead m₁ g₁ keyFn₁ k₁ ((i, st₁) :: env₁) st₁ (.port i 2) = some body →
      rawMaskRead m₂ g₂ keyFn₂ k₂ ((i, st₂) :: env₂) st₂ (.port i 2) = some body)
    (hBinder : tag = .lam → slot = 1 →
      maskPositions m₂ env₂ i st₂ = maskPositions m₁ env₁ i st₁)
    (hApp : tag = .app → slot = 2 → ∀ fn arg,
      rawMaskRead m₁ g₁ keyFn₁ k₁ env₁ st₁ (.port i 0) = some fn →
      rawMaskRead m₁ g₁ keyFn₁ k₁ env₁ st₁ (.port i 1) = some arg →
      rawMaskRead m₂ g₂ keyFn₂ k₂ env₂ st₂ (.port i 0) = some fn ∧
      rawMaskRead m₂ g₂ keyFn₂ k₂ env₂ st₂ (.port i 1) = some arg)
    (hLapp : tag = .lapp → slot = 0 → ∀ fn arg,
      rawMaskRead m₁ g₁ keyFn₁ k₁ env₁ st₁ (.port i 2) = some fn →
      rawMaskRead m₁ g₁ keyFn₁ k₁ env₁ st₁ (.port i 1) = some arg →
      rawMaskRead m₂ g₂ keyFn₂ k₂ env₂ st₂ (.port i 2) = some fn ∧
      rawMaskRead m₂ g₂ keyFn₂ k₂ env₂ st₂ (.port i 1) = some arg)
    (hDupNeg : tag = .dupNeg → ∀ b : Bool, slot = b.toNat + 1 →
      rawMaskRead m₁ g₁ keyFn₁ k₁ env₁ (lPush (keyFn₁ i .dupNeg) b st₁) (.port i 0) = some u →
      rawMaskRead m₂ g₂ keyFn₂ k₂ env₂ (lPush (keyFn₁ i .dupNeg) b st₂) (.port i 0) = some u)
    (hDupPos : tag = .dupPos → slot = 0 → ∀ b tl,
      lGet st₁ (keyFn₁ i .dupPos) = b :: tl →
      rawMaskRead m₁ g₁ keyFn₁ k₁ env₁ (lSet st₁ (keyFn₁ i .dupPos) tl)
        (.port i (if b then 2 else 1)) = some u →
      ∃ tl₂, lGet st₂ (keyFn₁ i .dupPos) = b :: tl₂ ∧
        rawMaskRead m₂ g₂ keyFn₂ k₂ env₂ (lSet st₂ (keyFn₁ i .dupPos) tl₂)
          (.port i (if b then 2 else 1)) = some u) :
    rawMaskRead m₂ g₂ keyFn₂ (k₂ + 1) env₂ st₂ e₂ = some u := by
  rw [rawMaskRead_succ, stackMove_of_wire reg₁ keyFn₁ w₁ live₁ st₁] at hit
  rw [rawMaskRead_succ, stackMove_of_wire reg₂ keyFn₂ w₂ live₂ st₂]
  cases tag with
  | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
  | frc =>
    rcases slot with _ | s1
    · exact hFollow 1 (.inl rfl) (.inl ⟨rfl, rfl⟩) hit
    · rcases s1 with _ | _
      · exact hFollow 0 (.inl rfl) (.inr ⟨rfl, rfl⟩) hit
      · simp [classify] at hit
  | nfrcPos =>
    rcases slot with _ | s1
    · exact hFollow 1 (.inr (.inl rfl)) (.inl ⟨rfl, rfl⟩) hit
    · rcases s1 with _ | _
      · exact hFollow 0 (.inr (.inl rfl)) (.inr ⟨rfl, rfl⟩) hit
      · simp [classify] at hit
  | nfrcNeg =>
    rcases slot with _ | s1
    · exact hFollow 1 (.inr (.inr rfl)) (.inl ⟨rfl, rfl⟩) hit
    · rcases s1 with _ | _
      · exact hFollow 0 (.inr (.inr rfl)) (.inr ⟨rfl, rfl⟩) hit
      · simp [classify] at hit
  | lam =>
    rcases slot with _ | s1
    · dsimp only [classify] at hit ⊢
      obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
      rw [hLam rfl rfl body hB]; rfl
    · rcases s1 with _ | _
      · dsimp only [classify] at hit ⊢
        rw [hBinder rfl rfl]; exact hit
      · simp [classify] at hit
  | app =>
    rcases slot with _ | s1
    · simp [classify] at hit
    · rcases s1 with _ | s2
      · simp [classify] at hit
      · rcases s2 with _ | _
        · dsimp only [classify] at hit ⊢
          obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
          obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
          obtain ⟨hF', hA'⟩ := hApp rfl rfl fn arg hF hA
          rw [hF', hA']; rfl
        · simp [classify] at hit
  | lapp =>
    rcases slot with _ | _
    · dsimp only [classify] at hit ⊢
      obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
      obtain ⟨hF', hA'⟩ := hLapp rfl rfl fn arg hF hA
      rw [hF', hA']; rfl
    · simp [classify] at hit
  | dupNeg =>
    rcases slot with _ | s1
    · simp at hit
    · rcases s1 with _ | s2
      · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
        rw [hKey]; exact hDupNeg rfl false rfl hit
      · rcases s2 with _ | _
        · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
          rw [hKey]; exact hDupNeg rfl true rfl hit
        · simp at hit
  | dupPos =>
    rcases slot with _ | _
    · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
      rw [hKey]
      unfold lPop at hit ⊢
      cases hTop : lGet st₁ (keyFn₁ i .dupPos) with
      | nil => simp [hTop] at hit
      | cons b tl =>
        simp only [hTop] at hit
        obtain ⟨tl₂, hTop₂, hRec⟩ := hDupPos rfl rfl b tl hTop hit
        rw [hTop₂]; exact hRec
    · simp at hit

private theorem mask_surviving_same [DecidableEq K]
    {mask : Nat → K → Bool} {g₁ g₂ : Net Tag} {keyFn₁ keyFn₂ : Nat → Tag → K}
    (reg₁ : Regular g₁) (reg₂ : Regular g₂)
    {e₁ e₂ : Endpoint} {i slot : Nat} {tag : Tag}
    (w₁ : g₁.HasWire e₁ (.port i slot)) (w₂ : g₂.HasWire e₂ (.port i slot))
    (live₁ : (i, tag) ∈ g₁.nodes) (live₂ : (i, tag) ∈ g₂.nodes)
    (hKey : keyFn₂ i tag = keyFn₁ i tag)
    {k₁ k₂ : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {u : Term}
    (hit : rawMaskRead mask g₁ keyFn₁ (k₁ + 1) env st e₁ = some u)
    (hStep : ∀ sNext env' st' u', sNext ≤ tag.aux.length →
      rawMaskRead mask g₁ keyFn₁ k₁ env' st' (.port i sNext) = some u' →
      rawMaskRead mask g₂ keyFn₂ k₂ env' st' (.port i sNext) = some u') :
    rawMaskRead mask g₂ keyFn₂ (k₂ + 1) env st e₂ = some u := by
  refine mask_surviving_dispatch reg₁ reg₂ w₁ w₂ live₁ live₂ hKey hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro sNext hTag hCase h
    have hle : sNext ≤ tag.aux.length := by
      rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    exact hStep sNext env st u hle h
  · intro hTag _ body hB; subst hTag; exact hStep 2 ((i, st) :: env) st body (by decide) hB
  · intro _ _; rfl
  · intro hTag _ fn arg hF hA; subst hTag
    exact ⟨hStep 0 env st fn (by decide) hF, hStep 1 env st arg (by decide) hA⟩
  · intro hTag _ fn arg hF hA; subst hTag
    exact ⟨hStep 2 env st fn (by decide) hF, hStep 1 env st arg (by decide) hA⟩
  · intro hTag b _ h; subst hTag; exact hStep 0 env _ u (by decide) h
  · intro hTag _ b tl hTop h; subst hTag
    exact ⟨tl, hTop, hStep (if b then 2 else 1) env _ u (by cases b <;> decide) h⟩

private theorem no_self_loop {g : Net Tag} (reg : Regular g) {e : Endpoint}
    (w : g.HasWire e e) : False := by
  have hmem : (e, e) ∈ g.wires := w.elim id id
  have hnd : (g.wires.flatMap fun (u, v) => [u, v]).Nodup := reg.unique
  generalize g.wires = ws at hmem hnd
  induction ws with
  | nil => cases hmem
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact hnd.1 List.mem_cons_self
    · exact ih htl hnd.2.2

private theorem slot_of_end_mem {g : Net Tag} (reg : Regular g) {i s : Nat} {t : Tag}
    (m : (i, t) ∈ g.nodes) (he : Endpoint.port i s ∈ FanNativeWires.ends g.wires) :
    s ≤ t.aux.length := by
  obtain ⟨⟨u, v⟩, hw, hHit⟩ := List.mem_flatMap.mp he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hHit
  rcases hHit with rfl | rfl
  · exact FanNativeWires.slot_of_wire reg m (.inl hw)
  · exact FanNativeWires.slot_of_wire reg m (.inr hw)

def rawMaskFails [DecidableEq K] (mask : Nat → K → Bool) (g : Net Tag)
    (keyFn : Nat → Tag → K) : Nat → List (Nat × FanStack K) → FanStack K → Endpoint → Bool
  | 0, _, _, _ => false
  | fuel + 1, env, st, e =>
    let (v, next) := stackMove g keyFn e st
    match v with
    | .stuck => true
    | .binder n => match maskPositions mask env n next with | [_] => false | _ => true
    | .abstraction n => rawMaskFails mask g keyFn fuel ((n, next) :: env) next (.port n 2)
    | .application f a =>
      rawMaskFails mask g keyFn fuel env next f ||
      rawMaskFails mask g keyFn fuel env next a
    | .follow p => rawMaskFails mask g keyFn fuel env next p

/-- Sound finite refutation oracle for `rawMaskRead`: if `rawMaskFails` returns `true`
    at some depth `k`, then `rawMaskRead` returns `none` at EVERY fuel `∀ fuel : Nat`! -/
theorem rawMaskFails_sound [DecidableEq K] {mask : Nat → K → Bool} {g : Net Tag}
    {keyFn : Nat → Tag → K} {k : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {e : Endpoint}
    (hFail : rawMaskFails mask g keyFn k env st e = true) :
    ∀ fuel v, rawMaskRead mask g keyFn fuel env st e ≠ some v := by
  induction k generalizing env st e with
  | zero => cases hFail
  | succ k ih =>
    intro fuel v hit
    cases fuel with
    | zero => cases hit
    | succ f =>
      rw [rawMaskRead_succ] at hit
      unfold rawMaskFails at hFail
      dsimp only at hit hFail
      cases hm : stackMove g keyFn e st with
      | mk layer next =>
        rw [hm] at hit hFail; dsimp only at hit hFail
        cases layer with
        | stuck => cases hit
        | binder n =>
          dsimp only at hit hFail
          cases hp : maskPositions mask env n next with
          | nil => rw [hp] at hit; cases hit
          | cons idx tl =>
            cases tl with
            | nil => rw [hp] at hFail; cases hFail
            | cons _ _ => rw [hp] at hit; cases hit
        | abstraction n =>
          obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
          exact ih hFail f body hB
        | application fnE argE =>
          obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
          obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
          rcases Bool.or_eq_true_iff.mp hFail with hf | ha
          · exact ih hf f fn hF
          · exact ih ha f arg hA
        | follow p => exact ih hFail f v hit

theorem rawMaskRead_congr_mask_on_lams [DecidableEq K] {m₁ m₂ : Nat → K → Bool}
    {g : Net Tag} {keyFn : Nat → Tag → K}
    (hAgree : ∀ n, Readback.label g n = some .lam → ∀ k, m₁ n k = m₂ n k)
    {fuel : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {e : Endpoint} :
    rawMaskRead m₁ g keyFn fuel env st e = rawMaskRead m₂ g keyFn fuel env st e := by
  induction fuel generalizing env st e with
  | zero => rfl
  | succ k ih =>
    rw [rawMaskRead_succ, rawMaskRead_succ]
    cases hm : stackMove g keyFn e st with
    | mk layer next =>
      dsimp only
      cases layer with
      | stuck => rfl
      | binder n =>
        dsimp only
        have hLam : Readback.label g n = some .lam := by
          unfold stackMove at hm
          cases hM : Readback.mate g e with
          | none => simp [hM] at hm
          | some ep =>
            rw [hM] at hm
            cases ep with
            | pin _ => simp at hm
            | port m s =>
              dsimp only at hm
              cases hL : Readback.label g m with
              | none => simp [hL] at hm; rcases s with _ | _ | _ | _ <;> simp [classify] at hm
              | some tag =>
                rw [hL] at hm
                cases tag with
                | lam =>
                  rcases s with _ | s1
                  · simp [classify] at hm
                  · rcases s1 with _ | _
                    · simp [classify] at hm; obtain ⟨rfl, _⟩ := hm; exact hL
                    · simp [classify] at hm
                | dupNeg => by_cases hs1 : s = 1 <;> by_cases hs2 : s = 2 <;> simp [hs1, hs2] at hm
                | dupPos =>
                  by_cases hs0 : s = 0
                  · subst hs0; simp at hm
                    cases hP : lPop (keyFn m .dupPos) st with
                    | none => simp [hP] at hm
                    | some pr => simp [hP] at hm
                  · simp [hs0] at hm
                | eraPos | eraNeg | frc | nfrcPos | nfrcNeg | app | lapp =>
                  rcases s with _ | _ | _ | _ <;> simp [classify] at hm
        have hF : m₁ n = m₂ n := funext (hAgree n hLam)
        have hPos : maskPositions m₁ env n next = maskPositions m₂ env n next := by
          unfold maskPositions; rw [hF]
        rw [hPos]
      | abstraction n => exact congrArg (Option.map Term.lam) (ih (env := (n, next) :: env))
      | application f a => dsimp only; rw [ih, ih]
      | follow p => exact ih

end SurvivingDispatch

/-! ### 1.2 GoI Path Reversibility (`ScanStep`, `ScanWalk`, `scanWalk_root_unique`) -/

section GoIReversibility

/-- One directed Geometry-of-Interaction readback step on net `g`:
    leaves `e₁` across a wire to a port of node `i`, updates stack `st₁ ↦ st₂`,
    and exits at port `(.port i sOut)`. -/
inductive ScanStep [DecidableEq K] (g : Net Tag) (keyFn : Nat → Tag → K) :
    Endpoint → FanStack K → Endpoint → FanStack K → Prop where
  | lam {e i st} : g.HasWire e (.port i 0) → (i, .lam) ∈ g.nodes →
      ScanStep g keyFn e st (.port i 2) st
  | app0 {e i st} : g.HasWire e (.port i 2) → (i, .app) ∈ g.nodes →
      ScanStep g keyFn e st (.port i 0) st
  | app1 {e i st} : g.HasWire e (.port i 2) → (i, .app) ∈ g.nodes →
      ScanStep g keyFn e st (.port i 1) st
  | lapp2 {e i st} : g.HasWire e (.port i 0) → (i, .lapp) ∈ g.nodes →
      ScanStep g keyFn e st (.port i 2) st
  | lapp1 {e i st} : g.HasWire e (.port i 0) → (i, .lapp) ∈ g.nodes →
      ScanStep g keyFn e st (.port i 1) st
  | unary0 {e i tag st} : (tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
      g.HasWire e (.port i 0) → (i, tag) ∈ g.nodes →
      ScanStep g keyFn e st (.port i 1) st
  | unary1 {e i tag st} : (tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
      g.HasWire e (.port i 1) → (i, tag) ∈ g.nodes →
      ScanStep g keyFn e st (.port i 0) st
  | dupNeg {e i st} (b : Bool) : g.HasWire e (.port i (b.toNat + 1)) → (i, .dupNeg) ∈ g.nodes →
      ScanStep g keyFn e st (.port i 0) (lPush (keyFn i .dupNeg) b st)
  | dupPos1 {e i st tl} : g.HasWire e (.port i 0) → (i, .dupPos) ∈ g.nodes →
      lGet st (keyFn i .dupPos) = false :: tl →
      ScanStep g keyFn e st (.port i 1) (lSet st (keyFn i .dupPos) tl)
  | dupPos2 {e i st tl} : g.HasWire e (.port i 0) → (i, .dupPos) ∈ g.nodes →
      lGet st (keyFn i .dupPos) = true :: tl →
      ScanStep g keyFn e st (.port i 2) (lSet st (keyFn i .dupPos) tl)

theorem scanStep_no_land_pin [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    {e st k st'} (h : ScanStep g keyFn e st (.pin k) st') : False := by
  cases h

/-- **GoI Step Backward Determinism (`scanStep_backward_deterministic`)**:
    Every `ScanStep` on any `Regular` net is strictly reversible up to `stackEq`!
    Knowing the exit port `e'` and exit stack `st'` uniquely determines the entry endpoint `e`
    and entry stack `st`! -/
theorem scanStep_backward_deterministic [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    (reg : Regular g) {e₁ e₂ e' : Endpoint} {st₁ st₂ st₁' st₂' : FanStack K}
    (h₁ : ScanStep g keyFn e₁ st₁ e' st₁')
    (h₂ : ScanStep g keyFn e₂ st₂ e' st₂')
    (hEq : stackEq st₁' st₂' = true) :
    e₁ = e₂ ∧ stackEq st₁ st₂ = true := by
  cases h₁ with
  | lam w₁ m₁ =>
    cases h₂ with
    | lam w₂ _ => exact ⟨other_unique reg w₁.symm w₂.symm, hEq⟩
    | lapp2 _ m₂ | dupPos2 _ m₂ _ => cases tag_eq_of_mem reg m₁ m₂
  | app0 w₁ m₁ =>
    cases h₂ with
    | app0 w₂ _ => exact ⟨other_unique reg w₁.symm w₂.symm, hEq⟩
    | dupNeg _ _ m₂ => cases tag_eq_of_mem reg m₁ m₂
    | unary1 hT _ m₂ => rcases hT with rfl | rfl | rfl <;> cases tag_eq_of_mem reg m₁ m₂
  | app1 w₁ m₁ =>
    cases h₂ with
    | app1 w₂ _ => exact ⟨other_unique reg w₁.symm w₂.symm, hEq⟩
    | lapp1 _ m₂ | dupPos1 _ m₂ _ => cases tag_eq_of_mem reg m₁ m₂
    | unary0 hT _ m₂ => rcases hT with rfl | rfl | rfl <;> cases tag_eq_of_mem reg m₁ m₂
  | lapp2 w₁ m₁ =>
    cases h₂ with
    | lapp2 w₂ _ => exact ⟨other_unique reg w₁.symm w₂.symm, hEq⟩
    | lam _ m₂ | dupPos2 _ m₂ _ => cases tag_eq_of_mem reg m₁ m₂
  | lapp1 w₁ m₁ =>
    cases h₂ with
    | lapp1 w₂ _ => exact ⟨other_unique reg w₁.symm w₂.symm, hEq⟩
    | app1 _ m₂ | dupPos1 _ m₂ _ => cases tag_eq_of_mem reg m₁ m₂
    | unary0 hT _ m₂ => rcases hT with rfl | rfl | rfl <;> cases tag_eq_of_mem reg m₁ m₂
  | unary0 hT₁ w₁ m₁ =>
    cases h₂ with
    | unary0 _ w₂ _ => exact ⟨other_unique reg w₁.symm w₂.symm, hEq⟩
    | app1 _ m₂ | lapp1 _ m₂ | dupPos1 _ m₂ _ =>
      rcases hT₁ with rfl | rfl | rfl <;> cases tag_eq_of_mem reg m₁ m₂
  | unary1 hT₁ w₁ m₁ =>
    cases h₂ with
    | unary1 _ w₂ _ => exact ⟨other_unique reg w₁.symm w₂.symm, hEq⟩
    | app0 _ m₂ | dupNeg _ _ m₂ =>
      rcases hT₁ with rfl | rfl | rfl <;> cases tag_eq_of_mem reg m₁ m₂
  | dupNeg b₁ w₁ m₁ =>
    rename_i i
    cases h₂ with
    | dupNeg b₂ w₂ _ =>
      have hK := (stackEq_iff _ _).mp hEq (keyFn i .dupNeg)
      rw [lGet_lPush, lGet_lPush, if_pos rfl, if_pos rfl] at hK
      have hb : b₁ = b₂ := (List.cons.inj hK).1
      have hTl : lGet st₁ (keyFn i .dupNeg) = lGet st₂ (keyFn i .dupNeg) := (List.cons.inj hK).2
      subst hb
      refine ⟨other_unique reg w₁.symm w₂.symm, (stackEq_iff _ _).mpr fun l => ?_⟩
      by_cases hl : l = keyFn i .dupNeg
      · subst hl; exact hTl
      · have hL := (stackEq_iff _ _).mp hEq l
        rwa [lGet_lPush, lGet_lPush, if_neg hl, if_neg hl] at hL
    | app0 _ m₂ => cases tag_eq_of_mem reg m₁ m₂
    | unary1 hT _ m₂ => rcases hT with rfl | rfl | rfl <;> cases tag_eq_of_mem reg m₁ m₂
  | dupPos1 w₁ m₁ hTop₁ =>
    rename_i i tl₁
    cases h₂ with
    | dupPos1 w₂ _ hTop₂ =>
      refine ⟨other_unique reg w₁.symm w₂.symm, (stackEq_iff _ _).mpr fun l => ?_⟩
      by_cases hl : l = keyFn i .dupPos
      · subst hl
        have hK := (stackEq_iff _ _).mp hEq (keyFn i .dupPos)
        rw [lGet_lSet, lGet_lSet, if_pos rfl, if_pos rfl] at hK
        rw [hTop₁, hTop₂, hK]
      · have hL := (stackEq_iff _ _).mp hEq l
        rwa [lGet_lSet, lGet_lSet, if_neg hl, if_neg hl] at hL
    | app1 _ m₂ | lapp1 _ m₂ => cases tag_eq_of_mem reg m₁ m₂
    | unary0 hT _ m₂ => rcases hT with rfl | rfl | rfl <;> cases tag_eq_of_mem reg m₁ m₂
  | dupPos2 w₁ m₁ hTop₁ =>
    rename_i i tl₁
    cases h₂ with
    | dupPos2 w₂ _ hTop₂ =>
      refine ⟨other_unique reg w₁.symm w₂.symm, (stackEq_iff _ _).mpr fun l => ?_⟩
      by_cases hl : l = keyFn i .dupPos
      · subst hl
        have hK := (stackEq_iff _ _).mp hEq (keyFn i .dupPos)
        rw [lGet_lSet, lGet_lSet, if_pos rfl, if_pos rfl] at hK
        rw [hTop₁, hTop₂, hK]
      · have hL := (stackEq_iff _ _).mp hEq l
        rwa [lGet_lSet, lGet_lSet, if_neg hl, if_neg hl] at hL
    | lam _ m₂ | lapp2 _ m₂ => cases tag_eq_of_mem reg m₁ m₂

/-- Rooted GoI scan walk starting at `(.pin 0, [])`, recording visited departure endpoints in reverse. -/
inductive ScanWalk [DecidableEq K] (g : Net Tag) (keyFn : Nat → Tag → K) :
    List Endpoint → Endpoint → FanStack K → Prop where
  | root : ScanWalk g keyFn [] (.pin 0) []
  | step {tr e₁ st₁ e₂ st₂} :
      ScanWalk g keyFn tr e₁ st₁ →
      ScanStep g keyFn e₁ st₁ e₂ st₂ →
      ScanWalk g keyFn (e₁ :: tr) e₂ st₂

/-- **GoI Rooted-Walk Uniqueness (`scanWalk_root_unique`)**:
    On ANY `Regular` net `g`, two rooted `ScanWalk`s arriving at the same endpoint `e` with
    `stackEq`-equivalent stacks MUST follow the **exact same endpoint trace** `tr₁ = tr₂`! -/
theorem scanWalk_root_unique [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    (reg : Regular g) {tr₁ tr₂ : List Endpoint} {e : Endpoint} {st₁ st₂ : FanStack K}
    (h₁ : ScanWalk g keyFn tr₁ e st₁) (h₂ : ScanWalk g keyFn tr₂ e st₂)
    (hEq : stackEq st₁ st₂ = true) :
    tr₁ = tr₂ := by
  induction h₁ generalizing tr₂ st₂ with
  | root =>
    cases h₂ with
    | root => rfl
    | step _ s₂ => exact (scanStep_no_land_pin s₂).elim
  | step h₁' s₁ ih =>
    cases h₂ with
    | root => exact (scanStep_no_land_pin s₁).elim
    | step h₂' s₂ =>
      obtain ⟨rfl, hSt⟩ := scanStep_backward_deterministic reg s₁ s₂ hEq
      exact congrArg (_ :: ·) (ih h₂' hSt)

/-- Every binder frame `(m, mst)` in `env` was entered at a strictly earlier depth on a rooted
    `ScanWalk` of length `< tr.length`. -/
def EnvOnWalk [DecidableEq K] (g : Net Tag) (keyFn : Nat → Tag → K)
    (tr : List Endpoint) (env : List (Nat × FanStack K)) : Prop :=
  ∃ depth : Nat → Nat,
    (∀ j, j < env.length → depth j < tr.length) ∧
    (∀ i j, i < j → j < env.length → depth j < depth i) ∧
    (∀ j m mst, env[j]? = some (m, mst) →
      ∃ eM trM, g.HasWire eM (.port m 0) ∧
        ScanWalk g keyFn trM eM mst ∧ trM.length = depth j)

private theorem envOnWalk_nil [DecidableEq K] (g : Net Tag) (keyFn : Nat → Tag → K)
    (tr : List Endpoint) : EnvOnWalk g keyFn tr [] :=
  ⟨fun _ => 0, (fun _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private theorem envOnWalk_step [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    {tr : List Endpoint} {env : List (Nat × FanStack K)} (e : Endpoint)
    (h : EnvOnWalk g keyFn tr env) : EnvOnWalk g keyFn (e :: tr) env := by
  obtain ⟨d, hLt, hDec, hW⟩ := h
  exact ⟨d, fun j hj => Nat.lt_succ_of_lt (hLt j hj), hDec, hW⟩

private theorem envOnWalk_lam [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    {tr : List Endpoint} {env : List (Nat × FanStack K)} {e : Endpoint} {m : Nat} {st : FanStack K}
    (hWalk : ScanWalk g keyFn tr e st) (hw : g.HasWire e (.port m 0))
    (hEnv : EnvOnWalk g keyFn tr env) :
    EnvOnWalk g keyFn (e :: tr) ((m, st) :: env) := by
  obtain ⟨d, hLt, hDec, hW⟩ := hEnv
  refine ⟨fun | 0 => tr.length | j + 1 => d j, ?_, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => exact Nat.lt_succ_self _
    | succ j' => exact Nat.lt_succ_of_lt (hLt j' (Nat.lt_of_succ_lt_succ hj))
  · intro i j hij hj
    cases j with
    | zero => omega
    | succ j' =>
      cases i with
      | zero => exact hLt j' (Nat.lt_of_succ_lt_succ hj)
      | succ i' => exact hDec i' j' (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)
  · intro j x xst hAt
    cases j with
    | zero =>
      cases Option.some.inj hAt
      exact ⟨e, tr, hw, hWalk, rfl⟩
    | succ j' => exact hW j' x xst hAt

/-- Under `EnvOnWalk`, ANY two matching `(m, st)` entries in `env` at `allTrue` coincide!
    Hence if index `j` matches `(m, st)`, `maskPositions (fun _ _ => true) env m st = [j]`! -/
private theorem envOnWalk_allTrue_unique [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    (reg : Regular g) {tr : List Endpoint} {env : List (Nat × FanStack K)}
    (hEnv : EnvOnWalk g keyFn tr env) {m j₁ j₂ : Nat} {st : FanStack K}
    (h₁ : j₁ ∈ maskPositions (fun _ _ => true) env m st)
    (h₂ : j₂ ∈ maskPositions (fun _ _ => true) env m st) :
    j₁ = j₂ := by
  obtain ⟨d, _, hDec, hW⟩ := hEnv
  obtain ⟨s₁, hAt₁, hEq₁⟩ := mem_maskPositions.mp h₁
  obtain ⟨s₂, hAt₂, hEq₂⟩ := mem_maskPositions.mp h₂
  have hj₁ : j₁ < env.length := Nat.lt_of_not_le fun hGe => by
    rw [List.getElem?_eq_none hGe] at hAt₁; cases hAt₁
  have hj₂ : j₂ < env.length := Nat.lt_of_not_le fun hGe => by
    rw [List.getElem?_eq_none hGe] at hAt₂; cases hAt₂
  obtain ⟨e₁, tr₁, hw₁, hWk₁, hL₁⟩ := hW j₁ m s₁ hAt₁
  obtain ⟨e₂, tr₂, hw₂, hWk₂, hL₂⟩ := hW j₂ m s₂ hAt₂
  have hE : e₁ = e₂ := other_unique reg hw₁.symm hw₂.symm
  subst hE
  have hS12 : stackEq s₁ s₂ = true := by
    rw [stackEq_iff]; intro k
    have q1 := (stackEqOn_iff _ _ _).mp hEq₁ k rfl
    have q2 := (stackEqOn_iff _ _ _).mp hEq₂ k rfl
    exact q1.trans q2.symm
  have hTrEq : tr₁ = tr₂ := scanWalk_root_unique reg hWk₁ hWk₂ hS12
  have hDEq : d j₁ = d j₂ := hL₁.symm.trans (congrArg List.length hTrEq |>.trans hL₂)
  rcases Nat.lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd hDEq (Nat.ne_of_gt (hDec j₁ j₂ hlt hj₂))
  · rfl
  · exact absurd hDEq (Nat.ne_of_lt (hDec j₂ j₁ hgt hj₁))

private theorem envOnWalk_allTrue_singleton [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    (reg : Regular g) {tr : List Endpoint} {env : List (Nat × FanStack K)}
    (hEnv : EnvOnWalk g keyFn tr env) {m j : Nat} {mst st : FanStack K}
    (hAt : env[j]? = some (m, mst)) (hEq : stackEq mst st = true) :
    maskPositions (fun _ _ => true) env m st = [j] := by
  have hMem : j ∈ maskPositions (fun _ _ => true) env m st :=
    mem_maskPositions.mpr ⟨mst, hAt, stackEqOn_of_stackEq _ hEq⟩
  have hNd := maskPositions_nodup (fun _ _ => true) env m st
  cases hL : maskPositions (fun _ _ => true) env m st with
  | nil => rw [hL] at hMem; cases hMem
  | cons a tl =>
    rw [hL] at hNd
    have ha : a = j := envOnWalk_allTrue_unique reg hEnv (by rw [hL]; exact List.mem_cons_self) hMem
    subst ha
    cases tl with
    | nil => rfl
    | cons b tl' =>
      have hb : b = a := envOnWalk_allTrue_unique reg hEnv
        (by rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (by rw [hL]; exact List.mem_cons_self)
      subst hb
      exact ((List.nodup_cons.mp hNd).1 List.mem_cons_self).elim

end GoIReversibility

/-! ### 1.3 De Bruijn Renaming, Substitution & `Term.Reduces` Congruence Helpers -/

section DeBruijnHelpers

private theorem reduces_trans {a b c : Term} (h1 : a.Reduces b) (h2 : b.Reduces c) :
    a.Reduces c := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

private theorem reduces_lam {a b : Term} (h : a.Reduces b) : (Term.lam a).Reduces (.lam b) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (.body s) ih

private theorem reduces_app_left {f f' a : Term} (h : f.Reduces f') :
    (Term.app f a).Reduces (.app f' a) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (.fn s) ih

private theorem reduces_app_right {f a a' : Term} (h : a.Reduces a') :
    (Term.app f a).Reduces (.app f a') := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (.arg s) ih

private theorem reduces_app {f f' a a' : Term} (hf : f.Reduces f') (ha : a.Reduces a') :
    (Term.app f a).Reduces (.app f' a') :=
  reduces_trans (reduces_app_left hf) (reduces_app_right ha)

private theorem liftRename_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) (i : Nat) :
    Term.liftRename ρ₁ i = Term.liftRename ρ₂ i := by
  cases i with
  | zero => rfl
  | succ i => exact congrArg Nat.succ (h i)

private theorem rename_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) (t : Term) :
    t.rename ρ₁ = t.rename ρ₂ := by
  induction t generalizing ρ₁ ρ₂ with
  | var i => exact congrArg Term.var (h i)
  | lam b ih => exact congrArg Term.lam (ih (liftRename_ext h))
  | app f a ihf iha => simp only [Term.rename, ihf h, iha h]

private theorem rename_id (t : Term) : t.rename id = t := by
  induction t with
  | var i => rfl
  | lam b ih =>
    have hL : ∀ i, Term.liftRename id i = id i := fun i => by cases i <;> rfl
    exact congrArg Term.lam ((rename_ext hL b).trans ih)
  | app f a ihf iha => simp only [Term.rename, ihf, iha]

private theorem liftRename_comp (ρ₁ ρ₂ : Nat → Nat) (i : Nat) :
    Term.liftRename (ρ₂ ∘ ρ₁) i = Term.liftRename ρ₂ (Term.liftRename ρ₁ i) := by
  cases i with
  | zero => rfl
  | succ i => rfl

private theorem rename_comp (ρ₁ ρ₂ : Nat → Nat) (t : Term) :
    (t.rename ρ₁).rename ρ₂ = t.rename (ρ₂ ∘ ρ₁) := by
  induction t generalizing ρ₁ ρ₂ with
  | var i => rfl
  | lam b ih =>
    exact congrArg Term.lam ((ih _ _).trans (rename_ext (fun i => (liftRename_comp ρ₁ ρ₂ i).symm) b))
  | app f a ihf iha => simp only [Term.rename, ihf, iha]

private theorem liftSubst_ext {σ₁ σ₂ : Nat → Term} (h : ∀ i, σ₁ i = σ₂ i) (i : Nat) :
    Term.liftSubst σ₁ i = Term.liftSubst σ₂ i := by
  cases i with
  | zero => rfl
  | succ i => exact congrArg (Term.rename Nat.succ) (h i)

private theorem substitute_ext {σ₁ σ₂ : Nat → Term} (h : ∀ i, σ₁ i = σ₂ i) (t : Term) :
    t.substitute σ₁ = t.substitute σ₂ := by
  induction t generalizing σ₁ σ₂ with
  | var i => exact h i
  | lam b ih => exact congrArg Term.lam (ih (liftSubst_ext h))
  | app f a ihf iha => simp only [Term.substitute, ihf h, iha h]

private theorem substitute_var_id (t : Term) : t.substitute Term.var = t := by
  induction t with
  | var i => rfl
  | lam b ih =>
    have hL : ∀ i, Term.liftSubst Term.var i = Term.var i := fun i => by cases i <;> rfl
    exact congrArg Term.lam ((substitute_ext hL b).trans ih)
  | app f a ihf iha => simp only [Term.substitute, ihf, iha]

private theorem substitute_rename (σ : Nat → Term) (ρ : Nat → Nat) (t : Term) :
    (t.rename ρ).substitute σ = t.substitute (fun i => σ (ρ i)) := by
  induction t generalizing σ ρ with
  | var i => rfl
  | lam b ih =>
    apply congrArg Term.lam
    refine (ih _ _).trans (substitute_ext (fun i => ?_) b)
    cases i with
    | zero => rfl
    | succ i => rfl
  | app f a ihf iha => simp only [Term.rename, Term.substitute, ihf, iha]

private theorem rename_substitute (ρ : Nat → Nat) (σ : Nat → Term) (t : Term) :
    (t.substitute σ).rename ρ = t.substitute (fun i => (σ i).rename ρ) := by
  induction t generalizing ρ σ with
  | var i => rfl
  | lam b ih =>
    apply congrArg Term.lam
    refine (ih _ _).trans (substitute_ext (fun i => ?_) b)
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Term.liftSubst]
      rw [rename_comp, rename_comp]
      exact rename_ext (fun _ => rfl) _
  | app f a ihf iha => simp only [Term.rename, Term.substitute, ihf, iha]

private theorem substitute_comp (σ₁ σ₂ : Nat → Term) (t : Term) :
    (t.substitute σ₁).substitute σ₂ = t.substitute (fun i => (σ₁ i).substitute σ₂) := by
  induction t generalizing σ₁ σ₂ with
  | var i => rfl
  | lam b ih =>
    apply congrArg Term.lam
    refine (ih _ _).trans (substitute_ext (fun i => ?_) b)
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Term.liftSubst]
      rw [substitute_rename, rename_substitute]
      exact substitute_ext (fun _ => rfl) _
  | app f a ihf iha => simp only [Term.substitute, ihf, iha]

private theorem instantiate_liftSubst (σ : Nat → Term) (b a : Term) :
    (b.substitute (Term.liftSubst σ)).instantiate a =
      b.substitute (fun | 0 => a | i + 1 => σ i) := by
  unfold Term.instantiate
  rw [substitute_comp]
  refine substitute_ext (fun i => ?_) b
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Term.liftSubst, substitute_rename]
    exact substitute_var_id _

private theorem beta_rename {ρ : Nat → Nat} {a b : Term} (h : a.Beta b) :
    (a.rename ρ).Beta (b.rename ρ) := by
  induction h generalizing ρ with
  | contract body arg =>
    have hInst : (body.instantiate arg).rename ρ = (body.rename (Term.liftRename ρ)).instantiate (arg.rename ρ) := by
      unfold Term.instantiate
      rw [rename_substitute, substitute_rename]
      refine substitute_ext (fun i => ?_) body
      cases i with
      | zero => rfl
      | succ i => rfl
    rw [hInst]
    exact .contract _ _
  | body _ ih => exact .body (ih (ρ := Term.liftRename ρ))
  | fn _ ih => exact .fn (ih (ρ := ρ))
  | arg _ ih => exact .arg (ih (ρ := ρ))

private theorem reduces_rename {ρ : Nat → Nat} {a b : Term} (h : a.Reduces b) :
    (a.rename ρ).Reduces (b.rename ρ) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (beta_rename s) ih

private theorem reduces_substitute_pointwise {σ₁ σ₂ : Nat → Term}
    (h : ∀ i, (σ₁ i).Reduces (σ₂ i)) (t : Term) :
    (t.substitute σ₁).Reduces (t.substitute σ₂) := by
  induction t generalizing σ₁ σ₂ with
  | var i => exact h i
  | lam b ih =>
    apply reduces_lam
    apply ih
    intro i
    cases i with
    | zero => exact .refl _
    | succ i => exact reduces_rename (h i)
  | app f a ihf iha => exact reduces_app (ihf h) (iha h)

private theorem reduces_instantiate_arg (b : Term) {a a' : Term} (h : a.Reduces a') :
    (b.instantiate a).Reduces (b.instantiate a') := by
  apply reduces_substitute_pointwise
  intro i
  cases i with
  | zero => exact h
  | succ i => exact .refl _

end DeBruijnHelpers

/-! ### 1.4 Unconditional `allTrue` `BETA` Preservation via GoI Reversibility (ZERO Side Conditions!) -/

section UnconditionalAllTrueBeta

private theorem beta_typed : ValidRHS nativeSignature .lam .app IdentityBetaContext.patch :=
  nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)

private theorem beta_old_outer {i j : Nat} {e : Endpoint} (h : e.away i j) :
    ContractWire.oldEnd i j 2 e = some (.outer e) := by
  cases e with
  | pin => rfl
  | port n k => obtain ⟨hi, hj⟩ := h; simp [ContractWire.oldEnd, hi, hj]

private theorem beta_frameWalk {g : Net Tag} {i j : Nat} {x y : Endpoint} {u v : ContractWire.Joint}
    (w : g.HasWire x y) (hx : ContractWire.oldEnd i j 2 x = some u)
    (hy : ContractWire.oldEnd i j 2 y = some v) :
    ContractWire.Connectivity.Walk
      (ContractWirePath.staged nativeSignature g i j .lam IdentityBetaContext.patch) u v := by
  have ins {s t z z'} (mem : (s, t) ∈ g.wires)
      (hs : ContractWire.oldEnd i j 2 s = some z) (ht : ContractWire.oldEnd i j 2 t = some z') :
      ContractWire.Connectivity.Walk
        (ContractWirePath.staged nativeSignature g i j .lam IdentityBetaContext.patch) z z' :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(s, t), mem, by
      change ContractWire.both (ContractWire.oldEnd i j 2) (s, t) = some (z, z')
      simp [ContractWire.both, hs, ht]⟩))
  exact w.elim (fun m => ins m hx hy) (fun m => (ins m hy hx).symm)

private theorem beta_splice_body {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol]) (cut : ActiveAt nativeSignature g p n .lam .app)
    {eOut eBody : Endpoint} (hOut : g.HasWire eOut (.port n 2)) (hBody : g.HasWire (.port p 2) eBody)
    (hOA : eOut.away p n) (hBA : eBody.away p n) :
    (IdentityBetaContext.after g p n).HasWire eOut eBody := by
  have reg := Regular.of_wellFormed wf
  have hNe : eOut ≠ eBody := by
    rintro rfl
    exact cut.1 (Endpoint.port.inj (other_unique reg hOut hBody.symm)).1.symm
  have wL := beta_frameWalk (i := p) (j := n) hOut (beta_old_outer hOA)
    (v := .socket 3) (by simp [ContractWire.oldEnd, cut.1.symm])
  have wP : ContractWire.Connectivity.Walk
      (ContractWirePath.staged nativeSignature g p n .lam IdentityBetaContext.patch)
      (.socket 3) (.socket 1) :=
    (ContractWire.Connectivity.Walk.edge
      (List.mem_append_right _ (.tail _ (.head _)))).symm
  have wR := beta_frameWalk (i := p) (j := n) hBody (u := .socket 1)
    (by simp [ContractWire.oldEnd]) (beta_old_outer hBA)
  exact (ContractWirePath.hasWire_iff wf cut beta_typed _ _).mpr ⟨hNe, wL.trans (wP.trans wR)⟩

private theorem beta_splice_arg {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol]) (cut : ActiveAt nativeSignature g p n .lam .app)
    {eBinder eArg : Endpoint} (hB : g.HasWire eBinder (.port p 1)) (hA : g.HasWire (.port n 1) eArg)
    (hBA : eBinder.away p n) (hAA : eArg.away p n) :
    (IdentityBetaContext.after g p n).HasWire eBinder eArg := by
  have reg := Regular.of_wellFormed wf
  have hNe : eBinder ≠ eArg := by
    rintro rfl
    exact cut.1 (Endpoint.port.inj (other_unique reg hB hA.symm)).1
  have wL := beta_frameWalk (i := p) (j := n) hB (beta_old_outer hBA)
    (v := .socket 0) (by simp [ContractWire.oldEnd])
  have wP : ContractWire.Connectivity.Walk
      (ContractWirePath.staged nativeSignature g p n .lam IdentityBetaContext.patch)
      (.socket 0) (.socket 2) :=
    .edge (List.mem_append_right _ (.head _))
  have wR := beta_frameWalk (i := p) (j := n) hA (u := .socket 2)
    (by simp [ContractWire.oldEnd, cut.1.symm]) (beta_old_outer hAA)
  exact (ContractWirePath.hasWire_iff wf cut beta_typed _ _).mpr ⟨hNe, wL.trans (wP.trans wR)⟩

private theorem beta_retain {g : Net Tag} {p n : Nat} {u v : Endpoint}
    (w : g.HasWire u v) (hu : u.away p n) (hv : v.away p n) :
    (IdentityBetaContext.after g p n).HasWire u v :=
  w.elim (fun m => .inl (contract_retains_wire m hu hv)) (fun m => .inr (contract_retains_wire m hv hu))

private def EnvEmbed [DecidableEq K] (envS envOut : List (Nat × FanStack K)) (ren : Nat → Nat) : Prop :=
  ∀ q m mst, envS[q]? = some (m, mst) →
    ∃ mst', envOut[ren q]? = some (m, mst') ∧ stackEq mst mst' = true

private theorem envEmbed_cons [DecidableEq K] {envS envOut : List (Nat × FanStack K)} {ren : Nat → Nat}
    {m : Nat} {st st' : FanStack K}
    (hE : EnvEmbed envS envOut ren) (hSt : stackEq st st' = true) :
    EnvEmbed ((m, st) :: envS) ((m, st') :: envOut) (Term.liftRename ren) := by
  intro q x xst hAt
  cases q with
  | zero =>
    cases Option.some.inj hAt
    exact ⟨st', rfl, hSt⟩
  | succ q' =>
    simpa [Term.liftRename] using hE q' x xst hAt

private inductive BetaCtxRel (outG : Net Tag) (kf2 : Nat → Tag → Option ForkKey)
    (p : Nat) (eP1 : Endpoint) :
    List (Nat × FanStack (Option ForkKey)) →
    List (Nat × FanStack (Option ForkKey)) →
    (Nat → Term) → Prop where
  | nil : BetaCtxRel outG kf2 p eP1 [] [] Term.var
  | keep {envG envS σ m mst} : m ≠ p →
      BetaCtxRel outG kf2 p eP1 envG envS σ →
      BetaCtxRel outG kf2 p eP1 ((m, mst) :: envG) ((m, mst) :: envS) (Term.liftSubst σ)
  | subst {envG envS σ st_c argS} :
      (∀ (envOut : List (Nat × FanStack (Option ForkKey))) (ren : Nat → Nat)
        (tr : List Endpoint) (st' : FanStack (Option ForkKey)),
        stackEq st_c st' = true →
        ScanWalk outG kf2 tr eP1 st' →
        EnvOnWalk outG kf2 tr envOut →
        EnvEmbed envS envOut ren →
        ∃ fuel', rawMaskRead (fun _ _ => true) outG kf2 fuel' envOut st' eP1 =
          some (argS.rename ren)) →
      BetaCtxRel outG kf2 p eP1 envG envS σ →
      BetaCtxRel outG kf2 p eP1 ((p, st_c) :: envG) envS (fun | 0 => argS | i + 1 => σ i)

private theorem betaCtxRel_lookup_ne {outG : Net Tag} {kf2 : Nat → Tag → Option ForkKey}
    {p : Nat} {eP1 : Endpoint} {envG envS : List (Nat × FanStack (Option ForkKey))} {σ : Nat → Term}
    (hCtx : BetaCtxRel outG kf2 p eP1 envG envS σ) {j m : Nat} {mst : FanStack (Option ForkKey)}
    (hm : m ≠ p) (hAt : envG[j]? = some (m, mst)) :
    ∃ r, envS[r]? = some (m, mst) ∧ σ j = .var r := by
  induction hCtx generalizing j with
  | nil => cases hAt
  | keep _ _ ih =>
    cases j with
    | zero =>
      cases Option.some.inj hAt
      exact ⟨0, rfl, rfl⟩
    | succ j' =>
      obtain ⟨r, hS, hSig⟩ := ih hAt
      exact ⟨r + 1, hS, by simp [Term.liftSubst, hSig, Term.rename]⟩
  | subst _ _ ih =>
    cases j with
    | zero =>
      cases Option.some.inj hAt
      exact (hm rfl).elim
    | succ j' => exact ih hAt

private theorem betaCtxRel_lookup_p {outG : Net Tag} {kf2 : Nat → Tag → Option ForkKey}
    {p : Nat} {eP1 : Endpoint} {envG envS : List (Nat × FanStack (Option ForkKey))} {σ : Nat → Term}
    (hCtx : BetaCtxRel outG kf2 p eP1 envG envS σ) {j : Nat} {st_c : FanStack (Option ForkKey)}
    (hAt : envG[j]? = some (p, st_c)) :
    ∃ (r : Nat) (envS_below : List (Nat × FanStack (Option ForkKey))) (argS : Term),
      (∀ q x, envS_below[q]? = some x → envS[r + q]? = some x) ∧
      σ j = argS.rename (fun q => r + q) ∧
      (∀ (envOut : List (Nat × FanStack (Option ForkKey))) (ren : Nat → Nat)
        (tr : List Endpoint) (st' : FanStack (Option ForkKey)),
        stackEq st_c st' = true →
        ScanWalk outG kf2 tr eP1 st' →
        EnvOnWalk outG kf2 tr envOut →
        EnvEmbed envS_below envOut ren →
        ∃ fuel', rawMaskRead (fun _ _ => true) outG kf2 fuel' envOut st' eP1 =
          some (argS.rename ren)) := by
  induction hCtx generalizing j with
  | nil => cases hAt
  | keep hmp _ ih =>
    cases j with
    | zero =>
      cases Option.some.inj hAt
      exact (hmp rfl).elim
    | succ j' =>
      obtain ⟨r, below, argS, hShift, hSig, hRead⟩ := ih hAt
      refine ⟨r + 1, below, argS, ?_, ?_, hRead⟩
      · intro q x hq
        simpa [Nat.succ_add] using hShift q x hq
      · simp only [Term.liftSubst, hSig, rename_comp]
        exact rename_ext (fun q => by simp [Function.comp]; omega) argS
  | @subst _ envS' _ _ argS' hRead0 _ ih =>
    cases j with
    | zero =>
      cases Option.some.inj hAt
      refine ⟨0, envS', argS', fun q x hq => by simpa using hq, ?_, hRead0⟩
      exact ((rename_ext (fun q => Nat.zero_add q) argS').trans (rename_id argS')).symm
    | succ j' => exact ih hAt

/-- **UNCONDITIONAL `allTrue` `BETA` Preservation (`step_allTrue_beta_stackRead_unconditional`)**:
    Via GoI path reversibility (`scanWalk_root_unique`), **EVERY** `BETA` step (`LAM × APP`) in ANY
    well-formed net — whether identity or non-identity, `bodyAway = true` or `false`, self-nested,
    or containing arbitrary live `.dupPos` fans — **100% UNCONDITIONALLY** preserves
    `stackReadWith (fun _ => true)` along `Term.Reduces` (ZERO side conditions)! -/
theorem step_allTrue_beta_stackRead_unconditional
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (hAct : f.action = beta)
    (input : stackReadWith (fun _ => true) r v) :
    ∃ w, v.Reduces w ∧ stackReadWith (fun _ => true) s w := by
  have reg := Regular.of_wellFormed wf
  have wfS := fire.wellFormed wf
  have regS := Regular.of_wellFormed wfS
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .app := congrArg Action.negative hAct
    subst ha; subst hb
    rw [IdentityBetaContext.native_patch] at rule; cases rule
    let outG := IdentityBetaContext.after r.net p n
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .lam .app :: r.past⟩
    obtain ⟨eP1, hEP1W⟩ := RootComponentProjection.connected wf
      (show RawSocket r.net (.port p 1) from ⟨.lam, cut.2.1, by decide⟩)
    obtain ⟨fuel, hit⟩ := input
    suffices hGen : ∀ (k : Nat) (envG envS : List (Nat × FanStack (Option ForkKey)))
        (σ : Nat → Term) (trG : List Endpoint) (eG eS : Endpoint)
        (st : FanStack (Option ForkKey)) (uG : Term),
        RawSocket r.net eG →
        ScanWalk r.net kf1 trG eG st →
        EnvOnWalk r.net kf1 trG envG →
        BetaCtxRel outG kf2 p eP1 envG envS σ →
        eG ≠ .port n 0 →
        (∀ tgt, r.net.HasWire eG tgt →
          (tgt.away p n → outG.HasWire eS tgt) ∧
          (tgt = .port n 2 → eG.away p n ∧ eS = eG) ∧
          (tgt = .port p 1 → eG.away p n ∧ eS = eG)) →
        rawMaskRead (fun _ _ => true) r.net kf1 k envG st eG = some uG →
        ∃ uS, (uG.substitute σ).Reduces uS ∧
          ∀ (envOut : List (Nat × FanStack (Option ForkKey))) (ren : Nat → Nat)
            (trS : List Endpoint) (st' : FanStack (Option ForkKey)),
            stackEq st st' = true →
            ScanWalk outG kf2 trS eS st' →
            EnvOnWalk outG kf2 trS envOut →
            EnvEmbed envS envOut ren →
            ∃ fuel', rawMaskRead (fun _ _ => true) outG kf2 fuel' envOut st' eS =
              some (uS.rename ren) by
      obtain ⟨w, hRed, hOut⟩ := hGen fuel [] [] Term.var [] (.pin 0) (.pin 0) [] v rfl
        .root (envOnWalk_nil _ _ _) .nil (by intro h; cases h)
        (fun tgt hw => ⟨fun hA => beta_retain hw trivial hA, fun _ => ⟨trivial, rfl⟩, fun _ => ⟨trivial, rfl⟩⟩)
        hit
      obtain ⟨fuel', hHit'⟩ := hOut [] id [] [] (stackEq_refl []) .root (envOnWalk_nil _ _ _)
        (fun _ _ _ h => by cases h)
      rw [substitute_var_id] at hRed
      rw [rename_id] at hHit'
      exact ⟨w, hRed, fuel', hHit'⟩
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro envG envS σ trG eG eS st uG hValid hWalkG hEnvG hCtx hNeN0 hSync hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨tgt, hW⟩ := RootComponentProjection.connected wf hValid
        cases tgt with
        | pin _ =>
          rw [rawMaskRead_succ] at hit
          simp [stackMove, ReadbackSockets.mate_of_wire reg hW] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            rw [rawMaskRead_succ, stackMove_of_wire reg kf1 hW cut.2.1 st] at hit
            rcases slot with _ | s1
            · exact (hNeN0 (other_unique reg hW.symm cut.2.2.2.2.2)).elim
            · rcases s1 with _ | _
              · -- port p 1: binder of p!
                dsimp only [classify] at hit
                cases hPos : maskPositions (fun _ _ => true) envG p st with
                | nil => rw [hPos] at hit; cases hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => rw [hPos] at hit; cases hit
                  | nil =>
                    rw [hPos] at hit; cases Option.some.inj hit
                    obtain ⟨st_c, hAtP, hEqSt⟩ := mem_maskPositions.mp (by rw [hPos]; exact List.mem_cons_self)
                    have hEqS : stackEq st_c st = true := by
                      rw [stackEq_iff]; intro kk; exact (stackEqOn_iff _ _ _).mp hEqSt kk rfl
                    obtain ⟨r, envS_below, argS, hShift, hSig, hArgRead⟩ := betaCtxRel_lookup_p hCtx hAtP
                    have hEqEP1 : eG = eP1 := other_unique reg hW.symm hEP1W
                    have hESEq : eS = eG := ((hSync (.port p 1) hW).2.2 rfl).2
                    subst eS; subst hEqEP1
                    refine ⟨argS.rename (fun q => r + q), by change (σ idx).Reduces _; rw [hSig]; exact .refl _, ?_⟩
                    intro envOut ren trS st' hStEq' hWalkS hEnvS hEmb
                    have hEmbBelow : EnvEmbed envS_below envOut (fun q => ren (r + q)) := by
                      intro q x xst hq; exact hEmb (r + q) x xst (hShift q (x, xst) hq)
                    obtain ⟨f', hHit'⟩ := hArgRead envOut (fun q => ren (r + q)) trS st'
                      (stackEq_trans hEqS hStEq') hWalkS hEnvS hEmbBelow
                    refine ⟨f', ?_⟩
                    rw [rename_comp]; exact hHit'
              · simp [classify] at hit
          · by_cases hn : i = n
            · subst i
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 hW cut.2.2.1 st] at hit
              rcases slot with _ | s1
              · simp [classify] at hit
              · rcases s1 with _ | s2
                · simp [classify] at hit
                · rcases s2 with _ | _
                  · -- port n 2: THE BETA REDEX (p, n)!
                    dsimp only [classify] at hit
                    obtain ⟨fnG, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨argG, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                    obtain ⟨hEGAway, hESEq⟩ := (hSync (.port n 2) hW).2.1 rfl
                    subst eS
                    -- Inspect fnG at (.port n 0) → crosses wire to (.port p 0) (lam p)!
                    cases k0 with
                    | zero => cases hFn
                    | succ k1 =>
                      rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hFn
                      dsimp only [classify] at hFn
                      obtain ⟨bodyG, hBody, rfl⟩ := Option.map_eq_some_iff.mp hFn
                      -- Walk extensions in r.net for (.port n 0), (.port p 2), (.port n 1):
                      have hWalkN0 : ScanWalk r.net kf1 (eG :: trG) (.port n 0) st :=
                        .step hWalkG (.app0 hW cut.2.2.1)
                      have hWalkP2 : ScanWalk r.net kf1 (.port n 0 :: eG :: trG) (.port p 2) st :=
                        .step hWalkN0 (.lam cut.2.2.2.2.2.symm cut.2.1)
                      have hWalkN1 : ScanWalk r.net kf1 (eG :: trG) (.port n 1) st :=
                        .step hWalkG (.app1 hW cut.2.2.1)
                      have hEnvN1 : EnvOnWalk r.net kf1 (eG :: trG) envG := envOnWalk_step eG hEnvG
                      have hEnvP2 : EnvOnWalk r.net kf1 (.port n 0 :: eG :: trG) ((p, st) :: envG) :=
                        envOnWalk_lam hWalkN0 cut.2.2.2.2.2.symm (envOnWalk_step eG hEnvG)
                      -- Locate mate eArg of (.port n 1) and prove eArg.away p n via scanWalk_root_unique!
                      obtain ⟨eArg, hArgW⟩ := RootComponentProjection.connected wf
                        (show RawSocket r.net (.port n 1) from ⟨.app, cut.2.2.1, by decide⟩)
                      have hArgAway : eArg.away p n := by
                        cases eArg with
                        | pin _ => trivial
                        | port m s0 =>
                          constructor
                          · intro hmEq; subst m
                            have hle := FanNativeWires.slot_of_wire reg cut.2.1 hArgW.symm
                            obtain rfl | rfl | rfl : s0 = 0 ∨ s0 = 1 ∨ s0 = 2 := by
                              have : Tag.lam.aux.length = 2 := rfl; omega
                            · cases other_unique reg hArgW.symm cut.2.2.2.2.2
                            · -- g.HasWire (.port n 1) (.port p 1): hArg hits binder p at stack st in envG!
                              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 hArgW cut.2.1 st] at hArg
                              dsimp only [classify] at hArg
                              cases hp0 : maskPositions (fun _ _ => true) envG p st with
                              | nil => rw [hp0] at hArg; cases hArg
                              | cons idx tl =>
                                cases tl with
                                | cons _ _ => rw [hp0] at hArg; cases hArg
                                | nil =>
                                  obtain ⟨st_old, hAtOld, hEqOld⟩ := mem_maskPositions.mp (by rw [hp0]; exact List.mem_cons_self)
                                  obtain ⟨d, hDLt, _, hDW⟩ := hEnvG
                                  have hIdxLt : idx < envG.length := Nat.lt_of_not_le fun hGe => by
                                    rw [List.getElem?_eq_none hGe] at hAtOld; cases hAtOld
                                  obtain ⟨eM, trM, hwM, hWkM, hLM⟩ := hDW idx p st_old hAtOld
                                  have hEMEq : eM = .port n 0 := other_unique reg hwM.symm cut.2.2.2.2.2
                                  subst hEMEq
                                  have hEqS : stackEq st_old st = true := by
                                    rw [stackEq_iff]; intro kk; exact (stackEqOn_iff _ _ _).mp hEqOld kk rfl
                                  have hTrEq := scanWalk_root_unique reg hWkM hWalkN0 hEqS
                                  have hLen := congrArg List.length hTrEq
                                  simp only [List.length_cons, hLM] at hLen
                                  have := hDLt idx hIdxLt; omega
                            · -- polarity: n.1 is neg, p.2 is neg!
                              have hPol := wellFormed_wire_opp_pol wf hArgW cut.2.2.1 cut.2.1 (p₁ := .neg) rfl (p₂ := .neg) rfl
                              cases hPol
                          · intro hmEq; subst m
                            have hle := FanNativeWires.slot_of_wire reg cut.2.2.1 hArgW.symm
                            obtain rfl | rfl | rfl : s0 = 0 ∨ s0 = 1 ∨ s0 = 2 := by
                              have : Tag.app.aux.length = 2 := rfl; omega
                            · exact cut.1 (Endpoint.port.inj (other_unique reg hArgW.symm cut.2.2.2.2.2.symm)).1.symm
                            · exact no_self_loop reg hArgW
                            · -- g.HasWire (.port n 1) (.port n 2) ⇒ eG = .port n 1 ⇒ loop on ScanWalk!
                              have hEG1 : eG = .port n 1 := other_unique reg hW.symm hArgW.symm
                              rw [hEG1] at hWalkG
                              have hTrEq := scanWalk_root_unique reg hWalkG hWalkN1 (stackEq_refl st)
                              have hLen := congrArg List.length hTrEq
                              simp at hLen
                      -- Branch on identity β (`g.HasWire (.port p 1) (.port p 2)`) vs general β!
                      by_cases hId : r.net.HasWire (.port p 1) (.port p 2)
                      · -- Identity β: bodyG = .var 0, splice eG directly to eArg!
                        have hBody0 : bodyG = .var 0 := by
                          cases k1 with
                          | zero => cases hBody
                          | succ k2 =>
                            rw [rawMaskRead_succ, stackMove_of_wire reg kf1 hId.symm cut.2.1 st] at hBody
                            dsimp only [classify] at hBody
                            rw [envOnWalk_allTrue_singleton reg hEnvP2 (j := 0) (mst := st) rfl (stackEq_refl st)] at hBody
                            exact (Option.some.inj hBody).symm
                        subst hBody0
                        have hSpliceId : outG.HasWire eG eArg :=
                          (IdentityBetaContext.splice wf cut hId hArgW hW.symm hArgAway hEGAway).symm
                        have hArgSync : ∀ tgt, r.net.HasWire (.port n 1) tgt →
                            (tgt.away p n → outG.HasWire eG tgt) ∧
                            (tgt = .port n 2 → (Endpoint.port n 1).away p n ∧ eG = .port n 1) ∧
                            (tgt = .port p 1 → (Endpoint.port n 1).away p n ∧ eG = .port n 1) := by
                          intro t0 hw0
                          have hEqT : t0 = eArg := other_unique reg hw0 hArgW
                          subst hEqT
                          exact ⟨fun _ => hSpliceId, fun h => by rw [h] at hArgAway; exact hArgAway.2 rfl |>.elim,
                                 fun h => by rw [h] at hArgAway; exact hArgAway.1 rfl |>.elim⟩
                        obtain ⟨argS, hRedArg, hArgOut⟩ :=
                          ih (k1 + 1) (by omega) envG envS σ (eG :: trG) (.port n 1) eG st argG
                            ⟨.app, cut.2.2.1, by decide⟩ hWalkN1 hEnvN1 hCtx (by intro h; cases h) hArgSync hArg
                        refine ⟨argS, ?_, hArgOut⟩
                        have hStep0 : (Term.app (.lam (.var 0)) argG).substitute σ =
                            .app (.lam (.var 0)) (argG.substitute σ) := rfl
                        rw [hStep0]
                        exact .step (.contract (.var 0) (argG.substitute σ)) hRedArg
                      · -- Non-identity β: locate eBody, prove eBody.away p n & eP1.away p n!
                        obtain ⟨eBody, hBodyW⟩ := RootComponentProjection.connected wf
                          (show RawSocket r.net (.port p 2) from ⟨.lam, cut.2.1, by decide⟩)
                        have hBodyAway : eBody.away p n := by
                          cases eBody with
                          | pin _ => trivial
                          | port m s0 =>
                            constructor
                            · intro hmEq; subst m
                              have hle := FanNativeWires.slot_of_wire reg cut.2.1 hBodyW.symm
                              obtain rfl | rfl | rfl : s0 = 0 ∨ s0 = 1 ∨ s0 = 2 := by
                                have : Tag.lam.aux.length = 2 := rfl; omega
                              · cases other_unique reg hBodyW.symm cut.2.2.2.2.2
                              · exact hId hBodyW.symm
                              · exact no_self_loop reg hBodyW
                            · intro hmEq; subst m
                              have hle := FanNativeWires.slot_of_wire reg cut.2.2.1 hBodyW.symm
                              obtain rfl | rfl | rfl : s0 = 0 ∨ s0 = 1 ∨ s0 = 2 := by
                                have : Tag.app.aux.length = 2 := rfl; omega
                              · cases other_unique reg hBodyW.symm cut.2.2.2.2.2.symm
                              · have hPol := wellFormed_wire_opp_pol wf hBodyW cut.2.1 cut.2.2.1 (p₁ := .neg) rfl (p₂ := .neg) rfl
                                cases hPol
                              · -- g.HasWire (.port p 2) (.port n 2) ⇒ eG = .port p 2 ⇒ loop on ScanWalk!
                                have hEG2 : eG = .port p 2 := other_unique reg hW.symm hBodyW.symm
                                rw [hEG2] at hWalkG
                                have hTrEq := scanWalk_root_unique reg hWalkG hWalkP2 (stackEq_refl st)
                                have hLen := congrArg List.length hTrEq
                                simp at hLen; omega
                        have hEP1Away : eP1.away p n := by
                          cases eP1 with
                          | pin _ => trivial
                          | port m s0 =>
                            constructor
                            · intro hmEq; subst m
                              have hle := FanNativeWires.slot_of_wire reg cut.2.1 hEP1W.symm
                              obtain rfl | rfl | rfl : s0 = 0 ∨ s0 = 1 ∨ s0 = 2 := by
                                have : Tag.lam.aux.length = 2 := rfl; omega
                              · cases other_unique reg hEP1W.symm cut.2.2.2.2.2
                              · exact no_self_loop reg hEP1W
                              · exact hId hEP1W
                            · intro hmEq; subst m
                              have hle := FanNativeWires.slot_of_wire reg cut.2.2.1 hEP1W.symm
                              obtain rfl | rfl | rfl : s0 = 0 ∨ s0 = 1 ∨ s0 = 2 := by
                                have : Tag.app.aux.length = 2 := rfl; omega
                              · cases other_unique reg hEP1W.symm cut.2.2.2.2.2.symm
                              · have hEqA := other_unique reg hArgW hEP1W.symm
                                rw [hEqA] at hArgAway; exact hArgAway.1 rfl
                              · have hPol := wellFormed_wire_opp_pol wf hEP1W cut.2.1 cut.2.2.1 (p₁ := .pos) rfl (p₂ := .pos) rfl
                                cases hPol
                        have hSpliceBody : outG.HasWire eG eBody :=
                          beta_splice_body wf cut hW hBodyW hEGAway hBodyAway
                        have hSpliceArg : outG.HasWire eP1 eArg :=
                          beta_splice_arg wf cut hEP1W.symm hArgW hEP1Away hArgAway
                        have hArgSync : ∀ tgt, r.net.HasWire (.port n 1) tgt →
                            (tgt.away p n → outG.HasWire eP1 tgt) ∧
                            (tgt = .port n 2 → (Endpoint.port n 1).away p n ∧ eP1 = .port n 1) ∧
                            (tgt = .port p 1 → (Endpoint.port n 1).away p n ∧ eP1 = .port n 1) := by
                          intro t0 hw0
                          have hEqT : t0 = eArg := other_unique reg hw0 hArgW
                          subst hEqT
                          exact ⟨fun _ => hSpliceArg, fun h => by rw [h] at hArgAway; exact hArgAway.2 rfl |>.elim,
                                 fun h => by rw [h] at hArgAway; exact hArgAway.1 rfl |>.elim⟩
                        obtain ⟨argS, hRedArg, hArgOut⟩ :=
                          ih (k1 + 1) (by omega) envG envS σ (eG :: trG) (.port n 1) eP1 st argG
                            ⟨.app, cut.2.2.1, by decide⟩ hWalkN1 hEnvN1 hCtx (by intro h; cases h) hArgSync hArg
                        have hCtx' : BetaCtxRel outG kf2 p eP1 ((p, st) :: envG) envS
                            (fun | 0 => argS | i + 1 => σ i) :=
                          .subst (fun envOut ren trS st' hEqS hWkS hES hEmb =>
                            hArgOut envOut ren trS st' hEqS hWkS hES hEmb) hCtx
                        have hBodySync : ∀ tgt, r.net.HasWire (.port p 2) tgt →
                            (tgt.away p n → outG.HasWire eG tgt) ∧
                            (tgt = .port n 2 → (Endpoint.port p 2).away p n ∧ eG = .port p 2) ∧
                            (tgt = .port p 1 → (Endpoint.port p 2).away p n ∧ eG = .port p 2) := by
                          intro t0 hw0
                          have hEqT : t0 = eBody := other_unique reg hw0 hBodyW
                          subst hEqT
                          exact ⟨fun _ => hSpliceBody, fun h => by rw [h] at hBodyAway; exact hBodyAway.2 rfl |>.elim,
                                 fun h => by rw [h] at hBodyAway; exact hBodyAway.1 rfl |>.elim⟩
                        obtain ⟨bodyS, hRedBody, hBodyOut⟩ :=
                          ih k1 (by omega) ((p, st) :: envG) envS (fun | 0 => argS | i + 1 => σ i)
                            (.port n 0 :: eG :: trG) (.port p 2) eG st bodyG
                            ⟨.lam, cut.2.1, by decide⟩ hWalkP2 hEnvP2 hCtx' (by intro h; cases h) hBodySync hBody
                        refine ⟨bodyS, ?_, hBodyOut⟩
                        have hBeta1 : ((Term.app (.lam bodyG) argG).substitute σ).Reduces
                            ((bodyG.substitute (Term.liftSubst σ)).instantiate (argG.substitute σ)) :=
                          .step (.contract _ _) (.refl _)
                        have hBeta2 := reduces_instantiate_arg (bodyG.substitute (Term.liftSubst σ)) hRedArg
                        rw [← instantiate_liftSubst] at hRedBody
                        exact reduces_trans hBeta1 (reduces_trans hBeta2 hRedBody)
                  · simp [classify] at hit
            · -- Surviving node `i ≠ p ∧ i ≠ n`!
              obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire hW.symm)
              have hiLt : i < r.net.nextId := r.net.lt_nextId_of_mem live
              have hLiveS : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have hWS : outG.HasWire eS (.port i slot) := (hSync (.port i slot) hW).1 ⟨hp, hn⟩
              have hKeyEq : kf2 i tag = kf1 i tag := hSurv i tag hiLt hp hn
              have hNextSync : ∀ sNext, ∀ tgt, r.net.HasWire (.port i sNext) tgt →
                  (tgt.away p n → outG.HasWire (.port i sNext) tgt) ∧
                  (tgt = .port n 2 → (Endpoint.port i sNext).away p n ∧ Endpoint.port i sNext = .port i sNext) ∧
                  (tgt = .port p 1 → (Endpoint.port i sNext).away p n ∧ Endpoint.port i sNext = .port i sNext) :=
                fun _ _ hw => ⟨fun hA => beta_retain hw ⟨hp, hn⟩ hA, fun _ => ⟨⟨hp, hn⟩, rfl⟩, fun _ => ⟨⟨hp, hn⟩, rfl⟩⟩
              have hINeN0 : ∀ sNext, Endpoint.port i sNext ≠ .port n 0 := fun _ h => hn (Endpoint.port.inj h).1
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 hW live st] at hit
              cases tag with
              | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
              | frc =>
                rcases slot with _ | s1
                · dsimp only [classify] at hit
                  obtain ⟨uS, hRed, hOut⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                    (.port i 1) (.port i 1) st uG ⟨.frc, live, by decide⟩
                    (.step hWalkG (.unary0 (.inl rfl) hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 1) (hNextSync 1) hit
                  refine ⟨uS, hRed, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                  obtain ⟨f', hHit'⟩ := hOut envOut ren (eS :: trS) st' hEqS
                    (.step hWkS (.unary0 (.inl rfl) hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                  refine ⟨f' + 1, ?_⟩
                  rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']; exact hHit'
                · rcases s1 with _ | _
                  · dsimp only [classify] at hit
                    obtain ⟨uS, hRed, hOut⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                      (.port i 0) (.port i 0) st uG ⟨.frc, live, by decide⟩
                      (.step hWalkG (.unary1 (.inl rfl) hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 0) (hNextSync 0) hit
                    refine ⟨uS, hRed, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                    obtain ⟨f', hHit'⟩ := hOut envOut ren (eS :: trS) st' hEqS
                      (.step hWkS (.unary1 (.inl rfl) hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                    refine ⟨f' + 1, ?_⟩
                    rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']; exact hHit'
                  · simp [classify] at hit
              | nfrcPos =>
                rcases slot with _ | s1
                · dsimp only [classify] at hit
                  obtain ⟨uS, hRed, hOut⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                    (.port i 1) (.port i 1) st uG ⟨.nfrcPos, live, by decide⟩
                    (.step hWalkG (.unary0 (.inr (.inl rfl)) hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 1) (hNextSync 1) hit
                  refine ⟨uS, hRed, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                  obtain ⟨f', hHit'⟩ := hOut envOut ren (eS :: trS) st' hEqS
                    (.step hWkS (.unary0 (.inr (.inl rfl)) hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                  refine ⟨f' + 1, ?_⟩
                  rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']; exact hHit'
                · rcases s1 with _ | _
                  · dsimp only [classify] at hit
                    obtain ⟨uS, hRed, hOut⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                      (.port i 0) (.port i 0) st uG ⟨.nfrcPos, live, by decide⟩
                      (.step hWalkG (.unary1 (.inr (.inl rfl)) hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 0) (hNextSync 0) hit
                    refine ⟨uS, hRed, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                    obtain ⟨f', hHit'⟩ := hOut envOut ren (eS :: trS) st' hEqS
                      (.step hWkS (.unary1 (.inr (.inl rfl)) hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                    refine ⟨f' + 1, ?_⟩
                    rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']; exact hHit'
                  · simp [classify] at hit
              | nfrcNeg =>
                rcases slot with _ | s1
                · dsimp only [classify] at hit
                  obtain ⟨uS, hRed, hOut⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                    (.port i 1) (.port i 1) st uG ⟨.nfrcNeg, live, by decide⟩
                    (.step hWalkG (.unary0 (.inr (.inr rfl)) hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 1) (hNextSync 1) hit
                  refine ⟨uS, hRed, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                  obtain ⟨f', hHit'⟩ := hOut envOut ren (eS :: trS) st' hEqS
                    (.step hWkS (.unary0 (.inr (.inr rfl)) hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                  refine ⟨f' + 1, ?_⟩
                  rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']; exact hHit'
                · rcases s1 with _ | _
                  · dsimp only [classify] at hit
                    obtain ⟨uS, hRed, hOut⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                      (.port i 0) (.port i 0) st uG ⟨.nfrcNeg, live, by decide⟩
                      (.step hWalkG (.unary1 (.inr (.inr rfl)) hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 0) (hNextSync 0) hit
                    refine ⟨uS, hRed, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                    obtain ⟨f', hHit'⟩ := hOut envOut ren (eS :: trS) st' hEqS
                      (.step hWkS (.unary1 (.inr (.inr rfl)) hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                    refine ⟨f' + 1, ?_⟩
                    rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']; exact hHit'
                  · simp [classify] at hit
              | lam =>
                rcases slot with _ | s1
                · dsimp only [classify] at hit
                  obtain ⟨bodyG, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                  obtain ⟨bodyS, hRedB, hOutB⟩ := ih k0 (Nat.lt_succ_self _)
                    ((i, st) :: envG) ((i, st) :: envS) (Term.liftSubst σ) (eG :: trG)
                    (.port i 2) (.port i 2) st bodyG ⟨.lam, live, by decide⟩
                    (.step hWalkG (.lam hW live)) (envOnWalk_lam hWalkG hW hEnvG)
                    (.keep hp hCtx) (hINeN0 2) (hNextSync 2) hB
                  refine ⟨.lam bodyS, reduces_lam hRedB, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                  obtain ⟨f', hHit'⟩ := hOutB ((i, st') :: envOut) (Term.liftRename ren) (eS :: trS) st'
                    hEqS (.step hWkS (.lam hWS hLiveS)) (envOnWalk_lam hWkS hWS hES) (envEmbed_cons hEmb hEqS)
                  refine ⟨f' + 1, ?_⟩
                  rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']
                  dsimp only [classify]; rw [hHit']; rfl
                · rcases s1 with _ | _
                  · dsimp only [classify] at hit
                    cases hPos : maskPositions (fun _ _ => true) envG i st with
                    | nil => rw [hPos] at hit; cases hit
                    | cons idx tl =>
                      cases tl with
                      | cons _ _ => rw [hPos] at hit; cases hit
                      | nil =>
                        rw [hPos] at hit; cases Option.some.inj hit
                        obtain ⟨mst, hAtM, hEqM⟩ := mem_maskPositions.mp (by rw [hPos]; exact List.mem_cons_self)
                        have hEqMS : stackEq mst st = true := by
                          rw [stackEq_iff]; intro kk; exact (stackEqOn_iff _ _ _).mp hEqM kk rfl
                        obtain ⟨r, hAtS, hSig⟩ := betaCtxRel_lookup_ne hCtx hp hAtM
                        refine ⟨.var r, by change (σ idx).Reduces _; rw [hSig]; exact .refl _, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                        obtain ⟨mst', hAtOut, hEqOut⟩ := hEmb r i mst hAtS
                        have hEqFinal : stackEq mst' st' = true :=
                          stackEq_trans (stackEq_symm hEqOut) (stackEq_trans hEqMS hEqS)
                        refine ⟨1, ?_⟩
                        rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']
                        dsimp only [classify]
                        rw [envOnWalk_allTrue_singleton regS hES hAtOut hEqFinal]; rfl
                  · simp [classify] at hit
              | app =>
                rcases slot with _ | s1
                · simp [classify] at hit
                · rcases s1 with _ | s2
                  · simp [classify] at hit
                  · rcases s2 with _ | _
                    · dsimp only [classify] at hit
                      obtain ⟨fnG, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                      obtain ⟨argG, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                      obtain ⟨fnS, hRedF, hOutF⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                        (.port i 0) (.port i 0) st fnG ⟨.app, live, by decide⟩
                        (.step hWalkG (.app0 hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 0) (hNextSync 0) hF
                      obtain ⟨argS, hRedA, hOutA⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                        (.port i 1) (.port i 1) st argG ⟨.app, live, by decide⟩
                        (.step hWalkG (.app1 hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 1) (hNextSync 1) hA
                      refine ⟨.app fnS argS, reduces_app hRedF hRedA, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                      obtain ⟨f₁, hHit₁⟩ := hOutF envOut ren (eS :: trS) st' hEqS
                        (.step hWkS (.app0 hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                      obtain ⟨f₂, hHit₂⟩ := hOutA envOut ren (eS :: trS) st' hEqS
                        (.step hWkS (.app1 hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                      refine ⟨max f₁ f₂ + 1, ?_⟩
                      rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']
                      dsimp only [classify]
                      rw [rawMaskRead_mono hHit₁ (Nat.le_max_left _ _),
                          rawMaskRead_mono hHit₂ (Nat.le_max_right _ _)]; rfl
                    · simp [classify] at hit
              | lapp =>
                rcases slot with _ | _
                · dsimp only [classify] at hit
                  obtain ⟨fnG, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨argG, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                  obtain ⟨fnS, hRedF, hOutF⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                    (.port i 2) (.port i 2) st fnG ⟨.lapp, live, by decide⟩
                    (.step hWalkG (.lapp2 hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 2) (hNextSync 2) hF
                  obtain ⟨argS, hRedA, hOutA⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                    (.port i 1) (.port i 1) st argG ⟨.lapp, live, by decide⟩
                    (.step hWalkG (.lapp1 hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 1) (hNextSync 1) hA
                  refine ⟨.app fnS argS, reduces_app hRedF hRedA, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                  obtain ⟨f₁, hHit₁⟩ := hOutF envOut ren (eS :: trS) st' hEqS
                    (.step hWkS (.lapp2 hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                  obtain ⟨f₂, hHit₂⟩ := hOutA envOut ren (eS :: trS) st' hEqS
                    (.step hWkS (.lapp1 hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                  refine ⟨max f₁ f₂ + 1, ?_⟩
                  rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']
                  dsimp only [classify]
                  rw [rawMaskRead_mono hHit₁ (Nat.le_max_left _ _),
                      rawMaskRead_mono hHit₂ (Nat.le_max_right _ _)]; rfl
                · simp [classify] at hit
              | dupNeg =>
                rcases slot with _ | s1
                · simp at hit
                · rcases s1 with _ | s2
                  · simp only [beq_self_eq_true, ↓reduceIte] at hit
                    obtain ⟨uS, hRed, hOut⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                      (.port i 0) (.port i 0) (lPush (kf1 i .dupNeg) false st) uG ⟨.dupNeg, live, by decide⟩
                      (.step hWalkG (.dupNeg false hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 0) (hNextSync 0) hit
                    refine ⟨uS, hRed, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                    have hPushEq : stackEq (lPush (kf1 i .dupNeg) false st) (lPush (kf2 i .dupNeg) false st') = true := by
                      rw [hKeyEq, stackEq_iff]; intro l; rw [lGet_lPush, lGet_lPush]
                      split <;> simp [(stackEq_iff _ _).mp hEqS]
                    obtain ⟨f', hHit'⟩ := hOut envOut ren (eS :: trS) (lPush (kf2 i .dupNeg) false st') hPushEq
                      (.step hWkS (.dupNeg false hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                    refine ⟨f' + 1, ?_⟩
                    rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']
                    simpa only [beq_self_eq_true, ↓reduceIte] using hHit'
                  · rcases s2 with _ | _
                    · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                      obtain ⟨uS, hRed, hOut⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                        (.port i 0) (.port i 0) (lPush (kf1 i .dupNeg) true st) uG ⟨.dupNeg, live, by decide⟩
                        (.step hWalkG (.dupNeg true hW live)) (envOnWalk_step eG hEnvG) hCtx (hINeN0 0) (hNextSync 0) hit
                      refine ⟨uS, hRed, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                      have hPushEq : stackEq (lPush (kf1 i .dupNeg) true st) (lPush (kf2 i .dupNeg) true st') = true := by
                        rw [hKeyEq, stackEq_iff]; intro l; rw [lGet_lPush, lGet_lPush]
                        split <;> simp [(stackEq_iff _ _).mp hEqS]
                      obtain ⟨f', hHit'⟩ := hOut envOut ren (eS :: trS) (lPush (kf2 i .dupNeg) true st') hPushEq
                        (.step hWkS (.dupNeg true hWS hLiveS)) (envOnWalk_step eS hES) hEmb
                      refine ⟨f' + 1, ?_⟩
                      rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']
                      simpa only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] using hHit'
                    · simp at hit
              | dupPos =>
                rcases slot with _ | _
                · simp only [beq_self_eq_true, ↓reduceIte] at hit
                  unfold lPop at hit
                  cases hTop : lGet st (kf1 i .dupPos) with
                  | nil => simp [hTop] at hit
                  | cons bit tl =>
                    simp only [hTop] at hit
                    obtain ⟨uS, hRed, hOut⟩ := ih k0 (Nat.lt_succ_self _) envG envS σ (eG :: trG)
                      (.port i (if bit then 2 else 1)) (.port i (if bit then 2 else 1))
                      (lSet st (kf1 i .dupPos) tl) uG ⟨.dupPos, live, by cases bit <;> decide⟩
                      (by cases bit
                          · exact .step hWalkG (.dupPos1 hW live hTop)
                          · exact .step hWalkG (.dupPos2 hW live hTop))
                      (envOnWalk_step eG hEnvG) hCtx (hINeN0 _) (hNextSync _) hit
                    refine ⟨uS, hRed, fun envOut ren trS st' hEqS hWkS hES hEmb => ?_⟩
                    have hTop' : lGet st' (kf2 i .dupPos) = bit :: tl := by
                      rw [hKeyEq, ← (stackEq_iff _ _).mp hEqS, hTop]
                    have hPopEq : stackEq (lSet st (kf1 i .dupPos) tl) (lSet st' (kf2 i .dupPos) tl) = true := by
                      rw [hKeyEq, stackEq_iff]; intro l; rw [lGet_lSet, lGet_lSet]
                      split <;> simp [(stackEq_iff _ _).mp hEqS]
                    obtain ⟨f', hHit'⟩ := hOut envOut ren (eS :: trS) (lSet st' (kf2 i .dupPos) tl) hPopEq
                      (by cases bit
                          · exact .step hWkS (.dupPos1 hWS hLiveS hTop')
                          · exact .step hWkS (.dupPos2 hWS hLiveS hTop'))
                      (envOnWalk_step eS hES) hEmb
                    refine ⟨f' + 1, ?_⟩
                    rw [rawMaskRead_succ, stackMove_of_wire regS kf2 hWS hLiveS st']
                    simp only [beq_self_eq_true, ↓reduceIte, lPop, hTop']
                    exact hHit'
                · simp at hit

end UnconditionalAllTrueBeta

/-! ### 1.5 Unconditional Per-Key `LAM × DUP-` Preservation (ZERO `NoAmbientPopInBody`!) -/

section PerKeyLambdaCopy

private def lamDupPatch : Net Tag := (nativeRhs false .lam .dupNeg).getD ⟨[], []⟩
private theorem lamDup_native_patch (choice : Bool) :
    nativeRhs choice .lam .dupNeg = some lamDupPatch := by cases choice <;> rfl

private def lamDupRt (p n bound : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i == p then
      if s == 1 then some (.port (bound + 2) 0)
      else if s == 2 then some (.port (bound + 3) 0)
      else none
    else if i == n then
      if s == 1 then some (.port bound 0)
      else if s == 2 then some (.port (bound + 1) 0)
      else none
    else some (.port i s)

private theorem lamDup_wires {g : Net Tag} {p n : Nat}
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n .lam .dupNeg) (u v : Endpoint) :
    (contract nativeSignature g p n .lam .dupNeg lamDupPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ lamDupRt p n g.nextId e = some u ∧ lamDupRt p n g.nextId d = some v) ∨
      (((u, v) ∈ [(.port g.nextId 1, .port (g.nextId + 2) 1),
                  (.port g.nextId 2, .port (g.nextId + 3) 1),
                  (.port (g.nextId + 1) 1, .port (g.nextId + 2) 2),
                  (.port (g.nextId + 1) 2, .port (g.nextId + 3) 2)]) ∨
       ((v, u) ∈ [(.port g.nextId 1, .port (g.nextId + 2) 1),
                  (.port g.nextId 2, .port (g.nextId + 3) 1),
                  (.port (g.nextId + 1) 1, .port (g.nextId + 2) 2),
                  (.port (g.nextId + 1) 2, .port (g.nextId + 3) 2)])) := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug :=
    [(0, .port (b + 2) 0), (1, .port (b + 3) 0), (2, .port b 0), (3, .port (b + 1) 0)]
  let intern : List Wire :=
    [(.port b 1, .port (b + 2) 1), (.port b 2, .port (b + 3) 1),
     (.port (b + 1) 1, .port (b + 2) 2), (.port (b + 1) 2, .port (b + 3) 2)]
  have hCong : FanNativeWires.Cong
      (lamDupPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.socket 2, .outer (.port (b + 0) 0)),
       FanNativeWires.pack (.socket 3, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 0, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 3) 0)),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 2) 1)),
       FanNativeWires.pack (.outer (.port (b + 0) 2), .outer (.port (b + 3) 1)),
       FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2)),
       FanNativeWires.pack (.outer (.port (b + 1) 2), .outer (.port (b + 3) 2))]
      [FanNativeWires.pack (.socket 0, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 3) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port b 0)),
       FanNativeWires.pack (.socket 3, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 2) 1)),
       FanNativeWires.pack (.outer (.port b 2), .outer (.port (b + 3) 1)),
       FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2)),
       FanNativeWires.pack (.outer (.port (b + 1) 2), .outer (.port (b + 3) 2))]
    simp only [Nat.add_zero]
    have h4 : ∀ (x₀ x₁ x₂ x₃ : FanNativeWires.EdgeClass) (tl : List FanNativeWires.EdgeClass),
        List.Perm (x₂ :: x₃ :: x₀ :: x₁ :: tl) (x₀ :: x₁ :: x₂ :: x₃ :: tl) := fun x₀ x₁ x₂ x₃ tl => by
      have p1 : List.Perm (x₂ :: x₃ :: x₀ :: x₁ :: tl) (x₀ :: x₂ :: x₃ :: x₁ :: tl) :=
        (List.Perm.cons x₂ (List.Perm.swap x₀ x₃ _)).trans (List.Perm.swap x₀ x₂ _)
      have p2 : List.Perm (x₂ :: x₃ :: x₁ :: tl) (x₁ :: x₂ :: x₃ :: tl) :=
        (List.Perm.cons x₂ (List.Perm.swap x₁ x₃ _)).trans (List.Perm.swap x₁ x₂ _)
      exact p1.trans (List.Perm.cons x₀ p2)
    exact h4 _ _ _ _ _
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.lam.aux.length e).map (FanNativeWires.plugAll ps) =
      (lamDupRt p n b e).map ContractWire.Joint.outer := by
    intro e he
    cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i
        have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ | _ <;> first | omega |
          simp [ContractWire.oldEnd, lamDupRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i
          have hle : s ≤ 2 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega |
            simp [ContractWire.oldEnd, Tag.aux, lamDupRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, lamDupRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  exact pendant_wire_iff reg cut ps intern rfl hCong (lamDupRt p n b) hRt u v

/-- Remap mask on `LAM × DUP-`: copies `bd` and `bd + 1` inherit the mask of `p`. -/
def dupLamMask [DecidableEq K] (mask : Nat → K → Bool) (p bd : Nat) : Nat → K → Bool :=
  fun m k => if m = bd ∨ m = bd + 1 then mask p k else mask m k

private inductive LamDupEnvRel [DecidableEq K] (p bd : Nat) (kN : K) :
    List (Nat × FanStack K) → List (Nat × FanStack K) → Prop where
  | nil : LamDupEnvRel p bd kN [] []
  | other {m mst e1 e2} : m < bd → m ≠ p →
      LamDupEnvRel p bd kN e1 e2 →
      LamDupEnvRel p bd kN ((m, mst) :: e1) ((m, mst) :: e2)
  | copy {c : Bool} {st e1 e2} :
      LamDupEnvRel p bd kN e1 e2 →
      LamDupEnvRel p bd kN ((p, lPush kN c st) :: e1) ((bd + c.toNat, st) :: e2)

private theorem lamDup_positions_other [DecidableEq K] {mask : Nat → K → Bool}
    {p bd i : Nat} {kN : K} {e1 e2 : List (Nat × FanStack K)} {st : FanStack K}
    (hRel : LamDupEnvRel p bd kN e1 e2) (hiLt : i < bd) (hip : i ≠ p) :
    maskPositions (dupLamMask mask p bd) e2 i st = maskPositions mask e1 i st := by
  have hMaskEq : dupLamMask mask p bd i = mask i := by
    funext k; unfold dupLamMask; simp [Nat.ne_of_lt hiLt, show i ≠ bd + 1 by omega]
  unfold maskPositions; rw [hMaskEq]
  suffices ∀ idx,
      (e2.zipIdx idx).filterMap (fun ((x, xst), q) => if x == i && stackEqOn (mask i) xst st then some q else none) =
      (e1.zipIdx idx).filterMap (fun ((x, xst), q) => if x == i && stackEqOn (mask i) xst st then some q else none) from
    this 0
  induction hRel with
  | nil => intro _; rfl
  | other _ _ _ ih =>
    intro idx; simp only [List.zipIdx_cons, List.filterMap_cons, ih (idx + 1)]
  | @copy c _ _ _ _ ih =>
    intro idx; simp only [List.zipIdx_cons, List.filterMap_cons]
    have h1 : (bd + c.toNat == i) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h2 : (p == i) = false := beq_eq_false_iff_ne.mpr hip.symm
    simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih (idx + 1)]

private theorem lamDup_positions_copy [DecidableEq K] {mask : Nat → K → Bool}
    {p bd : Nat} {kN : K} {c : Bool} {tl : List Bool} {e1 e2 : List (Nat × FanStack K)} {st : FanStack K}
    (hRel : LamDupEnvRel p bd kN e1 e2) (hMask : mask p kN = true) (hTop : lGet st kN = c :: tl) :
    maskPositions (dupLamMask mask p bd) e2 (bd + c.toNat) (lSet st kN tl) =
      maskPositions mask e1 p st := by
  have hMaskEq : dupLamMask mask p bd (bd + c.toNat) = mask p := by
    funext k; unfold dupLamMask; cases c <;> simp
  unfold maskPositions; rw [hMaskEq]
  suffices ∀ idx,
      (e2.zipIdx idx).filterMap
        (fun ((x, xst), q) => if x == bd + c.toNat && stackEqOn (mask p) xst (lSet st kN tl) then some q else none) =
      (e1.zipIdx idx).filterMap
        (fun ((x, xst), q) => if x == p && stackEqOn (mask p) xst st then some q else none) from
    this 0
  induction hRel with
  | nil => intro _; rfl
  | @other m _ _ _ hmLt hmp _ ih =>
    intro idx; simp only [List.zipIdx_cons, List.filterMap_cons]
    have h1 : (m == bd + c.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h2 : (m == p) = false := beq_eq_false_iff_ne.mpr hmp
    simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih (idx + 1)]
  | @copy c' st' _ _ _ ih =>
    intro idx; simp only [List.zipIdx_cons, List.filterMap_cons]
    by_cases hcc : c' = c
    · subst hcc
      have hCond : stackEqOn (mask p) st' (lSet st kN tl) = stackEqOn (mask p) (lPush kN c' st') st := by
        apply Bool.eq_iff_iff.mpr
        rw [stackEqOn_iff, stackEqOn_iff]
        constructor
        · intro h k hk
          by_cases hkk : k = kN
          · subst k; rw [lGet_lPush, if_pos rfl, hTop]; exact congrArg (c' :: ·) (by simpa [lGet_lSet] using h kN hk)
          · rw [lGet_lPush, if_neg hkk]; simpa [lGet_lSet, hkk] using h k hk
        · intro h k hk
          by_cases hkk : k = kN
          · subst k; rw [lGet_lSet, if_pos rfl]
            have hK := h kN hk; rw [lGet_lPush, if_pos rfl, hTop] at hK
            exact (List.cons.inj hK).2
          · rw [lGet_lSet, if_neg hkk]; simpa [lGet_lPush, hkk] using h k hk
      simp only [beq_self_eq_true, Bool.true_and, hCond, ih (idx + 1)]
    · have h1 : (bd + c'.toNat == bd + c.toNat) = false := by
        apply beq_eq_false_iff_ne.mpr; cases c' <;> cases c <;> simp_all
      have h2 : stackEqOn (mask p) (lPush kN c' st') st = false := by
        cases hB : stackEqOn (mask p) (lPush kN c' st') st with
        | false => rfl
        | true =>
          have hK := (stackEqOn_iff _ _ _).mp hB kN hMask
          rw [lGet_lPush, if_pos rfl, hTop] at hK
          exact (hcc (List.cons.inj hK).1).elim
      simp only [h1, h2, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih (idx + 1)]

/-- **UNCONDITIONAL Per-Key `LAM × DUP-` Preservation (`step_mask_lambdaCopy`)**:
    ZERO `NoAmbientPopInBody`! ZERO `noRootDupPos`! Works even on non-affine lambdas with live
    `.dupPos` fans inside their bodies, requiring ONLY the single key bit
    `mask f.positiveId (labelKey r f.negativeId .dupNeg) = true`! -/
theorem step_mask_lambdaCopy
    {mask : Nat → Option ForkKey → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r s : RefState} {f : Frame}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hAct : f.action = lambdaCopy)
    (hKeyOn : mask f.positiveId (labelKey r f.negativeId .dupNeg) = true)
    (input : maskReadWith mask r v) :
    maskReadWith (dupLamMask mask f.positiveId r.net.nextId) s v := by
  have wf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed wf
  have wfS := fire.wellFormed wf
  have after := Regular.of_wellFormed wfS
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupPos = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by simp)
      (congrArg Action.negative hAct) rfl (lamDup_native_patch false) (by decide)
  have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by simp)
      (congrArg Action.negative hAct) rfl (lamDup_native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lamDup_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .lam .dupNeg lamDupPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .lam .dupNeg :: r.past⟩
    let kN := kf1 n .dupNeg
    let mask' := dupLamMask mask p bd
    have hMove : ∀ {e d u v}, r.net.HasWire e d → lamDupRt p n bd e = some u →
        lamDupRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (lamDup_wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBornLam : ∀ c : Bool, (bd + c.toNat, Tag.lam) ∈ outG.nodes := fun c =>
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
        (by cases c <;> decide : (c.toNat, Tag.lam) ∈ lamDupPatch.nodes))
    have hBornPos : (bd + 2, Tag.dupPos) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
        (by decide : (2, Tag.dupPos) ∈ lamDupPatch.nodes))
    have hBornNeg : (bd + 3, Tag.dupNeg) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
        (by decide : (3, Tag.dupNeg) ∈ lamDupPatch.nodes))
    have hWBind : ∀ c : Bool, outG.HasWire (.port (bd + c.toNat) 1) (.port (bd + 2) (c.toNat + 1)) := by
      intro c; cases c
      · exact (lamDup_wires reg cut _ _).mpr (.inr (.inl List.mem_cons_self))
      · exact (lamDup_wires reg cut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hWBody : ∀ c : Bool, outG.HasWire (.port (bd + c.toNat) 2) (.port (bd + 3) (c.toNat + 1)) := by
      intro c; cases c
      · exact (lamDup_wires reg cut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact (lamDup_wires reg cut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨2 * fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (e1 e2 : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        LamDupEnvRel p bd kN e1 e2 → RawSocket r.net e → lamDupRt p n bd e = some z →
        rawMaskRead mask r.net kf1 k e1 st e = some u →
        rawMaskRead mask' outG kf2 (2 * k) e2 st z = some u from
      hGen fuel [] [] [] (.pin 0) (.pin 0) v .nil rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro e1 e2 st e z u hRel hValid hTr hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨tgt, hW⟩ := RootComponentProjection.connected wf hValid
        cases tgt with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg hW] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg hW.symm cut.2.2.2.2.2
              simp [eq, lamDupRt, cut.1.symm] at hTr
            obtain ⟨c, rfl⟩ := aux_of reg cut.2.1 hW nz
            cases c with
            | true =>
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 hW cut.2.1 st] at hit
              simp [classify] at hit
            | false =>
              -- Binder hit on `p.1`! `mask p kN = true` forces `lGet st kN = bit :: tl`!
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 hW cut.2.1 st] at hit
              simp only [Bool.toNat_false, Nat.zero_add, classify] at hit
              cases hPos : maskPositions mask e1 p st with
              | nil => rw [hPos] at hit; cases hit
              | cons idx tl0 =>
                cases tl0 with
                | cons _ _ => rw [hPos] at hit; cases hit
                | nil =>
                  obtain ⟨pst, hAt, hEqOn⟩ := mem_maskPositions.mp (by rw [hPos]; exact List.mem_cons_self)
                  -- Extract `bit` and `tl` from `LamDupEnvRel`: entry `idx` in `e1` MUST be `(p, lPush kN bit st0)`!
                  have hEntryP : ∃ bit st0, pst = lPush kN bit st0 := by
                    clear hPos hit hEqOn
                    induction hRel generalizing idx with
                    | nil => cases hAt
                    | other _ hmp _ ihR =>
                      cases idx with
                      | zero => cases Option.some.inj hAt; exact (hmp rfl).elim
                      | succ idx' => exact ihR idx' hAt
                    | @copy bit st0 _ _ _ ihR =>
                      cases idx with
                      | zero => cases Option.some.inj hAt; exact ⟨bit, st0, rfl⟩
                      | succ idx' => exact ihR idx' hAt
                  obtain ⟨bit, st0, rfl⟩ := hEntryP
                  have hKeyOnP : mask p kN = true := hKeyOn
                  have hK2' : kf2 (bd + 2) .dupPos = kN := hK2
                  have hTop : lGet st kN = bit :: lGet st0 kN := by
                    have hEqK := (stackEqOn_iff _ _ _).mp hEqOn kN hKeyOnP
                    rw [lGet_lPush, if_pos rfl] at hEqK; exact hEqK.symm
                  have wNew : outG.HasWire z (.port (bd + 2) 0) :=
                    hMove hW hTr (by simp [lamDupRt])
                  have hFuelEq : 2 * (k0 + 1) = (2 * k0) + 1 + 1 := by omega
                  rw [hFuelEq, rawMaskRead_succ, stackMove_of_wire after kf2 wNew hBornPos st]
                  simp only [beq_self_eq_true, ↓reduceIte, lPop, hK2', hTop]
                  have hPortEq : (if bit = true then 2 else 1) = bit.toNat + 1 := by cases bit <;> rfl
                  rw [hPortEq, rawMaskRead_succ, stackMove_of_wire after kf2 (hWBind bit).symm (hBornLam bit) _]
                  dsimp only [classify]
                  rw [lamDup_positions_copy hRel hKeyOnP hTop]
                  exact hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg hW.symm cut.2.2.2.2.2.symm
                simp [eq, lamDupRt] at hTr
              obtain ⟨c, rfl⟩ := aux_of reg cut.2.2.1 hW nz
              have hOld1 : stackMove r.net kf1 e st = (.follow (.port n 0), lPush kN c st) := by
                rw [stackMove_of_wire reg kf1 hW cut.2.2.1 st]; cases c <;> rfl
              rw [rawMaskRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _] at hit
                dsimp only [classify] at hit
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                have wNew : outG.HasWire z (.port (bd + c.toNat) 0) :=
                  hMove hW hTr (by cases c <;> simp [lamDupRt, cut.1.symm])
                have hFuelEq : 2 * (k1 + 1 + 1) = (2 * k1 + 2) + 1 + 1 := by omega
                rw [hFuelEq, rawMaskRead_succ, stackMove_of_wire after kf2 wNew (hBornLam c) st]
                dsimp only [classify]
                have hBody' : rawMaskRead mask' outG kf2 (2 * k1 + 1)
                    ((bd + c.toNat, st) :: e2) st (.port (bd + c.toNat) 2) = some body := by
                  rw [rawMaskRead_succ, stackMove_of_wire after kf2 (hWBody c) hBornNeg st]
                  have hK3' : kf2 (bd + 3) .dupNeg = kN := hK3
                  have hMoveNeg : (if c.toNat + 1 == 1 then (Readback.View.follow (.port (bd + 3) 0), lPush (kf2 (bd + 3) .dupNeg) false st)
                      else if c.toNat + 1 == 2 then (.follow (.port (bd + 3) 0), lPush (kf2 (bd + 3) .dupNeg) true st)
                      else (.stuck, st)) = (.follow (.port (bd + 3) 0), lPush kN c st) := by
                    rw [hK3']; cases c <;> simp
                  rw [hMoveNeg]; dsimp only
                  exact ih k1 (by omega) ((p, lPush kN c st) :: e1) ((bd + c.toNat, st) :: e2)
                    (lPush kN c st) (.port p 2) (.port (bd + 3) 0) body
                    (.copy hRel) ⟨.lam, cut.2.1, by decide⟩ (by simp [lamDupRt]) hB
                rw [rawMaskRead_mono hBody' (by omega)]; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire hW.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) := hMove hW hTr (by simp [lamDupRt, hp, hn])
              have hFuelEq : 2 * (k0 + 1) = (2 * k0 + 1) + 1 := by omega
              rw [hFuelEq]
              refine mask_surviving_dispatch reg after hW w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro sNext hTag hCase h
                have hle : sNext ≤ tag.aux.length := by
                  rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
                exact rawMaskRead_mono
                  (ih k0 (Nat.lt_succ_self _) e1 e2 st (.port i sNext) (.port i sNext) u hRel
                    ⟨tag, live, hle⟩ (by simp [lamDupRt, hp, hn]) h) (by omega)
              · intro hTag _ body hB; subst hTag
                exact rawMaskRead_mono
                  (ih k0 (Nat.lt_succ_self _) ((i, st) :: e1) ((i, st) :: e2) st (.port i 2) (.port i 2) body
                    (.other hiLt hp hRel) ⟨.lam, live, by decide⟩ (by simp [lamDupRt, hp, hn]) hB) (by omega)
              · intro _ _; exact lamDup_positions_other hRel hiLt hp
              · intro hTag _ fn arg hF hA; subst hTag
                exact ⟨rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) e1 e2 st (.port i 0) (.port i 0) fn hRel
                         ⟨.app, live, by decide⟩ (by simp [lamDupRt, hp, hn]) hF) (by omega),
                       rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) e1 e2 st (.port i 1) (.port i 1) arg hRel
                         ⟨.app, live, by decide⟩ (by simp [lamDupRt, hp, hn]) hA) (by omega)⟩
              · intro hTag _ fn arg hF hA; subst hTag
                exact ⟨rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) e1 e2 st (.port i 2) (.port i 2) fn hRel
                         ⟨.lapp, live, by decide⟩ (by simp [lamDupRt, hp, hn]) hF) (by omega),
                       rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) e1 e2 st (.port i 1) (.port i 1) arg hRel
                         ⟨.lapp, live, by decide⟩ (by simp [lamDupRt, hp, hn]) hA) (by omega)⟩
              · intro hTag b _ h; subst hTag
                exact rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) e1 e2 _ (.port i 0) (.port i 0) u hRel
                  ⟨.dupNeg, live, by decide⟩ (by simp [lamDupRt, hp, hn]) h) (by omega)
              · intro hTag _ b tl hTop h; subst hTag
                exact ⟨tl, hTop, rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) e1 e2 _
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u hRel
                  ⟨.dupPos, live, by cases b <;> decide⟩ (by simp [lamDupRt, hp, hn]) h) (by omega)⟩

/-- Immediate unconditional `allTrue` `LAM × DUP-` corollary (ZERO side conditions)! -/
theorem step_allTrue_lambdaCopy_unconditional
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r s : RefState} {f : Frame}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (hAct : f.action = lambdaCopy)
    (input : stackReadWith (fun _ => true) r v) :
    stackReadWith (fun _ => true) s v := by
  have h := step_mask_lambdaCopy (mask := fun _ _ => true) ct pre fire hAct rfl input
  obtain ⟨fuel, hit⟩ := h
  refine ⟨fuel, ?_⟩
  rw [← rawMaskRead_ext (m₁ := dupLamMask (fun _ _ => true) f.positiveId r.net.nextId)
    (m₂ := fun _ _ => true) (fun m k => by simp [dupLamMask])]
  exact hit

end PerKeyLambdaCopy

/-! ### 1.6 Remaining 24 Native Rules for Per-Key `rawMaskRead` & Master 26/26 `allTrue` Closure -/

section Remaining24RulesAndMasterAll26

/-- All 9 eraser rules (`ERA+ × b`, `a × ERA-`) preserve `maskReadWith mask` at exact fuel! -/
theorem step_eraser_maskRead {mask : Nat → Option ForkKey → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (erase : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg)
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    change a = .eraPos ∨ b = .eraNeg at erase
    let outG := contract nativeSignature r.net p n a b rhs
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n a b :: r.past⟩
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e : Endpoint) (u : Term),
        (∀ x ∈ env, x.1 ≠ p ∧ x.1 ≠ n) → RawSocket r.net e → e.away p n →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead mask outG kf2 k env st e = some u from
      hGen fuel [] [] (.pin 0) v (fun _ hm => nomatch hm) rfl trivial hit
    have deadPrincipal : ∀ (m eId : Nat) (eTag : Tag),
        r.net.HasWire (.port m 0) (.port eId 0) → (eId, eTag) ∈ r.net.nodes →
        (eTag = .eraPos ∨ eTag = .eraNeg) →
        ∀ k env st, rawMaskRead mask r.net kf1 k env st (.port m 0) = none := by
      intro m eId eTag hw hmem hEra k env st
      cases k with
      | zero => rfl
      | succ k' =>
        rw [rawMaskRead_succ, stackMove_of_wire reg kf1 hw hmem st]
        rcases hEra with rfl | rfl <;> rfl
    have deadPartner : ∀ (m eId : Nat) (mTag eTag : Tag) (slot : Nat) (e : Endpoint),
        r.net.HasWire e (.port m slot) → (m, mTag) ∈ r.net.nodes →
        r.net.HasWire (.port m 0) (.port eId 0) → (eId, eTag) ∈ r.net.nodes →
        (eTag = .eraPos ∨ eTag = .eraNeg) →
        ∀ k env st u, (∀ x ∈ env, x.1 ≠ m) → slot ≠ 0 →
        rawMaskRead mask r.net kf1 (k + 1) env st e = some u → False := by
      intro m eId mTag eTag slot e hw hM hPrinc hE hEra k env st u hEnv hnz hHit
      rw [rawMaskRead_succ, stackMove_of_wire reg kf1 hw hM st] at hHit
      cases mTag with
      | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hHit
      | dupPos => simp [beq_eq_false_iff_ne.mpr hnz] at hHit
      | dupNeg =>
        rcases slot with _ | s1
        · exact hnz rfl
        · rcases s1 with _ | s2
          · simp only [beq_self_eq_true, ↓reduceIte] at hHit
            rw [deadPrincipal m eId eTag hPrinc hE hEra] at hHit; cases hHit
          · rcases s2 with _ | _
            · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hHit
              rw [deadPrincipal m eId eTag hPrinc hE hEra] at hHit; cases hHit
            · simp at hHit
      | frc | nfrcPos | nfrcNeg =>
        rcases slot with _ | s1
        · exact hnz rfl
        · rcases s1 with _ | _
          · simp only [classify] at hHit
            rw [deadPrincipal m eId eTag hPrinc hE hEra] at hHit; cases hHit
          · simp [classify] at hHit
      | lapp =>
        rcases slot with _ | _
        · exact hnz rfl
        · simp [classify] at hHit
      | app =>
        rcases slot with _ | s1
        · exact hnz rfl
        · rcases s1 with _ | s2
          · simp [classify] at hHit
          · rcases s2 with _ | _
            · dsimp only [classify] at hHit
              rw [deadPrincipal m eId eTag hPrinc hE hEra] at hHit; cases hHit
            · simp [classify] at hHit
      | lam =>
        rcases slot with _ | s1
        · exact hnz rfl
        · rcases s1 with _ | _
          · dsimp only [classify] at hHit
            cases hp : maskPositions mask env m st with
            | nil => rw [hp] at hHit; cases hHit
            | cons idx tl =>
              cases tl with
              | cons _ _ => rw [hp] at hHit; cases hHit
              | nil =>
                obtain ⟨xst, hAt, _⟩ := mem_maskPositions.mp (by rw [hp]; exact List.mem_cons_self)
                exact hEnv (m, xst) (List.mem_of_getElem? hAt) rfl
          · simp [classify] at hHit
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _ h; cases h
    | succ k ih =>
      intro env st e u hEnv valid he hit
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
            rw [eq] at he; exact he.2 rfl
          rcases erase with rfl | rfl
          · rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
          · exact (deadPartner p n a .eraNeg slot e w cut.2.1 cut.2.2.2.2.2 cut.2.2.1 (.inr rfl)
              k env st u (fun x hx => (hEnv x hx).1) nz hit).elim
        · by_cases hn : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              rw [eq] at he; exact he.1 rfl
            rcases erase with rfl | rfl
            · exact (deadPartner n p b .eraPos slot e w cut.2.2.1 cut.2.2.2.2.2.symm cut.2.1 (.inl rfl)
                k env st u (fun x hx => (hEnv x hx).2) nz hit).elim
            · rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
              rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hiLt : i < r.net.nextId := r.net.lt_nextId_of_mem live
            have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
            have w₂ : outG.HasWire e (.port i slot) :=
              w.elim (fun m => .inl (contract_retains_wire m he ⟨hp, hn⟩))
                (fun m => .inr (contract_retains_wire m ⟨hp, hn⟩ he))
            refine mask_surviving_dispatch reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro sNext hTag hCase h
              have hle : sNext ≤ tag.aux.length := by
                rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
              exact ih env st (.port i sNext) u hEnv ⟨tag, live, hle⟩ ⟨hp, hn⟩ h
            · intro hTag _ body hB; subst hTag
              have hEnv' : ∀ x ∈ (i, st) :: env, x.1 ≠ p ∧ x.1 ≠ n := fun x hx =>
                (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨hp, hn⟩) (hEnv x)
              exact ih ((i, st) :: env) st (.port i 2) body hEnv' ⟨.lam, live, by decide⟩ ⟨hp, hn⟩ hB
            · intro _ _; rfl
            · intro hTag _ fn arg hF hA; subst hTag
              exact ⟨ih env st (.port i 0) fn hEnv ⟨.app, live, by decide⟩ ⟨hp, hn⟩ hF,
                     ih env st (.port i 1) arg hEnv ⟨.app, live, by decide⟩ ⟨hp, hn⟩ hA⟩
            · intro hTag _ fn arg hF hA; subst hTag
              exact ⟨ih env st (.port i 2) fn hEnv ⟨.lapp, live, by decide⟩ ⟨hp, hn⟩ hF,
                     ih env st (.port i 1) arg hEnv ⟨.lapp, live, by decide⟩ ⟨hp, hn⟩ hA⟩
            · intro hTag b' _ h; subst hTag
              exact ih env _ (.port i 0) u hEnv ⟨.dupNeg, live, by decide⟩ ⟨hp, hn⟩ h
            · intro hTag _ b' tl hTop h; subst hTag
              exact ⟨tl, hTop, ih env _ (.port i (if b' then 2 else 1)) u hEnv
                ⟨.dupPos, live, by cases b' <;> decide⟩ ⟨hp, hn⟩ h⟩

/-- Any step off the root component preserves `maskReadWith mask` at exact fuel! -/
theorem step_outside_maskRead {mask : Nat → Option ForkKey → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (off : f.positiveId ∉ RootComponentProjection.names r.net)
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    change p ∉ RootComponentProjection.names r.net at off
    have offN : n ∉ RootComponentProjection.names r.net := by
      intro hInN
      have hm : Readback.mate r.net (.port n 0) = some (.port p 0) :=
        ReadbackSockets.mate_of_wire reg cut.2.2.2.2.2.symm
      exact off (RootComponentProjection.target_visible wf (e := .port n 0) ⟨hInN, Nat.zero_le _⟩ hm).1
    let outG := contract nativeSignature r.net p n a b rhs
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n a b :: r.past⟩
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e : Endpoint) (u : Term),
        Visible r.net e →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead mask outG kf2 k env st e = some u from
      hGen fuel [] [] (.pin 0) v rfl hit
    intro k
    induction k with
    | zero => intro _ _ _ _ _ h; cases h
    | succ k ih =>
      intro env st e u vis hit
      have heAway : e.away p n := by
        cases e with
        | pin _ => trivial
        | port j _ => exact ⟨fun h => off (h ▸ vis.1), fun h => offN (h ▸ vis.1)⟩
      cases hm : Readback.mate r.net e with
      | none => rw [rawMaskRead_succ] at hit; simp [stackMove, hm] at hit
      | some target =>
        have w : r.net.HasWire e target := PassiveReadNormal.mate_wire hm
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, hm] at hit
        | port i slot =>
          obtain ⟨hInI, _⟩ := RootComponentProjection.target_visible wf vis hm
          have hp : i ≠ p := fun h => off (h ▸ hInI)
          have hn : i ≠ n := fun h => offN (h ▸ hInI)
          obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
          have hiLt : i < r.net.nextId := r.net.lt_nextId_of_mem live
          have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
          have w₂ : outG.HasWire e (.port i slot) :=
            w.elim (fun m => .inl (contract_retains_wire m heAway ⟨hp, hn⟩))
              (fun m => .inr (contract_retains_wire m ⟨hp, hn⟩ heAway))
          refine mask_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
          intro sNext env' st' u' hle h
          exact ih env' st' (.port i sNext) u' ⟨hInI, by
            have hAux : tag.aux.length ≤ 2 := by cases tag <;> decide
            omega⟩ h

/-- Matching fan annihilation (`DUP+ × DUP-`, `same = true`, `kP = kN`) preserves `maskReadWith mask`! -/
private def annPatch : Net Tag := (nativeRhs true .dupPos .dupNeg).getD ⟨[], []⟩
private theorem ann_native_patch : nativeRhs true .dupPos .dupNeg = some annPatch := rfl
private theorem ann_typed : ValidRHS nativeSignature .dupPos .dupNeg annPatch :=
  nativeRhs_valid .dupPos .dupNeg true annPatch ann_native_patch
private abbrev annOutput (g : Net Tag) (p n : Nat) :=
  contract nativeSignature g p n .dupPos .dupNeg annPatch

private theorem ann_old_outer {p n : Nat} {e : Endpoint} (he : e.away p n) :
    ContractWire.oldEnd p n 2 e = some (.outer e) := by
  cases e with | pin => rfl | port m k => simp [ContractWire.oldEnd, he.1, he.2]

private theorem ann_frameWalk {g : Net Tag} {p n : Nat} {x y : Endpoint} {u v : ContractWire.Joint}
    (hw : g.HasWire x y) (hx : ContractWire.oldEnd p n 2 x = some u) (hy : ContractWire.oldEnd p n 2 y = some v) :
    ContractWire.Connectivity.Walk
      (ContractWirePath.staged nativeSignature g p n .dupPos annPatch) u v := by
  have ins {s t z z'} (mem : (s, t) ∈ g.wires)
      (hs : ContractWire.oldEnd p n 2 s = some z) (ht : ContractWire.oldEnd p n 2 t = some z') :
      ContractWire.Connectivity.Walk
        (ContractWirePath.staged nativeSignature g p n .dupPos annPatch) z z' :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(s, t), mem, by
      change ContractWire.both (ContractWire.oldEnd p n 2) (s, t) = some (z, z')
      simp [ContractWire.both, hs, ht]⟩))
  exact hw.elim (fun m => ins m hx hy) (fun m => (ins m hy hx).symm)

private theorem ann_patch_edge (g : Net Tag) (p n : Nat) (b : Bool) :
    ContractWire.Connectivity.Walk
      (ContractWirePath.staged nativeSignature g p n .dupPos annPatch)
      (.socket b.toNat) (.socket (2 + b.toNat)) := by
  cases b
  · exact .edge (List.mem_append_right _ (.head _))
  · exact .edge (List.mem_append_right _ (.tail _ (.head _)))

private theorem ann_splice_one {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol]) (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    {e target : Endpoint} (he : e.away p n) (ht : target.away p n) (b : Bool)
    (w1 : g.HasWire e (.port n (b.toNat + 1))) (w2 : g.HasWire (.port p (b.toNat + 1)) target) :
    (annOutput g p n).HasWire e target := by
  have reg := Regular.of_wellFormed wf
  have hne : e ≠ target := by
    rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w1 w2.symm)).1.symm
  have wL := ann_frameWalk (g := g) (p := p) (n := n) w1 (ann_old_outer he)
    (v := .socket (2 + b.toNat)) (by cases b <;> simp [ContractWire.oldEnd, cut.1.symm])
  have wR := ann_frameWalk (g := g) (p := p) (n := n) w2
    (u := .socket b.toNat) (by cases b <;> simp [ContractWire.oldEnd]) (ann_old_outer ht)
  exact (ContractWirePath.hasWire_iff wf cut ann_typed e target).mpr
    ⟨hne, wL.trans ((ann_patch_edge g p n b).symm.trans wR)⟩

private theorem ann_splice_two {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol]) (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    {e target₂ : Endpoint} (he : e.away p n) (ht₂ : target₂.away p n) (b : Bool)
    (w1 : g.HasWire e (.port n (b.toNat + 1)))
    (wMid : g.HasWire (.port p (b.toNat + 1)) (.port n ((!b).toNat + 1)))
    (w2 : g.HasWire (.port p ((!b).toNat + 1)) target₂) :
    (annOutput g p n).HasWire e target₂ := by
  have reg := Regular.of_wellFormed wf
  have hne : e ≠ target₂ := by
    rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w1 w2.symm)).1.symm
  have wL := ann_frameWalk (g := g) (p := p) (n := n) w1 (ann_old_outer he)
    (v := .socket (2 + b.toNat)) (by cases b <;> simp [ContractWire.oldEnd, cut.1.symm])
  have wM := ann_frameWalk (g := g) (p := p) (n := n) wMid
    (u := .socket b.toNat) (by cases b <;> simp [ContractWire.oldEnd])
    (v := .socket (2 + (!b).toNat)) (by cases b <;> simp [ContractWire.oldEnd, cut.1.symm])
  have wR := ann_frameWalk (g := g) (p := p) (n := n) w2
    (u := .socket (!b).toNat) (by cases b <;> simp [ContractWire.oldEnd]) (ann_old_outer ht₂)
  exact (ContractWirePath.hasWire_iff wf cut ann_typed e target₂).mpr
    ⟨hne, wL.trans ((ann_patch_edge g p n b).symm.trans (wM.trans ((ann_patch_edge g p n (!b)).symm.trans wR)))⟩

theorem step_ann_maskRead {mask : Nat → Option ForkKey → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r s : RefState} {f : Frame}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.dupPos, .dupNeg, some true⟩)
    (hSameK : labelKey r f.positiveId .dupPos = labelKey r f.negativeId .dupNeg)
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  have hWf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed hWf
  have after := Regular.of_wellFormed (fire.wellFormed hWf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .dupPos := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    have hBit : o r p n = true := by
      have hp := congrArg Action.pairing hAct; simpa [frameOf, actionOf] using hp
    rw [hBit, ann_native_patch] at rule; cases rule
    let kf1 := labelKey r
    let kf2 := labelKey ⟨annOutput r.net p n, frameOf o r p n .dupPos .dupNeg :: r.past⟩
    have hRetain : ∀ {u w : Endpoint}, r.net.HasWire u w → u.away p n → w.away p n → (annOutput r.net p n).HasWire u w :=
      fun hw hu hw' => hw.elim (fun m => .inl (contract_retains_wire m hu hw'))
        (fun m => .inr (contract_retains_wire m hw' hu))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e : Endpoint) (u : Term),
        RawSocket r.net e → e.away p n →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead mask (annOutput r.net p n) kf2 k env st e = some u from
      hGen fuel [] [] (.pin 0) v rfl trivial hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e u valid he hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        have followTarget : ∀ {k' : Nat} {eOld target : Endpoint} {u' : Term},
            k' < k0 + 1 → r.net.HasWire eOld target → target.away p n → (annOutput r.net p n).HasWire e target →
            rawMaskRead mask r.net kf1 (k' + 1) env st eOld = some u' →
            rawMaskRead mask (annOutput r.net p n) kf2 (k' + 1) env st e = some u' := by
          intro k' eOld target u' hltF wOld htAway wNew hitOld
          cases target with
          | pin _ => rw [rawMaskRead_succ] at hitOld; simp [stackMove, ReadbackSockets.mate_of_wire reg wOld] at hitOld
          | port i slot =>
            obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire wOld.symm)
            have hiLt : i < r.net.nextId := r.net.lt_nextId_of_mem live
            have m₂ : (i, tag) ∈ (annOutput r.net p n).nodes := contract_retains_node live htAway.1 htAway.2
            refine mask_surviving_same reg after wOld wNew live m₂ (hSurv i tag hiLt htAway.1 htAway.2) hitOld ?_
            intro sNext env' st' u'' hle h
            exact ih k' hltF env' st' (.port i sNext) u'' ⟨tag, live, hle⟩ htAway h
        have hPopCancel : ∀ (br : Bool) (st0 : FanStack (Option ForkKey)),
            stackEq (lSet (lPush (kf1 n .dupNeg) br st0) (kf1 n .dupNeg) (lGet st0 (kf1 n .dupNeg))) st0 = true := by
          intro br st0; rw [stackEq_iff]; intro j
          rw [lGet_lSet, lGet_lPush]; by_cases hjn : j = kf1 n .dupNeg <;> simp [hjn]
        obtain ⟨target, w⟩ := RootComponentProjection.connected hWf valid
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; rw [eq] at he; exact he.2 rfl
            rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            simp [beq_eq_false_iff_ne.mpr nz] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; rw [eq] at he; exact he.1 rfl
              obtain ⟨br, rfl⟩ := aux_of reg cut.2.2.1 w nz
              have hOld1 : stackMove r.net kf1 e st = (.follow (.port n 0), lPush (kf1 n .dupNeg) br st) := by
                rw [stackMove_of_wire reg kf1 w cut.2.2.1 st]; cases br <;> rfl
              rw [rawMaskRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                have hOld2 : stackMove r.net kf1 (.port n 0) (lPush (kf1 n .dupNeg) br st) =
                    (.follow (.port p (br.toNat + 1)),
                     lSet (lPush (kf1 n .dupNeg) br st) (kf1 n .dupNeg) (lGet st (kf1 n .dupNeg))) := by
                  rw [stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _]
                  have hKeq : kf1 p .dupPos = kf1 n .dupNeg := hSameK
                  simp only [beq_self_eq_true, ↓reduceIte, hKeq, lPop, lGet_lPush, ↓reduceIte]
                  cases br <;> rfl
                rw [rawMaskRead_succ, hOld2] at hit; dsimp only at hit
                rw [rawMaskRead_congr (envStackEq_refl env) (hPopCancel br st)] at hit
                cases k1 with
                | zero => cases hit
                | succ k2 =>
                  obtain ⟨target1, w1⟩ := RootComponentProjection.connected hWf
                    (show RawSocket r.net (.port p (br.toNat + 1)) from ⟨.dupPos, cut.2.1, by cases br <;> decide⟩)
                  by_cases hAway1 : target1.away p n
                  · exact rawMaskRead_mono (followTarget (by omega) w1 hAway1 (ann_splice_one hWf cut he hAway1 br w w1) hit) (by omega)
                  · cases target1 with
                    | pin _ => exact (hAway1 trivial).elim
                    | port j1 s1 =>
                      by_cases hj1p : j1 = p
                      · subst j1
                        have nz1 : s1 ≠ 0 := by rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w1.symm cut.2.2.2.2.2)).1
                        rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w1 cut.2.1 st] at hit
                        simp [beq_eq_false_iff_ne.mpr nz1] at hit
                      · have hj1n : j1 = n := if h : j1 = n then h else absurd ⟨hj1p, h⟩ hAway1
                        subst j1
                        have nz1 : s1 ≠ 0 := by
                          rintro rfl; have hS := (Endpoint.port.inj (other_unique reg w1.symm cut.2.2.2.2.2.symm)).2
                          cases br <;> cases hS
                        obtain ⟨b1, rfl⟩ := aux_of reg cut.2.2.1 w1 nz1
                        by_cases hb1 : b1 = br
                        · subst hb1; have eq := other_unique reg w.symm w1.symm; rw [eq] at he; exact (he.1 rfl).elim
                        · have hb1eq : b1 = !br := by cases br <;> cases b1 <;> simp_all
                          subst hb1eq
                          have hOld3 : stackMove r.net kf1 (.port p (br.toNat + 1)) st =
                              (.follow (.port n 0), lPush (kf1 n .dupNeg) (!br) st) := by
                            rw [stackMove_of_wire reg kf1 w1 cut.2.2.1 st]; cases br <;> rfl
                          rw [rawMaskRead_succ, hOld3] at hit; dsimp only at hit
                          cases k2 with
                          | zero => cases hit
                          | succ k3 =>
                            have hOld4 : stackMove r.net kf1 (.port n 0) (lPush (kf1 n .dupNeg) (!br) st) =
                                (.follow (.port p ((!br).toNat + 1)),
                                 lSet (lPush (kf1 n .dupNeg) (!br) st) (kf1 n .dupNeg) (lGet st (kf1 n .dupNeg))) := by
                              rw [stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _]
                              have hKeq : kf1 p .dupPos = kf1 n .dupNeg := hSameK
                              simp only [beq_self_eq_true, ↓reduceIte, hKeq, lPop, lGet_lPush, ↓reduceIte]
                              cases br <;> rfl
                            rw [rawMaskRead_succ, hOld4] at hit; dsimp only at hit
                            rw [rawMaskRead_congr (envStackEq_refl env) (hPopCancel (!br) st)] at hit
                            cases k3 with
                            | zero => cases hit
                            | succ k4 =>
                              obtain ⟨target2, w2⟩ := RootComponentProjection.connected hWf
                                (show RawSocket r.net (.port p ((!br).toNat + 1)) from ⟨.dupPos, cut.2.1, by cases br <;> decide⟩)
                              by_cases hAway2 : target2.away p n
                              · exact rawMaskRead_mono
                                  (followTarget (by omega) w2 hAway2 (ann_splice_two hWf cut he hAway2 br w w1 w2) hit) (by omega)
                              · cases target2 with
                                | pin _ => exact (hAway2 trivial).elim
                                | port j2 s2 =>
                                  by_cases hj2p : j2 = p
                                  · subst j2
                                    have nz2 : s2 ≠ 0 := by rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w2.symm cut.2.2.2.2.2)).1
                                    rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w2 cut.2.1 st] at hit
                                    simp [beq_eq_false_iff_ne.mpr nz2] at hit
                                  · have hj2n : j2 = n := if h : j2 = n then h else absurd ⟨hj2p, h⟩ hAway2
                                    subst j2
                                    have nz2 : s2 ≠ 0 := by
                                      rintro rfl; have hS := (Endpoint.port.inj (other_unique reg w2.symm cut.2.2.2.2.2.symm)).2
                                      cases br <;> cases hS
                                    obtain ⟨b2, rfl⟩ := aux_of reg cut.2.2.1 w2 nz2
                                    by_cases hb2 : b2 = br
                                    · subst hb2; have eq := other_unique reg w.symm w2.symm; rw [eq] at he; exact (he.1 rfl).elim
                                    · have hb2eq : b2 = !br := by cases br <;> cases b2 <;> simp_all
                                      subst hb2eq; have eq := other_unique reg w2.symm w1.symm; cases br <;> cases eq
            · exact followTarget (Nat.lt_succ_self k0) w ⟨hp, hn⟩ (hRetain w he ⟨hp, hn⟩) hit

/-- `COMM` (`DUP+ × DUP-`, `isValidFanComm = true`) for ANY per-key `mask` uniform on `{kN, k0, k1}`! -/
private def commPatch : Net Tag := (nativeRhs false .dupPos .dupNeg).getD ⟨[], []⟩
private theorem comm_native_patch : nativeRhs false .dupPos .dupNeg = some commPatch := rfl
private abbrev commOutput (g : Net Tag) (p n : Nat) := contract nativeSignature g p n .dupPos .dupNeg commPatch
private abbrev commRouted (g : Net Tag) (p n : Nat) := route .dupPos p n g.nextId

private def NonSpecialEq [DecidableEq K] (Special : K → Prop) (s₁ s₂ : FanStack K) : Prop :=
  ∀ k, ¬ Special k → lGet s₁ k = lGet s₂ k

private def FrameCommRel [DecidableEq K] (Special : K → Prop) (m₁ m₂ s₁ s₂ : FanStack K) : Prop :=
  NonSpecialEq Special m₁ m₂ ∧
  ((∀ k, Special k → ∃ u, lGet s₁ k = u ++ lGet m₁ k ∧ lGet s₂ k = u ++ lGet m₂ k) ∨
   ((∃ k₁, Special k₁ ∧ (lGet m₁ k₁).length < (lGet s₁ k₁).length) ∧
    (∃ k₂, Special k₂ ∧ (lGet m₂ k₂).length < (lGet s₂ k₂).length)))

private def EnvCommRel [DecidableEq K] (Special : K → Prop)
    (env₁ env₂ : List (Nat × FanStack K)) (s₁ s₂ : FanStack K) : Prop :=
  env₁.length = env₂.length ∧
  ∀ j (h1 : j < env₁.length) (h2 : j < env₂.length),
    env₁[j].1 = env₂[j].1 ∧ FrameCommRel Special env₁[j].2 env₂[j].2 s₁ s₂

private theorem stackEqOn_eq_of_frameCommRel [DecidableEq K] {Special : K → Prop} {pred : K → Bool}
    (hUnif : ∀ k₁ k₂, Special k₁ → Special k₂ → pred k₁ = pred k₂)
    {m₁ m₂ s₁ s₂ : FanStack K} (hNS : NonSpecialEq Special s₁ s₂) (hF : FrameCommRel Special m₁ m₂ s₁ s₂) :
    stackEqOn pred m₁ s₁ = stackEqOn pred m₂ s₂ := by
  apply Bool.eq_iff_iff.mpr
  rw [stackEqOn_iff, stackEqOn_iff]
  rcases hF.2 with hSame | ⟨⟨k₁, hk₁, hlt₁⟩, ⟨k₂, hk₂, hlt₂⟩⟩
  · constructor
    · intro hEq k hPk
      by_cases hk : Special k
      · obtain ⟨u, h1, h2⟩ := hSame k hk
        have hLen := congrArg List.length ((hEq k hPk).trans h1)
        rw [List.length_append] at hLen
        have hU : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [h2, hU, List.nil_append]
      · rw [← hF.1 k hk, hEq k hPk, hNS k hk]
    · intro hEq k hPk
      by_cases hk : Special k
      · obtain ⟨u, h1, h2⟩ := hSame k hk
        have hLen := congrArg List.length ((hEq k hPk).trans h2)
        rw [List.length_append] at hLen
        have hU : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [h1, hU, List.nil_append]
      · rw [hF.1 k hk, hEq k hPk, ← hNS k hk]
  · cases hP1 : pred k₁ with
    | true =>
      have hP2 : pred k₂ = true := (hUnif k₁ k₂ hk₁ hk₂).symm.trans hP1
      constructor
      · intro hEq; have := congrArg List.length (hEq k₁ hP1); omega
      · intro hEq; have := congrArg List.length (hEq k₂ hP2); omega
    | false =>
      have hNoSp : ∀ k, Special k → pred k = false := fun k hk => (hUnif k₁ k hk₁ hk).symm.trans hP1
      constructor
      · intro hEq k hPk
        have hNot : ¬ Special k := fun hk => by rw [hNoSp k hk] at hPk; cases hPk
        rw [← hF.1 k hNot, hEq k hPk, hNS k hNot]
      · intro hEq k hPk
        have hNot : ¬ Special k := fun hk => by rw [hNoSp k hk] at hPk; cases hPk
        rw [hF.1 k hNot, hEq k hPk, ← hNS k hNot]

private theorem maskPositions_eq_of_envCommRel [DecidableEq K] {Special : K → Prop}
    {mask : Nat → K → Bool} (hUnif : ∀ m k₁ k₂, Special k₁ → Special k₂ → mask m k₁ = mask m k₂)
    {env₁ env₂ : List (Nat × FanStack K)} {s₁ s₂ : FanStack K}
    (hNS : NonSpecialEq Special s₁ s₂) (hE : EnvCommRel Special env₁ env₂ s₁ s₂) (target : Nat) :
    maskPositions mask env₁ target s₁ = maskPositions mask env₂ target s₂ := by
  unfold maskPositions
  suffices ∀ (idx : Nat) (l₁ l₂ : List (Nat × FanStack K)),
      EnvCommRel Special l₁ l₂ s₁ s₂ →
      (l₁.zipIdx idx).filterMap (fun ((x, xst), i) => if x == target && stackEqOn (mask target) xst s₁ then some i else none) =
      (l₂.zipIdx idx).filterMap (fun ((x, xst), i) => if x == target && stackEqOn (mask target) xst s₂ then some i else none) from
    this 0 env₁ env₂ hE
  intro idx l₁ l₂ h
  induction l₁ generalizing idx l₂ with
  | nil => cases l₂ with | nil => rfl | cons _ _ => exact absurd h.1 (by simp)
  | cons a l₁ ih =>
    cases l₂ with
    | nil => exact absurd h.1 (by simp)
    | cons b l₂ =>
      have hHead := h.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      dsimp only [List.getElem_cons_zero] at hHead
      have hTail : EnvCommRel Special l₁ l₂ s₁ s₂ :=
        ⟨Nat.succ.inj h.1, fun j h1 h2 => h.2 (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
      simp only [List.zipIdx_cons, List.filterMap_cons, hHead.1,
        stackEqOn_eq_of_frameCommRel (hUnif target) hNS hHead.2, ih (idx + 1) l₂ hTail]

theorem step_comm_maskRead {mask : Nat → Option ForkKey → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r s : RefState} {f : Frame}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r) (fire : RefFire o r f s)
    (commB : isValidFanComm r f = true)
    (hUnif : ∀ m,
      mask m (labelKey s (r.net.nextId + 0) .dupNeg) = mask m (labelKey r f.negativeId .dupNeg) ∧
      mask m (labelKey s (r.net.nextId + 1) .dupNeg) = mask m (labelKey r f.negativeId .dupNeg))
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  unfold isValidFanComm at commB
  split at commB
  · next hActB =>
    have hAct : f.action = ⟨.dupPos, .dupNeg, some false⟩ := beq_iff_eq.mp hActB
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true] at commB
    rcases commB with ⟨⟨⟨⟨_, hNSome⟩, hKeyNe⟩, hC0⟩, hC1⟩
    have wf := reference_compiled_wellFormed ct pre
    have reg := Regular.of_wellFormed wf
    have after := Regular.of_wellFormed (fire.wellFormed wf)
    have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
        labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
    have hFront : ∀ c : Bool, labelKey s (r.net.nextId + (2 + c.toNat)) .dupPos =
        labelKey r f.positiveId .dupPos := fun c => labelKey_comm_front ct pre fire hAct hNSome c
    cases fire with
    | @fire p n a b rhs cut rule =>
      have ha : a = .dupPos := congrArg Action.positive hAct
      have hb : b = .dupNeg := congrArg Action.negative hAct
      subst ha; subst hb
      have hBit : o r p n = false := by
        have hp := congrArg Action.pairing hAct; simpa [frameOf, actionOf] using hp
      rw [hBit, comm_native_patch] at rule; cases rule
      let outG := commOutput r.net p n
      let kf1 := labelKey r
      let kf2 := labelKey ⟨outG, frameOf o r p n .dupPos .dupNeg :: r.past⟩
      let Special : Option ForkKey → Prop := fun k =>
        (∀ i, (i, .dupPos) ∈ r.net.nodes → kf1 i .dupPos ≠ k) ∧
        (k = kf1 n .dupNeg ∨ k = kf2 (r.net.nextId + 0) .dupNeg ∨ k = kf2 (r.net.nextId + 1) .dupNeg)
      have hMaskUnif : ∀ m k₁ k₂, Special k₁ → Special k₂ → mask m k₁ = mask m k₂ := by
        intro m k₁ k₂ h1 h2
        have hEq1 : mask m k₁ = mask m (kf1 n .dupNeg) := by
          rcases h1.2 with rfl | rfl | rfl
          · rfl
          · exact (hUnif m).1
          · exact (hUnif m).2
        have hEq2 : mask m k₂ = mask m (kf1 n .dupNeg) := by
          rcases h2.2 with rfl | rfl | rfl
          · rfl
          · exact (hUnif m).1
          · exact (hUnif m).2
        exact hEq1.trans hEq2.symm
      have hNotSpecPos : ∀ i, (i, .dupPos) ∈ r.net.nodes → ¬ Special (kf1 i .dupPos) :=
        fun i hi hSp => hSp.1 i hi rfl
      have hCopyCompat : ∀ br : Bool,
          kf2 (r.net.nextId + br.toNat) .dupNeg = kf1 n .dupNeg ∨
          (∀ i, (i, .dupPos) ∈ r.net.nodes →
            kf1 i .dupPos ≠ kf1 n .dupNeg ∧ kf1 i .dupPos ≠ kf2 (r.net.nextId + br.toNat) .dupNeg) := by
        intro br; cases br
        · rcases hC0 with hEq | ⟨hNoN, hNo0⟩
          · exact .inl hEq
          · exact .inr fun i hi => ⟨by simpa using hNoN (i, .dupPos) hi, by simpa using hNo0 (i, .dupPos) hi⟩
        · rcases hC1 with hEq | ⟨hNoN, hNo1⟩
          · exact .inl hEq
          · exact .inr fun i hi => ⟨by simpa using hNoN (i, .dupPos) hi, by simpa using hNo1 (i, .dupPos) hi⟩
      have hMove : ∀ {e d u v}, r.net.HasWire e d → commRouted r.net p n e = some u →
          commRouted r.net p n d = some v → outG.HasWire u v :=
        fun hw h1 h2 => (FanNativeWires.wire_iff reg cut (.inl rfl) comm_native_patch _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
      have hBorn : ∀ {j tag}, (j, tag) ∈ commPatch.nodes → (r.net.nextId + j, tag) ∈ outG.nodes := fun m =>
        List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (r.net.nextId + j, t)) m)
      have hGrid : ∀ b j : Bool, outG.HasWire
          (.port (r.net.nextId + b.toNat) (j.toNat + 1)) (.port (r.net.nextId + (2 + j.toNat)) (b.toNat + 1)) := fun b j =>
        (FanNativeWires.wire_iff reg cut (.inl rfl) comm_native_patch _ _).mpr
          (.inr ⟨b.toNat, j.toNat, by cases b <;> decide, by cases j <;> decide, .inl ⟨rfl, rfl⟩⟩)
      have hPushSameNS : ∀ {s₁ s₂ : FanStack (Option ForkKey)}, NonSpecialEq Special s₁ s₂ →
          ∀ k b, NonSpecialEq Special (lPush k b s₁) (lPush k b s₂) := by
        intro s₁ s₂ h k b j hj
        rw [lGet_lPush, lGet_lPush]
        by_cases hjk : j = k
        · subst hjk; simp [h j hj]
        · simp [hjk, h j hj]
      have hPushSpecNS : ∀ {s₁ s₂ : FanStack (Option ForkKey)}, NonSpecialEq Special s₁ s₂ →
          ∀ {k₁ k₂}, Special k₁ → Special k₂ → ∀ b₁ b₂, NonSpecialEq Special (lPush k₁ b₁ s₁) (lPush k₂ b₂ s₂) := by
        intro s₁ s₂ h k₁ k₂ hk₁ hk₂ b₁ b₂ j hj
        have h1 : j ≠ k₁ := fun e => hj (e ▸ hk₁)
        have h2 : j ≠ k₂ := fun e => hj (e ▸ hk₂)
        rw [lGet_lPush, lGet_lPush, if_neg h1, if_neg h2]; exact h j hj
      have hPopNS : ∀ {s₁ s₂ : FanStack (Option ForkKey)}, NonSpecialEq Special s₁ s₂ →
          ∀ k tl, NonSpecialEq Special (lSet s₁ k tl) (lSet s₂ k tl) := by
        intro s₁ s₂ h k tl j hj
        rw [lGet_lSet, lGet_lSet]
        by_cases hjk : j = k
        · simp [hjk]
        · simp [hjk, h j hj]
      have hFCRPushSame : ∀ {m₁ m₂ s₁ s₂ : FanStack (Option ForkKey)}, FrameCommRel Special m₁ m₂ s₁ s₂ →
          ∀ k b, FrameCommRel Special m₁ m₂ (lPush k b s₁) (lPush k b s₂) := by
        intro m₁ m₂ s₁ s₂ h k b
        refine ⟨h.1, ?_⟩
        rcases h.2 with hS | ⟨⟨k₁, hk₁, hlt₁⟩, ⟨k₂, hk₂, hlt₂⟩⟩
        · left; intro j hj; obtain ⟨u, h1, h2⟩ := hS j hj; rw [lGet_lPush, lGet_lPush]
          by_cases hjk : j = k
          · subst hjk; exact ⟨b :: u, by simp [h1], by simp [h2]⟩
          · exact ⟨u, by simp [hjk, h1], by simp [hjk, h2]⟩
        · right; constructor
          · refine ⟨k₁, hk₁, ?_⟩; rw [lGet_lPush]; split <;> simp_all <;> omega
          · refine ⟨k₂, hk₂, ?_⟩; rw [lGet_lPush]; split <;> simp_all <;> omega
      have hFCRPushSpec : ∀ {m₁ m₂ s₁ s₂ : FanStack (Option ForkKey)}, FrameCommRel Special m₁ m₂ s₁ s₂ →
          ∀ {k₁ k₂}, Special k₁ → Special k₂ → ∀ b₁ b₂, FrameCommRel Special m₁ m₂ (lPush k₁ b₁ s₁) (lPush k₂ b₂ s₂) := by
        intro m₁ m₂ s₁ s₂ h k₁ k₂ hk₁ hk₂ b₁ b₂
        refine ⟨h.1, .inr ⟨?_, ?_⟩⟩
        · rcases h.2 with hS | ⟨⟨j, hj, hlt⟩, _⟩
          · obtain ⟨u, h1, _⟩ := hS _ hk₁; refine ⟨_, hk₁, ?_⟩; rw [lGet_lPush, if_pos rfl, h1]; simp; omega
          · refine ⟨j, hj, ?_⟩; rw [lGet_lPush]; split <;> simp_all <;> omega
        · rcases h.2 with hS | ⟨_, ⟨j, hj, hlt⟩⟩
          · obtain ⟨u, _, h2⟩ := hS _ hk₂; refine ⟨_, hk₂, ?_⟩; rw [lGet_lPush, if_pos rfl, h2]; simp; omega
          · refine ⟨j, hj, ?_⟩; rw [lGet_lPush]; split <;> simp_all <;> omega
      have hFCRPopNS : ∀ {m₁ m₂ s₁ s₂ : FanStack (Option ForkKey)}, FrameCommRel Special m₁ m₂ s₁ s₂ →
          ∀ {k}, ¬ Special k → ∀ tl₁ tl₂, FrameCommRel Special m₁ m₂ (lSet s₁ k tl₁) (lSet s₂ k tl₂) := by
        intro m₁ m₂ s₁ s₂ h k hk tl₁ tl₂
        refine ⟨h.1, ?_⟩
        rcases h.2 with hS | ⟨⟨k₁, hk₁, hlt₁⟩, ⟨k₂, hk₂, hlt₂⟩⟩
        · left; intro j hj
          have hjk : j ≠ k := fun e => hk (e ▸ hj)
          rw [lGet_lSet, lGet_lSet, if_neg hjk, if_neg hjk]
          exact hS j hj
        · right
          have h1 : k₁ ≠ k := fun e => hk (e ▸ hk₁)
          have h2 : k₂ ≠ k := fun e => hk (e ▸ hk₂)
          exact ⟨⟨k₁, hk₁, by rw [lGet_lSet, if_neg h1]; exact hlt₁⟩,
                 ⟨k₂, hk₂, by rw [lGet_lSet, if_neg h2]; exact hlt₂⟩⟩
      have hEnvMap : ∀ {e₁ e₂ s₁ s₂ s₁' s₂'},
          (∀ m₁ m₂, FrameCommRel Special m₁ m₂ s₁ s₂ → FrameCommRel Special m₁ m₂ s₁' s₂') →
          EnvCommRel Special e₁ e₂ s₁ s₂ → EnvCommRel Special e₁ e₂ s₁' s₂' :=
        fun hf h => ⟨h.1, fun j h1 h2 => ⟨(h.2 j h1 h2).1, hf _ _ (h.2 j h1 h2).2⟩⟩
      obtain ⟨fuel, hit⟩ := input
      refine ⟨fuel, ?_⟩
      suffices hGen : ∀ (k : Nat) (e1 e2 : List (Nat × FanStack (Option ForkKey)))
          (st1 st2 : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
          NonSpecialEq Special st1 st2 → EnvCommRel Special e1 e2 st1 st2 →
          RawSocket r.net e → commRouted r.net p n e = some z →
          rawMaskRead mask r.net kf1 k e1 st1 e = some u →
          rawMaskRead mask outG kf2 k e2 st2 z = some u from
        hGen fuel [] [] [] [] (.pin 0) (.pin 0) v (fun _ _ => rfl) ⟨rfl, fun _ h => nomatch h⟩ rfl rfl hit
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro e1 e2 st1 st2 e z u hNS hEnv valid tr hit
        cases k with
        | zero => cases hit
        | succ k0 =>
          obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
          cases target with
          | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
          | port i slot =>
            by_cases hp : i = p
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; simp [eq, commRouted, route, cut.1.symm] at tr
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st1] at hit
              simp [beq_eq_false_iff_ne.mpr nz] at hit
            · by_cases hn : i = n
              · subst i
                have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; simp [eq, commRouted, route] at tr
                obtain ⟨c, rfl⟩ := aux_of reg cut.2.2.1 w nz
                have hOld1 : stackMove r.net kf1 e st1 = (.follow (.port n 0), lPush (kf1 n .dupNeg) c st1) := by
                  rw [stackMove_of_wire reg kf1 w cut.2.2.1 st1]; cases c <;> rfl
                rw [rawMaskRead_succ, hOld1] at hit; dsimp only at hit
                cases k0 with
                | zero => cases hit
                | succ k1 =>
                  have hKNe : kf1 p .dupPos ≠ kf1 n .dupNeg := hKeyNe
                  rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _] at hit
                  simp only [beq_self_eq_true, ↓reduceIte, lPop, lGet_lPush, if_neg hKNe] at hit
                  cases hStP : lGet st1 (kf1 p .dupPos) with
                  | nil => simp [hStP] at hit
                  | cons br tl =>
                    simp only [hStP] at hit
                    have hNotSpP : ¬ Special (kf1 p .dupPos) := hNotSpecPos p cut.2.1
                    have hStP2 : lGet st2 (kf1 p .dupPos) = br :: tl := by rw [← hNS _ hNotSpP, hStP]
                    have wNew : outG.HasWire z (.port (r.net.nextId + (2 + c.toNat)) 0) :=
                      hMove w tr (by cases c <;> simp [commRouted, FanNativeWires.route, cut.1.symm])
                    have mFront : (r.net.nextId + (2 + c.toNat), Tag.dupPos) ∈ outG.nodes :=
                      hBorn (by cases c <;> decide)
                    have mCopy : (r.net.nextId + br.toNat, Tag.dupNeg) ∈ outG.nodes :=
                      hBorn (by cases br <;> decide)
                    have hMove1 : stackMove outG kf2 z st2 =
                        (.follow (.port (r.net.nextId + (2 + c.toNat)) (br.toNat + 1)),
                         lSet st2 (kf1 p .dupPos) tl) := by
                      rw [stackMove_of_wire after kf2 wNew mFront st2]
                      have hFc : kf2 (r.net.nextId + (2 + c.toNat)) .dupPos = kf1 p .dupPos := hFront c
                      simp only [beq_self_eq_true, ↓reduceIte, hFc, lPop, hStP2]; cases br <;> rfl
                    have hMove2 : stackMove outG kf2 (.port (r.net.nextId + (2 + c.toNat)) (br.toNat + 1))
                        (lSet st2 (kf1 p .dupPos) tl) =
                        (.follow (.port (r.net.nextId + br.toNat) 0),
                         lPush (kf2 (r.net.nextId + br.toNat) .dupNeg) c (lSet st2 (kf1 p .dupPos) tl)) := by
                      rw [stackMove_of_wire after kf2 (hGrid br c).symm mCopy _]; cases c <;> rfl
                    rw [rawMaskRead_succ, hMove1]; dsimp only
                    rw [rawMaskRead_succ, hMove2]; dsimp only
                    have hSwap : stackEq (lSet (lPush (kf1 n .dupNeg) c st1) (kf1 p .dupPos) tl)
                        (lPush (kf1 n .dupNeg) c (lSet st1 (kf1 p .dupPos) tl)) = true := by
                      rw [stackEq_iff]; intro l; simp only [lGet_lSet, lGet_lPush]
                      by_cases hlp : l = kf1 p .dupPos
                      · subst l; simp [hKNe]
                      · by_cases hln : l = kf1 n .dupNeg
                        · subst l; simp [hlp]
                        · simp [hlp, hln]
                    have hPortEq : (if br then 2 else 1) = br.toNat + 1 := by cases br <;> rfl
                    rw [hPortEq] at hit
                    rw [rawMaskRead_congr (envStackEq_refl e1) hSwap] at hit
                    have hNS' : NonSpecialEq Special (lPush (kf1 n .dupNeg) c (lSet st1 (kf1 p .dupPos) tl))
                        (lPush (kf2 (r.net.nextId + br.toNat) .dupNeg) c (lSet st2 (kf1 p .dupPos) tl)) := by
                      rcases hCopyCompat br with hEq | ⟨hNo⟩
                      · rw [hEq]; exact hPushSameNS (hPopNS hNS _ tl) _ c
                      · exact hPushSpecNS (hPopNS hNS _ tl)
                          ⟨fun i hi => (hNo i hi).1, .inl rfl⟩
                          ⟨fun i hi => (hNo i hi).2, by cases br <;> simp⟩ c c
                    have hEnv' : EnvCommRel Special e1 e2
                        (lPush (kf1 n .dupNeg) c (lSet st1 (kf1 p .dupPos) tl))
                        (lPush (kf2 (r.net.nextId + br.toNat) .dupNeg) c (lSet st2 (kf1 p .dupPos) tl)) := by
                      rcases hCopyCompat br with hEq | ⟨hNo⟩
                      · rw [hEq]
                        exact hEnvMap (fun _ _ h => hFCRPushSame (hFCRPopNS h hNotSpP tl tl) _ c) hEnv
                      · exact hEnvMap (fun _ _ h => hFCRPushSpec (hFCRPopNS h hNotSpP tl tl)
                          ⟨fun i hi => (hNo i hi).1, .inl rfl⟩
                          ⟨fun i hi => (hNo i hi).2, by cases br <;> simp⟩ c c) hEnv
                    exact ih k1 (by omega) e1 e2 _ _ (.port p (br.toNat + 1)) (.port (r.net.nextId + br.toNat) 0) u
                      hNS' hEnv' ⟨.dupPos, cut.2.1, by cases br <;> decide⟩
                      (by cases br <;> simp [commRouted, route]) hit
              · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
                have hiLt : i < r.net.nextId := r.net.lt_nextId_of_mem live
                have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
                have w₂ : outG.HasWire z (.port i slot) := hMove w tr (by simp [commRouted, route, hp, hn])
                refine mask_surviving_dispatch reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
                · intro sNext hTag hCase h
                  have hle : sNext ≤ tag.aux.length := by
                    rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
                  exact ih k0 (Nat.lt_succ_self _) e1 e2 st1 st2 (.port i sNext) (.port i sNext) u
                    hNS hEnv ⟨tag, live, hle⟩ (by simp [commRouted, route, hp, hn]) h
                · intro hTag _ body hB; subst hTag
                  have hEnv' : EnvCommRel Special ((i, st1) :: e1) ((i, st2) :: e2) st1 st2 := by
                    refine ⟨by simp [hEnv.1], fun j h1 h2 => ?_⟩
                    cases j with
                    | zero => exact ⟨rfl, ⟨hNS, .inl fun _ _ => ⟨[], rfl, rfl⟩⟩⟩
                    | succ j' => exact hEnv.2 j' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
                  exact ih k0 (Nat.lt_succ_self _) ((i, st1) :: e1) ((i, st2) :: e2) st1 st2
                    (.port i 2) (.port i 2) body hNS hEnv' ⟨.lam, live, by decide⟩ (by simp [commRouted, route, hp, hn]) hB
                · intro _ _; exact (maskPositions_eq_of_envCommRel hMaskUnif hNS hEnv i).symm
                · intro hTag _ fn arg hF hA; subst hTag
                  exact ⟨ih k0 (Nat.lt_succ_self _) e1 e2 st1 st2 (.port i 0) (.port i 0) fn hNS hEnv ⟨.app, live, by decide⟩ (by simp [commRouted, route, hp, hn]) hF,
                         ih k0 (Nat.lt_succ_self _) e1 e2 st1 st2 (.port i 1) (.port i 1) arg hNS hEnv ⟨.app, live, by decide⟩ (by simp [commRouted, route, hp, hn]) hA⟩
                · intro hTag _ fn arg hF hA; subst hTag
                  exact ⟨ih k0 (Nat.lt_succ_self _) e1 e2 st1 st2 (.port i 2) (.port i 2) fn hNS hEnv ⟨.lapp, live, by decide⟩ (by simp [commRouted, route, hp, hn]) hF,
                         ih k0 (Nat.lt_succ_self _) e1 e2 st1 st2 (.port i 1) (.port i 1) arg hNS hEnv ⟨.lapp, live, by decide⟩ (by simp [commRouted, route, hp, hn]) hA⟩
                · intro hTag b' _ h; subst hTag
                  exact ih k0 (Nat.lt_succ_self _) e1 e2 _ _ (.port i 0) (.port i 0) u
                    (hPushSameNS hNS _ b') (hEnvMap (fun _ _ hf => hFCRPushSame hf _ b') hEnv)
                    ⟨.dupNeg, live, by decide⟩ (by simp [commRouted, route, hp, hn]) h
                · intro hTag _ b' tl hTop h; subst hTag
                  have hNotSp : ¬ Special (kf1 i .dupPos) := hNotSpecPos i live
                  have hTop2 : lGet st2 (kf1 i .dupPos) = b' :: tl := by rw [← hNS _ hNotSp, hTop]
                  exact ⟨tl, hTop2, ih k0 (Nat.lt_succ_self _) e1 e2 _ _
                    (.port i (if b' then 2 else 1)) (.port i (if b' then 2 else 1)) u
                    (hPopNS hNS _ tl) (hEnvMap (fun _ _ hf => hFCRPopNS hf hNotSp tl tl) hEnv)
                    ⟨.dupPos, live, by cases b' <;> decide⟩ (by simp [commRouted, route, hp, hn]) h⟩
  · cases commB

/-- `DUP+ × APP` preserves `maskReadWith mask` unconditionally for arbitrary `mask`! -/
private def dupAppPatch : Net Tag := (nativeRhs false .dupPos .app).getD ⟨[], []⟩
private theorem dupApp_native_patch (choice : Bool) : nativeRhs choice .dupPos .app = some dupAppPatch := by cases choice <;> rfl

private theorem dupApp_wires {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .dupPos .app) (u v : Endpoint) :
    (contract nativeSignature g p n .dupPos .app dupAppPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ route .dupPos p n g.nextId e = some u ∧ route .dupPos p n g.nextId d = some v) ∨
      Grid g.nextId u v := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug :=
    [(0, .port b 0), (1, .port (b + 1) 0), (2, .port (b + 2) 0), (3, .port (b + 3) 0)]
  let intern : List Wire :=
    [(.port b 1, .port (b + 2) 1), (.port b 2, .port (b + 3) 1),
     (.port (b + 1) 1, .port (b + 2) 2), (.port (b + 1) 2, .port (b + 3) 2)]
  have hCong : FanNativeWires.Cong
      (dupAppPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.socket 3, .outer (.port (b + 3) 0)),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 2) 1)),
       FanNativeWires.pack (.outer (.port (b + 0) 2), .outer (.port (b + 3) 1)),
       FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2)),
       FanNativeWires.pack (.outer (.port (b + 1) 2), .outer (.port (b + 3) 2))]
      [FanNativeWires.pack (.socket 0, .outer (.port b 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.socket 3, .outer (.port (b + 3) 0)),
       FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 2) 1)),
       FanNativeWires.pack (.outer (.port b 2), .outer (.port (b + 3) 1)),
       FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2)),
       FanNativeWires.pack (.outer (.port (b + 1) 2), .outer (.port (b + 3) 2))]
    simp only [Nat.add_zero]; exact List.Perm.refl _
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.dupPos.aux.length e).map (FanNativeWires.plugAll ps) =
      (route .dupPos p n b e).map ContractWire.Joint.outer := by
    intro e he; cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i; have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, route, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i; have hle : s ≤ 2 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, route, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, route, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  have hP := pendant_wire_iff reg cut ps intern rfl hCong (route .dupPos p n b) hRt u v
  rw [hP]
  apply or_congr_right
  have hG : ((u, v) ∈ intern ∨ (v, u) ∈ intern) ↔ Grid b u v := by
    constructor
    · rintro (h | h)
      · rcases List.mem_cons.mp h with h0 | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact ⟨0, 0, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
        · rcases List.mem_cons.mp h with h0 | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact ⟨0, 1, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
          · rcases List.mem_cons.mp h with h0 | h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact ⟨1, 0, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
              exact ⟨1, 1, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
      · rcases List.mem_cons.mp h with h0 | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact ⟨0, 0, by decide, by decide, .inr ⟨rfl, rfl⟩⟩
        · rcases List.mem_cons.mp h with h0 | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact ⟨0, 1, by decide, by decide, .inr ⟨rfl, rfl⟩⟩
          · rcases List.mem_cons.mp h with h0 | h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact ⟨1, 0, by decide, by decide, .inr ⟨rfl, rfl⟩⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
              exact ⟨1, 1, by decide, by decide, .inr ⟨rfl, rfl⟩⟩
    · rintro ⟨i, j, hi, hj, hdir⟩
      have hi' : i = 0 ∨ i = 1 := by omega
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [intern]
  exact hG

theorem step_dupPos_app_maskRead {mask : Nat → Option ForkKey → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r s : RefState} {f : Frame}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.dupPos, .app, none⟩)
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  have wf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupNeg = labelKey r f.positiveId .dupPos :=
    labelKey_posFan_born ct pre fire (congrArg Action.positive hAct) (congrArg Action.negative hAct)
      (by decide) rfl (dupApp_native_patch false) (by decide)
  have hK3 : labelKey s (r.net.nextId + 3) .dupPos = labelKey r f.positiveId .dupPos :=
    labelKey_posFan_born ct pre fire (congrArg Action.positive hAct) (congrArg Action.negative hAct)
      (by decide) rfl (dupApp_native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .dupPos := congrArg Action.positive hAct
    have hb : b = .app := congrArg Action.negative hAct
    subst ha; subst hb
    rw [dupApp_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .dupPos .app dupAppPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .dupPos .app :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → route .dupPos p n bd e = some u →
        route .dupPos p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (dupApp_wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBorn : ∀ {j tag}, (j, tag) ∈ dupAppPatch.nodes → (bd + j, tag) ∈ outG.nodes := fun m =>
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t)) m)
    have hGrid : ∀ b j : Bool, outG.HasWire (.port (bd + b.toNat) (j.toNat + 1)) (.port (bd + (2 + j.toNat)) (b.toNat + 1)) :=
      fun b j => (dupApp_wires reg cut _ _).mpr (.inr ⟨b.toNat, j.toNat, by cases b <;> decide, by cases j <;> decide, .inl ⟨rfl, rfl⟩⟩)
    obtain ⟨fuel, hit⟩ := input
    refine ⟨3 * fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        RawSocket r.net e → route .dupPos p n bd e = some z →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead mask outG kf2 (3 * k) env st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid tr hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; simp [eq, route, cut.1.symm] at tr
            rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            simp [beq_eq_false_iff_ne.mpr nz] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; simp [eq, route] at tr
              obtain ⟨c, rfl⟩ := aux_of reg cut.2.2.1 w nz
              cases c with
              | false =>
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
                simp [Bool.toNat_false, classify] at hit
              | true =>
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
                simp only [Bool.toNat_true, classify] at hit
                obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                cases k0 with
                | zero => cases hFn
                | succ k1 =>
                  rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hFn
                  simp only [beq_self_eq_true, ↓reduceIte, lPop] at hFn
                  cases hStP : lGet st (kf1 p .dupPos) with
                  | nil => simp [hStP] at hFn
                  | cons br tl =>
                    simp only [hStP] at hFn
                    have wNew : outG.HasWire z (.port (bd + 3) 0) := hMove w tr (by simp [route, cut.1.symm])
                    have mApp : (bd + br.toNat, Tag.app) ∈ outG.nodes := hBorn (by cases br <;> decide)
                    have m2 : (bd + 2, Tag.dupNeg) ∈ outG.nodes := hBorn (by decide)
                    have m3 : (bd + 3, Tag.dupPos) ∈ outG.nodes := hBorn (by decide)
                    have hK3' : kf2 (bd + 3) .dupPos = kf1 p .dupPos := hK3
                    have hK2' : kf2 (bd + 2) .dupNeg = kf1 p .dupPos := hK2
                    have hMove1 : stackMove outG kf2 z st =
                        (.follow (.port (bd + 3) (br.toNat + 1)), lSet st (kf1 p .dupPos) tl) := by
                      rw [stackMove_of_wire after kf2 wNew m3 st]
                      simp only [beq_self_eq_true, ↓reduceIte, hK3', lPop, hStP]; cases br <;> rfl
                    have hMove2 : stackMove outG kf2 (.port (bd + 3) (br.toNat + 1)) (lSet st (kf1 p .dupPos) tl) =
                        (.application (.port (bd + br.toNat) 0) (.port (bd + br.toNat) 1), lSet st (kf1 p .dupPos) tl) := by
                      rw [stackMove_of_wire after kf2 (by simpa using (hGrid br true).symm) mApp _]; rfl
                    have hMove3 : stackMove outG kf2 (.port (bd + br.toNat) 1) (lSet st (kf1 p .dupPos) tl) =
                        (.follow (.port (bd + 2) 0), lPush (kf1 p .dupPos) br (lSet st (kf1 p .dupPos) tl)) := by
                      rw [stackMove_of_wire after kf2 (by simpa using hGrid br false) m2 _]; cases br <;> simp [hK2']
                    have hFuelEq : 3 * (k1 + 1 + 1) = (3 * k1 + 4) + 1 + 1 := by omega
                    rw [hFuelEq, rawMaskRead_succ, hMove1]; dsimp only
                    rw [rawMaskRead_succ, hMove2]; dsimp only
                    have hPortEq : (if br then 2 else 1) = br.toNat + 1 := by cases br <;> rfl
                    rw [hPortEq] at hFn
                    have hFnRec := ih k1 (by omega) env (lSet st (kf1 p .dupPos) tl)
                      (.port p (br.toNat + 1)) (.port (bd + br.toNat) 0) fn
                      ⟨.dupPos, cut.2.1, by cases br <;> decide⟩ (by cases br <;> simp [route]) hFn
                    have hArgRec := ih (k1 + 1) (by omega) env st (.port n 1) (.port (bd + 2) 0) arg
                      ⟨.app, cut.2.2.1, by decide⟩ (by simp [route, cut.1.symm]) hArg
                    have hStBack : stackEq (lPush (kf1 p .dupPos) br (lSet st (kf1 p .dupPos) tl)) st = true := by
                      rw [stackEq_iff]; intro j; rw [lGet_lPush, lGet_lSet]
                      by_cases hjk : j = kf1 p .dupPos
                      · subst hjk; simp [hStP]
                      · simp only [if_neg hjk]; rw [lGet_lSet, if_neg hjk]
                    have hArgStep : rawMaskRead mask outG kf2 (3 * k1 + 4) env (lSet st (kf1 p .dupPos) tl) (.port (bd + br.toNat) 1) = some arg := by
                      rw [show 3 * k1 + 4 = (3 * (k1 + 1)) + 1 by omega, rawMaskRead_succ, hMove3]; dsimp only
                      rw [rawMaskRead_congr (envStackEq_refl env) hStBack]; exact hArgRec
                    rw [rawMaskRead_mono hFnRec (by omega), hArgStep]; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) := hMove w tr (by simp [route, hp, hn])
              rw [show 3 * (k0 + 1) = (3 * k0 + 2) + 1 by omega]
              refine mask_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) env' st' (.port i sNext) (.port i sNext) u'
                ⟨tag, live, hle⟩ (by simp [route, hp, hn]) h) (by omega)

/-- `LAPP × DUP-` preserves `maskReadWith mask` unconditionally for arbitrary `mask`! -/
theorem step_lapp_dupNeg_maskRead {mask : Nat → Option ForkKey → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r s : RefState} {f : Frame}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.lapp, .dupNeg, none⟩)
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  have wf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (FrozenCopyRead.native_patch false) (by decide)
  have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (FrozenCopyRead.native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lapp := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [FrozenCopyRead.native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := FrozenCopyRead.output r.net p n
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .lapp .dupNeg :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → FrozenCopyRead.routed r.net p n e = some u →
        FrozenCopyRead.routed r.net p n d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (FrozenCopyRead.wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBorn : ∀ {j tag}, (j, tag) ∈ FrozenCopyRead.patch.nodes → (bd + j, tag) ∈ outG.nodes := fun m =>
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t)) m)
    have hGrid : ∀ b j : Bool, outG.HasWire (.port (bd + b.toNat) (j.toNat + 1)) (.port (bd + (2 + j.toNat)) (b.toNat + 1)) :=
      fun b j => (FrozenCopyRead.wires reg cut _ _).mpr (.inr ⟨b.toNat, j.toNat, by cases b <;> decide, by cases j <;> decide, .inl ⟨rfl, rfl⟩⟩)
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        RawSocket r.net e → FrozenCopyRead.routed r.net p n e = some z →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead mask outG kf2 k env st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid tr hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; simp [eq, FrozenCopyRead.routed, route, cut.1.symm] at tr
            rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            rcases slot with _ | _
            · exact (nz rfl).elim
            · simp [classify] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; simp [eq, FrozenCopyRead.routed, route] at tr
              obtain ⟨br, rfl⟩ := aux_of reg cut.2.2.1 w nz
              have hOld1 : stackMove r.net kf1 e st = (.follow (.port n 0), lPush (kf1 n .dupNeg) br st) := by
                rw [stackMove_of_wire reg kf1 w cut.2.2.1 st]; cases br <;> rfl
              rw [rawMaskRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _] at hit
                dsimp only [classify] at hit
                obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                have wNew : outG.HasWire z (.port (bd + br.toNat) 0) :=
                  hMove w tr (by cases br <;> simp [FrozenCopyRead.routed, FanNativeWires.route, bd, cut.1.symm])
                have mLapp : (bd + br.toNat, Tag.lapp) ∈ outG.nodes := hBorn (by cases br <;> decide)
                have m2 : (bd + 2, Tag.dupNeg) ∈ outG.nodes := hBorn (by decide)
                have m3 : (bd + 3, Tag.dupNeg) ∈ outG.nodes := hBorn (by decide)
                have hK2' : kf2 (bd + 2) .dupNeg = kf1 n .dupNeg := hK2
                have hK3' : kf2 (bd + 3) .dupNeg = kf1 n .dupNeg := hK3
                rw [rawMaskRead_succ, stackMove_of_wire after kf2 wNew mLapp st]; dsimp only [classify]
                have hFn' : rawMaskRead mask outG kf2 (k1 + 1) env st (.port (bd + br.toNat) 2) = some fn := by
                  rw [rawMaskRead_succ, stackMove_of_wire after kf2 (by simpa using hGrid br true) m3 st]
                  have hM : (if br.toNat + 1 == 1 then (Readback.View.follow (.port (bd + 3) 0), lPush (kf2 (bd + 3) .dupNeg) false st)
                      else if br.toNat + 1 == 2 then (.follow (.port (bd + 3) 0), lPush (kf2 (bd + 3) .dupNeg) true st)
                      else (.stuck, st)) = (.follow (.port (bd + 3) 0), lPush (kf1 n .dupNeg) br st) := by
                    rw [hK3']; cases br <;> simp
                  rw [hM]; dsimp only
                  exact ih k1 (by omega) env _ (.port p 2) (.port (bd + 3) 0) fn
                    ⟨.lapp, cut.2.1, by decide⟩ (by simp [FrozenCopyRead.routed, FanNativeWires.route, bd]) hFn
                have hArg' : rawMaskRead mask outG kf2 (k1 + 1) env st (.port (bd + br.toNat) 1) = some arg := by
                  rw [rawMaskRead_succ, stackMove_of_wire after kf2 (by simpa using hGrid br false) m2 st]
                  have hM : (if br.toNat + 1 == 1 then (Readback.View.follow (.port (bd + 2) 0), lPush (kf2 (bd + 2) .dupNeg) false st)
                      else if br.toNat + 1 == 2 then (.follow (.port (bd + 2) 0), lPush (kf2 (bd + 2) .dupNeg) true st)
                      else (.stuck, st)) = (.follow (.port (bd + 2) 0), lPush (kf1 n .dupNeg) br st) := by
                    rw [hK2']; cases br <;> simp
                  rw [hM]; dsimp only
                  exact ih k1 (by omega) env _ (.port p 1) (.port (bd + 2) 0) arg
                    ⟨.lapp, cut.2.1, by decide⟩ (by simp [FrozenCopyRead.routed, FanNativeWires.route, bd]) hArg
                rw [hFn', hArg']; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) := hMove w tr (by simp [FrozenCopyRead.routed, route, hp, hn])
              refine mask_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact ih k0 (Nat.lt_succ_self _) env' st' (.port i sNext) (.port i sNext) u'
                ⟨tag, live, hle⟩ (by simp [FrozenCopyRead.routed, route, hp, hn]) h

/-- `LAPP × {APP, FRC, NFRC-}` preserves `maskReadWith mask` unconditionally for arbitrary `mask`! -/
private def lappRotPatch (c : Tag) : Net Tag := (nativeRhs false .lapp c).getD ⟨[], []⟩
private theorem lappRot_native_patch (choice : Bool) {c : Tag} (hc : c = .app ∨ c = .frc ∨ c = .nfrcNeg) :
    nativeRhs choice .lapp c = some (lappRotPatch c) := by
  rcases hc with rfl | rfl | rfl <;> cases choice <;> rfl

private def lappRotRt (p n bound : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i == p then
      if s == 1 then some (.port bound 1)
      else if s == 2 then some (.port bound 0)
      else none
    else if i == n then
      if s == 1 then some (.port (bound + 1) 1)
      else if s == 2 then some (.port (bound + 1) 2)
      else none
    else some (.port i s)

private theorem lappRot_wires {g : Net Tag} {p n : Nat} {c : Tag}
    (hc : c = .app ∨ c = .frc ∨ c = .nfrcNeg)
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n .lapp c) (u v : Endpoint) :
    (contract nativeSignature g p n .lapp c (lappRotPatch c)).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ lappRotRt p n g.nextId e = some u ∧ lappRotRt p n g.nextId d = some v) ∨
      ((u, v) = (.port (g.nextId + 1) 0, .port g.nextId 2) ∨
       (v, u) = (.port (g.nextId + 1) 0, .port g.nextId 2)) := by
  let b := g.nextId
  rcases hc with rfl | rfl | rfl
  · let ps : List FanNativeWires.Plug := [(0, .port b 1), (1, .port b 0), (2, .port (b + 1) 1), (3, .port (b + 1) 2)]
    have hCong : FanNativeWires.Cong
        ((lappRotPatch .app).wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
        (ps.map FanNativeWires.linkPlug ++ [(.port (b + 1) 0, .port b 2)].map pOuterWire) := by
      change List.Perm
        [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 1)),
         FanNativeWires.pack (.socket 1, .outer (.port (b + 0) 0)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port (b + 0) 2)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1)),
         FanNativeWires.pack (.socket 3, .outer (.port (b + 1) 2))]
        [FanNativeWires.pack (.socket 0, .outer (.port b 1)),
         FanNativeWires.pack (.socket 1, .outer (.port b 0)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1)),
         FanNativeWires.pack (.socket 3, .outer (.port (b + 1) 2)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port b 2))]
      simp only [Nat.add_zero]
      exact List.Perm.cons _ (List.Perm.cons _ ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))))
    have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
        (ContractWire.oldEnd p n Tag.lapp.aux.length e).map (FanNativeWires.plugAll ps) =
        (lappRotRt p n b e).map ContractWire.Joint.outer := by
      intro e he; cases e with
      | pin k => rfl
      | port i s =>
        by_cases hp : i = p
        · subst i; have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, lappRotRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · by_cases hn : i = n
          · subst i; have hle : s ≤ 2 := slot_of_end_mem reg cut.2.2.1 he
            rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, lappRotRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
          · simp [ContractWire.oldEnd, lappRotRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
    simpa only [List.mem_singleton] using pendant_wire_iff reg cut ps [(.port (b + 1) 0, .port b 2)] rfl hCong (lappRotRt p n b) hRt u v
  · let ps : List FanNativeWires.Plug := [(0, .port b 1), (1, .port b 0), (2, .port (b + 1) 1)]
    have hCong : FanNativeWires.Cong
        ((lappRotPatch .frc).wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
        (ps.map FanNativeWires.linkPlug ++ [(.port (b + 1) 0, .port b 2)].map pOuterWire) := by
      change List.Perm
        [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 1)),
         FanNativeWires.pack (.socket 1, .outer (.port (b + 0) 0)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port (b + 0) 2)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1))]
        [FanNativeWires.pack (.socket 0, .outer (.port b 1)),
         FanNativeWires.pack (.socket 1, .outer (.port b 0)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port b 2))]
      simp only [Nat.add_zero]; exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
    have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
        (ContractWire.oldEnd p n Tag.lapp.aux.length e).map (FanNativeWires.plugAll ps) =
        (lappRotRt p n b e).map ContractWire.Joint.outer := by
      intro e he; cases e with
      | pin k => rfl
      | port i s =>
        by_cases hp : i = p
        · subst i; have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, lappRotRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · by_cases hn : i = n
          · subst i; have hle : s ≤ 1 := slot_of_end_mem reg cut.2.2.1 he
            rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, lappRotRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
          · simp [ContractWire.oldEnd, lappRotRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
    simpa only [List.mem_singleton] using pendant_wire_iff reg cut ps [(.port (b + 1) 0, .port b 2)] rfl hCong (lappRotRt p n b) hRt u v
  · let ps : List FanNativeWires.Plug := [(0, .port b 1), (1, .port b 0), (2, .port (b + 1) 1)]
    have hCong : FanNativeWires.Cong
        ((lappRotPatch .nfrcNeg).wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
        (ps.map FanNativeWires.linkPlug ++ [(.port (b + 1) 0, .port b 2)].map pOuterWire) := by
      change List.Perm
        [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 1)),
         FanNativeWires.pack (.socket 1, .outer (.port (b + 0) 0)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port (b + 0) 2)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1))]
        [FanNativeWires.pack (.socket 0, .outer (.port b 1)),
         FanNativeWires.pack (.socket 1, .outer (.port b 0)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port b 2))]
      simp only [Nat.add_zero]; exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
    have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
        (ContractWire.oldEnd p n Tag.lapp.aux.length e).map (FanNativeWires.plugAll ps) =
        (lappRotRt p n b e).map ContractWire.Joint.outer := by
      intro e he; cases e with
      | pin k => rfl
      | port i s =>
        by_cases hp : i = p
        · subst i; have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, lappRotRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · by_cases hn : i = n
          · subst i; have hle : s ≤ 1 := slot_of_end_mem reg cut.2.2.1 he
            rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, lappRotRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
          · simp [ContractWire.oldEnd, lappRotRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
    simpa only [List.mem_singleton] using pendant_wire_iff reg cut ps [(.port (b + 1) 0, .port b 2)] rfl hCong (lappRotRt p n b) hRt u v

theorem step_lapp_rotate_maskRead {mask : Nat → Option ForkKey → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term} {c : Tag}
    (hc : c = .app ∨ c = .frc ∨ c = .nfrcNeg)
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.lapp, c, none⟩)
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lapp := congrArg Action.positive hAct
    have hb : b = c := congrArg Action.negative hAct
    subst ha; subst b
    rw [lappRot_native_patch _ hc] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .lapp c (lappRotPatch c)
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .lapp c :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → lappRotRt p n bd e = some u →
        lappRotRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (lappRot_wires hc reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBornApp : (bd, Tag.app) ∈ outG.nodes := by
      have m : (0, Tag.app) ∈ (lappRotPatch c).nodes := by rcases hc with rfl | rfl | rfl <;> decide
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(0, .app), m, by simp [bd]⟩)
    have hBornC : (bd + 1, c) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
        (by rcases hc with rfl | rfl | rfl <;> decide : (1, c) ∈ (lappRotPatch c).nodes))
    have hIntern : outG.HasWire (.port (bd + 1) 0) (.port bd 2) :=
      (lappRot_wires hc reg cut _ _).mpr (.inr (.inl rfl))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        RawSocket r.net e → lappRotRt p n bd e = some z →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead mask outG kf2 k env st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid tr hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; simp [eq, lappRotRt, cut.1.symm] at tr
            rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            rcases slot with _ | _
            · exact (nz rfl).elim
            · simp [classify] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; simp [eq, lappRotRt] at tr
              rcases hc with rfl | rfl | rfl
              · obtain ⟨br, rfl⟩ := aux_of reg cut.2.2.1 w nz
                cases br with
                | false => rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit; simp [Bool.toNat_false, classify] at hit
                | true =>
                  rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
                  simp only [Bool.toNat_true, classify] at hit
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  cases k0 with
                  | zero => cases hFn
                  | succ k1 =>
                    rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hFn
                    dsimp only [classify] at hFn
                    obtain ⟨fn1, hFn1, hRest1⟩ := Option.bind_eq_some_iff.mp hFn
                    obtain ⟨arg1, hArg1, rfl⟩ := Option.map_eq_some_iff.mp hRest1
                    have wNew : outG.HasWire z (.port (bd + 1) 2) := hMove w tr (by simp [lappRotRt, cut.1.symm])
                    rw [rawMaskRead_succ, stackMove_of_wire after kf2 wNew hBornC st]; dsimp only [classify]
                    have hLeft : rawMaskRead mask outG kf2 (k1 + 1) env st (.port (bd + 1) 0) = some (.app fn1 arg1) := by
                      rw [rawMaskRead_succ, stackMove_of_wire after kf2 hIntern hBornApp st]; dsimp only [classify]
                      rw [ih k1 (by omega) env st (.port p 2) (.port bd 0) fn1 ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hFn1,
                          ih k1 (by omega) env st (.port p 1) (.port bd 1) arg1 ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hArg1]; rfl
                    rw [hLeft, ih (k1 + 1) (by omega) env st (.port n 1) (.port (bd + 1) 1) arg ⟨.app, cut.2.2.1, by decide⟩ (by simp [lappRotRt, cut.1.symm]) hArg]; rfl
              · have rflS : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz; subst rflS
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit; dsimp only [classify] at hit
                cases k0 with
                | zero => cases hit
                | succ k1 =>
                  rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit; dsimp only [classify] at hit
                  obtain ⟨fn1, hFn1, hRest1⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg1, hArg1, rfl⟩ := Option.map_eq_some_iff.mp hRest1
                  have wNew : outG.HasWire z (.port (bd + 1) 1) := hMove w tr (by simp [lappRotRt, cut.1.symm])
                  rw [rawMaskRead_succ, stackMove_of_wire after kf2 wNew hBornC st]; dsimp only [classify]
                  rw [rawMaskRead_succ, stackMove_of_wire after kf2 hIntern hBornApp st]; dsimp only [classify]
                  rw [ih k1 (by omega) env st (.port p 2) (.port bd 0) fn1 ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hFn1,
                      ih k1 (by omega) env st (.port p 1) (.port bd 1) arg1 ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hArg1]; rfl
              · have rflS : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz; subst rflS
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit; dsimp only [classify] at hit
                cases k0 with
                | zero => cases hit
                | succ k1 =>
                  rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit; dsimp only [classify] at hit
                  obtain ⟨fn1, hFn1, hRest1⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg1, hArg1, rfl⟩ := Option.map_eq_some_iff.mp hRest1
                  have wNew : outG.HasWire z (.port (bd + 1) 1) := hMove w tr (by simp [lappRotRt, cut.1.symm])
                  rw [rawMaskRead_succ, stackMove_of_wire after kf2 wNew hBornC st]; dsimp only [classify]
                  rw [rawMaskRead_succ, stackMove_of_wire after kf2 hIntern hBornApp st]; dsimp only [classify]
                  rw [ih k1 (by omega) env st (.port p 2) (.port bd 0) fn1 ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hFn1,
                      ih k1 (by omega) env st (.port p 1) (.port bd 1) arg1 ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hArg1]; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) := hMove w tr (by simp [lappRotRt, hp, hn])
              refine mask_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact ih k0 (Nat.lt_succ_self _) env' st' (.port i sNext) (.port i sNext) u'
                ⟨tag, live, hle⟩ (by simp [lappRotRt, hp, hn]) h

/-! #### `DUP+ × {FRC, NFRC-}` -/

private def dupPosUnaryPatch (c : Tag) : Net Tag :=
  ⟨[(0, c), (1, c), (2, .dupPos)],
   [(.pin 0, .port 0 0), (.pin 1, .port 1 0), (.pin 2, .port 2 0),
    (.port 0 1, .port 2 1), (.port 1 1, .port 2 2)]⟩

private theorem dupPosUnary_native_patch (bit : Bool) {c : Tag} (hc : c = .frc ∨ c = .nfrcNeg) :
    nativeRhs bit .dupPos c = some (dupPosUnaryPatch c) := by
  rcases hc with rfl | rfl <;> cases bit <;> rfl

private def dupPosUnaryRt (p n b : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i = p then
      if s = 1 then some (.port b 0) else if s = 2 then some (.port (b + 1) 0) else none
    else if i = n then
      if s = 1 then some (.port (b + 2) 0) else none
    else some (.port i s)

private theorem dupPosUnary_wires {g : Net Tag} {p n : Nat} {c : Tag}
    (hc : c = .frc ∨ c = .nfrcNeg) (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .dupPos c) (u v : Endpoint) :
    (contract nativeSignature g p n .dupPos c (dupPosUnaryPatch c)).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ dupPosUnaryRt p n g.nextId e = some u ∧ dupPosUnaryRt p n g.nextId d = some v) ∨
      (u, v) ∈ [(.port g.nextId 1, .port (g.nextId + 2) 1), (.port (g.nextId + 1) 1, .port (g.nextId + 2) 2)] ∨
      (v, u) ∈ [(.port g.nextId 1, .port (g.nextId + 2) 1), (.port (g.nextId + 1) 1, .port (g.nextId + 2) 2)] := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug := [(0, .port b 0), (1, .port (b + 1) 0), (2, .port (b + 2) 0)]
  let intern : List Wire := [(.port b 1, .port (b + 2) 1), (.port (b + 1) 1, .port (b + 2) 2)]
  have hCong : FanNativeWires.Cong
      ((dupPosUnaryPatch c).wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 2) 1)),
       FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2))]
      [FanNativeWires.pack (.socket 0, .outer (.port b 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 2) 1)),
       FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2))]
    simp only [Nat.add_zero]; exact List.Perm.refl _
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.dupPos.aux.length e).map (FanNativeWires.plugAll ps) =
      (dupPosUnaryRt p n b e).map ContractWire.Joint.outer := by
    intro e he; cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i; have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, dupPosUnaryRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i
          have hle : s ≤ 1 := by
            have h0 := slot_of_end_mem reg cut.2.2.1 he
            rcases hc with rfl | rfl <;> exact h0
          rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, dupPosUnaryRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, dupPosUnaryRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  exact pendant_wire_iff reg cut ps intern (by rcases hc with rfl | rfl <;> rfl) hCong (dupPosUnaryRt p n b) hRt u v

theorem step_dupPos_unary_maskRead {mask : Nat → Option ForkKey → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r s : RefState} {f : Frame} {c : Tag}
    (hc : c = .frc ∨ c = .nfrcNeg)
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.dupPos, c, none⟩)
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  have wf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupPos = labelKey r f.positiveId .dupPos :=
    labelKey_posFan_born ct pre fire (congrArg Action.positive hAct) (congrArg Action.negative hAct)
      (by rcases hc with rfl | rfl <;> decide) rfl (dupPosUnary_native_patch false hc) (by rcases hc with rfl | rfl <;> decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .dupPos := congrArg Action.positive hAct
    have hb : b = c := congrArg Action.negative hAct
    subst ha; subst b
    rw [dupPosUnary_native_patch _ hc] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .dupPos c (dupPosUnaryPatch c)
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .dupPos c :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → dupPosUnaryRt p n bd e = some u →
        dupPosUnaryRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (dupPosUnary_wires hc reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBornC : ∀ br : Bool, (bd + br.toNat, c) ∈ outG.nodes := fun br =>
      List.mem_append_right _ (List.mem_map.mpr ⟨(br.toNat, c), by cases br <;> simp [dupPosUnaryPatch], rfl⟩)
    have hBorn2 : (bd + 2, Tag.dupPos) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(2, .dupPos), by simp [dupPosUnaryPatch], rfl⟩)
    have hGrid : ∀ br : Bool, outG.HasWire (.port (bd + br.toNat) 1) (.port (bd + 2) (br.toNat + 1)) := by
      intro br; cases br
      · exact (dupPosUnary_wires hc reg cut _ _).mpr (.inr (.inl List.mem_cons_self))
      · exact (dupPosUnary_wires hc reg cut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        RawSocket r.net e → dupPosUnaryRt p n bd e = some z →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead mask outG kf2 k env st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid tr hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; simp [eq, dupPosUnaryRt, cut.1.symm] at tr
            rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            simp [beq_eq_false_iff_ne.mpr nz] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; simp [eq, dupPosUnaryRt] at tr
              have rflS : slot = 1 := aux_unary reg cut.2.2.1 w (by rcases hc with rfl | rfl <;> rfl) nz
              subst rflS
              have hOld1 : stackMove r.net kf1 e st = (.follow (.port n 0), st) := by
                rw [stackMove_of_wire reg kf1 w cut.2.2.1 st]; rcases hc with rfl | rfl <;> rfl
              rw [rawMaskRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit
                simp only [beq_self_eq_true, ↓reduceIte, lPop] at hit
                cases hStP : lGet st (kf1 p .dupPos) with
                | nil => simp [hStP] at hit
                | cons br tl =>
                  simp only [hStP] at hit
                  have wNew : outG.HasWire z (.port (bd + 2) 0) := hMove w tr (by simp [dupPosUnaryRt, cut.1.symm])
                  have hK2' : kf2 (bd + 2) .dupPos = kf1 p .dupPos := hK2
                  have hNew1 : stackMove outG kf2 z st =
                      (.follow (.port (bd + 2) (br.toNat + 1)), lSet st (kf1 p .dupPos) tl) := by
                    rw [stackMove_of_wire after kf2 wNew hBorn2 st]
                    simp only [beq_self_eq_true, ↓reduceIte, hK2', lPop, hStP]; cases br <;> rfl
                  have hNew2 : stackMove outG kf2 (.port (bd + 2) (br.toNat + 1)) (lSet st (kf1 p .dupPos) tl) =
                      (.follow (.port (bd + br.toNat) 0), lSet st (kf1 p .dupPos) tl) := by
                    rw [stackMove_of_wire after kf2 (hGrid br).symm (hBornC br) _]; rcases hc with rfl | rfl <;> rfl
                  rw [rawMaskRead_succ, hNew1]; dsimp only
                  rw [rawMaskRead_succ, hNew2]; dsimp only
                  have hPortEq : (if br then 2 else 1) = br.toNat + 1 := by cases br <;> rfl
                  rw [hPortEq] at hit
                  exact ih k1 (by omega) env (lSet st (kf1 p .dupPos) tl)
                    (.port p (br.toNat + 1)) (.port (bd + br.toNat) 0) u
                    ⟨.dupPos, cut.2.1, by cases br <;> decide⟩ (by cases br <;> simp [dupPosUnaryRt]) hit
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) := hMove w tr (by simp [dupPosUnaryRt, hp, hn])
              refine mask_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact ih k0 (Nat.lt_succ_self _) env' st' (.port i sNext) (.port i sNext) u'
                ⟨tag, live, hle⟩ (by simp [dupPosUnaryRt, hp, hn]) h

/-! #### `NFRC+ × NFRC-` (Wave Annihilation) -/

private def nfrcAnnPatch : Net Tag := ⟨[], [(.pin 0, .pin 1)]⟩
private theorem nfrcAnn_native_patch (bit : Bool) : nativeRhs bit .nfrcPos .nfrcNeg = some nfrcAnnPatch := by
  cases bit <;> rfl
private theorem nfrcAnn_typed : ValidRHS nativeSignature .nfrcPos .nfrcNeg nfrcAnnPatch :=
  nativeRhs_valid .nfrcPos .nfrcNeg false nfrcAnnPatch (nfrcAnn_native_patch false)

private theorem nfrcAnn_splice {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol]) (cut : ActiveAt nativeSignature g p n .nfrcPos .nfrcNeg)
    {e target : Endpoint} (he : e.away p n) (ht : target.away p n)
    (w1 : g.HasWire e (.port n 1)) (w2 : g.HasWire (.port p 1) target) :
    (contract nativeSignature g p n .nfrcPos .nfrcNeg nfrcAnnPatch).HasWire e target := by
  have reg := Regular.of_wellFormed wf
  have hne : e ≠ target := by
    rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w1 w2.symm)).1.symm
  have hOldOuter : ∀ {x : Endpoint}, x.away p n → ContractWire.oldEnd p n 1 x = some (.outer x) := by
    intro x hx; cases x with | pin _ => rfl | port i s => simp [ContractWire.oldEnd, hx.1, hx.2]
  have hFrameWalk : ∀ {x y : Endpoint} {u v : ContractWire.Joint},
      g.HasWire x y → ContractWire.oldEnd p n 1 x = some u → ContractWire.oldEnd p n 1 y = some v →
      ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature g p n .nfrcPos nfrcAnnPatch) u v := by
    intro x y u v hw hx hy
    have ins {s t z z'} (mem : (s, t) ∈ g.wires)
        (hs : ContractWire.oldEnd p n 1 s = some z) (ht : ContractWire.oldEnd p n 1 t = some z') :
        ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature g p n .nfrcPos nfrcAnnPatch) z z' :=
      .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(s, t), mem, by
        change ContractWire.both (ContractWire.oldEnd p n 1) (s, t) = some (z, z')
        simp [ContractWire.both, hs, ht]⟩))
    exact hw.elim (fun m => ins m hx hy) (fun m => (ins m hy hx).symm)
  have wL := hFrameWalk w1 (hOldOuter he) (v := .socket 1) (by simp [ContractWire.oldEnd, cut.1.symm])
  have wP : ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature g p n .nfrcPos nfrcAnnPatch)
      (.socket 0) (.socket 1) := .edge (List.mem_append_right _ (.head _))
  have wR := hFrameWalk w2 (u := .socket 0) (by simp [ContractWire.oldEnd]) (hOldOuter ht)
  exact (ContractWirePath.hasWire_iff wf cut nfrcAnn_typed e target).mpr ⟨hne, wL.trans (wP.symm.trans wR)⟩

theorem step_nfrc_nfrc_maskRead {mask : Nat → Option ForkKey → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.nfrcPos, .nfrcNeg, none⟩)
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .nfrcPos := congrArg Action.positive hAct
    have hb : b = .nfrcNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [nfrcAnn_native_patch] at rule; cases rule
    let outG := contract nativeSignature r.net p n .nfrcPos .nfrcNeg nfrcAnnPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .nfrcPos .nfrcNeg :: r.past⟩
    have hRetain : ∀ {u w : Endpoint}, r.net.HasWire u w → u.away p n → w.away p n → outG.HasWire u w :=
      fun hw hu hw' => hw.elim (fun m => .inl (contract_retains_wire m hu hw')) (fun m => .inr (contract_retains_wire m hw' hu))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e : Endpoint) (u : Term),
        RawSocket r.net e → e.away p n →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead mask outG kf2 k env st e = some u from
      hGen fuel [] [] (.pin 0) v rfl trivial hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e u valid he hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; rw [eq] at he; exact he.2 rfl
            have rflS : slot = 1 := aux_unary reg cut.2.1 w rfl nz; subst rflS
            rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit; dsimp only [classify] at hit
            cases k0 with
            | zero => cases hit
            | succ k1 =>
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2 cut.2.2.1 st] at hit; dsimp only [classify] at hit
              cases k1 with
              | zero => cases hit
              | succ k2 =>
                obtain ⟨target1, w1⟩ := RootComponentProjection.connected wf
                  (show RawSocket r.net (.port n 1) from ⟨.nfrcNeg, cut.2.2.1, by decide⟩)
                have htAway : target1.away p n := by
                  cases target1 with
                  | pin _ => trivial
                  | port j s1 =>
                    constructor
                    · intro hjp; subst j
                      have hle := FanNativeWires.slot_of_wire reg cut.2.1 w1.symm
                      rcases s1 with _ | _ | s2
                      · exact absurd (Endpoint.port.inj (other_unique reg w1.symm cut.2.2.2.2.2)).2 (by decide)
                      · have eq := other_unique reg w.symm w1.symm; rw [eq] at he; exact he.2 rfl
                      · have : Tag.nfrcPos.aux.length = 1 := rfl; omega
                    · intro hjn; subst j
                      have hle := FanNativeWires.slot_of_wire reg cut.2.2.1 w1.symm
                      rcases s1 with _ | _ | s2
                      · exact cut.1 (Endpoint.port.inj (other_unique reg w1.symm cut.2.2.2.2.2.symm)).1.symm
                      · exact no_self_loop reg w1
                      · have : Tag.nfrcNeg.aux.length = 1 := rfl; omega
                have wNew : outG.HasWire e target1 := (nfrcAnn_splice wf cut htAway he w1.symm w.symm).symm
                cases target1 with
                | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w1] at hit
                | port j s1 =>
                  obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w1.symm)
                  have hjLt : j < r.net.nextId := r.net.lt_nextId_of_mem live
                  have m₂ : (j, tag) ∈ outG.nodes := contract_retains_node live htAway.1 htAway.2
                  have hSub := mask_surviving_same reg after w1 wNew live m₂ (hSurv j tag hjLt htAway.1 htAway.2) hit (k₂ := k2)
                    (fun sNext env' st' u' hle h => ih k2 (by omega) env' st' (.port j sNext) u' ⟨tag, live, hle⟩ htAway h)
                  exact rawMaskRead_mono hSub (by omega)
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; rw [eq] at he; exact he.1 rfl
              have rflS : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz; subst rflS
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit; dsimp only [classify] at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit; dsimp only [classify] at hit
                cases k1 with
                | zero => cases hit
                | succ k2 =>
                  obtain ⟨target1, w1⟩ := RootComponentProjection.connected wf
                    (show RawSocket r.net (.port p 1) from ⟨.nfrcPos, cut.2.1, by decide⟩)
                  have htAway : target1.away p n := by
                    cases target1 with
                    | pin _ => trivial
                    | port j s1 =>
                      constructor
                      · intro hjp; subst j
                        have hle := FanNativeWires.slot_of_wire reg cut.2.1 w1.symm
                        rcases s1 with _ | _ | s2
                        · exact cut.1 (Endpoint.port.inj (other_unique reg w1.symm cut.2.2.2.2.2)).1
                        · exact no_self_loop reg w1
                        · have : Tag.nfrcPos.aux.length = 1 := rfl; omega
                      · intro hjn; subst j
                        have hle := FanNativeWires.slot_of_wire reg cut.2.2.1 w1.symm
                        rcases s1 with _ | _ | s2
                        · exact absurd (Endpoint.port.inj (other_unique reg w1.symm cut.2.2.2.2.2.symm)).2 (by decide)
                        · have eq := other_unique reg w.symm w1.symm; rw [eq] at he; exact he.1 rfl
                        · have : Tag.nfrcNeg.aux.length = 1 := rfl; omega
                  have wNew : outG.HasWire e target1 := nfrcAnn_splice wf cut he htAway w w1
                  cases target1 with
                  | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w1] at hit
                  | port j s1 =>
                    obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w1.symm)
                    have hjLt : j < r.net.nextId := r.net.lt_nextId_of_mem live
                    have m₂ : (j, tag) ∈ outG.nodes := contract_retains_node live htAway.1 htAway.2
                    have hSub := mask_surviving_same reg after w1 wNew live m₂ (hSurv j tag hjLt htAway.1 htAway.2) hit (k₂ := k2)
                      (fun sNext env' st' u' hle h => ih k2 (by omega) env' st' (.port j sNext) u' ⟨tag, live, hle⟩ htAway h)
                    exact rawMaskRead_mono hSub (by omega)
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < r.net.nextId := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire e (.port i slot) := hRetain w he ⟨hp, hn⟩
              refine mask_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact ih k0 (Nat.lt_succ_self _) env' st' (.port i sNext) u' ⟨tag, live, hle⟩ ⟨hp, hn⟩ h

/-! #### `NFRC+ × FRC`, `NFRC+ × APP`, `NFRC+ × DUP-` -/

private def nfrcFrcPatch : Net Tag :=
  ⟨[(0, .frc), (1, .nfrcPos)], [(.pin 0, .port 0 0), (.pin 1, .port 1 0), (.port 0 1, .port 1 1)]⟩
private theorem nfrcFrc_native_patch (bit : Bool) : nativeRhs bit .nfrcPos .frc = some nfrcFrcPatch := by
  cases bit <;> rfl
private def nfrcFrcRt (p n b : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i = p then if s = 1 then some (.port b 0) else none
    else if i = n then if s = 1 then some (.port (b + 1) 0) else none
    else some (.port i s)

private theorem nfrcFrc_wires {g : Net Tag} {p n : Nat} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .nfrcPos .frc) (u v : Endpoint) :
    (contract nativeSignature g p n .nfrcPos .frc nfrcFrcPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ nfrcFrcRt p n g.nextId e = some u ∧ nfrcFrcRt p n g.nextId d = some v) ∨
      (u, v) = (.port g.nextId 1, .port (g.nextId + 1) 1) ∨ (v, u) = (.port g.nextId 1, .port (g.nextId + 1) 1) := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug := [(0, .port b 0), (1, .port (b + 1) 0)]
  have hCong : FanNativeWires.Cong
      (nfrcFrcPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ [(.port b 1, .port (b + 1) 1)].map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 1) 1))]
      [FanNativeWires.pack (.socket 0, .outer (.port b 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 1) 1))]
    simp only [Nat.add_zero]; exact List.Perm.refl _
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.nfrcPos.aux.length e).map (FanNativeWires.plugAll ps) =
      (nfrcFrcRt p n b e).map ContractWire.Joint.outer := by
    intro e he; cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i; have hle : s ≤ 1 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, nfrcFrcRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i; have hle : s ≤ 1 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, nfrcFrcRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, nfrcFrcRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  simpa only [List.mem_singleton] using pendant_wire_iff reg cut ps [(.port b 1, .port (b + 1) 1)] rfl hCong (nfrcFrcRt p n b) hRt u v

theorem step_nfrc_frc_maskRead {mask : Nat → Option ForkKey → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.nfrcPos, .frc, none⟩)
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .nfrcPos := congrArg Action.positive hAct
    have hb : b = .frc := congrArg Action.negative hAct
    subst ha; subst hb
    rw [nfrcFrc_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .nfrcPos .frc nfrcFrcPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .nfrcPos .frc :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → nfrcFrcRt p n bd e = some u →
        nfrcFrcRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (nfrcFrc_wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hB0 : (bd, Tag.frc) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(0, .frc), by decide, by simp [bd]⟩)
    have hB1 : (bd + 1, Tag.nfrcPos) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(1, .nfrcPos), by decide, rfl⟩)
    have hInt : outG.HasWire (.port bd 1) (.port (bd + 1) 1) := (nfrcFrc_wires reg cut _ _).mpr (.inr (.inl rfl))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        RawSocket r.net e → nfrcFrcRt p n bd e = some z →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead mask outG kf2 k env st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid tr hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; simp [eq, nfrcFrcRt, cut.1.symm] at tr
            have rflS : slot = 1 := aux_unary reg cut.2.1 w rfl nz; subst rflS
            rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit; dsimp only [classify] at hit
            cases k0 with
            | zero => cases hit
            | succ k1 =>
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2 cut.2.2.1 st] at hit; dsimp only [classify] at hit
              have wNew : outG.HasWire z (.port bd 0) := hMove w tr (by simp [nfrcFrcRt])
              rw [rawMaskRead_succ, stackMove_of_wire after kf2 wNew hB0 st]; dsimp only [classify]
              rw [rawMaskRead_succ, stackMove_of_wire after kf2 hInt hB1 st]; dsimp only [classify]
              exact ih k1 (by omega) env st (.port n 1) (.port (bd + 1) 0) u ⟨.frc, cut.2.2.1, by decide⟩ (by simp [nfrcFrcRt, cut.1.symm]) hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; simp [eq, nfrcFrcRt] at tr
              have rflS : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz; subst rflS
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit; dsimp only [classify] at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit; dsimp only [classify] at hit
                have wNew : outG.HasWire z (.port (bd + 1) 0) := hMove w tr (by simp [nfrcFrcRt, cut.1.symm])
                rw [rawMaskRead_succ, stackMove_of_wire after kf2 wNew hB1 st]; dsimp only [classify]
                rw [rawMaskRead_succ, stackMove_of_wire after kf2 hInt.symm hB0 st]; dsimp only [classify]
                exact ih k1 (by omega) env st (.port p 1) (.port bd 0) u ⟨.nfrcPos, cut.2.1, by decide⟩ (by simp [nfrcFrcRt]) hit
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) := hMove w tr (by simp [nfrcFrcRt, hp, hn])
              refine mask_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact ih k0 (Nat.lt_succ_self _) env' st' (.port i sNext) (.port i sNext) u' ⟨tag, live, hle⟩ (by simp [nfrcFrcRt, hp, hn]) h

private def nfrcAppPatch : Net Tag :=
  ⟨[(0, .app), (1, .nfrcNeg), (2, .nfrcPos)],
   [(.pin 0, .port 0 0), (.pin 1, .port 1 0), (.pin 2, .port 2 0),
    (.port 0 1, .port 1 1), (.port 0 2, .port 2 1)]⟩
private theorem nfrcApp_native_patch (bit : Bool) : nativeRhs bit .nfrcPos .app = some nfrcAppPatch := by
  cases bit <;> rfl
private def nfrcAppRt (p n b : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i = p then if s = 1 then some (.port b 0) else none
    else if i = n then if s = 1 then some (.port (b + 1) 0) else if s = 2 then some (.port (b + 2) 0) else none
    else some (.port i s)

private theorem nfrcApp_wires {g : Net Tag} {p n : Nat} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .nfrcPos .app) (u v : Endpoint) :
    (contract nativeSignature g p n .nfrcPos .app nfrcAppPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ nfrcAppRt p n g.nextId e = some u ∧ nfrcAppRt p n g.nextId d = some v) ∨
      (u, v) ∈ [(.port g.nextId 1, .port (g.nextId + 1) 1), (.port g.nextId 2, .port (g.nextId + 2) 1)] ∨
      (v, u) ∈ [(.port g.nextId 1, .port (g.nextId + 1) 1), (.port g.nextId 2, .port (g.nextId + 2) 1)] := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug := [(0, .port b 0), (1, .port (b + 1) 0), (2, .port (b + 2) 0)]
  let intern : List Wire := [(.port b 1, .port (b + 1) 1), (.port b 2, .port (b + 2) 1)]
  have hCong : FanNativeWires.Cong
      (nfrcAppPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 1) 1)),
       FanNativeWires.pack (.outer (.port (b + 0) 2), .outer (.port (b + 2) 1))]
      [FanNativeWires.pack (.socket 0, .outer (.port b 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 1) 1)),
       FanNativeWires.pack (.outer (.port b 2), .outer (.port (b + 2) 1))]
    simp only [Nat.add_zero]; exact List.Perm.refl _
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.nfrcPos.aux.length e).map (FanNativeWires.plugAll ps) =
      (nfrcAppRt p n b e).map ContractWire.Joint.outer := by
    intro e he; cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i; have hle : s ≤ 1 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, nfrcAppRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i; have hle : s ≤ 2 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, nfrcAppRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, nfrcAppRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  exact pendant_wire_iff reg cut ps intern rfl hCong (nfrcAppRt p n b) hRt u v

theorem step_nfrc_app_maskRead {mask : Nat → Option ForkKey → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.nfrcPos, .app, none⟩)
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .nfrcPos := congrArg Action.positive hAct
    have hb : b = .app := congrArg Action.negative hAct
    subst ha; subst hb
    rw [nfrcApp_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .nfrcPos .app nfrcAppPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .nfrcPos .app :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → nfrcAppRt p n bd e = some u →
        nfrcAppRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (nfrcApp_wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hB0 : (bd, Tag.app) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(0, .app), by decide, by simp [bd]⟩)
    have hB1 : (bd + 1, Tag.nfrcNeg) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(1, .nfrcNeg), by decide, rfl⟩)
    have hB2 : (bd + 2, Tag.nfrcPos) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(2, .nfrcPos), by decide, rfl⟩)
    have hInt1 : outG.HasWire (.port bd 1) (.port (bd + 1) 1) := (nfrcApp_wires reg cut _ _).mpr (.inr (.inl List.mem_cons_self))
    have hInt2 : outG.HasWire (.port bd 2) (.port (bd + 2) 1) := (nfrcApp_wires reg cut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨3 * fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        RawSocket r.net e → nfrcAppRt p n bd e = some z →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead mask outG kf2 (3 * k) env st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid tr hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; simp [eq, nfrcAppRt, cut.1.symm] at tr
            have rflS : slot = 1 := aux_unary reg cut.2.1 w rfl nz; subst rflS
            rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit; dsimp only [classify] at hit
            cases k0 with
            | zero => cases hit
            | succ k1 => rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2 cut.2.2.1 st] at hit; simp [classify] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; simp [eq, nfrcAppRt] at tr
              obtain ⟨br, rfl⟩ := aux_of reg cut.2.2.1 w nz
              cases br with
              | false => rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit; simp [Bool.toNat_false, classify] at hit
              | true =>
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
                simp only [Bool.toNat_true, classify] at hit
                obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                cases k0 with
                | zero => cases hFn
                | succ k1 =>
                  rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hFn
                  dsimp only [classify] at hFn
                  have wNew : outG.HasWire z (.port (bd + 2) 0) := hMove w tr (by simp [nfrcAppRt, cut.1.symm])
                  have hF : 3 * (k1 + 1 + 1) = (3 * k1 + 4) + 1 + 1 := by omega
                  rw [hF, rawMaskRead_succ, stackMove_of_wire after kf2 wNew hB2 st]; dsimp only [classify]
                  rw [rawMaskRead_succ, stackMove_of_wire after kf2 hInt2.symm hB0 st]; dsimp only [classify]
                  have hFn' := rawMaskRead_mono (m := 3 * k1 + 4)
                    (ih k1 (by omega) env st (.port p 1) (.port bd 0) fn ⟨.nfrcPos, cut.2.1, by decide⟩ (by simp [nfrcAppRt]) hFn) (by omega)
                  have hArg' : rawMaskRead mask outG kf2 (3 * k1 + 4) env st (.port bd 1) = some arg := by
                    have hF2 : 3 * k1 + 4 = (3 * k1 + 3) + 1 := by omega
                    rw [hF2, rawMaskRead_succ, stackMove_of_wire after kf2 hInt1 hB1 st]; dsimp only [classify]
                    exact ih (k1 + 1) (by omega) env st (.port n 1) (.port (bd + 1) 0) arg
                      ⟨.app, cut.2.2.1, by decide⟩ (by simp [nfrcAppRt, cut.1.symm]) hArg
                  rw [hFn', hArg']; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) := hMove w tr (by simp [nfrcAppRt, hp, hn])
              have hF : 3 * (k0 + 1) = (3 * k0 + 2) + 1 := by omega
              rw [hF]
              refine mask_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) env' st' (.port i sNext) (.port i sNext) u'
                ⟨tag, live, hle⟩ (by simp [nfrcAppRt, hp, hn]) h) (by omega)

private def nfrcDupNegPatch : Net Tag :=
  ⟨[(0, .nfrcPos), (1, .nfrcPos), (2, .dupNeg)],
   [(.pin 1, .port 0 0), (.pin 2, .port 1 0), (.pin 0, .port 2 0),
    (.port 0 1, .port 2 1), (.port 1 1, .port 2 2)]⟩
private theorem nfrcDupNeg_native_patch (bit : Bool) : nativeRhs bit .nfrcPos .dupNeg = some nfrcDupNegPatch := by
  cases bit <;> rfl
private def nfrcDupNegRt (p n b : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i = p then if s = 1 then some (.port (b + 2) 0) else none
    else if i = n then if s = 1 then some (.port b 0) else if s = 2 then some (.port (b + 1) 0) else none
    else some (.port i s)

private theorem nfrcDupNeg_wires {g : Net Tag} {p n : Nat} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .nfrcPos .dupNeg) (u v : Endpoint) :
    (contract nativeSignature g p n .nfrcPos .dupNeg nfrcDupNegPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ nfrcDupNegRt p n g.nextId e = some u ∧ nfrcDupNegRt p n g.nextId d = some v) ∨
      (u, v) ∈ [(.port g.nextId 1, .port (g.nextId + 2) 1), (.port (g.nextId + 1) 1, .port (g.nextId + 2) 2)] ∨
      (v, u) ∈ [(.port g.nextId 1, .port (g.nextId + 2) 1), (.port (g.nextId + 1) 1, .port (g.nextId + 2) 2)] := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug := [(0, .port (b + 2) 0), (1, .port b 0), (2, .port (b + 1) 0)]
  let intern : List Wire := [(.port b 1, .port (b + 2) 1), (.port (b + 1) 1, .port (b + 2) 2)]
  have hCong : FanNativeWires.Cong
      (nfrcDupNegPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.socket 1, .outer (.port (b + 0) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 0, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 2) 1)),
       FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2))]
      [FanNativeWires.pack (.socket 0, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port b 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 2) 1)),
       FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2))]
    simp only [Nat.add_zero]
    exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.nfrcPos.aux.length e).map (FanNativeWires.plugAll ps) =
      (nfrcDupNegRt p n b e).map ContractWire.Joint.outer := by
    intro e he; cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i; have hle : s ≤ 1 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, nfrcDupNegRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i; have hle : s ≤ 2 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, nfrcDupNegRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, nfrcDupNegRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  exact pendant_wire_iff reg cut ps intern rfl hCong (nfrcDupNegRt p n b) hRt u v

theorem step_nfrc_dupNeg_maskRead {mask : Nat → Option ForkKey → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r s : RefState} {f : Frame}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.nfrcPos, .dupNeg, none⟩)
    (input : maskReadWith mask r v) : maskReadWith mask s v := by
  have wf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (nfrcDupNeg_native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .nfrcPos := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [nfrcDupNeg_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .nfrcPos .dupNeg nfrcDupNegPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .nfrcPos .dupNeg :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → nfrcDupNegRt p n bd e = some u →
        nfrcDupNegRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (nfrcDupNeg_wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBornN : ∀ br : Bool, (bd + br.toNat, Tag.nfrcPos) ∈ outG.nodes := fun br =>
      List.mem_append_right _ (List.mem_map.mpr ⟨(br.toNat, .nfrcPos), by cases br <;> decide, rfl⟩)
    have hBorn2 : (bd + 2, Tag.dupNeg) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(2, .dupNeg), by decide, rfl⟩)
    have hGrid : ∀ br : Bool, outG.HasWire (.port (bd + br.toNat) 1) (.port (bd + 2) (br.toNat + 1)) := by
      intro br; cases br
      · exact (nfrcDupNeg_wires reg cut _ _).mpr (.inr (.inl List.mem_cons_self))
      · exact (nfrcDupNeg_wires reg cut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        RawSocket r.net e → nfrcDupNegRt p n bd e = some z →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead mask outG kf2 k env st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid tr hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; simp [eq, nfrcDupNegRt, cut.1.symm] at tr
            have rflS : slot = 1 := aux_unary reg cut.2.1 w rfl nz; subst rflS
            rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit; dsimp only [classify] at hit
            cases k0 with
            | zero => cases hit
            | succ k1 => rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2 cut.2.2.1 st] at hit; simp at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; simp [eq, nfrcDupNegRt] at tr
              obtain ⟨br, rfl⟩ := aux_of reg cut.2.2.1 w nz
              have hOld1 : stackMove r.net kf1 e st = (.follow (.port n 0), lPush (kf1 n .dupNeg) br st) := by
                rw [stackMove_of_wire reg kf1 w cut.2.2.1 st]; cases br <;> rfl
              rw [rawMaskRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _] at hit; dsimp only [classify] at hit
                have wNew : outG.HasWire z (.port (bd + br.toNat) 0) := hMove w tr (by cases br <;> simp [nfrcDupNegRt, cut.1.symm])
                have hK2' : kf2 (bd + 2) .dupNeg = kf1 n .dupNeg := hK2
                rw [rawMaskRead_succ, stackMove_of_wire after kf2 wNew (hBornN br) st]; dsimp only [classify]
                have hNew2 : stackMove outG kf2 (.port (bd + br.toNat) 1) st =
                    (.follow (.port (bd + 2) 0), lPush (kf1 n .dupNeg) br st) := by
                  rw [stackMove_of_wire after kf2 (hGrid br) hBorn2 st]; cases br <;> simp [hK2']
                rw [rawMaskRead_succ, hNew2]; dsimp only
                exact ih k1 (by omega) env _ (.port p 1) (.port (bd + 2) 0) u
                  ⟨.nfrcPos, cut.2.1, by decide⟩ (by simp [nfrcDupNegRt]) hit
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) := hMove w tr (by simp [nfrcDupNegRt, hp, hn])
              refine mask_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact ih k0 (Nat.lt_succ_self _) env' st' (.port i sNext) (.port i sNext) u' ⟨tag, live, hle⟩ (by simp [nfrcDupNegRt, hp, hn]) h

/-! #### `LAM × FRC` & `LAM × NFRC-` (Mask Remapping) -/

def remapMask [DecidableEq K] (mask : Nat → K → Bool) (p bd : Nat) : Nat → K → Bool :=
  fun m k => if m == bd then mask p k else mask m k

theorem remapMask_allTrue [DecidableEq K] (p bd : Nat) :
    remapMask (K := K) (fun _ _ => true) p bd = fun _ _ => true := by
  funext m k; unfold remapMask; split <;> rfl

private def remapEnv [DecidableEq K] (env : List (Nat × FanStack K)) (p bd : Nat) :
    List (Nat × FanStack K) :=
  env.map fun (m, mst) => (if m == p then bd else m, mst)

private theorem maskPositions_remap [DecidableEq K] (mask : Nat → K → Bool)
    {p bd target : Nat} {env : List (Nat × FanStack K)} {st : FanStack K}
    (hEnvLt : ∀ x ∈ env, x.1 < bd) (hTgtLt : target < bd) :
    maskPositions (remapMask mask p bd) (remapEnv env p bd) (if target == p then bd else target) st =
      maskPositions mask env target st := by
  have hMaskEq : remapMask mask p bd (if target == p then bd else target) = mask target := by
    funext k; unfold remapMask
    by_cases htp : target = p
    · subst target; simp
    · simp [htp, Nat.ne_of_lt hTgtLt]
  unfold maskPositions; rw [hMaskEq]
  suffices ∀ idx (l : List (Nat × FanStack K)), (∀ x ∈ l, x.1 < bd) →
      ((remapEnv l p bd).zipIdx idx).filterMap
        (fun ((x, xst), i) => if x == (if target == p then bd else target) && stackEqOn (mask target) xst st then some i else none) =
      (l.zipIdx idx).filterMap
        (fun ((x, xst), i) => if x == target && stackEqOn (mask target) xst st then some i else none) from
    this 0 env hEnvLt
  intro idx l hLt
  induction l generalizing idx with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, mst⟩
    have hmLt : m < bd := hLt (m, mst) List.mem_cons_self
    have hBeq : ((if m == p then bd else m) == (if target == p then bd else target)) = (m == target) := by
      by_cases hmp : m = p <;> by_cases htp : target = p
      · subst m; subst target; simp
      · subst m
        have h1 : (bd == target) = false := beq_eq_false_iff_ne.mpr (Ne.symm (Nat.ne_of_lt hTgtLt))
        have h2 : (p == target) = false := beq_eq_false_iff_ne.mpr (Ne.symm htp)
        simp [htp, h1, h2]
      · subst target
        have h1 : (m == bd) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hmLt)
        simp [hmp, h1]
      · simp [hmp, htp]
    have hMapCons : remapEnv ((m, mst) :: tl) p bd = (if m == p then bd else m, mst) :: remapEnv tl p bd := rfl
    rw [hMapCons]
    simp only [List.zipIdx_cons, List.filterMap_cons, hBeq]
    rw [ih (idx + 1) (fun x hx => hLt x (List.mem_cons_of_mem _ hx))]

private def lamFrcPatch : Net Tag :=
  ⟨[(0, .lam)], [(.port 0 0, .pin 2), (.port 0 1, .pin 0), (.port 0 2, .pin 1)]⟩
private theorem lamFrc_native_patch (bit : Bool) : nativeRhs bit .lam .frc = some lamFrcPatch := by
  cases bit <;> rfl
private def lamFrcRt (p n b : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i = p then if s = 1 then some (.port b 1) else if s = 2 then some (.port b 2) else none
    else if i = n then if s = 1 then some (.port b 0) else none
    else some (.port i s)

private theorem lamFrc_wires {g : Net Tag} {p n : Nat} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .lam .frc) (u v : Endpoint) :
    (contract nativeSignature g p n .lam .frc lamFrcPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ lamFrcRt p n g.nextId e = some u ∧ lamFrcRt p n g.nextId d = some v) := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug := [(0, .port b 1), (1, .port b 2), (2, .port b 0)]
  have hCong : FanNativeWires.Cong
      (lamFrcPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ ([] : List Wire).map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.outer (.port (b + 0) 0), .socket 2),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .socket 0),
       FanNativeWires.pack (.outer (.port (b + 0) 2), .socket 1)]
      [FanNativeWires.pack (.socket 0, .outer (.port b 1)),
       FanNativeWires.pack (.socket 1, .outer (.port b 2)),
       FanNativeWires.pack (.socket 2, .outer (.port b 0))]
    have hPack : ∀ s e, FanNativeWires.pack (.outer e, .socket s) = FanNativeWires.pack (.socket s, .outer e) :=
      fun s e => FanNativeWires.flip (.outer e) (.socket s)
    simp only [Nat.add_zero, hPack]
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.lam.aux.length e).map (FanNativeWires.plugAll ps) =
      (lamFrcRt p n b e).map ContractWire.Joint.outer := by
    intro e he; cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i; have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, lamFrcRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i; have hle : s ≤ 1 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, lamFrcRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, lamFrcRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  simpa using pendant_wire_iff reg cut ps [] rfl hCong (lamFrcRt p n b) hRt u v

theorem step_lam_frc_maskRead {mask : Nat → Option ForkKey → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.lam, .frc, none⟩)
    (input : maskReadWith mask r v) : maskReadWith (remapMask mask f.positiveId r.net.nextId) s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .frc := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lamFrc_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .lam .frc lamFrcPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .lam .frc :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → lamFrcRt p n bd e = some u →
        lamFrcRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (lamFrc_wires reg cut _ _).mpr ⟨_, _, hw, h1, h2⟩
    have hB0 : (bd, Tag.lam) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(0, .lam), by decide, by simp [bd]⟩)
    have hpLt : p < bd := r.net.lt_nextId_of_mem cut.2.1
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        (∀ x ∈ env, x.1 < bd) → RawSocket r.net e → lamFrcRt p n bd e = some z →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead (remapMask mask p bd) outG kf2 k (remapEnv env p bd) st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v (fun _ h => nomatch h) rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u hEnvLt valid tr hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; simp [eq, lamFrcRt, cut.1.symm] at tr
            obtain ⟨br, rfl⟩ := aux_of reg cut.2.1 w nz
            cases br with
            | true => rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit; simp [Bool.toNat_true, classify] at hit
            | false =>
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
              simp only [Bool.toNat_false, classify] at hit
              have wNew : outG.HasWire z (.port bd 1) := hMove w tr (by simp [lamFrcRt])
              rw [rawMaskRead_succ, stackMove_of_wire after kf2 wNew hB0 st]; dsimp only [classify]
              have hPos := maskPositions_remap mask (p := p) hEnvLt hpLt (st := st)
              simp only [beq_self_eq_true, ↓reduceIte] at hPos
              rw [hPos]; exact hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; simp [eq, lamFrcRt] at tr
              have rflS : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz; subst rflS
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit; dsimp only [classify] at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit
                dsimp only [classify] at hit
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                have wNew : outG.HasWire z (.port bd 0) := hMove w tr (by simp [lamFrcRt, cut.1.symm])
                rw [rawMaskRead_succ, stackMove_of_wire after kf2 wNew hB0 st]; dsimp only [classify]
                have hEnv' : (bd, st) :: remapEnv env p bd = remapEnv ((p, st) :: env) p bd := by simp [remapEnv]
                rw [hEnv']
                have hBody' := rawMaskRead_mono (m := k1 + 1) (ih k1 (by omega) ((p, st) :: env) st (.port p 2) (.port bd 2) body
                  (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hpLt; exact hEnvLt x hx')
                  ⟨.lam, cut.2.1, by decide⟩ (by simp [lamFrcRt]) hBody) (by omega)
                rw [hBody']; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) := hMove w tr (by simp [lamFrcRt, hp, hn])
              refine mask_surviving_dispatch reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro sNext hTag hCase h
                have hle : sNext ≤ tag.aux.length := by rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
                exact ih k0 (Nat.lt_succ_self _) env st (.port i sNext) (.port i sNext) u hEnvLt ⟨tag, live, hle⟩ (by simp [lamFrcRt, hp, hn]) h
              · intro hTag _ body hBody; subst hTag
                have hEnv' : (i, st) :: remapEnv env p bd = remapEnv ((i, st) :: env) p bd := by simp [remapEnv, hp]
                rw [hEnv']
                exact ih k0 (Nat.lt_succ_self _) ((i, st) :: env) st (.port i 2) (.port i 2) body
                  (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hiLt; exact hEnvLt x hx')
                  ⟨.lam, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) hBody
              · intro _ _
                have hPos := maskPositions_remap mask (p := p) hEnvLt hiLt (st := st)
                simp only [beq_eq_false_iff_ne.mpr hp, Bool.false_eq_true, ↓reduceIte] at hPos; exact hPos
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨ih k0 (Nat.lt_succ_self _) env st (.port i 0) (.port i 0) fn hEnvLt ⟨.app, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) hFn,
                       ih k0 (Nat.lt_succ_self _) env st (.port i 1) (.port i 1) arg hEnvLt ⟨.app, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) hArg⟩
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨ih k0 (Nat.lt_succ_self _) env st (.port i 2) (.port i 2) fn hEnvLt ⟨.lapp, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) hFn,
                       ih k0 (Nat.lt_succ_self _) env st (.port i 1) (.port i 1) arg hEnvLt ⟨.lapp, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) hArg⟩
              · intro hTag br _ h; subst hTag
                exact ih k0 (Nat.lt_succ_self _) env _ (.port i 0) (.port i 0) u hEnvLt ⟨.dupNeg, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) h
              · intro hTag _ br tl hTop h; subst hTag
                exact ⟨tl, hTop, ih k0 (Nat.lt_succ_self _) env _ (.port i (if br then 2 else 1)) (.port i (if br then 2 else 1)) u
                  hEnvLt ⟨.dupPos, live, by cases br <;> decide⟩ (by simp [lamFrcRt, hp, hn]) h⟩

private def lamNfrcPatch : Net Tag :=
  ⟨[(0, .lam), (1, .nfrcPos), (2, .nfrcNeg)],
   [(.pin 2, .port 0 0), (.pin 0, .port 1 0), (.pin 1, .port 2 0),
    (.port 0 1, .port 1 1), (.port 0 2, .port 2 1)]⟩
private theorem lamNfrc_native_patch (bit : Bool) : nativeRhs bit .lam .nfrcNeg = some lamNfrcPatch := by
  cases bit <;> rfl
private def lamNfrcRt (p n b : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i = p then if s = 1 then some (.port (b + 1) 0) else if s = 2 then some (.port (b + 2) 0) else none
    else if i = n then if s = 1 then some (.port b 0) else none
    else some (.port i s)

private theorem lamNfrc_wires {g : Net Tag} {p n : Nat} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .lam .nfrcNeg) (u v : Endpoint) :
    (contract nativeSignature g p n .lam .nfrcNeg lamNfrcPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ lamNfrcRt p n g.nextId e = some u ∧ lamNfrcRt p n g.nextId d = some v) ∨
      (u, v) ∈ [(.port g.nextId 1, .port (g.nextId + 1) 1), (.port g.nextId 2, .port (g.nextId + 2) 1)] ∨
      (v, u) ∈ [(.port g.nextId 1, .port (g.nextId + 1) 1), (.port g.nextId 2, .port (g.nextId + 2) 1)] := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug := [(0, .port (b + 1) 0), (1, .port (b + 2) 0), (2, .port b 0)]
  let intern : List Wire := [(.port b 1, .port (b + 1) 1), (.port b 2, .port (b + 2) 1)]
  have hCong : FanNativeWires.Cong
      (lamNfrcPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.socket 2, .outer (.port (b + 0) 0)),
       FanNativeWires.pack (.socket 0, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 1) 1)),
       FanNativeWires.pack (.outer (.port (b + 0) 2), .outer (.port (b + 2) 1))]
      [FanNativeWires.pack (.socket 0, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port b 0)),
       FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 1) 1)),
       FanNativeWires.pack (.outer (.port b 2), .outer (.port (b + 2) 1))]
    simp only [Nat.add_zero]
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.lam.aux.length e).map (FanNativeWires.plugAll ps) =
      (lamNfrcRt p n b e).map ContractWire.Joint.outer := by
    intro e he; cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i; have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, lamNfrcRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i; have hle : s ≤ 1 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, lamNfrcRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, lamNfrcRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  exact pendant_wire_iff reg cut ps intern rfl hCong (lamNfrcRt p n b) hRt u v

theorem step_lam_nfrc_maskRead {mask : Nat → Option ForkKey → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.lam, .nfrcNeg, none⟩)
    (input : maskReadWith mask r v) : maskReadWith (remapMask mask f.positiveId r.net.nextId) s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .nfrcNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lamNfrc_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .lam .nfrcNeg lamNfrcPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .lam .nfrcNeg :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → lamNfrcRt p n bd e = some u →
        lamNfrcRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (lamNfrc_wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hB0 : (bd, Tag.lam) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(0, .lam), by decide, by simp [bd]⟩)
    have hB1 : (bd + 1, Tag.nfrcPos) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(1, .nfrcPos), by decide, rfl⟩)
    have hB2 : (bd + 2, Tag.nfrcNeg) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(2, .nfrcNeg), by decide, rfl⟩)
    have hInt1 : outG.HasWire (.port bd 1) (.port (bd + 1) 1) := (lamNfrc_wires reg cut _ _).mpr (.inr (.inl List.mem_cons_self))
    have hInt2 : outG.HasWire (.port bd 2) (.port (bd + 2) 1) := (lamNfrc_wires reg cut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hpLt : p < bd := r.net.lt_nextId_of_mem cut.2.1
    obtain ⟨fuel, hit⟩ := input
    refine ⟨2 * fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        (∀ x ∈ env, x.1 < bd) → RawSocket r.net e → lamNfrcRt p n bd e = some z →
        rawMaskRead mask r.net kf1 k env st e = some u →
        rawMaskRead (remapMask mask p bd) outG kf2 (2 * k) (remapEnv env p bd) st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v (fun _ h => nomatch h) rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u hEnvLt valid tr hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawMaskRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; simp [eq, lamNfrcRt, cut.1.symm] at tr
            obtain ⟨br, rfl⟩ := aux_of reg cut.2.1 w nz
            cases br with
            | true => rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit; simp [Bool.toNat_true, classify] at hit
            | false =>
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
              simp only [Bool.toNat_false, classify] at hit
              have wNew : outG.HasWire z (.port (bd + 1) 0) := hMove w tr (by simp [lamNfrcRt])
              have hF : 2 * (k0 + 1) = (2 * k0) + 1 + 1 := by omega
              rw [hF, rawMaskRead_succ, stackMove_of_wire after kf2 wNew hB1 st]; dsimp only [classify]
              rw [rawMaskRead_succ, stackMove_of_wire after kf2 hInt1.symm hB0 st]; dsimp only [classify]
              have hPos := maskPositions_remap mask (p := p) hEnvLt hpLt (st := st)
              simp only [beq_self_eq_true, ↓reduceIte] at hPos
              rw [hPos]; exact hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; simp [eq, lamNfrcRt] at tr
              have rflS : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz; subst rflS
              rw [rawMaskRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit; dsimp only [classify] at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawMaskRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit
                dsimp only [classify] at hit
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                have wNew : outG.HasWire z (.port bd 0) := hMove w tr (by simp [lamNfrcRt, cut.1.symm])
                have hF : 2 * (k1 + 1 + 1) = (2 * k1 + 2) + 1 + 1 := by omega
                rw [hF, rawMaskRead_succ, stackMove_of_wire after kf2 wNew hB0 st]; dsimp only [classify]
                have hBodyStep : rawMaskRead (remapMask mask p bd) outG kf2 (2 * k1 + 2 + 1)
                    ((bd, st) :: remapEnv env p bd) st (.port bd 2) = some body := by
                  rw [rawMaskRead_succ, stackMove_of_wire after kf2 hInt2 hB2 st]; dsimp only [classify]
                  have hEnv' : (bd, st) :: remapEnv env p bd = remapEnv ((p, st) :: env) p bd := by simp [remapEnv]
                  rw [hEnv']
                  exact rawMaskRead_mono (ih k1 (by omega) ((p, st) :: env) st (.port p 2) (.port (bd + 2) 0) body
                    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hpLt; exact hEnvLt x hx')
                    ⟨.lam, cut.2.1, by decide⟩ (by simp [lamNfrcRt]) hBody) (by omega)
                rw [hBodyStep]; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) := hMove w tr (by simp [lamNfrcRt, hp, hn])
              have hF : 2 * (k0 + 1) = (2 * k0 + 1) + 1 := by omega
              rw [hF]
              refine mask_surviving_dispatch reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro sNext hTag hCase h
                have hle : sNext ≤ tag.aux.length := by rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
                exact rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) env st (.port i sNext) (.port i sNext) u hEnvLt ⟨tag, live, hle⟩ (by simp [lamNfrcRt, hp, hn]) h) (by omega)
              · intro hTag _ body hBody; subst hTag
                have hEnv' : (i, st) :: remapEnv env p bd = remapEnv ((i, st) :: env) p bd := by simp [remapEnv, hp]
                rw [hEnv']
                exact rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) ((i, st) :: env) st (.port i 2) (.port i 2) body
                  (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hiLt; exact hEnvLt x hx')
                  ⟨.lam, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) hBody) (by omega)
              · intro _ _
                have hPos := maskPositions_remap mask (p := p) hEnvLt hiLt (st := st)
                simp only [beq_eq_false_iff_ne.mpr hp, Bool.false_eq_true, ↓reduceIte] at hPos; exact hPos
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) env st (.port i 0) (.port i 0) fn hEnvLt ⟨.app, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) hFn) (by omega),
                       rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) env st (.port i 1) (.port i 1) arg hEnvLt ⟨.app, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) hArg) (by omega)⟩
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) env st (.port i 2) (.port i 2) fn hEnvLt ⟨.lapp, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) hFn) (by omega),
                       rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) env st (.port i 1) (.port i 1) arg hEnvLt ⟨.lapp, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) hArg) (by omega)⟩
              · intro hTag br _ h; subst hTag
                exact rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) env _ (.port i 0) (.port i 0) u hEnvLt ⟨.dupNeg, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) h) (by omega)
              · intro hTag _ br tl hTop h; subst hTag
                exact ⟨tl, hTop, rawMaskRead_mono (ih k0 (Nat.lt_succ_self _) env _ (.port i (if br then 2 else 1)) (.port i (if br then 2 else 1)) u
                  hEnvLt ⟨.dupPos, live, by cases br <;> decide⟩ (by simp [lamNfrcRt, hp, hn]) h) (by omega)⟩

/-! #### MASTER 26/26 UNCONDITIONAL `allTrue` THEOREM & AFFINE / BASIN `O2 + O3` CLOSURE -/

/-- **MASTER 26/26 UNCONDITIONAL `allTrue` PRESERVATION (`step_allTrue_stackRead_all_26_unconditional`)**:
    Under `KeyFaithfulFrame r f`, **ALL 26/26 NATIVE S8S10 INTERACTION RULES** — including arbitrary
    active-`.dupPos` `BETA` (via GoI reversibility), arbitrary `LAM × DUP-` (ZERO `NoAmbientPopInBody`),
    `ANN`, `COMM`, all 9 erasers, all 3 `LAPP` rotations, `LAPP × DUP-`, all 3 `DUP+` spreads, all 4
    `NFRC+` rules, and `LAM × {FRC, NFRC-}` — **100% UNCONDITIONALLY** preserve
    `stackReadWith (fun _ => true)` along `Term.Reduces` with **ZERO** structural side conditions! -/
theorem step_allTrue_stackRead_all_26_unconditional
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r s : RefState} {f : Frame}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (hKF : KeyFaithfulFrame r f)
    (input : stackReadWith (fun _ => true) r v) :
    ∃ w, v.Reduces w ∧ stackReadWith (fun _ => true) s w := by
  have wf := reference_compiled_wellFormed ct pre
  have hActPair : f.action.positive.principal = .pos ∧ f.action.negative.principal = .neg := by
    cases fire with | @fire _ _ a b _ cut _ => exact ⟨cut.2.2.2.1, cut.2.2.2.2.1⟩
  have hPairNone : f.action.positive ≠ .dupPos ∨ f.action.negative ≠ .dupNeg → f.action.pairing = none := by
    intro hNe
    cases fire with
    | @fire p n a b _ _ _ =>
      change a ≠ .dupPos ∨ b ≠ .dupNeg at hNe
      unfold frameOf actionOf
      have hB : (a == .dupPos && b == .dupNeg) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact hNe
      simp [hB]
  have hActOf : ∀ (pa pb : Tag), f.action.positive = pa → f.action.negative = pb →
      (pa ≠ .dupPos ∨ pb ≠ .dupNeg) → f.action = ⟨pa, pb, none⟩ := by
    intro pa pb h1 h2 hne
    cases hF : f.action with
    | mk p0 n0 pr =>
      simp only [hF] at h1 h2; subst p0; subst n0
      have hp := hPairNone (by simpa [hF] using hne)
      simp only [hF] at hp; subst pr; rfl
  rcases hPos : f.action.positive with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases hNeg : f.action.negative with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals
    try (rw [hPos] at hActPair; cases hActPair.1)
    try (rw [hNeg] at hActPair; cases hActPair.2)
  · exact step_allTrue_beta_stackRead_unconditional wf fire (hActOf .lam .app hPos hNeg (.inl (by decide))) input
  · exact ⟨v, .refl _, by simpa [stackReadWith, remapMask_allTrue] using step_lam_frc_maskRead wf fire (hActOf .lam .frc hPos hNeg (.inl (by decide))) input⟩
  · exact ⟨v, .refl _, by simpa [stackReadWith, remapMask_allTrue] using step_lam_nfrc_maskRead wf fire (hActOf .lam .nfrcNeg hPos hNeg (.inl (by decide))) input⟩
  · exact ⟨v, .refl _, step_eraser_maskRead wf fire (.inr hNeg) input⟩
  · exact ⟨v, .refl _, step_allTrue_lambdaCopy_unconditional ct pre fire (hActOf .lam .dupNeg hPos hNeg (.inl (by decide))) input⟩
  · exact ⟨v, .refl _, step_lapp_rotate_maskRead (.inl rfl) wf fire (hActOf .lapp .app hPos hNeg (.inl (by decide))) input⟩
  · exact ⟨v, .refl _, step_lapp_rotate_maskRead (.inr (.inl rfl)) wf fire (hActOf .lapp .frc hPos hNeg (.inl (by decide))) input⟩
  · exact ⟨v, .refl _, step_lapp_rotate_maskRead (.inr (.inr rfl)) wf fire (hActOf .lapp .nfrcNeg hPos hNeg (.inl (by decide))) input⟩
  · exact ⟨v, .refl _, step_eraser_maskRead wf fire (.inr hNeg) input⟩
  · exact ⟨v, .refl _, step_lapp_dupNeg_maskRead ct pre fire (hActOf .lapp .dupNeg hPos hNeg (.inl (by decide))) input⟩
  · exact ⟨v, .refl _, step_nfrc_app_maskRead wf fire (hActOf .nfrcPos .app hPos hNeg (.inl (by decide))) input⟩
  · exact ⟨v, .refl _, step_nfrc_frc_maskRead wf fire (hActOf .nfrcPos .frc hPos hNeg (.inl (by decide))) input⟩
  · exact ⟨v, .refl _, step_nfrc_nfrc_maskRead wf fire (hActOf .nfrcPos .nfrcNeg hPos hNeg (.inl (by decide))) input⟩
  · exact ⟨v, .refl _, step_eraser_maskRead wf fire (.inr hNeg) input⟩
  · exact ⟨v, .refl _, step_nfrc_dupNeg_maskRead ct pre fire (hActOf .nfrcPos .dupNeg hPos hNeg (.inl (by decide))) input⟩
  · exact ⟨v, .refl _, step_eraser_maskRead wf fire (.inl hPos) input⟩
  · exact ⟨v, .refl _, step_eraser_maskRead wf fire (.inl hPos) input⟩
  · exact ⟨v, .refl _, step_eraser_maskRead wf fire (.inl hPos) input⟩
  · exact ⟨v, .refl _, step_eraser_maskRead wf fire (.inl hPos) input⟩
  · exact ⟨v, .refl _, step_eraser_maskRead wf fire (.inl hPos) input⟩
  · exact ⟨v, .refl _, step_dupPos_app_maskRead ct pre fire (hActOf .dupPos .app hPos hNeg (.inr (by decide))) input⟩
  · exact ⟨v, .refl _, step_dupPos_unary_maskRead (.inl rfl) ct pre fire (hActOf .dupPos .frc hPos hNeg (.inr (by decide))) input⟩
  · exact ⟨v, .refl _, step_dupPos_unary_maskRead (.inr rfl) ct pre fire (hActOf .dupPos .nfrcNeg hPos hNeg (.inr (by decide))) input⟩
  · exact ⟨v, .refl _, step_eraser_maskRead wf fire (.inr hNeg) input⟩
  · rcases hP : f.action.pairing with _ | bit
    · cases fire with | @fire p n a b _ _ _ => simp [frameOf, actionOf] at hPos hNeg hP; subst_vars; simp at hP
    · cases bit with
      | true =>
        have hA : f.action = ⟨.dupPos, .dupNeg, some true⟩ := by
          cases hF : f.action; simp [hF] at hPos hNeg hP; subst_vars; rfl
        rcases hKF hPos hNeg with ⟨_, hSameK⟩ | hComm
        · exact ⟨v, .refl _, step_ann_maskRead ct pre fire hA hSameK input⟩
        · unfold isValidFanComm at hComm; rw [hA] at hComm; cases hComm
      | false =>
        have hA : f.action = ⟨.dupPos, .dupNeg, some false⟩ := by
          cases hF : f.action; simp [hF] at hPos hNeg hP; subst_vars; rfl
        rcases hKF hPos hNeg with ⟨hP1, _⟩ | hComm
        · rw [hA] at hP1; cases hP1
        · exact ⟨v, .refl _, step_comm_maskRead ct pre fire hComm (fun _ => ⟨rfl, rfl⟩) input⟩

private theorem steps_snoc {R : α → α → Prop} {k : Nat} {a b c : α}
    (h : Steps R k a b) (s : R b c) : Steps R (k + 1) a c := by
  induction h with
  | nil => exact .cons s .nil
  | cons edge _ ih => exact .cons edge (ih s)

/-- **Unconditional Multi-Step `allTrue` Adequacy From Any Basin State**:
    From ANY reachable state `r` that enters `stackReadWith (fun _ => true) r v` (whether an affine
    initial net, a post-β non-affine state with linear remaining lambdas, or any `BoxScopedBalancedNet`),
    EVERY future `KeyFaithfulTrace o fs r z` across ALL 26/26 native rules preserves
    `stackReadWith (fun _ => true)` along `Term.Reduces` AND yields exact upstream `ScopedReferenceReading`! -/
theorem trace_allTrue_stackRead_adequacy_from
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {fs : List Frame} {r z : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r)
    (hKF : KeyFaithfulTrace o fs r z)
    (hInit : stackReadWith (fun _ => true) r v) :
    ∃ w, v.Reduces w ∧ stackReadWith (fun _ => true) z w ∧
      (∀ u, ScopedReferenceReading.reading.denotes (LampingPublicCriterion.retained z) u ↔ u = w) := by
  suffices hGen : ∀ (fs : List Frame) (steps : Nat) (r z : RefState) (v : Term),
      Steps (RefStep o) steps (refInit A t) r →
      KeyFaithfulTrace o fs r z →
      stackReadWith (fun _ => true) r v →
      ∃ w, v.Reduces w ∧ stackReadWith (fun _ => true) z w ∧ Steps (RefStep o) (steps + fs.length) (refInit A t) z by
    obtain ⟨w, hRed, hSR, hSteps⟩ := hGen fs steps r z v pre hKF hInit
    have hDen := stackRead_reachable ct hSteps ⟨fun _ => true, hSR⟩
    exact ⟨w, hRed, hSR, fun u => ⟨fun h => ScopedReferenceReading.reading.unique h hDen, fun e => e ▸ hDen⟩⟩
  intro fs
  induction fs with
  | nil =>
    intro steps r z v pre hKF hIn
    cases hKF
    exact ⟨v, .refl _, hIn, pre⟩
  | cons f rest ih =>
    intro steps r z v pre hKF hIn
    obtain ⟨mid, fire, hKFf, hRest⟩ := hKF
    obtain ⟨v1, hRed1, hSR1⟩ := step_allTrue_stackRead_all_26_unconditional ct pre fire hKFf hIn
    obtain ⟨w, hRed2, hSR2, hSteps2⟩ := ih (steps + 1) mid z v1 (steps_snoc pre ⟨f, fire⟩) hRest hSR1
    have hEq : steps + (rest.length + 1) = (steps + 1) + rest.length := by omega
    exact ⟨w, reduces_trans hRed1 hRed2, hSR2, hEq ▸ hSteps2⟩

/-- **Unconditional `O2 + O3` Closure From Any `allTrue` Basin State**:
    Whenever a reachable state `r` enters `stackReadWith (fun _ => true) r v` with `t.Reduces v`,
    EVERY subsequent `KeyFaithfulTrace` to a whole-net halt `z` unconditionally closes `t.NormalFormOf w`,
    upstream `projects`, upstream `remainingScopes`, and both `O2` and `O3`! -/
theorem halt_allTrue_o2_o3_closure_from
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {fs : List Frame} {r z : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r)
    (hRed0 : t.Reduces v)
    (hKF : KeyFaithfulTrace o fs r z) (hTerm : NoActivePair nativeSignature z.net)
    (hInit : stackReadWith (fun _ => true) r v) :
    (∃ w, stackReadWith (fun _ => true) z w ∧ t.NormalFormOf w ∧
      ScopedReferenceReading.projects t (LampingPublicCriterion.retained z) ∧
      NativeReferenceCoverage.remainingScopes t z ∧
      (∀ u, ScopedReferenceReading.reading.denotes (LampingPublicCriterion.retained z) u ↔ u = w)) ∧
    (∀ u, ReadsRoot z.net u → Quot.mk Term.Beta t = Quot.mk Term.Beta u) := by
  obtain ⟨w, hRed1, hSR, hObs⟩ := trace_allTrue_stackRead_adequacy_from ct pre hKF hInit
  have hSteps : Steps (RefStep o) (steps + fs.length) (refInit A t) z := by
    clear hInit hRed1 hSR hObs
    induction fs generalizing steps r with
    | nil => cases hKF; exact pre
    | cons f rest ih =>
      obtain ⟨mid, fire, _, hRest⟩ := hKF
      have hEq : steps + (rest.length + 1) = (steps + 1) + rest.length := by omega
      exact hEq ▸ ih (steps_snoc pre ⟨f, fire⟩) hRest
  have hStop := (ref_terminal_iff o z).mpr hTerm
  have hNorm := stackRead_terminal_normal ct hSteps hStop ⟨fun _ => true, hSR⟩
  have hNF : t.NormalFormOf w := ⟨reduces_trans hRed0 hRed1, hNorm⟩
  have hProj : ScopedReferenceReading.projects t (LampingPublicCriterion.retained z) :=
    (ScopedReferenceReading.projects_iff ct).mpr ⟨w, (hObs w).mpr rfl, hNF⟩
  have hRem : NativeReferenceCoverage.remainingScopes t z :=
    (NativeReferenceCoverage.remainingScopes_iff ct hSteps).mpr
      ((NativeReferenceObligations.scopedResult_iff ct).mpr hProj)
  refine ⟨⟨w, hSR, hNF, hProj, hRem, hObs⟩, fun u hOrd => ?_⟩
  exact (NativePrefixPublicRead.ordinary_halt_iff_conversion ct hSteps hStop hOrd).mp hProj

/-- **Universal Affine Initial Basin Theorem (`stackReadWith_refInit_affine_allTrue`)**:
    For EVERY placement `A` and EVERY closed affine term `t`, `refInit A t` is fan-free and hence
    immediately satisfies `stackReadWith (fun _ => true) (refInit A t) t`! -/
theorem stackReadWith_refInit_affine_allTrue (A : Placement) {t : Term} (ct : t.Closed) (aff : t.Affine) :
    stackReadWith (fun _ => true) (refInit A t) t := by
  have hFF : FanFree (compileRoot A t) := aff.fanFree A
  have wf := compileRoot_wellFormed A t ct
  have reg := Regular.of_wellFormed wf
  obtain ⟨fuel, hit⟩ := readsRoot_implies_stackRead (r := refInit A t)
    ⟨_, DemandTransparentRead.compile_at_bound A ct⟩
  refine ⟨fuel, ?_⟩
  suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey))) (e : Endpoint) (u : Term),
      (∀ x ∈ env, x.2 = []) →
      rawMaskRead (fun _ _ => false) (compileRoot A t) (labelKey (refInit A t)) k env [] e = some u →
      rawMaskRead (fun _ _ => true) (compileRoot A t) (labelKey (refInit A t)) k env [] e = some u from
    hGen fuel [] (.pin 0) t (fun _ h => nomatch h) hit
  intro k
  induction k with
  | zero => intro _ _ _ _ h; cases h
  | succ k ih =>
    intro env e u hEnv hit
    rw [rawMaskRead_succ] at hit ⊢
    cases hm : Readback.mate (compileRoot A t) e with
    | none => simp [hm, stackMove] at hit ⊢
    | some ep =>
      cases ep with
      | pin _ => simp [hm, stackMove] at hit ⊢
      | port i slot =>
        cases hl : Readback.label (compileRoot A t) i with
        | none => simp [hm, hl, stackMove, classify] at hit ⊢
        | some tag =>
          have hLive : (i, tag) ∈ (compileRoot A t).nodes := PassiveReadNormal.label_live hl
          have hNotFan := hFF i tag hLive
          have hMove : stackMove (compileRoot A t) (labelKey (refInit A t)) e [] = (classify (some tag) i slot, []) := by
            unfold stackMove; rw [hm]; dsimp only; rw [hl]
            cases tag with
            | dupPos => exact (hNotFan.1 rfl).elim
            | dupNeg => exact (hNotFan.2 rfl).elim
            | lam | app | lapp | frc | nfrcNeg | nfrcPos | eraNeg | eraPos => rfl
          rw [hMove] at hit ⊢; dsimp only at hit ⊢
          cases hCl : classify (some tag) i slot with
          | stuck => simp [hCl] at hit
          | binder m =>
            simp only [hCl] at hit ⊢
            have hPos : maskPositions (fun _ _ => true) env m [] = maskPositions (fun _ _ => false) env m [] := by
              unfold maskPositions
              suffices ∀ idx (l : List (Nat × FanStack (Option ForkKey))), (∀ x ∈ l, x.2 = []) →
                  (l.zipIdx idx).filterMap (fun ((x, xst), q) => if x == m && stackEqOn (fun _ => true) xst [] then some q else none) =
                  (l.zipIdx idx).filterMap (fun ((x, xst), q) => if x == m && stackEqOn (fun _ => false) xst [] then some q else none) from
                this 0 env hEnv
              intro idx l hL; induction l generalizing idx with
              | nil => rfl
              | cons hd tl ihl =>
                rcases hd with ⟨x, xst⟩
                have hx : xst = [] := hL (x, xst) List.mem_cons_self
                subst hx
                simp only [List.zipIdx_cons, List.filterMap_cons, stackEqOn_refl, Bool.and_true,
                  ihl (idx + 1) (fun y hy => hL y (List.mem_cons_of_mem _ hy))]
            rw [hPos]; exact hit
          | abstraction m =>
            simp only [hCl] at hit ⊢
            obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
            rw [ih ((m, []) :: env) (.port m 2) body
              (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; rfl; exact hEnv y hy') hB]; rfl
          | application f1 a1 =>
            simp only [hCl] at hit ⊢
            obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
            obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
            rw [ih env f1 fn hEnv hF, ih env a1 arg hEnv hA]; rfl
          | follow p1 =>
            simp only [hCl] at hit ⊢; exact ih env p1 u hEnv hit

end Remaining24RulesAndMasterAll26

end Part1GoIReversibilityAndAll26

/-! ============================================================================
    PART 2 — `BoxScopedNet`, Universal `boxScopedNet_refInit`, Per-Key Upgrade
             (`maskRead_upgrade_of_balanced`), `PrePushRef` Unconditional
             `LAM × DUP-` Preservation (Zero `NoAmbientPopInBody`), &
             `BoxScopedBalancedNet` 26/26 `O2 + O3` Closure
    ============================================================================ -/

section Part2BoxScopedNetAndPrePushRef

/-! ### 2.1 Signed-Depth `StackDelta`, `IndLamBodyReachStop`, & Generalized Per-Key Upgrade -/

abbrev StackDelta (K : Type) := List (K × (List Bool × Nat))

def dEmpty {K : Type} : StackDelta K := []

def dGet [DecidableEq K] (d : StackDelta K) (k : K) : List Bool × Nat :=
  match d with
  | [] => ([], 0)
  | (k', v) :: rest => if k = k' then v else dGet rest k

def dSet [DecidableEq K] (d : StackDelta K) (k : K) (v : List Bool × Nat) : StackDelta K :=
  (k, v) :: d

theorem dGet_dEmpty [DecidableEq K] (k : K) : dGet (dEmpty : StackDelta K) k = ([], 0) := rfl

theorem dGet_dSet [DecidableEq K] (d : StackDelta K) (k j : K) (v : List Bool × Nat) :
    dGet (dSet d k v) j = if j = k then v else dGet d j := rfl

def dPush [DecidableEq K] (k : K) (b : Bool) (d : StackDelta K) : StackDelta K :=
  let (ps, np) := dGet d k
  dSet d k (b :: ps, np)

def dPopAmb [DecidableEq K] (k : K) (d : StackDelta K) : StackDelta K :=
  let (ps, np) := dGet d k
  dSet d k (ps, np + 1)

theorem dGet_dPush [DecidableEq K] (k j : K) (b : Bool) (d : StackDelta K) :
    dGet (dPush k b d) j = if j = k then (b :: (dGet d k).1, (dGet d k).2) else dGet d j := by
  unfold dPush; rw [dGet_dSet]

theorem dGet_dPopAmb [DecidableEq K] (k j : K) (d : StackDelta K) :
    dGet (dPopAmb k d) j = if j = k then ((dGet d k).1, (dGet d k).2 + 1) else dGet d j := by
  unfold dPopAmb; rw [dGet_dSet]

def DeltaIdentityOn [DecidableEq K] (d : StackDelta K) (k : K) : Prop :=
  dGet d k = ([], 0)

def DeltaIdentity [DecidableEq K] (d : StackDelta K) : Prop :=
  ∀ k, DeltaIdentityOn d k

def ApplyDelta [DecidableEq K] (d : StackDelta K) (mst st : FanStack K) : Prop :=
  ∀ k, ∃ dropped base : List Bool,
    dropped.length = (dGet d k).2 ∧
    lGet mst k = dropped ++ base ∧
    lGet st k = (dGet d k).1 ++ base

theorem applyDelta_empty [DecidableEq K] {mst st : FanStack K} (h : stackEq mst st = true) :
    ApplyDelta (dEmpty : StackDelta K) mst st := by
  intro k
  exact ⟨[], lGet st k, rfl, (stackEq_iff mst st).mp h k, rfl⟩

theorem applyDelta_push [DecidableEq K] {d : StackDelta K} {mst st : FanStack K}
    (h : ApplyDelta d mst st) (k : K) (b : Bool) :
    ApplyDelta (dPush k b d) mst (lPush k b st) := by
  intro j
  obtain ⟨dropped, base, hLen, hM, hS⟩ := h j
  rw [dGet_dPush, lGet_lPush]
  by_cases hjk : j = k
  · subst j; exact ⟨dropped, base, by simpa using hLen, hM, by simpa [List.cons_append] using congrArg (b :: ·) hS⟩
  · simp only [hjk, ↓reduceIte]; exact ⟨dropped, base, hLen, hM, hS⟩

theorem applyDelta_popLocal [DecidableEq K] {d : StackDelta K} {mst st : FanStack K}
    (h : ApplyDelta d mst st) {k : K} {b : Bool} {tl ps : List Bool} {np : Nat}
    (hTop : lGet st k = b :: tl) (hD : dGet d k = (b :: ps, np)) :
    ApplyDelta (dSet d k (ps, np)) mst (lSet st k tl) := by
  intro j
  obtain ⟨dropped, base, hLen, hM, hS⟩ := h j
  rw [dGet_dSet, lGet_lSet]
  by_cases hjk : j = k
  · subst j; rw [if_pos rfl, if_pos rfl]
    rw [hTop, hD] at hS
    exact ⟨dropped, base, by simpa [hD] using hLen, hM, (List.cons.inj hS).2⟩
  · rw [if_neg hjk, if_neg hjk]; exact ⟨dropped, base, hLen, hM, hS⟩

theorem applyDelta_popAmb [DecidableEq K] {d : StackDelta K} {mst st : FanStack K}
    (h : ApplyDelta d mst st) {k : K} {b : Bool} {tl : List Bool} {np : Nat}
    (hTop : lGet st k = b :: tl) (hD : dGet d k = ([], np)) :
    ApplyDelta (dPopAmb k d) mst (lSet st k tl) := by
  intro j
  obtain ⟨dropped, base, hLen, hM, hS⟩ := h j
  rw [dGet_dPopAmb, lGet_lSet]
  by_cases hjk : j = k
  · subst j; rw [if_pos rfl, if_pos rfl]
    rw [hTop, hD] at hS
    have hBase : base = b :: tl := by simpa using hS.symm
    subst hBase
    refine ⟨dropped ++ [b], tl, ?_, ?_, by simp [hD]⟩
    · simp only [List.length_append, List.length_singleton]; rw [hD] at hLen; simpa [hD] using hLen
    · simpa [List.append_assoc] using hM
  · rw [if_neg hjk, if_neg hjk]; exact ⟨dropped, base, hLen, hM, hS⟩

theorem applyDelta_identityOn [DecidableEq K] {d : StackDelta K} {mst st : FanStack K}
    (h : ApplyDelta d mst st) {k : K} (hId : DeltaIdentityOn d k) :
    lGet mst k = lGet st k := by
  obtain ⟨dropped, base, hLen, hM, hS⟩ := h k
  rw [hId] at hLen hS
  have hDrop : dropped = [] := List.eq_nil_of_length_eq_zero hLen
  rw [hM, hS, hDrop]

/-- Exact signed-depth inductive reachability inside the body of lambda `lamId` avoiding `Stop`. -/
inductive IndLamBodyReachStop [DecidableEq K] (g : Net Tag) (kf : Nat → Tag → K)
    (lamId : Nat) (Stop : Nat → Prop) : Endpoint → StackDelta K → Prop where
  | seed : IndLamBodyReachStop g kf lamId Stop (.port lamId 2) dEmpty
  | lam {e d i} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 0) → (i, .lam) ∈ g.nodes → ¬ Stop i →
      IndLamBodyReachStop g kf lamId Stop (.port i 2) d
  | app0 {e d i} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 2) → (i, .app) ∈ g.nodes → ¬ Stop i →
      IndLamBodyReachStop g kf lamId Stop (.port i 0) d
  | app1 {e d i} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 2) → (i, .app) ∈ g.nodes → ¬ Stop i →
      IndLamBodyReachStop g kf lamId Stop (.port i 1) d
  | lapp2 {e d i} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 0) → (i, .lapp) ∈ g.nodes → ¬ Stop i →
      IndLamBodyReachStop g kf lamId Stop (.port i 2) d
  | lapp1 {e d i} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 0) → (i, .lapp) ∈ g.nodes → ¬ Stop i →
      IndLamBodyReachStop g kf lamId Stop (.port i 1) d
  | unary0 {e d i tag} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 0) → (i, tag) ∈ g.nodes →
      (tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) → ¬ Stop i →
      IndLamBodyReachStop g kf lamId Stop (.port i 1) d
  | unary1 {e d i tag} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 1) → (i, tag) ∈ g.nodes →
      (tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) → ¬ Stop i →
      IndLamBodyReachStop g kf lamId Stop (.port i 0) d
  | dupNeg1 {e d i} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 1) → (i, .dupNeg) ∈ g.nodes → ¬ Stop i →
      IndLamBodyReachStop g kf lamId Stop (.port i 0) (dPush (kf i .dupNeg) false d)
  | dupNeg2 {e d i} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 2) → (i, .dupNeg) ∈ g.nodes → ¬ Stop i →
      IndLamBodyReachStop g kf lamId Stop (.port i 0) (dPush (kf i .dupNeg) true d)
  | dupPosLocal {e d i b ps np} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 0) → (i, .dupPos) ∈ g.nodes → ¬ Stop i →
      dGet d (kf i .dupPos) = (b :: ps, np) →
      IndLamBodyReachStop g kf lamId Stop (.port i (if b then 2 else 1)) (dSet d (kf i .dupPos) (ps, np))
  | dupPosAmb1 {e d i np} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 0) → (i, .dupPos) ∈ g.nodes → ¬ Stop i →
      dGet d (kf i .dupPos) = ([], np) →
      IndLamBodyReachStop g kf lamId Stop (.port i 1) (dPopAmb (kf i .dupPos) d)
  | dupPosAmb2 {e d i np} : IndLamBodyReachStop g kf lamId Stop e d →
      g.HasWire e (.port i 0) → (i, .dupPos) ∈ g.nodes → ¬ Stop i →
      dGet d (kf i .dupPos) = ([], np) →
      IndLamBodyReachStop g kf lamId Stop (.port i 2) (dPopAmb (kf i .dupPos) d)

abbrev IndLamBodyReach [DecidableEq K] (g : Net Tag) (kf : Nat → Tag → K) (lamId : Nat) :=
  IndLamBodyReachStop g kf lamId (fun _ => False)

def StructuralDeltaBalancedOn (r : RefState) (lamId : Nat) (k : Option ForkKey) : Prop :=
  ∀ e d, IndLamBodyReach r.net (labelKey r) lamId e d →
    r.net.HasWire e (.port lamId 1) → DeltaIdentityOn d k

def StructuralDeltaBalanced (r : RefState) (lamId : Nat) : Prop :=
  ∀ k, StructuralDeltaBalancedOn r lamId k

def AllLamsDeltaBalanced (r : RefState) : Prop :=
  ∀ lamId, (lamId, .lam) ∈ r.net.nodes → StructuralDeltaBalanced r lamId

/-- **Generalized Per-Key Mask Upgrade Theorem (`maskRead_upgrade_of_balanced`)**:
    Whenever two per-key masks `m₁` and `m₂` differ ONLY on `(lamId, k)` pairs satisfying
    `StructuralDeltaBalancedOn r lamId k`, `maskReadWith m₁ r v → maskReadWith m₂ r v` at the
    EXACT same fuel! Unifies single-key mask upgrades AND full `allFalse → allTrue` upgrades! -/
theorem maskRead_upgrade_of_balanced {m₁ m₂ : Nat → Option ForkKey → Bool}
    {r : RefState} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (hDiff : ∀ lamId k, (lamId, .lam) ∈ r.net.nodes → m₁ lamId k ≠ m₂ lamId k →
      StructuralDeltaBalancedOn r lamId k)
    (input : maskReadWith m₁ r v) : maskReadWith m₂ r v := by
  have reg := Regular.of_wellFormed wf
  let kf := labelKey r
  obtain ⟨fuel, hit⟩ := input
  refine ⟨fuel, ?_⟩
  let EnvDelta (env : List (Nat × FanStack (Option ForkKey))) (e : Endpoint) (st : FanStack (Option ForkKey)) : Prop :=
    ∀ x ∈ env, (x.1, .lam) ∈ r.net.nodes ∧ ∃ d, IndLamBodyReach r.net kf x.1 e d ∧ ApplyDelta d x.2 st
  suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
      (st : FanStack (Option ForkKey)) (e : Endpoint) (u : Term),
      RawSocket r.net e → EnvDelta env e st →
      rawMaskRead m₁ r.net kf k env st e = some u →
      rawMaskRead m₂ r.net kf k env st e = some u from
    hGen fuel [] [] (.pin 0) v rfl (fun _ h => nomatch h) hit
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ k ih =>
    intro env st e u valid hED hit
    obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
    cases target with
    | pin _ => rw [rawMaskRead_succ] at hit ⊢; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit ⊢
    | port i slot =>
      obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
      rw [rawMaskRead_succ, stackMove_of_wire reg kf w live st] at hit ⊢
      cases tag with
      | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
      | frc =>
        rcases slot with _ | s1
        · dsimp only [classify] at hit ⊢
          exact ih env st (.port i 1) u ⟨.frc, live, by decide⟩
            (fun x hx => let ⟨hL, d, hR, hA⟩ := hED x hx; ⟨hL, d, .unary0 hR w live (.inl rfl) id, hA⟩) hit
        · rcases s1 with _ | _
          · dsimp only [classify] at hit ⊢
            exact ih env st (.port i 0) u ⟨.frc, live, by decide⟩
              (fun x hx => let ⟨hL, d, hR, hA⟩ := hED x hx; ⟨hL, d, .unary1 hR w live (.inl rfl) id, hA⟩) hit
          · simp [classify] at hit
      | nfrcPos =>
        rcases slot with _ | s1
        · dsimp only [classify] at hit ⊢
          exact ih env st (.port i 1) u ⟨.nfrcPos, live, by decide⟩
            (fun x hx => let ⟨hL, d, hR, hA⟩ := hED x hx; ⟨hL, d, .unary0 hR w live (.inr (.inl rfl)) id, hA⟩) hit
        · rcases s1 with _ | _
          · dsimp only [classify] at hit ⊢
            exact ih env st (.port i 0) u ⟨.nfrcPos, live, by decide⟩
              (fun x hx => let ⟨hL, d, hR, hA⟩ := hED x hx; ⟨hL, d, .unary1 hR w live (.inr (.inl rfl)) id, hA⟩) hit
          · simp [classify] at hit
      | nfrcNeg =>
        rcases slot with _ | s1
        · dsimp only [classify] at hit ⊢
          exact ih env st (.port i 1) u ⟨.nfrcNeg, live, by decide⟩
            (fun x hx => let ⟨hL, d, hR, hA⟩ := hED x hx; ⟨hL, d, .unary0 hR w live (.inr (.inr rfl)) id, hA⟩) hit
        · rcases s1 with _ | _
          · dsimp only [classify] at hit ⊢
            exact ih env st (.port i 0) u ⟨.nfrcNeg, live, by decide⟩
              (fun x hx => let ⟨hL, d, hR, hA⟩ := hED x hx; ⟨hL, d, .unary1 hR w live (.inr (.inr rfl)) id, hA⟩) hit
          · simp [classify] at hit
      | lam =>
        rcases slot with _ | s1
        · dsimp only [classify] at hit ⊢
          obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
          have hED' : EnvDelta ((i, st) :: env) (.port i 2) st := by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨live, dEmpty, .seed, applyDelta_empty (stackEq_refl st)⟩
            · obtain ⟨hL, d, hR, hA⟩ := hED x hx'; exact ⟨hL, d, .lam hR w live id, hA⟩
          rw [ih ((i, st) :: env) st (.port i 2) body ⟨.lam, live, by decide⟩ hED' hB]; rfl
        · rcases s1 with _ | _
          · dsimp only [classify] at hit ⊢
            have hPos : maskPositions m₂ env i st = maskPositions m₁ env i st := by
              unfold maskPositions
              suffices ∀ idx (l : List (Nat × FanStack (Option ForkKey))), (∀ x ∈ l, x ∈ env) →
                  (l.zipIdx idx).filterMap (fun ((x, xst), q) => if x == i && stackEqOn (m₂ i) xst st then some q else none) =
                  (l.zipIdx idx).filterMap (fun ((x, xst), q) => if x == i && stackEqOn (m₁ i) xst st then some q else none) from
                this 0 env (fun _ h => h)
              intro idx l hl; induction l generalizing idx with
              | nil => rfl
              | cons hd tl ihl =>
                rcases hd with ⟨x, xst⟩
                simp only [List.zipIdx_cons, List.filterMap_cons]
                by_cases hxi : x = i
                · subst x
                  obtain ⟨_, d, hR, hA⟩ := hED (i, xst) (hl _ List.mem_cons_self)
                  have hEq : stackEqOn (m₂ i) xst st = stackEqOn (m₁ i) xst st := by
                    apply Bool.eq_iff_iff.mpr; rw [stackEqOn_iff, stackEqOn_iff]
                    constructor
                    · intro h kk hk1
                      by_cases hk2 : m₂ i kk = true
                      · exact h kk hk2
                      · have hNe : m₁ i kk ≠ m₂ i kk := by rw [hk1]; exact fun e => hk2 e.symm
                        exact applyDelta_identityOn hA (hDiff i kk live hNe e d hR w)
                    · intro h kk hk2
                      by_cases hk1 : m₁ i kk = true
                      · exact h kk hk1
                      · have hNe : m₁ i kk ≠ m₂ i kk := by rw [hk2]; exact fun e => hk1 e
                        exact applyDelta_identityOn hA (hDiff i kk live hNe e d hR w)
                  simp only [beq_self_eq_true, Bool.true_and, hEq, ihl (idx + 1) (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
                · simp only [beq_eq_false_iff_ne.mpr hxi, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                    ihl (idx + 1) (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
            rw [hPos]; exact hit
          · simp [classify] at hit
      | app =>
        rcases slot with _ | s1
        · simp [classify] at hit
        · rcases s1 with _ | s2
          · simp [classify] at hit
          · rcases s2 with _ | _
            · dsimp only [classify] at hit ⊢
              obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
              rw [ih env st (.port i 0) fn ⟨.app, live, by decide⟩
                    (fun x hx => let ⟨hL, d, hRd, hAd⟩ := hED x hx; ⟨hL, d, .app0 hRd w live id, hAd⟩) hF,
                  ih env st (.port i 1) arg ⟨.app, live, by decide⟩
                    (fun x hx => let ⟨hL, d, hRd, hAd⟩ := hED x hx; ⟨hL, d, .app1 hRd w live id, hAd⟩) hA]; rfl
            · simp [classify] at hit
      | lapp =>
        rcases slot with _ | _
        · dsimp only [classify] at hit ⊢
          obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
          obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
          rw [ih env st (.port i 2) fn ⟨.lapp, live, by decide⟩
                (fun x hx => let ⟨hL, d, hRd, hAd⟩ := hED x hx; ⟨hL, d, .lapp2 hRd w live id, hAd⟩) hF,
              ih env st (.port i 1) arg ⟨.lapp, live, by decide⟩
                (fun x hx => let ⟨hL, d, hRd, hAd⟩ := hED x hx; ⟨hL, d, .lapp1 hRd w live id, hAd⟩) hA]; rfl
        · simp [classify] at hit
      | dupNeg =>
        rcases slot with _ | s1
        · simp at hit
        · rcases s1 with _ | s2
          · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
            exact ih env _ (.port i 0) u ⟨.dupNeg, live, by decide⟩
              (fun x hx => let ⟨hL, d, hRd, hAd⟩ := hED x hx; ⟨hL, _, .dupNeg1 hRd w live id, applyDelta_push hAd _ false⟩) hit
          · rcases s2 with _ | _
            · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
              exact ih env _ (.port i 0) u ⟨.dupNeg, live, by decide⟩
                (fun x hx => let ⟨hL, d, hRd, hAd⟩ := hED x hx; ⟨hL, _, .dupNeg2 hRd w live id, applyDelta_push hAd _ true⟩) hit
            · simp at hit
      | dupPos =>
        rcases slot with _ | _
        · simp only [beq_self_eq_true, ↓reduceIte, lPop] at hit ⊢
          cases hTop : lGet st (kf i .dupPos) with
          | nil => simp [hTop] at hit
          | cons br tl =>
            simp only [hTop] at hit ⊢
            refine ih env (lSet st (kf i .dupPos) tl) (.port i (if br then 2 else 1)) u
              ⟨.dupPos, live, by cases br <;> decide⟩ (fun x hx => ?_) hit
            obtain ⟨hL, d, hRd, hAd⟩ := hED x hx
            cases hD : dGet d (kf i .dupPos) with
            | mk ps np =>
              cases ps with
              | nil =>
                cases br with
                | false => exact ⟨hL, _, .dupPosAmb1 hRd w live id hD, applyDelta_popAmb hAd hTop hD⟩
                | true => exact ⟨hL, _, .dupPosAmb2 hRd w live id hD, applyDelta_popAmb hAd hTop hD⟩
              | cons b0 ps' =>
                obtain ⟨dropped, base, _, _, hS⟩ := hAd (kf i .dupPos)
                rw [hTop, hD] at hS
                have hBeq : br = b0 := (List.cons.inj hS).1
                subst hBeq
                exact ⟨hL, _, .dupPosLocal hRd w live id hD, applyDelta_popLocal hAd hTop hD⟩
        · simp at hit

theorem maskRead_upgrade_key {mask : Nat → Option ForkKey → Bool}
    {r : RefState} {pol : Polarity} {lamId : Nat} {k : Option ForkKey} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (hBal : StructuralDeltaBalancedOn r lamId k)
    (input : maskReadWith mask r v) :
    maskReadWith (fun m j => if m == lamId && j == k then true else mask m j) r v := by
  refine maskRead_upgrade_of_balanced wf (fun m j _ hNe => ?_) input
  by_cases hm : m = lamId
  · subst m
    by_cases hj : j = k
    · subst j; exact hBal
    · simp [hj] at hNe
  · simp [hm] at hNe

theorem allLamsDeltaBalanced_upgrade_allTrue {r : RefState} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (hBal : AllLamsDeltaBalanced r)
    (input : stackReadWith (fun _ => false) r v) :
    stackReadWith (fun _ => true) r v :=
  maskRead_upgrade_of_balanced wf (fun lamId k hLive _ => hBal lamId hLive k) input

/-! ### 2.2 `BoxScopedNet`, `BoxScopedBalancedNet`, & Universal `boxScopedNet_refInit` (ZERO `decide`!) -/

/-- Structural binder domination: every `ScanWalk` from `.pin 0` reaching a wire incident to
    `(.port lamId 1)` must first cross `(.port lamId 0)`. -/
def BinderDominated (r : RefState) (lamId : Nat) : Prop :=
  ∀ tr e st, ScanWalk r.net (labelKey r) tr e st →
    r.net.HasWire e (.port lamId 1) →
    ∃ e0, r.net.HasWire e0 (.port lamId 0) ∧ e0 ∈ tr

/-- Structural box-scoping invariant on a native state: every live lambda is binder-dominated. -/
def BoxScopedNet (r : RefState) : Prop :=
  ∀ lamId, (lamId, .lam) ∈ r.net.nodes → BinderDominated r lamId

/-- Full box-scoped delta-balanced invariant (`BoxScopedNet ∧ AllLamsDeltaBalanced`). -/
def BoxScopedBalancedNet (r : RefState) : Prop :=
  BoxScopedNet r ∧ AllLamsDeltaBalanced r

/-- **Universal Structural Box-Scoping Theorem (`boxScopedNet_of_maskRead`)**:
    ANY well-formed native state `r` — even containing arbitrary live `.dupPos` fans, after
    arbitrary `LAM × DUP-`, `COMM`, `ANN`, and `BETA` steps — that admits `maskRead r v`
    automatically satisfies `BoxScopedNet r` (`BinderDominated r lamId` for EVERY live lambda)! -/
theorem boxScopedNet_of_maskRead {r : RefState} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (hm : maskRead r v) :
    BoxScopedNet r := by
  have reg := Regular.of_wellFormed wf
  let kf := labelKey r
  obtain ⟨mask, fuel, hit⟩ := hm
  have hWalk : ∀ {tr : List Endpoint} {e : Endpoint} {st : FanStack (Option ForkKey)},
      ScanWalk r.net kf tr e st →
      ∃ k env u, rawMaskRead mask r.net kf k env st e = some u ∧
        (∀ x ∈ env, ∃ e0, r.net.HasWire e0 (.port x.1 0) ∧ e0 ∈ tr) := by
    intro tr e st wk
    induction wk with
    | root => exact ⟨fuel, [], v, hit, fun _ h => nomatch h⟩
    | @step tr0 e0 st0 e1 st1 _ hStep ih =>
      obtain ⟨k, env, u, hRead, hInv⟩ := ih
      cases k with
      | zero => cases hRead
      | succ k0 =>
        cases hStep with
        | lam hw live =>
          rename_i i
          rw [rawMaskRead_succ, stackMove_of_wire reg kf hw live st0] at hRead
          dsimp only [classify] at hRead
          obtain ⟨body, hB, _⟩ := Option.map_eq_some_iff.mp hRead
          refine ⟨k0, (i, st0) :: env, body, hB, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨e0, hw, List.mem_cons_self⟩
          · obtain ⟨ep, hwp, hmp⟩ := hInv x hx'; exact ⟨ep, hwp, List.mem_cons_of_mem _ hmp⟩
        | app0 hw live =>
          rw [rawMaskRead_succ, stackMove_of_wire reg kf hw live st0] at hRead
          dsimp only [classify] at hRead
          obtain ⟨fn, hF, _⟩ := Option.bind_eq_some_iff.mp hRead
          exact ⟨k0, env, fn, hF, fun x hx => let ⟨ep, hwp, hmp⟩ := hInv x hx; ⟨ep, hwp, List.mem_cons_of_mem _ hmp⟩⟩
        | app1 hw live =>
          rw [rawMaskRead_succ, stackMove_of_wire reg kf hw live st0] at hRead
          dsimp only [classify] at hRead
          obtain ⟨_, _, hRest⟩ := Option.bind_eq_some_iff.mp hRead
          obtain ⟨arg, hA, _⟩ := Option.map_eq_some_iff.mp hRest
          exact ⟨k0, env, arg, hA, fun x hx => let ⟨ep, hwp, hmp⟩ := hInv x hx; ⟨ep, hwp, List.mem_cons_of_mem _ hmp⟩⟩
        | lapp2 hw live =>
          rw [rawMaskRead_succ, stackMove_of_wire reg kf hw live st0] at hRead
          dsimp only [classify] at hRead
          obtain ⟨fn, hF, _⟩ := Option.bind_eq_some_iff.mp hRead
          exact ⟨k0, env, fn, hF, fun x hx => let ⟨ep, hwp, hmp⟩ := hInv x hx; ⟨ep, hwp, List.mem_cons_of_mem _ hmp⟩⟩
        | lapp1 hw live =>
          rw [rawMaskRead_succ, stackMove_of_wire reg kf hw live st0] at hRead
          dsimp only [classify] at hRead
          obtain ⟨_, _, hRest⟩ := Option.bind_eq_some_iff.mp hRead
          obtain ⟨arg, hA, _⟩ := Option.map_eq_some_iff.mp hRest
          exact ⟨k0, env, arg, hA, fun x hx => let ⟨ep, hwp, hmp⟩ := hInv x hx; ⟨ep, hwp, List.mem_cons_of_mem _ hmp⟩⟩
        | unary0 hTag hw live =>
          rw [rawMaskRead_succ, stackMove_of_wire reg kf hw live st0] at hRead
          rcases hTag with rfl | rfl | rfl <;>
            exact ⟨k0, env, u, hRead, fun x hx => let ⟨ep, hwp, hmp⟩ := hInv x hx; ⟨ep, hwp, List.mem_cons_of_mem _ hmp⟩⟩
        | unary1 hTag hw live =>
          rw [rawMaskRead_succ, stackMove_of_wire reg kf hw live st0] at hRead
          rcases hTag with rfl | rfl | rfl <;>
            exact ⟨k0, env, u, hRead, fun x hx => let ⟨ep, hwp, hmp⟩ := hInv x hx; ⟨ep, hwp, List.mem_cons_of_mem _ hmp⟩⟩
        | dupNeg br hw live =>
          rw [rawMaskRead_succ, stackMove_of_wire reg kf hw live st0] at hRead
          cases br <;> simp only [Bool.toNat_false, Bool.toNat_true, beq_self_eq_true, ↓reduceIte,
              show (2 == 1) = false by decide, Bool.false_eq_true] at hRead <;>
            exact ⟨k0, env, u, hRead, fun x hx => let ⟨ep, hwp, hmp⟩ := hInv x hx; ⟨ep, hwp, List.mem_cons_of_mem _ hmp⟩⟩
        | dupPos1 hw live hTop =>
          rw [rawMaskRead_succ, stackMove_of_wire reg kf hw live st0] at hRead
          simp only [beq_self_eq_true, ↓reduceIte, lPop, hTop] at hRead
          exact ⟨k0, env, u, hRead, fun x hx => let ⟨ep, hwp, hmp⟩ := hInv x hx; ⟨ep, hwp, List.mem_cons_of_mem _ hmp⟩⟩
        | dupPos2 hw live hTop =>
          rw [rawMaskRead_succ, stackMove_of_wire reg kf hw live st0] at hRead
          simp only [beq_self_eq_true, ↓reduceIte, lPop, hTop] at hRead
          exact ⟨k0, env, u, hRead, fun x hx => let ⟨ep, hwp, hmp⟩ := hInv x hx; ⟨ep, hwp, List.mem_cons_of_mem _ hmp⟩⟩
  intro lamId live tr e st wk hWire
  obtain ⟨k, env, u, hRead, hInv⟩ := hWalk wk
  cases k with
  | zero => cases hRead
  | succ k0 =>
    rw [rawMaskRead_succ, stackMove_of_wire reg kf hWire live st] at hRead
    dsimp only [classify] at hRead
    cases hPos : maskPositions mask env lamId st with
    | nil => rw [hPos] at hRead; cases hRead
    | cons idx tl =>
      cases tl with
      | cons _ _ => rw [hPos] at hRead; cases hRead
      | nil =>
        obtain ⟨xst, hAt, _⟩ := mem_maskPositions.mp (by rw [hPos]; exact List.mem_cons_self)
        exact hInv (lamId, xst) (List.mem_of_getElem? hAt)

/-- **Unconditional Universal `refInit` Box-Scoping Theorem (`boxScopedNet_refInit`)**:
    ZERO `decide`! For EVERY `A : Placement` and EVERY closed `t : Term`, `BoxScopedNet (refInit A t)`! -/
theorem boxScopedNet_refInit (A : Placement) {t : Term} (ct : t.Closed) :
    BoxScopedNet (refInit A t) :=
  boxScopedNet_of_maskRead (compileRoot_wellFormed A t ct)
    (maskRead_of_stackReadWith (readsRoot_implies_stackRead ⟨_, DemandTransparentRead.compile_at_bound A ct⟩))

/-- **Universal Affine Initial `BoxScopedBalancedNet` (`boxScopedBalancedNet_refInit_affine`)**:
    For EVERY `A : Placement` and EVERY closed affine `t : Term`, `BoxScopedBalancedNet (refInit A t)`! -/
theorem boxScopedBalancedNet_refInit_affine (A : Placement) {t : Term} (ct : t.Closed) (aff : t.Affine) :
    BoxScopedBalancedNet (refInit A t) := by
  refine ⟨boxScopedNet_refInit A ct, ?_⟩
  have hFF : FanFree (compileRoot A t) := aff.fanFree A
  intro lamId _ k e d hReach _
  have hId : ∀ e d, IndLamBodyReach (compileRoot A t) (labelKey (refInit A t)) lamId e d → DeltaIdentityOn d k := by
    intro e0 d0 hR0
    induction hR0 with
    | seed => rfl
    | lam _ _ _ _ ih => exact ih
    | app0 _ _ _ _ ih => exact ih
    | app1 _ _ _ _ ih => exact ih
    | lapp2 _ _ _ _ ih => exact ih
    | lapp1 _ _ _ _ ih => exact ih
    | unary0 _ _ _ _ _ ih => exact ih
    | unary1 _ _ _ _ _ ih => exact ih
    | dupNeg1 _ _ hLive _ _ => exact ((hFF _ _ hLive).2 rfl).elim
    | dupNeg2 _ _ hLive _ _ => exact ((hFF _ _ hLive).2 rfl).elim
    | dupPosLocal _ _ hLive _ _ _ => exact ((hFF _ _ hLive).1 rfl).elim
    | dupPosAmb1 _ _ hLive _ _ _ => exact ((hFF _ _ hLive).1 rfl).elim
    | dupPosAmb2 _ _ hLive _ _ _ => exact ((hFF _ _ hLive).1 rfl).elim
  exact hId e d hReach

/-! ### 2.3 `PrePushRef`: Unconditional `LAM × DUP-` Preservation of `StructuralDeltaBalancedOn`
    (ZERO `NoAmbientPopInBody` Side Condition!) -/

/-- Exact 2-case pre-pushed stack-delta refinement for key `kN` with bottom bit `c : Bool`.
    - Case 1 (intact): `dOld[kN] = (ps, 0)` and `dNew[kN] = (ps ++ [c], 0)`.
    - Case 2 (consumed): `dOld[kN] = (ps, np + 1)` and `dNew[kN] = (ps, np)`.
    ZERO `NoAmbientPopInBody` side condition is needed! -/
def PrePushRef [DecidableEq K] (kN : K) (c : Bool) (dOld dNew : StackDelta K) : Prop :=
  (∀ k, k ≠ kN → dGet dNew k = dGet dOld k) ∧
  ((∃ ps, dGet dOld kN = (ps, 0) ∧ dGet dNew kN = (ps ++ [c], 0)) ∨
   (∃ ps np, dGet dOld kN = (ps, np + 1) ∧ dGet dNew kN = (ps, np)))

theorem prePushRef_seed [DecidableEq K] (kN : K) (c : Bool) :
    PrePushRef kN c dEmpty (dPush kN c dEmpty) :=
  ⟨fun k hne => by rw [dGet_dPush, if_neg hne], .inl ⟨[], rfl, by rw [dGet_dPush, if_pos rfl]; rfl⟩⟩

theorem prePushRef_push [DecidableEq K] {kN : K} {c : Bool} {dOld dNew : StackDelta K}
    (h : PrePushRef kN c dOld dNew) (k : K) (b : Bool) :
    PrePushRef kN c (dPush k b dOld) (dPush k b dNew) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [dGet_dPush, dGet_dPush]
    by_cases hjk : j = k
    · subst j; simp [h.1 k hj]
    · simp [hjk, h.1 j hj]
  · rcases h.2 with ⟨ps, hO, hN⟩ | ⟨ps, np, hO, hN⟩
    · left
      by_cases hkk : k = kN
      · subst k; exact ⟨b :: ps, by simp [dGet_dPush, hO], by simp [dGet_dPush, hN]⟩
      · exact ⟨ps, by simp [dGet_dPush, Ne.symm hkk, hO], by simp [dGet_dPush, Ne.symm hkk, hN]⟩
    · right
      by_cases hkk : k = kN
      · subst k; exact ⟨b :: ps, np, by simp [dGet_dPush, hO], by simp [dGet_dPush, hN]⟩
      · exact ⟨ps, np, by simp [dGet_dPush, Ne.symm hkk, hO], by simp [dGet_dPush, Ne.symm hkk, hN]⟩

theorem prePushRef_popLocal [DecidableEq K] {kN : K} {c : Bool} {dOld dNew : StackDelta K}
    (h : PrePushRef kN c dOld dNew) {k : K} {b : Bool} {ps : List Bool} {np : Nat}
    (hN : dGet dNew k = (b :: ps, np)) :
    (∃ ps0 np0, dGet dOld k = (b :: ps0, np0) ∧ PrePushRef kN c (dSet dOld k (ps0, np0)) (dSet dNew k (ps, np))) ∨
    (∃ np0, dGet dOld k = ([], np0) ∧ PrePushRef kN c (dPopAmb k dOld) (dSet dNew k (ps, np))) := by
  by_cases hkk : k = kN
  · subst k
    rcases h.2 with ⟨ps0, hO, hN0⟩ | ⟨ps0, np0, hO, hN0⟩
    · cases ps0 with
      | nil =>
        rw [hN0] at hN; simp only [List.nil_append, Prod.mk.injEq, List.cons.injEq] at hN
        rcases hN with ⟨⟨rfl, rfl⟩, rfl⟩
        exact .inr ⟨0, hO, ⟨fun j hj => by rw [dGet_dSet, if_neg hj, dGet_dPopAmb, if_neg hj]; exact h.1 j hj,
          .inr ⟨[], 0, by rw [dGet_dPopAmb, if_pos rfl, hO], by rw [dGet_dSet, if_pos rfl]⟩⟩⟩
      | cons b0 ps1 =>
        rw [hN0] at hN; simp only [List.cons_append, Prod.mk.injEq, List.cons.injEq] at hN
        rcases hN with ⟨⟨rfl, rfl⟩, rfl⟩
        exact .inl ⟨ps1, 0, hO, ⟨fun j hj => by rw [dGet_dSet, if_neg hj, dGet_dSet, if_neg hj]; exact h.1 j hj,
          .inl ⟨ps1, by rw [dGet_dSet, if_pos rfl], by rw [dGet_dSet, if_pos rfl]⟩⟩⟩
    · rw [hN0] at hN; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hN
      exact .inl ⟨ps, np0 + 1, hO, ⟨fun j hj => by rw [dGet_dSet, if_neg hj, dGet_dSet, if_neg hj]; exact h.1 j hj,
        .inr ⟨ps, np0, by rw [dGet_dSet, if_pos rfl], by rw [dGet_dSet, if_pos rfl]⟩⟩⟩
  · have hO : dGet dOld k = (b :: ps, np) := (h.1 k hkk).symm.trans hN
    refine .inl ⟨ps, np, hO, ⟨fun j hj => ?_, ?_⟩⟩
    · rw [dGet_dSet, dGet_dSet]; by_cases hjk : j = k <;> simp [hjk, h.1 j hj]
    · rcases h.2 with ⟨ps0, hOk, hNk⟩ | ⟨ps0, np0, hOk, hNk⟩
      · exact .inl ⟨ps0, by rw [dGet_dSet, if_neg (Ne.symm hkk)]; exact hOk,
                         by rw [dGet_dSet, if_neg (Ne.symm hkk)]; exact hNk⟩
      · exact .inr ⟨ps0, np0, by rw [dGet_dSet, if_neg (Ne.symm hkk)]; exact hOk,
                              by rw [dGet_dSet, if_neg (Ne.symm hkk)]; exact hNk⟩

theorem prePushRef_popAmb [DecidableEq K] {kN : K} {c : Bool} {dOld dNew : StackDelta K}
    (h : PrePushRef kN c dOld dNew) {k : K} {np : Nat}
    (hN : dGet dNew k = ([], np)) :
    ∃ np0, dGet dOld k = ([], np0) ∧ PrePushRef kN c (dPopAmb k dOld) (dPopAmb k dNew) := by
  by_cases hkk : k = kN
  · subst k
    rcases h.2 with ⟨ps0, _, hN0⟩ | ⟨ps0, np0, hO, hN0⟩
    · rw [hN0] at hN; have hNil := (Prod.mk.inj hN).1
      exact absurd (congrArg List.length hNil) (by simp)
    · rw [hN0] at hN; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hN
      exact ⟨np0 + 1, hO, ⟨fun j hj => by rw [dGet_dPopAmb, if_neg hj, dGet_dPopAmb, if_neg hj]; exact h.1 j hj,
        .inr ⟨[], np0 + 1, by rw [dGet_dPopAmb, if_pos rfl, hO], by rw [dGet_dPopAmb, if_pos rfl, hN0]⟩⟩⟩
  · have hO : dGet dOld k = ([], np) := (h.1 k hkk).symm.trans hN
    refine ⟨np, hO, ⟨fun j hj => ?_, ?_⟩⟩
    · rw [dGet_dPopAmb, dGet_dPopAmb]
      by_cases hjk : j = k
      · subst j; simp [h.1 k hj]
      · simp [hjk, h.1 j hj]
    · rcases h.2 with ⟨ps0, hOk, hNk⟩ | ⟨ps0, np0, hOk, hNk⟩
      · exact .inl ⟨ps0, by rw [dGet_dPopAmb, if_neg (Ne.symm hkk)]; exact hOk,
                         by rw [dGet_dPopAmb, if_neg (Ne.symm hkk)]; exact hNk⟩
      · exact .inr ⟨ps0, np0, by rw [dGet_dPopAmb, if_neg (Ne.symm hkk)]; exact hOk,
                              by rw [dGet_dPopAmb, if_neg (Ne.symm hkk)]; exact hNk⟩

/-- **Unconditional `PrePushRef` Cancellation at Copy Binder (`prePushRef_at_binder`)**:
    If `PrePushRef kN c dOld dNew` holds AND `DeltaIdentityOn dOld kN`, then `dNew` MUST still have
    `dGet dNew kN = ([c], 0)`, so popping `kN` at the born `.dupPos` `(bd + 2)` cancels `c` locally
    and restores `DeltaIdentityOn` on `kN` (and preserves `DeltaIdentityOn` on every `k ≠ kN`) —
    completely eliminating `35U`'s `NoAmbientPopInBody` side condition! -/
theorem prePushRef_at_binder [DecidableEq K] {kN : K} {c : Bool} {dOld dNew : StackDelta K}
    (h : PrePushRef kN c dOld dNew) (hIdN : DeltaIdentityOn dOld kN) :
    dGet dNew kN = ([c], 0) ∧
    DeltaIdentityOn (dSet dNew kN ([], 0)) kN ∧
    (∀ k, k ≠ kN → DeltaIdentityOn dOld k → DeltaIdentityOn (dSet dNew kN ([], 0)) k) := by
  rcases h.2 with ⟨ps, hO, hN⟩ | ⟨_, np, hO, _⟩
  · rw [hIdN] at hO; obtain ⟨rfl, _⟩ := Prod.mk.inj hO
    refine ⟨hN, by rw [DeltaIdentityOn, dGet_dSet, if_pos rfl], fun k hne hIdk => ?_⟩
    rw [DeltaIdentityOn, dGet_dSet, if_neg hne, h.1 k hne]; exact hIdk
  · rw [hIdN] at hO; cases (Prod.mk.inj hO).2

/-- **Unconditional `LAM × DUP-` Copy-Balance Preservation (`structuralDeltaBalanced_copy_lambdaCopy_unconditional`)**:
    For EVERY `LAM × DUP-` step firing `(p, n)` with `kN = labelKey r n .dupNeg`, if the copied lambda `p`
    was `StructuralDeltaBalancedOn r p kN` and `StructuralDeltaBalancedOn r p k` (and its body avoids
    re-entering `p` or `n` — automatically satisfied whenever `p` is non-self-referential), then BOTH
    copied lambdas `bd` and `bd + 1` unconditionally preserve `StructuralDeltaBalancedOn` on `k` with
    **ZERO `NoAmbientPopInBody`** side condition! -/
theorem structuralDeltaBalanced_copy_lambdaCopy_unconditional
    {A : Placement} {t : Term} {o : Oracle} {steps : Nat} {r s : RefState} {f : Frame}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (hAct : f.action = lambdaCopy)
    (hBalN : StructuralDeltaBalancedOn r f.positiveId (labelKey r f.negativeId .dupNeg))
    (c : Bool) (k : Option ForkKey)
    (hBalK : StructuralDeltaBalancedOn r f.positiveId k)
    (hNoReenter : ∀ e d, IndLamBodyReach r.net (labelKey r) f.positiveId e d →
      ¬ r.net.HasWire e (.port f.positiveId 0) ∧ ¬ r.net.HasWire e (.port f.negativeId 1) ∧
      ¬ r.net.HasWire e (.port f.negativeId 2)) :
    StructuralDeltaBalancedOn s (r.net.nextId + c.toNat) k := by
  have wf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed wf
  have wfS := fire.wellFormed wf
  have after := Regular.of_wellFormed wfS
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupPos = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (lamDup_native_patch false) (by decide)
  have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (lamDup_native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lamDup_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .lam .dupNeg lamDupPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .lam .dupNeg :: r.past⟩
    let kN := kf1 n .dupNeg
    have hK2' : kf2 (bd + 2) .dupPos = kN := hK2
    have hK3' : kf2 (bd + 3) .dupNeg = kN := hK3
    have hWOut : ∀ u v, outG.HasWire u v ↔
        (∃ e d, r.net.HasWire e d ∧ lamDupRt p n bd e = some u ∧ lamDupRt p n bd d = some v) ∨
        (u, v) ∈ [(.port bd 1, .port (bd + 2) 1), (.port bd 2, .port (bd + 3) 1),
                  (.port (bd + 1) 1, .port (bd + 2) 2), (.port (bd + 1) 2, .port (bd + 3) 2)] ∨
        (v, u) ∈ [(.port bd 1, .port (bd + 2) 1), (.port bd 2, .port (bd + 3) 1),
                  (.port (bd + 1) 1, .port (bd + 2) 2), (.port (bd + 1) 2, .port (bd + 3) 2)] :=
      lamDup_wires reg cut
    have hInt2 : outG.HasWire (.port (bd + c.toNat) 2) (.port (bd + 3) (c.toNat + 1)) := by
      cases c
      · exact (hWOut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact (hWOut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    have hInt1 : outG.HasWire (.port (bd + c.toNat) 1) (.port (bd + 2) (c.toNat + 1)) := by
      cases c
      · exact (hWOut _ _).mpr (.inr (.inl List.mem_cons_self))
      · exact (hWOut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hBornLt : ∀ i tag, (i, tag) ∈ outG.nodes →
        (i < bd ∧ i ≠ p ∧ i ≠ n ∧ (i, tag) ∈ r.net.nodes) ∨
        (i = bd ∧ tag = .lam) ∨ (i = bd + 1 ∧ tag = .lam) ∨
        (i = bd + 2 ∧ tag = .dupPos) ∨ (i = bd + 3 ∧ tag = .dupNeg) := by
      intro i tag hm
      rcases List.mem_append.mp hm with hOld | hNew
      · obtain ⟨hm', hFilt⟩ := List.mem_filter.mp hOld
        have hLt := r.net.lt_nextId_of_mem hm'
        have hFilt' : (i != p && i != n) = true := hFilt
        have hNe : i ≠ p ∧ i ≠ n := by simpa [Bool.and_eq_true, bne_iff_ne] using hFilt'
        exact .inl ⟨hLt, hNe.1, hNe.2, hm'⟩
      · obtain ⟨⟨j, tj⟩, hInP, hEq⟩ := List.mem_map.mp hNew
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rcases List.mem_cons.mp hInP with h0 | h1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact .inr (.inl ⟨Nat.add_zero bd, rfl⟩)
        · rcases List.mem_cons.mp h1 with h0 | h2
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
          · rcases List.mem_cons.mp h2 with h0 | h3
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h3)
              exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    -- Fast O(1) left-inverse of `lamDupRt p n bd` on endpoints `< bd`!
    let unrt : Endpoint → Endpoint
      | .pin k => .pin k
      | .port i s =>
        if i = bd ∧ s = 0 then .port n 1
        else if i = bd + 1 ∧ s = 0 then .port n 2
        else if i = bd + 2 ∧ s = 0 then .port p 1
        else if i = bd + 3 ∧ s = 0 then .port p 2
        else .port i s
    have hUnrt : ∀ {u z : Endpoint}, (∀ x sx, u = .port x sx → x < bd) →
        lamDupRt p n bd u = some z → unrt z = u := by
      intro u z huLt hu
      cases u with
      | pin k => cases Option.some.inj hu; rfl
      | port x sx =>
        have hx := huLt x sx rfl
        by_cases hxp : x = p
        · subst x
          simp only [lamDupRt, beq_self_eq_true, ↓reduceIte] at hu
          by_cases hs1 : sx = 1
          · subst sx; cases Option.some.inj hu; simp [unrt]
          · by_cases hs2 : sx = 2
            · subst sx; cases Option.some.inj hu; simp [unrt]
            · simp [hs1, hs2] at hu
        · by_cases hxn : x = n
          · subst x
            simp only [lamDupRt, beq_eq_false_iff_ne.mpr hxp, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hu
            by_cases hs1 : sx = 1
            · subst sx; cases Option.some.inj hu; simp [unrt]
            · by_cases hs2 : sx = 2
              · subst sx; cases Option.some.inj hu; simp [unrt]
              · simp [hs1, hs2] at hu
          · simp only [lamDupRt, beq_eq_false_iff_ne.mpr hxp, beq_eq_false_iff_ne.mpr hxn, Bool.false_eq_true, ↓reduceIte] at hu
            cases Option.some.inj hu
            simp only [unrt, show ¬ (x = bd ∧ sx = 0) by omega, show ¬ (x = bd + 1 ∧ sx = 0) by omega,
              show ¬ (x = bd + 2 ∧ sx = 0) by omega, show ¬ (x = bd + 3 ∧ sx = 0) by omega, ↓reduceIte]
    have hRtInj : ∀ {u v z : Endpoint},
        (∀ x sx, u = .port x sx → x < bd) → (∀ y sy, v = .port y sy → y < bd) →
        lamDupRt p n bd u = some z → lamDupRt p n bd v = some z → u = v :=
      fun huLt hvLt hu hv => (hUnrt huLt hu).symm.trans (hUnrt hvLt hv)
    have hReachLt : ∀ {e d}, IndLamBodyReach r.net kf1 p e d → ∀ x sx, e = .port x sx → x < bd := by
      intro e d hR x sx heq; subst heq
      cases hR with
      | seed => exact r.net.lt_nextId_of_mem cut.2.1
      | lam _ _ l _ => exact r.net.lt_nextId_of_mem l
      | app0 _ _ l _ => exact r.net.lt_nextId_of_mem l
      | app1 _ _ l _ => exact r.net.lt_nextId_of_mem l
      | lapp2 _ _ l _ => exact r.net.lt_nextId_of_mem l
      | lapp1 _ _ l _ => exact r.net.lt_nextId_of_mem l
      | unary0 _ _ l _ _ => exact r.net.lt_nextId_of_mem l
      | unary1 _ _ l _ _ => exact r.net.lt_nextId_of_mem l
      | dupNeg1 _ _ l _ => exact r.net.lt_nextId_of_mem l
      | dupNeg2 _ _ l _ => exact r.net.lt_nextId_of_mem l
      | dupPosLocal _ _ l _ _ => exact r.net.lt_nextId_of_mem l
      | dupPosAmb1 _ _ l _ _ => exact r.net.lt_nextId_of_mem l
      | dupPosAmb2 _ _ l _ _ => exact r.net.lt_nextId_of_mem l
    have hEndLt : ∀ {u v}, r.net.HasWire u v → ∀ x sx, u = .port x sx → x < bd := by
      intro u v hw x sx heq; subst heq
      obtain ⟨tx, ltx, _⟩ := reg.declared (FanNativeWires.end_of_wire hw)
      exact r.net.lt_nextId_of_mem ltx
    have hPullSurv : ∀ {eOld dOld e0 i s}, IndLamBodyReach r.net kf1 p eOld dOld →
        lamDupRt p n bd eOld = some e0 → outG.HasWire e0 (.port i s) →
        i < bd → i ≠ p → i ≠ n → r.net.HasWire eOld (.port i s) := by
      intro eOld dOld e0 i s hROld hTr hw hiLt hip hin
      rcases (hWOut _ _).mp hw with ⟨u, v, hwOld, hu, hv⟩ | hI | hI
      · have huEq := hRtInj (hEndLt hwOld) (hReachLt hROld) hu hTr
        have hvEq := hRtInj (v := .port i s) (hEndLt hwOld.symm) (fun x _ heq => by cases heq; exact hiLt) hv (by simp [lamDupRt, hip, hin])
        subst u; subst v; exact hwOld
      · exfalso; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Endpoint.port.injEq] at hI; omega
      · exfalso; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Endpoint.port.injEq] at hI; omega
    have hPullBorn : ∀ {eOld dOld e0 tgt uExp}, IndLamBodyReach r.net kf1 p eOld dOld →
        lamDupRt p n bd eOld = some e0 → outG.HasWire e0 tgt →
        (∀ x sx, uExp = .port x sx → x < bd) → lamDupRt p n bd uExp = some tgt →
        (∀ w ∈ [(.port bd 1, .port (bd + 2) 1), (.port bd 2, .port (bd + 3) 1),
                (.port (bd + 1) 1, .port (bd + 2) 2), (.port (bd + 1) 2, .port (bd + 3) 2)],
          w.2 ≠ tgt ∧ w.1 ≠ tgt) →
        r.net.HasWire eOld uExp := by
      intro eOld dOld e0 tgt uExp hROld hTr hw hExpLt hExpRt hNoInt
      rcases (hWOut _ _).mp hw with ⟨u, v, hwOld, hu, hv⟩ | hI | hI
      · have huEq := hRtInj (hEndLt hwOld) (hReachLt hROld) hu hTr
        have hvEq := hRtInj (hEndLt hwOld.symm) hExpLt hv hExpRt
        subst u; subst v; exact hwOld
      · exact ((hNoInt (e0, tgt) hI).1 rfl).elim
      · exact ((hNoInt (tgt, e0) hI).2 rfl).elim
    have hNoInt0 : ∀ j, j ≤ 3 → ∀ w : Wire, w ∈ ([(.port bd 1, .port (bd + 2) 1), (.port bd 2, .port (bd + 3) 1),
        (.port (bd + 1) 1, .port (bd + 2) 2), (.port (bd + 1) 2, .port (bd + 3) 2)] : List Wire) →
        w.2 ≠ Endpoint.port (bd + j) 0 ∧ w.1 ≠ Endpoint.port (bd + j) 0 := by
      intro j _ w hw
      rcases List.mem_cons.mp hw with rfl | h1
      · exact ⟨(fun h => by cases (Endpoint.port.inj h).2), (fun h => by cases (Endpoint.port.inj h).2)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases (Endpoint.port.inj h).2), (fun h => by cases (Endpoint.port.inj h).2)⟩
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact ⟨(fun h => by cases (Endpoint.port.inj h).2), (fun h => by cases (Endpoint.port.inj h).2)⟩
          · obtain rfl := List.mem_singleton.mp h3
            exact ⟨(fun h => by cases (Endpoint.port.inj h).2), (fun h => by cases (Endpoint.port.inj h).2)⟩
    have hB3 : (bd + 3, Tag.dupNeg) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(3, .dupNeg), by decide, rfl⟩)
    have hBL : (bd + c.toNat, Tag.lam) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(c.toNat, .lam), by cases c <;> decide, rfl⟩)
    have hNotRtGt : ∀ {eOld : Endpoint} {i s : Nat}, (∀ x sx, eOld = .port x sx → x < bd) →
        bd ≤ i → s ≠ 0 → lamDupRt p n bd eOld ≠ some (.port i s) := by
      intro eOld i s hLt hGe hs h
      cases eOld with
      | pin _ => simp [lamDupRt] at h
      | port x sx =>
        have hx := hLt x sx rfl
        by_cases hxp : x = p
        · subst x; simp only [lamDupRt, beq_self_eq_true, ↓reduceIte] at h
          by_cases h1 : sx = 1
          · subst sx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Endpoint.port.injEq] at h; exact hs h.2.symm
          · by_cases h2 : sx = 2
            · subst sx; simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Endpoint.port.injEq] at h; exact hs h.2.symm
            · simp [h1, h2] at h
        · by_cases hxn : x = n
          · subst x; simp only [lamDupRt, beq_eq_false_iff_ne.mpr hxp, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
            by_cases h1 : sx = 1
            · subst sx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Endpoint.port.injEq] at h; exact hs h.2.symm
            · by_cases h2 : sx = 2
              · subst sx; simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Endpoint.port.injEq] at h; exact hs h.2.symm
              · simp [h1, h2] at h
          · simp only [lamDupRt, beq_eq_false_iff_ne.mpr hxp, beq_eq_false_iff_ne.mpr hxn, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Endpoint.port.injEq] at h
            omega
    -- Back-translate every endpoint reached from `(bd + c.toNat, 2)` in `outG`!
    have hSim : ∀ eS dNew, IndLamBodyReach outG kf2 (bd + c.toNat) eS dNew →
        (eS = .port (bd + c.toNat) 2 ∧ dNew = dEmpty) ∨
        (∃ eOld dOld, IndLamBodyReach r.net kf1 p eOld dOld ∧ lamDupRt p n bd eOld = some eS ∧ PrePushRef kN c dOld dNew) ∨
        (eS = .port (bd + 2) (c.toNat + 1) ∧ DeltaIdentityOn dNew kN ∧ DeltaIdentityOn dNew k) := by
      intro eS dNew hR
      induction hR with
      | seed => exact .inl ⟨rfl, rfl⟩
      | @lam e0 d0 i _ hw live _ ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · cases other_unique after hw hInt2
        · rcases hBornLt i .lam live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨_, hC⟩
          · exact .inr (.inl ⟨.port i 2, dOld, .lam hROld (hPullSurv hROld hTr hw hiLt hip hin) liveOld id,
              by simp [lamDupRt, hip, hin], hPre⟩)
          · exfalso
            have hwOld := hPullBorn hROld hTr hw (uExp := .port n 1) (fun x _ h => by cases h; exact r.net.lt_nextId_of_mem cut.2.2.1)
              (by simp [lamDupRt, cut.1.symm]) (by simpa only [Nat.add_zero] using hNoInt0 0 (by omega))
            exact (hNoReenter eOld dOld hROld).2.1 hwOld
          · exfalso
            have hwOld := hPullBorn hROld hTr hw (uExp := .port n 2) (fun x _ h => by cases h; exact r.net.lt_nextId_of_mem cut.2.2.1)
              (by simp [lamDupRt, cut.1.symm]) (hNoInt0 1 (by omega))
            exact (hNoReenter eOld dOld hROld).2.2 hwOld
          · cases hC
          · cases hC
        · cases other_unique after hw hInt1.symm
      | @app0 e0 d0 i _ hw live _ ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · obtain ⟨rfl, _⟩ := Endpoint.port.inj (other_unique after hw hInt2); cases tag_eq_of_mem after live hB3
        · rcases hBornLt i .app live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩
          · exact .inr (.inl ⟨.port i 0, dOld, .app0 hROld (hPullSurv hROld hTr hw hiLt hip hin) liveOld id,
              by simp [lamDupRt, hip, hin], hPre⟩)
          all_goals cases hC
        · cases other_unique after hw hInt1.symm
      | @app1 e0 d0 i _ hw live _ ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · obtain ⟨rfl, _⟩ := Endpoint.port.inj (other_unique after hw hInt2); cases tag_eq_of_mem after live hB3
        · rcases hBornLt i .app live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩
          · exact .inr (.inl ⟨.port i 1, dOld, .app1 hROld (hPullSurv hROld hTr hw hiLt hip hin) liveOld id,
              by simp [lamDupRt, hip, hin], hPre⟩)
          all_goals cases hC
        · cases other_unique after hw hInt1.symm
      | @lapp2 e0 d0 i _ hw live _ ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · cases other_unique after hw hInt2
        · rcases hBornLt i .lapp live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩
          · exact .inr (.inl ⟨.port i 2, dOld, .lapp2 hROld (hPullSurv hROld hTr hw hiLt hip hin) liveOld id,
              by simp [lamDupRt, hip, hin], hPre⟩)
          all_goals cases hC
        · cases other_unique after hw hInt1.symm
      | @lapp1 e0 d0 i _ hw live _ ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · cases other_unique after hw hInt2
        · rcases hBornLt i .lapp live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩
          · exact .inr (.inl ⟨.port i 1, dOld, .lapp1 hROld (hPullSurv hROld hTr hw hiLt hip hin) liveOld id,
              by simp [lamDupRt, hip, hin], hPre⟩)
          all_goals cases hC
        · cases other_unique after hw hInt1.symm
      | @unary0 e0 d0 i tag _ hw live hTag _ ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · cases other_unique after hw hInt2
        · rcases hBornLt i tag live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact .inr (.inl ⟨.port i 1, dOld, .unary0 hROld (hPullSurv hROld hTr hw hiLt hip hin) liveOld hTag id,
              by simp [lamDupRt, hip, hin], hPre⟩)
          all_goals rcases hTag with hC | hC | hC <;> cases hC
        · cases other_unique after hw hInt1.symm
      | @unary1 e0 d0 i tag _ hw live hTag _ ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · obtain ⟨rfl, _⟩ := Endpoint.port.inj (other_unique after hw hInt2)
          have hT := tag_eq_of_mem after live hB3; rcases hTag with rfl | rfl | rfl <;> cases hT
        · rcases hBornLt i tag live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact .inr (.inl ⟨.port i 0, dOld, .unary1 hROld (hPullSurv hROld hTr hw hiLt hip hin) liveOld hTag id,
              by simp [lamDupRt, hip, hin], hPre⟩)
          all_goals rcases hTag with hC | hC | hC <;> cases hC
        · obtain ⟨rfl, _⟩ := Endpoint.port.inj (other_unique after hw hInt1.symm)
          have hT := tag_eq_of_mem after live hBL; rcases hTag with rfl | rfl | rfl <;> cases hT
      | @dupNeg1 e0 d0 i _ hw live _ ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · have hEq := other_unique after hw hInt2
          obtain ⟨rfl, hSlot⟩ := Endpoint.port.inj hEq
          have hcF : c = false := by cases c <;> first | rfl | cases hSlot
          subst hcF
          refine .inr (.inl ⟨.port p 2, dEmpty, .seed, by simp [lamDupRt], ?_⟩)
          rw [hK3']; exact prePushRef_seed kN false
        · rcases hBornLt i .dupNeg live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨rfl, _⟩
          · have hK : kf2 i .dupNeg = kf1 i .dupNeg := hSurv i .dupNeg hiLt hip hin
            rw [hK]
            exact .inr (.inl ⟨.port i 0, dPush (kf1 i .dupNeg) false dOld,
              .dupNeg1 hROld (hPullSurv hROld hTr hw hiLt hip hin) liveOld id,
              by simp [lamDupRt, hip, hin], prePushRef_push hPre (kf1 i .dupNeg) false⟩)
          · cases hC
          · cases hC
          · cases hC
          · exfalso
            have hEq := other_unique after hw.symm
              ((hWOut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))).symm
            rw [hEq] at hTr
            exact hNotRtGt (hReachLt hROld) (Nat.le_refl bd) (by decide) hTr
        · obtain ⟨rfl, _⟩ := Endpoint.port.inj (other_unique after hw hInt1.symm); cases tag_eq_of_mem after live hBL
      | @dupNeg2 e0 d0 i _ hw live _ ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · have hEq := other_unique after hw hInt2
          obtain ⟨rfl, hSlot⟩ := Endpoint.port.inj hEq
          have hcT : c = true := by cases c <;> first | rfl | cases hSlot
          subst hcT
          refine .inr (.inl ⟨.port p 2, dEmpty, .seed, by simp [lamDupRt], ?_⟩)
          rw [hK3']; exact prePushRef_seed kN true
        · rcases hBornLt i .dupNeg live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨rfl, _⟩
          · have hK : kf2 i .dupNeg = kf1 i .dupNeg := hSurv i .dupNeg hiLt hip hin
            rw [hK]
            exact .inr (.inl ⟨.port i 0, dPush (kf1 i .dupNeg) true dOld,
              .dupNeg2 hROld (hPullSurv hROld hTr hw hiLt hip hin) liveOld id,
              by simp [lamDupRt, hip, hin], prePushRef_push hPre (kf1 i .dupNeg) true⟩)
          · cases hC
          · cases hC
          · cases hC
          · exfalso
            have hEq := other_unique after hw.symm
              ((hWOut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))).symm
            rw [hEq] at hTr
            exact hNotRtGt (hReachLt hROld) (by omega) (by decide) hTr
        · cases other_unique after hw hInt1.symm
      | @dupPosLocal e0 d0 i br ps np _ hw live _ hD ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · cases other_unique after hw hInt2
        · rcases hBornLt i .dupPos live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩
          · have hK : kf2 i .dupPos = kf1 i .dupPos := hSurv i .dupPos hiLt hip hin
            rw [hK] at hD ⊢
            have hwOld := hPullSurv hROld hTr hw hiLt hip hin
            rcases prePushRef_popLocal hPre hD with ⟨ps0, np0, hDO, hPre'⟩ | ⟨np0, hDO, hPre'⟩
            · exact .inr (.inl ⟨.port i (if br then 2 else 1), dSet dOld (kf1 i .dupPos) (ps0, np0),
                .dupPosLocal hROld hwOld liveOld id hDO, by simp [lamDupRt, hip, hin], hPre'⟩)
            · cases br with
              | false =>
                exact .inr (.inl ⟨.port i 1, dPopAmb (kf1 i .dupPos) dOld,
                  .dupPosAmb1 hROld hwOld liveOld id hDO, by simp [lamDupRt, hip, hin], hPre'⟩)
              | true =>
                exact .inr (.inl ⟨.port i 2, dPopAmb (kf1 i .dupPos) dOld,
                  .dupPosAmb2 hROld hwOld liveOld id hDO, by simp [lamDupRt, hip, hin], hPre'⟩)
          · cases hC
          · cases hC
          · -- Hit born `.dupPos` `(bd + 2)` port 0 ⇒ `eOld` was wired to `(.port p 1)`!
            have hwOld := hPullBorn hROld hTr hw (uExp := .port p 1) (fun x _ h => by cases h; exact r.net.lt_nextId_of_mem cut.2.1)
              (by simp [lamDupRt]) (hNoInt0 2 (by omega))
            have hIdN : DeltaIdentityOn dOld kN := hBalN eOld dOld hROld hwOld
            have hIdK : DeltaIdentityOn dOld k := hBalK eOld dOld hROld hwOld
            obtain ⟨hD0, hResN, hResK⟩ := prePushRef_at_binder hPre hIdN
            rw [hK2'] at hD ⊢
            rw [hD0] at hD; simp only [Prod.mk.injEq, List.cons.injEq] at hD
            rcases hD with ⟨⟨rfl, rfl⟩, rfl⟩
            refine .inr (.inr ⟨by cases c <;> rfl, hResN, ?_⟩)
            by_cases hkk : k = kN
            · subst k; exact hResN
            · exact hResK k hkk hIdK
          · cases hC
        · cases other_unique after hw hInt1.symm
      | @dupPosAmb1 e0 d0 i np _ hw live _ hD ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · cases other_unique after hw hInt2
        · rcases hBornLt i .dupPos live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩
          · have hK : kf2 i .dupPos = kf1 i .dupPos := hSurv i .dupPos hiLt hip hin
            rw [hK] at hD ⊢
            obtain ⟨np0, hDO, hPre'⟩ := prePushRef_popAmb hPre hD
            exact .inr (.inl ⟨.port i 1, dPopAmb (kf1 i .dupPos) dOld,
              .dupPosAmb1 hROld (hPullSurv hROld hTr hw hiLt hip hin) liveOld id hDO,
              by simp [lamDupRt, hip, hin], hPre'⟩)
          · cases hC
          · cases hC
          · exfalso
            have hwOld := hPullBorn hROld hTr hw (uExp := .port p 1) (fun x _ h => by cases h; exact r.net.lt_nextId_of_mem cut.2.1)
              (by simp [lamDupRt]) (hNoInt0 2 (by omega))
            obtain ⟨hD0, _, _⟩ := prePushRef_at_binder hPre (hBalN eOld dOld hROld hwOld)
            rw [hK2', hD0] at hD; cases hD
          · cases hC
        · cases other_unique after hw hInt1.symm
      | @dupPosAmb2 e0 d0 i np _ hw live _ hD ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, _⟩
        · cases other_unique after hw hInt2
        · rcases hBornLt i .dupPos live with ⟨hiLt, hip, hin, liveOld⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩
          · have hK : kf2 i .dupPos = kf1 i .dupPos := hSurv i .dupPos hiLt hip hin
            rw [hK] at hD ⊢
            obtain ⟨np0, hDO, hPre'⟩ := prePushRef_popAmb hPre hD
            exact .inr (.inl ⟨.port i 2, dPopAmb (kf1 i .dupPos) dOld,
              .dupPosAmb2 hROld (hPullSurv hROld hTr hw hiLt hip hin) liveOld id hDO,
              by simp [lamDupRt, hip, hin], hPre'⟩)
          · cases hC
          · cases hC
          · exfalso
            have hwOld := hPullBorn hROld hTr hw (uExp := .port p 1) (fun x _ h => by cases h; exact r.net.lt_nextId_of_mem cut.2.1)
              (by simp [lamDupRt]) (hNoInt0 2 (by omega))
            obtain ⟨hD0, _, _⟩ := prePushRef_at_binder hPre (hBalN eOld dOld hROld hwOld)
            rw [hK2', hD0] at hD; cases hD
          · cases hC
        · cases other_unique after hw hInt1.symm
    intro eS dNew hR hWire
    rcases hSim eS dNew hR with ⟨rfl, rfl⟩ | ⟨eOld, dOld, hROld, hTr, hPre⟩ | ⟨rfl, _, hIdK⟩
    · obtain ⟨hEqId, _⟩ := Endpoint.port.inj (other_unique after hWire hInt2)
      cases c <;> omega
    · exfalso
      have hEq := other_unique after hWire.symm hInt1
      rw [hEq] at hTr
      exact hNotRtGt (hReachLt hROld) (by omega) (Nat.succ_ne_zero _) hTr
    · exact hIdK

/-! ### 2.4 `BoxScopedBalancedNet` Unconditional 26/26 `O2 + O3` Closure -/

/-- **Unconditional `BoxScopedBalancedNet` 26/26 `O2 + O3` Closure (`boxScopedBalancedNet_trace_o2_o3_closure`)**:
    For ANY reachable `BoxScopedBalancedNet` state `r` (even with arbitrary active `.dupPos` fans!)
    reading `v` via ordinary `ReadsRoot` or flat `stackReadWith (fun _ => false)` with `t.Reduces v`,
    `r` immediately upgrades to `stackReadWith (fun _ => true)` via `allLamsDeltaBalanced_upgrade_allTrue`
    and therefore closes **ALL 26/26 NATIVE RULES, `t.NormalFormOf w`, upstream `projects`, upstream
    `remainingScopes`, and `O2 + O3`** for EVERY subsequent `KeyFaithfulTrace`! -/
theorem boxScopedBalancedNet_trace_o2_o3_closure
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {fs : List Frame} {r z : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r)
    (hRed0 : t.Reduces v)
    (hBSB : BoxScopedBalancedNet r)
    (hFlat : stackReadWith (fun _ => false) r v)
    (hKF : KeyFaithfulTrace o fs r z) (hTerm : NoActivePair nativeSignature z.net) :
    (∃ w, stackReadWith (fun _ => true) z w ∧ t.NormalFormOf w ∧
      ScopedReferenceReading.projects t (LampingPublicCriterion.retained z) ∧
      NativeReferenceCoverage.remainingScopes t z ∧
      (∀ u, ScopedReferenceReading.reading.denotes (LampingPublicCriterion.retained z) u ↔ u = w)) ∧
    (∀ u, ReadsRoot z.net u → Quot.mk Term.Beta t = Quot.mk Term.Beta u) :=
  halt_allTrue_o2_o3_closure_from ct pre hRed0 hKF hTerm
    (allLamsDeltaBalanced_upgrade_allTrue (reference_compiled_wellFormed ct pre) hBSB.2 hFlat)

end Part2BoxScopedNetAndPrePushRef

/-! ============================================================================
    PART 3 — Constructive Refutation of `SharpRemainingStepObligation`,
             Upstream `Contract D (reading.observe retained)`, & Upstream `O3` (`T5`),
             Strict 4-Tier Readback Hierarchy Separation (`T3` & `T5`),
             and Per-Key `maskRead` Recovery on `T5`
    ============================================================================ -/

section Part3RefutationAndHierarchySeparation

open Lamping Lamping.AG Lamping.AG.Readback
open NativeTerminalSemanticCorrespondence (withScopes)
open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading projects)
open NativeReferenceCoverage (remainingScopes)
open CompleteKeySpecification (Halt Contract)
open CompleteKeyReference (Reports reader)
open SourceTableSemantics (Fires)

/-! ### 3.1 Oracle-Independent Fan-Pairing-Free Literal-Chain Verification Engine -/

private theorem termIndex_eq_of_agrees {A B : Placement} (t : Term) (path : List Branch)
    (sink : Endpoint) (s : Compiler.Builder)
    (ok : SourcePlacementRecovery.Agrees A B path t) :
    CompiledSiteNames.termIndex A path sink s t = CompiledSiteNames.termIndex B path sink s t := by
  induction t generalizing path sink s with
  | var => rfl
  | lam b ih =>
    simp only [CompiledSiteNames.termIndex, SourcePlacementRecovery.emit_eq b _ _ _ ok, ih _ _ _ ok]
  | app f a ihf iha =>
    simp only [CompiledSiteNames.termIndex, ok.1, SourcePlacementRecovery.emit_eq f _ _ _ ok.2.1,
      ihf _ _ _ ok.2.1, iha _ _ _ ok.2.2]

private theorem seed_eq_of_steps {A : Placement} {t : Term} {o : Oracle} {k : Nat} {r : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    CompiledSiteNames.seed (SourcePlacementRecovery.placement r) t = CompiledSiteNames.seed A t := by
  have ok := SourcePlacementRecovery.agrees_of_steps ct pre
  have hC : compileRoot (SourcePlacementRecovery.placement r) t = compileRoot A t := by
    rw [SourcePlacementRecovery.compile_recovered ct pre, RefState.initialNet_of_steps pre]
  have hI : CompiledSiteNames.index (SourcePlacementRecovery.placement r) t = CompiledSiteNames.index A t := by
    unfold CompiledSiteNames.index; rw [termIndex_eq_of_agrees t _ _ _ ok]
  funext id tag
  simp only [CompiledSiteNames.seed, CompiledSiteNames.resolve, hC, hI]

private theorem labelKey_eq_direct {A : Placement} {t : Term} {o : Oracle} {k : Nat} {r : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (i : Nat) (a : Tag) :
    labelKey r i a =
      if nativeFan a then
        ((TotalProducerHistory.extract (CompiledSiteNames.seed A t) (compileRoot A t) r.past i a).bind fork).map Prod.fst
      else none := by
  unfold labelKey NativeRetainedFanNames.key NativeRetainedFanNames.record CompleteMeetingKeys.vertex
  rw [RefState.source_of_steps ct pre, Option.bind_some, RefState.initialNet_of_steps pre, seed_eq_of_steps ct pre]

private theorem stackMove_congr_kf [DecidableEq K] {g : Net Tag} {kf₁ kf₂ : Nat → Tag → K}
    (hAgree : ∀ n tag, Readback.label g n = some tag → (tag = .dupNeg ∨ tag = .dupPos) → kf₁ n tag = kf₂ n tag)
    (e : Endpoint) (st : FanStack K) :
    stackMove g kf₁ e st = stackMove g kf₂ e st := by
  unfold stackMove
  cases Readback.mate g e with
  | none => rfl
  | some ep =>
    cases ep with
    | pin _ => rfl
    | port n s =>
      dsimp only
      cases hL : Readback.label g n with
      | none => rfl
      | some tag =>
        cases tag with
        | dupPos => dsimp only; rw [hAgree n .dupPos hL (.inr rfl)]
        | dupNeg => dsimp only; rw [hAgree n .dupNeg hL (.inl rfl)]
        | lam | app | lapp | frc | nfrcNeg | nfrcPos | eraNeg | eraPos => rfl

private theorem rawMaskRead_congr_kf [DecidableEq K] {mask : Nat → K → Bool} {g : Net Tag}
    {kf₁ kf₂ : Nat → Tag → K}
    (hAgree : ∀ n tag, Readback.label g n = some tag → (tag = .dupNeg ∨ tag = .dupPos) → kf₁ n tag = kf₂ n tag)
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K) (e : Endpoint) :
    rawMaskRead mask g kf₁ fuel env st e = rawMaskRead mask g kf₂ fuel env st e := by
  induction fuel generalizing env st e with
  | zero => rfl
  | succ k ih =>
    simp only [rawMaskRead_succ, stackMove_congr_kf hAgree]
    cases stackMove g kf₂ e st with
    | mk layer next =>
      cases layer with
      | stuck | binder _ => rfl
      | abstraction n => simp only [ih]
      | application f a => simp only [ih]
      | follow p => exact ih env next p

def checkChainStep (g g' : Net Tag) (p n : Nat) (a b : Tag) : Bool :=
  p != n && a.principal == .pos && b.principal == .neg &&
  (a != .dupPos || b != .dupNeg) &&
  (Readback.label g p == some a) && (Readback.label g n == some b) &&
  (g.wires.contains (.port p 0, .port n 0) || g.wires.contains (.port n 0, .port p 0)) &&
  match nativeRhs false a b with
  | some rhs =>
    match contract nativeSignature g p n a b rhs with
    | ⟨ns, ws⟩ => ns == g'.nodes && ws == g'.wires
  | none => false

def checkChain : List (Net Tag) → List (Nat × Nat × Tag × Tag) → Bool
  | [_], [] => true
  | g :: g' :: rest, (p, n, a, b) :: srest =>
    checkChainStep g g' p n a b && checkChain (g' :: rest) srest
  | _, _ => false

private theorem checkChain_split {g0 g1 g2 g3 g4 g5 g6 : Net Tag} {rest : List (Net Tag)}
    {s0 s1 s2 s3 s4 s5 : Nat × Nat × Tag × Tag} {srest : List (Nat × Nat × Tag × Tag)}
    (h1 : checkChain [g0, g1, g2, g3, g4, g5, g6] [s0, s1, s2, s3, s4, s5] = true)
    (h2 : checkChain (g6 :: rest) srest = true) :
    checkChain (g0 :: g1 :: g2 :: g3 :: g4 :: g5 :: g6 :: rest) (s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: srest) = true := by
  simp only [checkChain, Bool.and_eq_true, Bool.and_true] at h1 ⊢
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, h2⟩

def framesOfChain : List (Net Tag) → List (Nat × Nat × Tag × Tag) → List Frame
  | g :: g' :: rest, (p, n, a, b) :: srest =>
    ⟨g, p, n, ⟨a, b, none⟩⟩ :: framesOfChain (g' :: rest) srest
  | _, _ => []

def noActivePairBool (g : Net Tag) : Bool :=
  g.wires.all fun (e1, e2) =>
    match e1, e2 with
    | .port i 0, .port j 0 =>
      match Readback.label g i, Readback.label g j with
      | some a, some b => !((a.principal == .pos && b.principal == .neg) || (b.principal == .pos && a.principal == .neg))
      | _, _ => true
    | _, _ => true

private theorem checkChainStep_sound {g g' : Net Tag} {p n : Nat} {a b : Tag}
    (h : checkChainStep g g' p n a b = true) (past : List Frame) :
    let f : Frame := ⟨g, p, n, ⟨a, b, none⟩⟩
    (∀ o : Oracle, RefFire o ⟨g, past⟩ f ⟨g', f :: past⟩) ∧
    KeyFaithfulFrame ⟨g, past⟩ f ∧
    (∀ R t, Fires R t ⟨g, past⟩ f ⟨g', f :: past⟩) := by
  unfold checkChainStep at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hne, hpa⟩, hnb⟩, hNotFan⟩, ha⟩, hb⟩, hW⟩, hRhsMatch⟩
  cases hRhs : nativeRhs false a b with
  | none => rw [hRhs] at hRhsMatch; cases hRhsMatch
  | some rhs =>
    rw [hRhs] at hRhsMatch
    have hOutEq : contract nativeSignature g p n a b rhs = g' := by
      cases hC : contract nativeSignature g p n a b rhs
      cases g'
      dsimp only at hRhsMatch
      rw [hC] at hRhsMatch
      dsimp only at hRhsMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hRhsMatch
      rcases hRhsMatch with ⟨rfl, rfl⟩; rfl
    have hCut : ActiveAt nativeSignature g p n a b :=
      ⟨hne, PassiveReadNormal.label_live ha, PassiveReadNormal.label_live hb, hpa, hnb, hW⟩
    have hNotBoth : ¬ (a = .dupPos ∧ b = .dupNeg) := fun ⟨h1, h2⟩ => hNotFan.elim (fun x => x h1) (fun x => x h2)
    have hFire : ∀ o : Oracle, RefFire o ⟨g, past⟩ ⟨g, p, n, ⟨a, b, none⟩⟩ ⟨g', ⟨g, p, n, ⟨a, b, none⟩⟩ :: past⟩ := by
      intro o
      have hRule : nativeRhs (o ⟨g, past⟩ p n) a b = some rhs := by
        cases hBit : o ⟨g, past⟩ p n
        · exact hRhs
        · rw [← oracle_irrelevant_off_fans a b hNotBoth]; exact hRhs
      have hFrameEq : frameOf o ⟨g, past⟩ p n a b = ⟨g, p, n, ⟨a, b, none⟩⟩ := by
        unfold frameOf actionOf
        have hF : (a == .dupPos && b == .dupNeg) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact hNotFan
        simp [hF]
      rw [← hOutEq, ← hFrameEq]
      exact RefFire.fire hCut hRule
    refine ⟨hFire, keyFaithfulFrame_of_non_fan_pair hNotBoth, fun R t => ?_⟩
    exact SourceTableSemantics.of_justified (hFire (fun _ _ _ => false)) (fun _ hp => by cases hp)

private theorem checkChain_sound :
    ∀ (steps : List (Nat × Nat × Tag × Tag)) (g0 : Net Tag) (rest : List (Net Tag)) (past : List Frame),
    checkChain (g0 :: rest) steps = true →
    let fs := framesOfChain (g0 :: rest) steps
    let gLast := (g0 :: rest).getLast (List.cons_ne_nil _ _)
    (∀ o : Oracle, Schedule.Trace (RefFire o) fs ⟨g0, past⟩ ⟨gLast, fs.reverse ++ past⟩) ∧
    (∀ o : Oracle, KeyFaithfulTrace o fs ⟨g0, past⟩ ⟨gLast, fs.reverse ++ past⟩) ∧
    (∀ R t, Schedule.Trace (Fires R t) fs ⟨g0, past⟩ ⟨gLast, fs.reverse ++ past⟩) := by
  intro steps
  induction steps with
  | nil =>
    intro g0 rest past h
    cases rest with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl, fun _ _ => .nil⟩
    | cons _ _ => cases h
  | cons st srest ih =>
    rcases st with ⟨p, n, a, b⟩
    intro g0 rest past h
    cases rest with
    | nil => cases h
    | cons g1 rest' =>
      simp only [checkChain, Bool.and_eq_true] at h
      obtain ⟨hF1, hKF1, hFires1⟩ := checkChainStep_sound h.1 past
      let f : Frame := ⟨g0, p, n, ⟨a, b, none⟩⟩
      obtain ⟨hTr2, hKF2, hFires2⟩ := ih g1 rest' (f :: past) h.2
      have hLastEq : (g0 :: g1 :: rest').getLast (List.cons_ne_nil _ _) =
          (g1 :: rest').getLast (List.cons_ne_nil _ _) := rfl
      have hPastEq : (f :: framesOfChain (g1 :: rest') srest).reverse ++ past =
          (framesOfChain (g1 :: rest') srest).reverse ++ (f :: past) := by
        simp [List.reverse_cons, List.append_assoc]
      dsimp only [framesOfChain]
      rw [hLastEq, hPastEq]
      exact ⟨fun o => .cons (hF1 o) (hTr2 o),
             fun o => ⟨⟨g1, f :: past⟩, hF1 o, hKF1, hKF2 o⟩,
             fun R t => .cons (hFires1 R t) (hFires2 R t)⟩

theorem noActivePairBool_sound {g : Net Tag} {pol : Polarity}
    (wf : g.WellFormed nativeSignature [pol]) (h : noActivePairBool g = true) :
    NoActivePair nativeSignature g := by
  have reg := Regular.of_wellFormed wf
  intro i j a b cut
  have hAll := List.all_eq_true.mp h
  have hLa : Readback.label g i = some a := ReadbackSockets.label_of_mem reg cut.2.1
  have hLb : Readback.label g j = some b := ReadbackSockets.label_of_mem reg cut.2.2.1
  have hpa : a.principal = .pos := cut.2.2.2.1
  have hnb : b.principal = .neg := cut.2.2.2.2.1
  rcases cut.2.2.2.2.2 with hw | hw
  · have hCheck := hAll (.port i 0, .port j 0) hw
    dsimp only at hCheck; rw [hLa, hLb] at hCheck; dsimp only at hCheck; rw [hpa, hnb] at hCheck; cases hCheck
  · have hCheck := hAll (.port j 0, .port i 0) hw
    dsimp only at hCheck; rw [hLa, hLb] at hCheck; dsimp only at hCheck; rw [hpa, hnb] at hCheck; cases hCheck

/-! ### 3.2 Symbolic Interval-Certified `readbackFuel` Failure Engine (4 Cases, < 0.2s!) -/

private theorem shellEqual_refl (n : Nat) (c : ContextData) : shellEqual n c c = true := by
  unfold shellEqual; apply List.all_eq_true.mpr; intro k _; simp

private theorem shellEqual_mono {a b : Nat} {l r : ContextData} (hle : a ≤ b)
    (h : shellEqual b l r = true) : shellEqual a l r = true := by
  unfold shellEqual at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro k hk
  exact h k (List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hk) hle))

private inductive ScanMatch {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g0 : Lamping.Graph.Net AG.signature N B W} {w : N → Nat} :
    ScanResult g0 → ScanResult (withScopes g0 w) → Prop where
  | failed {r} : ScanMatch (.failed r) (.failed r)
  | next {dep ctx} : ScanMatch (.next dep ctx) (.next dep ctx)
  | terminal {arr kind ctx} : ScanMatch (.terminal arr kind ctx) (.terminal arr kind ctx)

private theorem scanOne_withScopes_match {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    (g0 : Lamping.Graph.Net AG.signature N B W) (w : N → Nat)
    (dep : AG.Endpoint g0) (ctx : ContextData) :
    ScanMatch (w := w) (scanOne g0 dep ctx) (scanOne (withScopes g0 w) dep ctx) := by
  unfold scanOne; dsimp only [withScopes]
  cases g0.wire dep with
  | inr p => cases p <;> constructor
  | inl np =>
    rcases np with ⟨node, port⟩
    dsimp only
    cases hpk : portKind (g0.label node).sort port with
    | some kind => exact .terminal
    | none =>
      by_cases hLam : (g0.label node).sort = .op .lam
      · have hEq : executeControl (g0.label node).index (g0.label node).sort port ctx = none := by
          generalize (g0.label node).sort = s at port hLam ⊢; subst hLam; rfl
        have hEqW : executeControl (if (g0.label node).sort = .op .lam then w node else (g0.label node).index) (g0.label node).sort port ctx = none := by
          generalize (g0.label node).sort = s at port hLam ⊢; subst hLam; rfl
        rw [hEq, hEqW]; exact .failed
      · simp only [hLam, ↓reduceIte]
        cases executeControl (g0.label node).index (g0.label node).sort port ctx with
        | none => exact .failed
        | some p => exact .next

private theorem machineFuel_failed_ne_done {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    [DecidableEq N] [DecidableEq B] [DecidableEq W]
    {g : Lamping.Graph.Net AG.signature N B W} {k₁ k₂ : Nat} {st : MachineState g}
    {err : MachineFailure} {v : Lamping.Lambda.Term}
    (hFail : machineFuel g k₁ st = .failed err) :
    machineFuel g k₂ st ≠ .done v := by
  induction k₁ generalizing k₂ st with
  | zero => cases hFail
  | succ k1 ih =>
    cases k₂ with
    | zero => intro h; cases h
    | succ k2 =>
      unfold machineFuel at hFail ⊢
      cases hs : machineStep g st with
      | next nxt => rw [hs] at hFail; exact ih hFail
      | done _ => rw [hs] at hFail; cases hFail
      | failed _ => intro h; cases h

private def frameCertOk {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    [DecidableEq N] [DecidableEq B] [DecidableEq W]
    (g0 : Lamping.Graph.Net AG.signature N B W)
    (lo : N → Nat) (hi : N → Option Nat)
    (node : N) (path : List (AG.Endpoint g0)) (after : ContextData)
    (fr : BinderFrame g0) : Bool :=
  if fr.node == node && (fr.stem ++ [fr.bodyDeparture]).isPrefixOf path then
    (fr.seam == after) ||
    (match hi fr.node with | some b => shellEqual b fr.seam after | none => false) ||
    !(shellEqual (lo fr.node) fr.seam after)
  else true

private def frameCertHit {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    [DecidableEq N] [DecidableEq B] [DecidableEq W]
    (g0 : Lamping.Graph.Net AG.signature N B W)
    (hi : N → Option Nat)
    (node : N) (path : List (AG.Endpoint g0)) (after : ContextData)
    (fr : BinderFrame g0) : Bool :=
  fr.node == node && (fr.stem ++ [fr.bodyDeparture]).isPrefixOf path &&
    ((fr.seam == after) || (match hi fr.node with | some b => shellEqual b fr.seam after | none => false))

/-- Executable symbolic interval certificate: verifies that for EVERY width assignment `w : N → Nat`
    satisfying `lo n ≤ w n` and `hi n = some b → w n ≤ b`, `readbackFuel (withScopes g0 w)`
    reaches `.failed` within `fuel` steps! -/
private def certMachineFails {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    [DecidableEq N] [DecidableEq B] [DecidableEq W]
    (g0 : Lamping.Graph.Net AG.signature N B W)
    (lo : N → Nat) (hi : N → Option Nat) :
    Nat → MachineState g0 → Bool
  | 0, _ => false
  | fuel + 1, st =>
    match st.pending with
    | [] => match st.values with | [_] => false | _ => true
    | .buildApp :: rest =>
      match st.values with
      | arg :: fn :: vals => certMachineFails g0 lo hi fuel ⟨rest, .app fn arg :: vals⟩
      | _ => true
    | .buildLam :: rest =>
      match st.values with
      | body :: vals => certMachineFails g0 lo hi fuel ⟨rest, .lam body :: vals⟩
      | _ => true
    | .read dep ctx stem frames :: rest =>
      match scanOne g0 dep ctx with
      | .failed _ => true
      | .next nxt after => certMachineFails g0 lo hi fuel ⟨.read nxt after (stem ++ [dep]) frames :: rest, st.values⟩
      | .terminal arr kind after =>
        let path := stem ++ [dep]
        match kind with
        | .app =>
          if sort : (g0.label arr.1).sort = .op .app then
            let fn : AG.Endpoint g0 := .inl ⟨arr.1, sort.symm ▸ (.inl ())⟩
            let arg : AG.Endpoint g0 := .inl ⟨arr.1, sort.symm ▸ appArg⟩
            certMachineFails g0 lo hi fuel ⟨.read fn after path frames :: .read arg after path frames :: .buildApp :: rest, st.values⟩
          else true
        | .lam =>
          if sort : (g0.label arr.1).sort = .op .lam then
            let body : AG.Endpoint g0 := .inl ⟨arr.1, sort.symm ▸ lamBody⟩
            let fr : BinderFrame g0 := ⟨arr.1, (g0.label arr.1).index, path, body, after⟩
            certMachineFails g0 lo hi fuel ⟨.read body after path (fr :: frames) :: .buildLam :: rest, st.values⟩
          else true
        | .var =>
          if frames.all (frameCertOk g0 lo hi arr.1 path after) then
            let cands := frames.zipIdx.filterMap fun (fr, k) =>
              if frameCertHit g0 hi arr.1 path after fr then some k else none
            match cands with
            | [idx] => certMachineFails g0 lo hi fuel ⟨rest, .var idx :: st.values⟩
            | _ => true
          else false

private def FrameMatch {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g0 : Lamping.Graph.Net AG.signature N B W} (w : N → Nat)
    (fr0 : BinderFrame g0) (frW : BinderFrame (withScopes g0 w)) : Prop :=
  fr0.node = frW.node ∧ fr0.stem = frW.stem ∧ fr0.bodyDeparture = frW.bodyDeparture ∧
  fr0.seam = frW.seam ∧ frW.index = w frW.node

private inductive PairRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : PairRel R [] []
  | cons {a b xs ys} : R a b → PairRel R xs ys → PairRel R (a :: xs) (b :: ys)

private inductive TaskMatch {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g0 : Lamping.Graph.Net AG.signature N B W} (w : N → Nat) :
    ReadbackTask g0 → ReadbackTask (withScopes g0 w) → Prop where
  | buildApp : TaskMatch w .buildApp .buildApp
  | buildLam : TaskMatch w .buildLam .buildLam
  | read {dep ctx stem fs0 fsW} : PairRel (FrameMatch w) fs0 fsW →
      TaskMatch w (.read dep ctx stem fs0) (.read dep ctx stem fsW)

private def StateMatch {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g0 : Lamping.Graph.Net AG.signature N B W} (w : N → Nat)
    (st0 : MachineState g0) (stW : MachineState (withScopes g0 w)) : Prop :=
  st0.values = stW.values ∧ PairRel (TaskMatch w) st0.pending stW.pending

private theorem endpointSame_withScopes {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    [DecidableEq N] [DecidableEq B] [DecidableEq W]
    (g0 : Lamping.Graph.Net AG.signature N B W) (w : N → Nat)
    (x y : AG.Endpoint g0) :
    endpointSame (withScopes g0 w) x y = endpointSame g0 x y := by
  cases x with
  | inl a => cases y with | inl b => rfl | inr b => cases b <;> rfl
  | inr a => cases a <;> cases y with | inl b => rfl | inr b => cases b <;> rfl

private theorem isPrefixOf_withScopes {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    [DecidableEq N] [DecidableEq B] [DecidableEq W]
    (g0 : Lamping.Graph.Net AG.signature N B W) (w : N → Nat)
    (xs ys : List (AG.Endpoint g0)) :
    (@List.isPrefixOf _ ⟨endpointSame (withScopes g0 w)⟩ xs ys) =
    (@List.isPrefixOf _ ⟨endpointSame g0⟩ xs ys) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys => simp only [List.isPrefixOf, BEq.beq, endpointSame_withScopes, ih]

private theorem binderCandidates_cert_eq {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    [DecidableEq N] [DecidableEq B] [DecidableEq W]
    {g0 : Lamping.Graph.Net AG.signature N B W} {lo : N → Nat} {hi : N → Option Nat} {w : N → Nat}
    (hBound : ∀ n, lo n ≤ w n ∧ ∀ b, hi n = some b → w n ≤ b)
    {fs0 : List (BinderFrame g0)} {fsW : List (BinderFrame (withScopes g0 w))}
    (hFM : PairRel (FrameMatch w) fs0 fsW)
    (node : N) (path : List (AG.Endpoint g0)) (after : ContextData)
    (hAll : fs0.all (frameCertOk g0 lo hi node path after) = true) :
    binderCandidates (withScopes g0 w) fsW node path after =
      fs0.zipIdx.filterMap fun (fr, k) => if frameCertHit g0 hi node path after fr then some k else none := by
  unfold binderCandidates
  suffices ∀ (idx : Nat) (l0 : List (BinderFrame g0)) (lW : List (BinderFrame (withScopes g0 w))),
      PairRel (FrameMatch w) l0 lW →
      l0.all (frameCertOk g0 lo hi node path after) = true →
      (lW.zipIdx idx).filterMap (fun (frame, k) =>
        if (decide (frame.node = node) && shellEqual frame.index frame.seam after &&
            (frame.stem ++ [frame.bodyDeparture]).isPrefixOf path) = true then some k else none) =
      (l0.zipIdx idx).filterMap (fun (fr, k) =>
        if frameCertHit g0 hi node path after fr = true then some k else none) from
    this 0 fs0 fsW hFM hAll
  intro idx l0 lW hF hA
  induction hF generalizing idx with
  | nil => rfl
  | @cons fr0 frW tl0 tlW hHd hTl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hA
    rcases hHd with ⟨hN, hSt, hBD, hSeam, hIdx⟩
    have hPref : (@List.isPrefixOf _ ⟨endpointSame (withScopes g0 w)⟩ (frW.stem ++ [frW.bodyDeparture]) path) =
                 (@List.isPrefixOf _ ⟨endpointSame g0⟩ (fr0.stem ++ [fr0.bodyDeparture]) path) := by
      rw [← hSt, ← hBD]; exact isPrefixOf_withScopes g0 w _ _
    have hCondEq :
        (decide (frW.node = node) && shellEqual frW.index frW.seam after &&
          (@List.isPrefixOf _ ⟨endpointSame (withScopes g0 w)⟩ (frW.stem ++ [frW.bodyDeparture]) path)) =
        frameCertHit g0 hi node path after fr0 := by
      unfold frameCertHit; rw [hPref, hIdx, ← hN, ← hSeam]
      by_cases hNode : fr0.node = node
      · subst hNode
        cases hP : (@List.isPrefixOf _ ⟨endpointSame g0⟩ (fr0.stem ++ [fr0.bodyDeparture]) path) with
        | false => simp
        | true =>
          have hOk := hA.1
          unfold frameCertOk at hOk
          simp only [beq_self_eq_true, hP, Bool.and_self, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hOk
          simp only [decide_true, Bool.true_and, Bool.and_true, beq_self_eq_true]
          rcases hOk with (hEqS | hHi) | hLo
          · have hEq : fr0.seam = after := beq_iff_eq.mp hEqS
            rw [hEq, shellEqual_refl]; simp
          · cases hHiEq : hi fr0.node with
            | none => simp [hHiEq] at hHi
            | some b =>
              simp only [hHiEq] at hHi ⊢
              rw [shellEqual_mono ((hBound fr0.node).2 b hHiEq) hHi, hHi]; simp
          · have hShF : shellEqual (w fr0.node) fr0.seam after = false := by
              cases hS : shellEqual (w fr0.node) fr0.seam after with
              | false => rfl
              | true => exact absurd (shellEqual_mono (hBound fr0.node).1 hS) (by rw [hLo]; decide)
            rw [hShF]
            cases hSeamEq : (fr0.seam == after) with
            | true =>
              have hEq : fr0.seam = after := beq_iff_eq.mp hSeamEq
              rw [hEq, shellEqual_refl] at hShF; cases hShF
            | false =>
              cases hHiEq : hi fr0.node with
              | none => rfl
              | some b =>
                cases hSb : shellEqual b fr0.seam after with
                | false => simp [hSb]
                | true =>
                  have hTrue := shellEqual_mono ((hBound fr0.node).2 b hHiEq) hSb
                  rw [hTrue] at hShF; cases hShF
      · simp [hNode]
    simp only [List.zipIdx_cons, List.filterMap_cons]
    dsimp only
    rw [hCondEq, ih (idx + 1) hA.2]

private theorem certMachineFails_sound {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    [DecidableEq N] [DecidableEq B] [DecidableEq W]
    {g0 : Lamping.Graph.Net AG.signature N B W} {lo : N → Nat} {hi : N → Option Nat} {w : N → Nat}
    (hBound : ∀ n, lo n ≤ w n ∧ ∀ b, hi n = some b → w n ≤ b)
    {fuel : Nat} {st0 : MachineState g0} {stW : MachineState (withScopes g0 w)}
    (hM : StateMatch w st0 stW)
    (hCert : certMachineFails g0 lo hi fuel st0 = true) :
    ∃ err, machineFuel (withScopes g0 w) fuel stW = .failed err := by
  induction fuel generalizing st0 stW with
  | zero => cases hCert
  | succ fuel ih =>
    unfold certMachineFails at hCert
    unfold machineFuel machineStep
    rcases st0 with ⟨p0, v0⟩
    rcases stW with ⟨pW, vW⟩
    dsimp only [StateMatch] at hM
    rcases hM with ⟨hVals, hPend⟩
    cases hPend with
    | nil =>
      simp only [← hVals] at hCert ⊢
      cases hV : v0 with
      | nil => exact ⟨.malformedStack, rfl⟩
      | cons a tl =>
        cases tl with
        | nil => rw [hV] at hCert; cases hCert
        | cons _ _ => exact ⟨.malformedStack, rfl⟩
    | @cons t0 tW r0 rW hT hR =>
      cases hT with
      | buildApp =>
        simp only [← hVals] at hCert ⊢
        cases hV : v0 with
        | nil => exact ⟨.malformedStack, rfl⟩
        | cons a tl =>
          cases tl with
          | nil => exact ⟨.malformedStack, rfl⟩
          | cons f restV =>
            rw [hV] at hCert
            exact ih ⟨rfl, hR⟩ hCert
      | buildLam =>
        simp only [← hVals] at hCert ⊢
        cases hV : v0 with
        | nil => exact ⟨.malformedStack, rfl⟩
        | cons b restV =>
          rw [hV] at hCert
          exact ih ⟨rfl, hR⟩ hCert
      | @read dep ctx stem fs0 fsW hFM =>
        dsimp only at hCert ⊢
        have hScM := scanOne_withScopes_match g0 w dep ctx
        cases hSc : scanOne g0 dep ctx with
        | failed reason =>
          cases hScW : scanOne (withScopes g0 w) dep ctx <;> rw [hSc, hScW] at hScM <;> cases hScM
          exact ⟨.scan reason, rfl⟩
        | next nxt after =>
          cases hScW : scanOne (withScopes g0 w) dep ctx <;> rw [hSc, hScW] at hScM <;> cases hScM
          rw [hSc] at hCert; dsimp only at hCert ⊢
          exact ih ⟨hVals, .cons (.read hFM) hR⟩ hCert
        | terminal arr kind after =>
          cases hScW : scanOne (withScopes g0 w) dep ctx <;> rw [hSc, hScW] at hScM <;> cases hScM
          rw [hSc] at hCert; dsimp only at hCert ⊢
          cases kind with
          | app =>
            dsimp only [withScopes] at hCert ⊢
            split at hCert
            · next hSort =>
              rw [dif_pos hSort]; dsimp only at hCert ⊢
              exact ih ⟨hVals, .cons (.read hFM) (.cons (.read hFM) (.cons .buildApp hR))⟩ hCert
            · next hNot => rw [dif_neg hNot]; exact ⟨.inconsistentTerminal, rfl⟩
          | lam =>
            dsimp only [withScopes] at hCert ⊢
            split at hCert
            · next hSort =>
              rw [dif_pos hSort]; dsimp only at hCert ⊢
              have hFr : FrameMatch w
                  ⟨arr.1, (g0.label arr.1).index, stem ++ [dep], .inl ⟨arr.1, hSort.symm ▸ lamBody⟩, after⟩
                  ⟨arr.1, ((withScopes g0 w).label arr.1).index, stem ++ [dep], .inl ⟨arr.1, hSort.symm ▸ lamBody⟩, after⟩ :=
                ⟨rfl, rfl, rfl, rfl, by simp [withScopes, hSort]⟩
              exact ih ⟨hVals, .cons (.read (.cons hFr hFM)) (.cons .buildLam hR)⟩ hCert
            · next hNot => rw [dif_neg hNot]; exact ⟨.inconsistentTerminal, rfl⟩
          | var =>
            dsimp only at hCert ⊢
            split at hCert
            · next hAll =>
              rw [binderCandidates_cert_eq hBound hFM arr.1 (stem ++ [dep]) after hAll]
              cases hC : fs0.zipIdx.filterMap (fun (fr, k) => if frameCertHit g0 hi arr.1 (stem ++ [dep]) after fr = true then some k else none) with
              | nil => exact ⟨.missingBinder, rfl⟩
              | cons idx tl =>
                cases tl with
                | nil =>
                  simp only [hC] at hCert; dsimp only at hCert ⊢
                  exact ih ⟨by simp [hVals], hR⟩ hCert
                | cons _ _ => exact ⟨.ambiguousBinder, rfl⟩
            · cases hCert

private theorem readbackFuel_never_done_of_cert {N B W : Type}
    [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    [DecidableEq N] [DecidableEq B] [DecidableEq W]
    {g0 : Lamping.Graph.Net AG.signature N B W} {root : B} {lo : N → Nat} {hi : N → Option Nat} {w : N → Nat}
    {fuel : Nat}
    (hBound : ∀ n, lo n ≤ w n ∧ ∀ b, hi n = some b → w n ≤ b)
    (hCert : certMachineFails g0 lo hi fuel (initialState g0 root) = true) :
    ∀ k v, readbackFuel (withScopes g0 w) root k ≠ .done v := by
  have hInit : StateMatch w (initialState g0 root) (initialState (withScopes g0 w) root) :=
    ⟨rfl, .cons (.read .nil) .nil⟩
  obtain ⟨err, hFail⟩ := certMachineFails_sound hBound hInit hCert
  intro k v
  exact machineFuel_failed_ne_done hFail

/-! ### 3.3 Counterexample `T5`: Disproof of `SharpRemainingStepObligation`, Upstream `Contract`, & Upstream `O3`! -/

/-- The 24-step fan-pairing-free UTLC counterexample `T5`:
    `λa. λb. λc. c ((λf. f (f b)) (λy. b (λz. (a (z z)) y)))`. -/
def T5 : Term :=
  .lam (.lam (.lam
    (.app (.var 0)
      (.app
        (.lam (.app (.var 0) (.app (.var 0) (.var 2))))
        (.lam (.app (.var 2) (.lam (.app (.app (.var 4) (.app (.var 0) (.var 0))) (.var 1)))))))))

def T5_nf : Term :=
  .lam (.lam (.lam
    (.app (.var 0)
      (.app (.var 1)
        (.lam (.app
          (.app (.var 3) (.app (.var 0) (.var 0)))
          (.app (.var 2)
            (.lam (.app
              (.app (.var 4) (.app (.var 0) (.var 0)))
              (.var 3))))))))))

private def netT5_0 : Net Tag := ⟨[(0, .nfrcNeg), (1, .lam), (2, .lam), (3, .lam), (4, .app), (5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (11, .app), (12, .lam), (13, .app), (14, .app), (15, .app), (16, .dupNeg), (17, .dupNeg)], [(.pin 0, .port 0 1), (.port 0 0, .port 1 0), (.port 1 2, .port 2 0), (.port 2 2, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 10 2, .port 11 2), (.port 11 1, .port 12 0), (.port 12 2, .port 13 2), (.port 13 0, .port 14 2), (.port 14 1, .port 15 2), (.port 12 1, .port 16 0), (.port 16 1, .port 15 0), (.port 16 2, .port 15 1), (.port 10 1, .port 13 1), (.port 3 1, .port 4 0), (.port 2 1, .port 17 0), (.port 17 1, .port 8 1), (.port 17 2, .port 11 0), (.port 1 1, .port 14 0)]⟩
private def netT5_1 : Net Tag := ⟨[(2, .lam), (3, .lam), (4, .app), (5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (11, .app), (12, .lam), (13, .app), (14, .app), (15, .app), (16, .dupNeg), (17, .dupNeg), (18, .lam), (19, .nfrcPos), (20, .nfrcNeg)], [(.pin 0, .port 18 0), (.port 2 0, .port 20 0), (.port 14 0, .port 19 0), (.port 2 2, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 10 2, .port 11 2), (.port 11 1, .port 12 0), (.port 12 2, .port 13 2), (.port 13 0, .port 14 2), (.port 14 1, .port 15 2), (.port 12 1, .port 16 0), (.port 16 1, .port 15 0), (.port 16 2, .port 15 1), (.port 10 1, .port 13 1), (.port 3 1, .port 4 0), (.port 2 1, .port 17 0), (.port 17 1, .port 8 1), (.port 17 2, .port 11 0), (.port 18 1, .port 19 1), (.port 18 2, .port 20 1)]⟩
private def netT5_2 : Net Tag := ⟨[(3, .lam), (4, .app), (5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (11, .app), (12, .lam), (13, .app), (14, .app), (15, .app), (16, .dupNeg), (17, .dupNeg), (18, .lam), (19, .nfrcPos), (21, .lam), (22, .nfrcPos), (23, .nfrcNeg)], [(.port 18 2, .port 21 0), (.port 3 0, .port 23 0), (.port 17 0, .port 22 0), (.pin 0, .port 18 0), (.port 14 0, .port 19 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 10 2, .port 11 2), (.port 11 1, .port 12 0), (.port 12 2, .port 13 2), (.port 13 0, .port 14 2), (.port 14 1, .port 15 2), (.port 12 1, .port 16 0), (.port 16 1, .port 15 0), (.port 16 2, .port 15 1), (.port 10 1, .port 13 1), (.port 3 1, .port 4 0), (.port 17 1, .port 8 1), (.port 17 2, .port 11 0), (.port 18 1, .port 19 1), (.port 21 1, .port 22 1), (.port 21 2, .port 23 1)]⟩
private def netT5_3 : Net Tag := ⟨[(4, .app), (5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (11, .app), (12, .lam), (13, .app), (14, .app), (15, .app), (16, .dupNeg), (17, .dupNeg), (18, .lam), (19, .nfrcPos), (21, .lam), (22, .nfrcPos), (24, .lam), (25, .nfrcPos), (26, .nfrcNeg)], [(.port 21 2, .port 24 0), (.port 4 2, .port 26 0), (.port 4 0, .port 25 0), (.port 18 2, .port 21 0), (.port 17 0, .port 22 0), (.pin 0, .port 18 0), (.port 14 0, .port 19 0), (.port 4 1, .port 5 2), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 10 2, .port 11 2), (.port 11 1, .port 12 0), (.port 12 2, .port 13 2), (.port 13 0, .port 14 2), (.port 14 1, .port 15 2), (.port 12 1, .port 16 0), (.port 16 1, .port 15 0), (.port 16 2, .port 15 1), (.port 10 1, .port 13 1), (.port 17 1, .port 8 1), (.port 17 2, .port 11 0), (.port 18 1, .port 19 1), (.port 21 1, .port 22 1), (.port 24 1, .port 25 1), (.port 24 2, .port 26 1)]⟩
private def netT5_4 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (11, .app), (12, .lam), (13, .app), (14, .app), (15, .app), (16, .dupNeg), (17, .dupNeg), (18, .lam), (19, .nfrcPos), (21, .lam), (22, .nfrcPos), (24, .lam), (26, .nfrcNeg), (27, .app), (28, .nfrcNeg), (29, .nfrcPos)], [(.port 26 0, .port 29 0), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.port 17 0, .port 22 0), (.pin 0, .port 18 0), (.port 14 0, .port 19 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 10 2, .port 11 2), (.port 11 1, .port 12 0), (.port 12 2, .port 13 2), (.port 13 0, .port 14 2), (.port 14 1, .port 15 2), (.port 12 1, .port 16 0), (.port 16 1, .port 15 0), (.port 16 2, .port 15 1), (.port 10 1, .port 13 1), (.port 17 1, .port 8 1), (.port 17 2, .port 11 0), (.port 18 1, .port 19 1), (.port 21 1, .port 22 1), (.port 24 2, .port 26 1), (.port 27 1, .port 28 1), (.port 27 2, .port 29 1)]⟩
private def netT5_5 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (11, .app), (12, .lam), (13, .app), (14, .app), (15, .app), (16, .dupNeg), (17, .dupNeg), (18, .lam), (19, .nfrcPos), (21, .lam), (22, .nfrcPos), (24, .lam), (27, .app), (28, .nfrcNeg)], [(.port 27 2, .port 24 2), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.port 17 0, .port 22 0), (.pin 0, .port 18 0), (.port 14 0, .port 19 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 10 2, .port 11 2), (.port 11 1, .port 12 0), (.port 12 2, .port 13 2), (.port 13 0, .port 14 2), (.port 14 1, .port 15 2), (.port 12 1, .port 16 0), (.port 16 1, .port 15 0), (.port 16 2, .port 15 1), (.port 10 1, .port 13 1), (.port 17 1, .port 8 1), (.port 17 2, .port 11 0), (.port 18 1, .port 19 1), (.port 21 1, .port 22 1), (.port 27 1, .port 28 1)]⟩
private def netT5_6 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (11, .app), (12, .lam), (13, .app), (14, .app), (15, .app), (16, .dupNeg), (18, .lam), (19, .nfrcPos), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (30, .nfrcPos), (31, .dupNeg)], [(.port 11 0, .port 30 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 14 0, .port 19 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 10 2, .port 11 2), (.port 11 1, .port 12 0), (.port 12 2, .port 13 2), (.port 13 0, .port 14 2), (.port 14 1, .port 15 2), (.port 12 1, .port 16 0), (.port 16 1, .port 15 0), (.port 16 2, .port 15 1), (.port 10 1, .port 13 1), (.port 18 1, .port 19 1), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 30 1, .port 31 2)]⟩
private def netT5_7 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (12, .lam), (13, .app), (14, .app), (15, .app), (16, .dupNeg), (18, .lam), (19, .nfrcPos), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (33, .nfrcNeg), (34, .nfrcPos)], [(.port 10 2, .port 34 0), (.port 12 0, .port 33 0), (.port 31 2, .port 32 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 14 0, .port 19 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 12 2, .port 13 2), (.port 13 0, .port 14 2), (.port 14 1, .port 15 2), (.port 12 1, .port 16 0), (.port 16 1, .port 15 0), (.port 16 2, .port 15 1), (.port 10 1, .port 13 1), (.port 18 1, .port 19 1), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 1, .port 33 1), (.port 32 2, .port 34 1)]⟩
private def netT5_8 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (13, .app), (14, .app), (15, .app), (16, .dupNeg), (18, .lam), (19, .nfrcPos), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (36, .nfrcPos), (37, .nfrcNeg)], [(.port 32 1, .port 35 0), (.port 13 2, .port 37 0), (.port 16 0, .port 36 0), (.port 10 2, .port 34 0), (.port 31 2, .port 32 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 14 0, .port 19 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 13 0, .port 14 2), (.port 14 1, .port 15 2), (.port 16 1, .port 15 0), (.port 16 2, .port 15 1), (.port 10 1, .port 13 1), (.port 18 1, .port 19 1), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 35 1, .port 36 1), (.port 35 2, .port 37 1)]⟩
private def netT5_9 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (13, .app), (14, .app), (15, .app), (18, .lam), (19, .nfrcPos), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (37, .nfrcNeg), (38, .nfrcPos), (39, .nfrcPos), (40, .dupNeg)], [(.port 15 1, .port 39 0), (.port 15 0, .port 38 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 13 2, .port 37 0), (.port 10 2, .port 34 0), (.port 31 2, .port 32 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 14 0, .port 19 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 13 0, .port 14 2), (.port 14 1, .port 15 2), (.port 10 1, .port 13 1), (.port 18 1, .port 19 1), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 35 2, .port 37 1), (.port 38 1, .port 40 1), (.port 39 1, .port 40 2)]⟩
private def netT5_10 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (13, .app), (14, .app), (18, .lam), (19, .nfrcPos), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (37, .nfrcNeg), (39, .nfrcPos), (40, .dupNeg), (41, .app), (42, .nfrcNeg), (43, .nfrcPos)], [(.port 14 1, .port 43 0), (.port 39 0, .port 42 0), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 13 2, .port 37 0), (.port 10 2, .port 34 0), (.port 31 2, .port 32 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 14 0, .port 19 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 13 0, .port 14 2), (.port 10 1, .port 13 1), (.port 18 1, .port 19 1), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 35 2, .port 37 1), (.port 39 1, .port 40 2), (.port 41 1, .port 42 1), (.port 41 2, .port 43 1)]⟩
private def netT5_11 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (13, .app), (14, .app), (18, .lam), (19, .nfrcPos), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (37, .nfrcNeg), (40, .dupNeg), (41, .app), (43, .nfrcPos)], [(.port 40 2, .port 41 1), (.port 14 1, .port 43 0), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 13 2, .port 37 0), (.port 10 2, .port 34 0), (.port 31 2, .port 32 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 14 0, .port 19 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 13 0, .port 14 2), (.port 10 1, .port 13 1), (.port 18 1, .port 19 1), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 35 2, .port 37 1), (.port 41 2, .port 43 1)]⟩
private def netT5_12 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (13, .app), (18, .lam), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (37, .nfrcNeg), (40, .dupNeg), (41, .app), (43, .nfrcPos), (44, .app), (45, .nfrcNeg), (46, .nfrcPos)], [(.port 13 0, .port 46 0), (.port 43 0, .port 45 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 13 2, .port 37 0), (.port 10 2, .port 34 0), (.port 31 2, .port 32 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 10 1, .port 13 1), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 35 2, .port 37 1), (.port 41 2, .port 43 1), (.port 44 1, .port 45 1), (.port 44 2, .port 46 1)]⟩
private def netT5_13 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (18, .lam), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (37, .nfrcNeg), (40, .dupNeg), (41, .app), (43, .nfrcPos), (44, .app), (45, .nfrcNeg), (47, .app), (48, .nfrcNeg), (49, .nfrcPos)], [(.port 37 0, .port 49 0), (.port 10 1, .port 48 0), (.port 44 2, .port 47 0), (.port 43 0, .port 45 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 10 2, .port 34 0), (.port 31 2, .port 32 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 35 2, .port 37 1), (.port 41 2, .port 43 1), (.port 44 1, .port 45 1), (.port 47 1, .port 48 1), (.port 47 2, .port 49 1)]⟩
private def netT5_14 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (18, .lam), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (40, .dupNeg), (41, .app), (43, .nfrcPos), (44, .app), (45, .nfrcNeg), (47, .app), (48, .nfrcNeg)], [(.port 47 2, .port 35 2), (.port 10 1, .port 48 0), (.port 44 2, .port 47 0), (.port 43 0, .port 45 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 10 2, .port 34 0), (.port 31 2, .port 32 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 41 2, .port 43 1), (.port 44 1, .port 45 1), (.port 47 1, .port 48 1)]⟩
private def netT5_15 : Net Tag := ⟨[(5, .app), (6, .lam), (7, .app), (8, .app), (9, .dupNeg), (10, .lam), (18, .lam), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (40, .dupNeg), (41, .app), (44, .app), (47, .app), (48, .nfrcNeg)], [(.port 41 2, .port 44 1), (.port 47 2, .port 35 2), (.port 10 1, .port 48 0), (.port 44 2, .port 47 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 10 2, .port 34 0), (.port 31 2, .port 32 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 5 2, .port 28 0), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 5 0, .port 6 0), (.port 6 2, .port 7 2), (.port 7 1, .port 8 2), (.port 6 1, .port 9 0), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 5 1, .port 10 0), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 47 1, .port 48 1)]⟩
private def netT5_16 : Net Tag := ⟨[(7, .app), (8, .app), (9, .dupNeg), (10, .lam), (18, .lam), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (40, .dupNeg), (41, .app), (44, .app), (47, .app), (48, .nfrcNeg)], [(.port 7 2, .port 28 0), (.port 9 0, .port 10 0), (.port 41 2, .port 44 1), (.port 47 2, .port 35 2), (.port 10 1, .port 48 0), (.port 44 2, .port 47 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 10 2, .port 34 0), (.port 31 2, .port 32 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 7 1, .port 8 2), (.port 9 1, .port 7 0), (.port 9 2, .port 8 0), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 47 1, .port 48 1)]⟩
private def netT5_17 : Net Tag := ⟨[(7, .app), (8, .app), (18, .lam), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (40, .dupNeg), (41, .app), (44, .app), (47, .app), (48, .nfrcNeg), (49, .lam), (50, .lam), (51, .dupPos), (52, .dupNeg)], [(.port 8 0, .port 50 0), (.port 7 0, .port 49 0), (.port 34 0, .port 52 0), (.port 48 0, .port 51 0), (.port 7 2, .port 28 0), (.port 41 2, .port 44 1), (.port 47 2, .port 35 2), (.port 44 2, .port 47 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 31 2, .port 32 0), (.port 8 1, .port 29 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 7 1, .port 8 2), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 47 1, .port 48 1), (.port 49 1, .port 51 1), (.port 49 2, .port 52 1), (.port 50 1, .port 51 2), (.port 50 2, .port 52 2)]⟩
private def netT5_18 : Net Tag := ⟨[(7, .app), (18, .lam), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (40, .dupNeg), (41, .app), (44, .app), (47, .app), (48, .nfrcNeg), (49, .lam), (51, .dupPos), (52, .dupNeg)], [(.port 52 2, .port 7 1), (.port 51 2, .port 29 0), (.port 7 0, .port 49 0), (.port 34 0, .port 52 0), (.port 48 0, .port 51 0), (.port 7 2, .port 28 0), (.port 41 2, .port 44 1), (.port 47 2, .port 35 2), (.port 44 2, .port 47 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 31 2, .port 32 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 47 1, .port 48 1), (.port 49 1, .port 51 1), (.port 49 2, .port 52 1)]⟩
private def netT5_19 : Net Tag := ⟨[(18, .lam), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (34, .nfrcPos), (35, .lam), (40, .dupNeg), (41, .app), (44, .app), (47, .app), (48, .nfrcNeg), (51, .dupPos), (52, .dupNeg)], [(.port 52 1, .port 28 0), (.port 51 1, .port 52 2), (.port 51 2, .port 29 0), (.port 34 0, .port 52 0), (.port 48 0, .port 51 0), (.port 41 2, .port 44 1), (.port 47 2, .port 35 2), (.port 44 2, .port 47 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 31 2, .port 32 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 32 2, .port 34 1), (.port 47 1, .port 48 1)]⟩
private def netT5_20 : Net Tag := ⟨[(18, .lam), (21, .lam), (24, .lam), (27, .app), (28, .nfrcNeg), (29, .nfrcPos), (31, .dupNeg), (32, .app), (35, .lam), (40, .dupNeg), (41, .app), (44, .app), (47, .app), (48, .nfrcNeg), (51, .dupPos), (53, .nfrcPos), (54, .nfrcPos), (55, .dupNeg)], [(.port 51 1, .port 54 0), (.port 28 0, .port 53 0), (.port 32 2, .port 55 0), (.port 51 2, .port 29 0), (.port 48 0, .port 51 0), (.port 41 2, .port 44 1), (.port 47 2, .port 35 2), (.port 44 2, .port 47 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 31 2, .port 32 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 27 1, .port 28 1), (.port 29 1, .port 31 1), (.port 47 1, .port 48 1), (.port 53 1, .port 55 1), (.port 54 1, .port 55 2)]⟩
private def netT5_21 : Net Tag := ⟨[(18, .lam), (21, .lam), (24, .lam), (27, .app), (29, .nfrcPos), (31, .dupNeg), (32, .app), (35, .lam), (40, .dupNeg), (41, .app), (44, .app), (47, .app), (48, .nfrcNeg), (51, .dupPos), (54, .nfrcPos), (55, .dupNeg)], [(.port 55 1, .port 27 1), (.port 51 1, .port 54 0), (.port 32 2, .port 55 0), (.port 51 2, .port 29 0), (.port 48 0, .port 51 0), (.port 41 2, .port 44 1), (.port 47 2, .port 35 2), (.port 44 2, .port 47 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 31 2, .port 32 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 29 1, .port 31 1), (.port 47 1, .port 48 1), (.port 54 1, .port 55 2)]⟩
private def netT5_22 : Net Tag := ⟨[(18, .lam), (21, .lam), (24, .lam), (27, .app), (29, .nfrcPos), (31, .dupNeg), (32, .app), (35, .lam), (40, .dupNeg), (41, .app), (44, .app), (47, .app), (54, .nfrcPos), (55, .dupNeg), (56, .nfrcNeg), (57, .nfrcNeg), (58, .dupPos)], [(.port 47 1, .port 58 0), (.port 29 0, .port 57 0), (.port 54 0, .port 56 0), (.port 55 1, .port 27 1), (.port 32 2, .port 55 0), (.port 41 2, .port 44 1), (.port 47 2, .port 35 2), (.port 44 2, .port 47 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 31 2, .port 32 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 29 1, .port 31 1), (.port 54 1, .port 55 2), (.port 56 1, .port 58 1), (.port 57 1, .port 58 2)]⟩
private def netT5_23 : Net Tag := ⟨[(18, .lam), (21, .lam), (24, .lam), (27, .app), (31, .dupNeg), (32, .app), (35, .lam), (40, .dupNeg), (41, .app), (44, .app), (47, .app), (54, .nfrcPos), (55, .dupNeg), (56, .nfrcNeg), (58, .dupPos)], [(.port 31 1, .port 58 2), (.port 47 1, .port 58 0), (.port 54 0, .port 56 0), (.port 55 1, .port 27 1), (.port 32 2, .port 55 0), (.port 41 2, .port 44 1), (.port 47 2, .port 35 2), (.port 44 2, .port 47 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 31 2, .port 32 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0), (.port 54 1, .port 55 2), (.port 56 1, .port 58 1)]⟩
private def netT5_24 : Net Tag := ⟨[(18, .lam), (21, .lam), (24, .lam), (27, .app), (31, .dupNeg), (32, .app), (35, .lam), (40, .dupNeg), (41, .app), (44, .app), (47, .app), (55, .dupNeg), (58, .dupPos)], [(.port 55 2, .port 58 1), (.port 31 1, .port 58 2), (.port 47 1, .port 58 0), (.port 55 1, .port 27 1), (.port 32 2, .port 55 0), (.port 41 2, .port 44 1), (.port 47 2, .port 35 2), (.port 44 2, .port 47 0), (.port 18 1, .port 44 0), (.port 40 2, .port 41 1), (.port 40 1, .port 41 0), (.port 35 1, .port 40 0), (.port 32 1, .port 35 0), (.port 31 2, .port 32 0), (.port 21 1, .port 31 0), (.port 27 2, .port 24 2), (.port 24 1, .port 27 0), (.port 21 2, .port 24 0), (.port 18 2, .port 21 0), (.pin 0, .port 18 0)]⟩

private def netsT5 : List (Net Tag) :=
  [netT5_0, netT5_1, netT5_2, netT5_3, netT5_4, netT5_5, netT5_6, netT5_7, netT5_8, netT5_9,
   netT5_10, netT5_11, netT5_12, netT5_13, netT5_14, netT5_15, netT5_16, netT5_17, netT5_18,
   netT5_19, netT5_20, netT5_21, netT5_22, netT5_23, netT5_24]

private def stepsT5 : List (Nat × Nat × Tag × Tag) :=
  [(1, 0, .lam, .nfrcNeg), (2, 20, .lam, .nfrcNeg), (3, 23, .lam, .nfrcNeg),
   (25, 4, .nfrcPos, .app), (29, 26, .nfrcPos, .nfrcNeg), (22, 17, .nfrcPos, .dupNeg),
   (30, 11, .nfrcPos, .app), (12, 33, .lam, .nfrcNeg), (36, 16, .nfrcPos, .dupNeg),
   (38, 15, .nfrcPos, .app), (39, 42, .nfrcPos, .nfrcNeg), (19, 14, .nfrcPos, .app),
   (46, 13, .nfrcPos, .app), (49, 37, .nfrcPos, .nfrcNeg), (43, 45, .nfrcPos, .nfrcNeg),
   (6, 5, .lam, .app), (10, 9, .lam, .dupNeg), (50, 8, .lam, .app), (49, 7, .lam, .app),
   (34, 52, .nfrcPos, .dupNeg), (53, 28, .nfrcPos, .nfrcNeg), (51, 48, .dupPos, .nfrcNeg),
   (29, 57, .nfrcPos, .nfrcNeg), (54, 56, .nfrcPos, .nfrcNeg)]

def fsT5 : List Frame := framesOfChain netsT5 stepsT5
def zT5 : RefState := ⟨netT5_24, fsT5.reverse⟩

theorem T5_closed : T5.Closed := by simp [T5, Term.Closed, Term.Scoped]
theorem T5_normalForm : T5.NormalFormOf T5_nf := Term.normalizeFor_sound (fuel := 50) rfl

private theorem T5_init_eq : refInit (fun _ => true) T5 = ⟨netT5_0, []⟩ := rfl
private theorem T5_c1 : checkChain [netT5_0, netT5_1, netT5_2, netT5_3, netT5_4, netT5_5, netT5_6]
    [(1, 0, .lam, .nfrcNeg), (2, 20, .lam, .nfrcNeg), (3, 23, .lam, .nfrcNeg),
     (25, 4, .nfrcPos, .app), (29, 26, .nfrcPos, .nfrcNeg), (22, 17, .nfrcPos, .dupNeg)] = true := rfl
private theorem T5_c2 : checkChain [netT5_6, netT5_7, netT5_8, netT5_9, netT5_10, netT5_11, netT5_12]
    [(30, 11, .nfrcPos, .app), (12, 33, .lam, .nfrcNeg), (36, 16, .nfrcPos, .dupNeg),
     (38, 15, .nfrcPos, .app), (39, 42, .nfrcPos, .nfrcNeg), (19, 14, .nfrcPos, .app)] = true := rfl
private theorem T5_c3 : checkChain [netT5_12, netT5_13, netT5_14, netT5_15, netT5_16, netT5_17, netT5_18]
    [(46, 13, .nfrcPos, .app), (49, 37, .nfrcPos, .nfrcNeg), (43, 45, .nfrcPos, .nfrcNeg),
     (6, 5, .lam, .app), (10, 9, .lam, .dupNeg), (50, 8, .lam, .app)] = true := rfl
private theorem T5_c4 : checkChain [netT5_18, netT5_19, netT5_20, netT5_21, netT5_22, netT5_23, netT5_24]
    [(49, 7, .lam, .app), (34, 52, .nfrcPos, .dupNeg), (53, 28, .nfrcPos, .nfrcNeg),
     (51, 48, .dupPos, .nfrcNeg), (29, 57, .nfrcPos, .nfrcNeg), (54, 56, .nfrcPos, .nfrcNeg)] = true := rfl
private theorem T5_chain_ok : checkChain netsT5 stepsT5 = true :=
  checkChain_split T5_c1 (checkChain_split T5_c2 (checkChain_split T5_c3 T5_c4))
private theorem T5_noActive_bool : noActivePairBool netT5_24 = true := rfl

theorem T5_trace_all_oracles (o : Oracle) :
    Schedule.Trace (RefFire o) fsT5 (refInit (fun _ => true) T5) zT5 := by
  rw [T5_init_eq]
  simpa only [List.append_nil] using (checkChain_sound stepsT5 netT5_0 netsT5.tail [] T5_chain_ok).1 o

theorem T5_keyFaithfulTrace (o : Oracle) :
    KeyFaithfulTrace o fsT5 (refInit (fun _ => true) T5) zT5 := by
  rw [T5_init_eq]
  simpa only [List.append_nil] using (checkChain_sound stepsT5 netT5_0 netsT5.tail [] T5_chain_ok).2.1 o

theorem T5_terminal : NoActivePair nativeSignature zT5.net :=
  noActivePairBool_sound (reference_compiled_wellFormed T5_closed (T5_trace_all_oracles (fun _ _ _ => false)).steps) T5_noActive_bool

/-- `T5` halts along an oracle-independent fan-pairing-free trace for **EVERY** report suite `D`! -/
theorem T5_halt_every_reports (D : Reports) : Halt D (fun _ => true) T5 fsT5 zT5 := by
  refine ⟨?_, T5_terminal⟩
  rw [T5_init_eq]
  simpa only [List.append_nil] using (checkChain_sound stepsT5 netT5_0 netsT5.tail [] T5_chain_ok).2.2 (reader D) T5

private theorem T5_not_covered : NativeCheckpointCoverage.covered fsT5 = false := rfl

private def kfT5_lit : Nat → Tag → Option ForkKey
  | 31, .dupNeg => some (.input (.site [.body] (.fork [])))
  | 40, .dupNeg => some (.input (.site [.body, .body, .body, .arg, .arg, .body, .arg] (.fork [])))
  | 55, .dupNeg => some (.input (.site [.body, .body, .body, .arg, .fn] (.fork [])))
  | 58, .dupPos => some (.input (.site [.body, .body, .body, .arg, .fn] (.fork [])))
  | _, _ => none

private theorem kfT5_direct_31 :
    ((TotalProducerHistory.extract (CompiledSiteNames.seed (fun _ => true) T5) netT5_0 zT5.past 31 .dupNeg).bind fork).map Prod.fst =
      kfT5_lit 31 .dupNeg := rfl
private theorem kfT5_direct_40 :
    ((TotalProducerHistory.extract (CompiledSiteNames.seed (fun _ => true) T5) netT5_0 zT5.past 40 .dupNeg).bind fork).map Prod.fst =
      kfT5_lit 40 .dupNeg := rfl
private theorem kfT5_direct_55 :
    ((TotalProducerHistory.extract (CompiledSiteNames.seed (fun _ => true) T5) netT5_0 zT5.past 55 .dupNeg).bind fork).map Prod.fst =
      kfT5_lit 55 .dupNeg := rfl
private theorem kfT5_direct_58 :
    ((TotalProducerHistory.extract (CompiledSiteNames.seed (fun _ => true) T5) netT5_0 zT5.past 58 .dupPos).bind fork).map Prod.fst =
      kfT5_lit 58 .dupPos := rfl

private theorem T5_kf_on_nodes : ∀ n tag, (n, tag) ∈ zT5.net.nodes → labelKey zT5 n tag = kfT5_lit n tag := by
  intro n tag hMem
  have hPre := (T5_trace_all_oracles (fun _ _ _ => false)).steps
  have hCompEq : compileRoot (fun _ => true) T5 = netT5_0 := congrArg RefState.net T5_init_eq
  rw [labelKey_eq_direct T5_closed hPre, hCompEq]
  by_cases hFan : nativeFan tag = true
  · simp only [hFan, ↓reduceIte]
    have hAll : ∀ p ∈ netT5_24.nodes, nativeFan p.2 = true →
        (p.1 = 31 ∧ p.2 = .dupNeg) ∨ (p.1 = 40 ∧ p.2 = .dupNeg) ∨
        (p.1 = 55 ∧ p.2 = .dupNeg) ∨ (p.1 = 58 ∧ p.2 = .dupPos) := by decide
    rcases hAll (n, tag) hMem hFan with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact kfT5_direct_31
    · exact kfT5_direct_40
    · exact kfT5_direct_55
    · exact kfT5_direct_58
  · simp only [hFan]
    have hNone : ∀ p ∈ netT5_24.nodes, nativeFan p.2 ≠ true → kfT5_lit p.1 p.2 = none := by decide
    exact (hNone (n, tag) hMem hFan).symm

private theorem T5_kf_agree : ∀ n tag, Readback.label zT5.net n = some tag →
    (tag = .dupNeg ∨ tag = .dupPos) → labelKey zT5 n tag = kfT5_lit n tag :=
  fun n tag hL _ => T5_kf_on_nodes n tag (PassiveReadNormal.label_live hL)

private def rawT5_lit : Net (Tag × Option ForkKey) :=
  ⟨netT5_24.nodes.map (fun (i, a) => (i, a, kfT5_lit i a)), netT5_24.wires⟩

private def cT5_lit : LampingReadbackConstruction.Component (Option ForkKey) :=
  ⟨some (.port 0 0), [
    ⟨some (.lam, none), [some (.pin 0), some (.port 1 0), some (.port 2 0)]⟩,
    ⟨some (.app, none), [some (.port 0 1), some (.port 3 2), some (.port 4 0)]⟩,
    ⟨some (.lam, none), [some (.port 0 2), some (.port 5 0), some (.port 6 0)]⟩,
    ⟨some (.app, none), [some (.port 7 1), some (.port 7 2), some (.port 1 1)]⟩,
    ⟨some (.app, none), [some (.port 1 2), some (.port 8 0), some (.port 9 2)]⟩,
    ⟨some (.dupNeg, some (.input (.site [.body] (.fork [])))), [some (.port 2 1), some (.port 8 2), some (.port 10 0)]⟩,
    ⟨some (.lam, none), [some (.port 2 2), some (.port 11 0), some (.port 11 2)]⟩,
    ⟨some (.dupNeg, some (.input (.site [.body, .body, .body, .arg, .arg, .body, .arg] (.fork [])))), [some (.port 9 1), some (.port 3 0), some (.port 3 1)]⟩,
    ⟨some (.dupPos, some (.input (.site [.body, .body, .body, .arg, .fn] (.fork [])))), [some (.port 4 1), some (.port 12 2), some (.port 5 1)]⟩,
    ⟨some (.lam, none), [some (.port 10 1), some (.port 7 0), some (.port 4 2)]⟩,
    ⟨some (.app, none), [some (.port 5 2), some (.port 9 0), some (.port 12 0)]⟩,
    ⟨some (.app, none), [some (.port 6 1), some (.port 12 1), some (.port 6 2)]⟩,
    ⟨some (.dupNeg, some (.input (.site [.body, .body, .body, .arg, .fn] (.fork [])))), [some (.port 10 2), some (.port 11 1), some (.port 8 1)]⟩]⟩

private theorem T5_rooted_eq : LampingReadbackConstruction.rooted (graphOf rawT5_lit) = cT5_lit := rfl

private theorem cT5_eq : LampingReadbackConstruction.componentOf (retained zT5) = cT5_lit := by
  rw [NativeRetainedFanNames.component_eq]
  have hRaw : NativeRetainedFanNames.raw zT5 = rawT5_lit := by
    unfold NativeRetainedFanNames.raw rawT5_lit
    exact congrArg (fun ns => Net.mk ns netT5_24.wires)
      (List.map_congr_left fun ⟨i, a⟩ hMem => by simp only [T5_kf_on_nodes i a hMem])
  rw [hRaw]; exact T5_rooted_eq

private theorem cT5_lit_named : LampingReadbackConstruction.namedFans cT5_lit = true := rfl
private theorem cT5_lit_checked : cT5_lit.checked = true := rfl
private def gT5 := cT5_lit.asNet cT5_lit_checked

private def loT5_1 : cT5_lit.Node → Nat := fun n => if n.val.val == 2 then 6 else 0
private def hiT5_1 : cT5_lit.Node → Option Nat := fun _ => none
private def loT5_2 : cT5_lit.Node → Nat := fun n => if n.val.val == 0 then 9 else 0
private def hiT5_2 : cT5_lit.Node → Option Nat := fun n => if n.val.val == 2 then some 5 else none
private def loT5_3 : cT5_lit.Node → Nat := fun n => if n.val.val == 9 then 8 else 0
private def hiT5_3 : cT5_lit.Node → Option Nat := fun n => if n.val.val == 2 then some 5 else if n.val.val == 0 then some 8 else none
private def loT5_4 : cT5_lit.Node → Nat := fun _ => 0
private def hiT5_4 : cT5_lit.Node → Option Nat := fun n =>
  if n.val.val == 2 then some 5 else if n.val.val == 0 then some 8 else if n.val.val == 9 then some 7 else none

private theorem certT5_case1 : certMachineFails gT5 loT5_1 hiT5_1 12 (initialState gT5 ()) = true := rfl
private theorem certT5_case2 : certMachineFails gT5 loT5_2 hiT5_2 16 (initialState gT5 ()) = true := rfl
private theorem certT5_case3 : certMachineFails gT5 loT5_3 hiT5_3 20 (initialState gT5 ()) = true := rfl
private theorem certT5_case4 : certMachineFails gT5 loT5_4 hiT5_4 36 (initialState gT5 ()) = true := rfl

/-- **CONSTRUCTIVE REFUTATION OF UPSTREAM `ScopedReferenceReading.reading` ON `T5` (`T5_no_scoped_reading`)**:
    For EVERY term `v : Term`, upstream `ScopedReferenceReading.reading.denotes (retained zT5) v` is
    **FALSE**! No numeric prefix width assignment `w : cT5_lit.Node → Nat` can read `zT5`! -/
theorem T5_no_scoped_reading : ∀ v : Term, ¬ reading.denotes (retained zT5) v := by
  intro v hDen
  obtain ⟨base, hTrans, w, inputs, clear, matchV⟩ :=
    (NativeTerminalScopeSearch.retained_result_iff (retained zT5)).mp
      ((NativeTerminalScopeBound.read_iff (retained zT5)).mp hDen)
  have hBaseEq : base = ExecutableNet.ofNet gT5 := by
    unfold LampingReadbackConstruction.translate at hTrans
    dsimp only at hTrans
    rw [cT5_eq, cT5_lit_named] at hTrans
    simp only [↓reduceIte, LampingReadbackConstruction.Component.translate] at hTrans
    rw [dif_pos cT5_lit_checked] at hTrans
    exact (Option.some.inj hTrans).symm
  subst hBaseEq
  dsimp only [ExecutableNet.ofNet, ActualNet.ofNet] at w inputs clear matchV
  obtain ⟨k, hDone⟩ := readbackFuel_terminates matchV inputs clear
  let r0 : cT5_lit.Node := ⟨⟨0, by decide⟩, by decide⟩
  let r2 : cT5_lit.Node := ⟨⟨2, by decide⟩, by decide⟩
  let r9 : cT5_lit.Node := ⟨⟨9, by decide⟩, by decide⟩
  by_cases h2 : 6 ≤ w r2
  · refine readbackFuel_never_done_of_cert (lo := loT5_1) (hi := hiT5_1) (w := w) ?_ certT5_case1 k (LampingProjection.encode v) hDone
    intro n; refine ⟨?_, fun _ h => by cases h⟩
    unfold loT5_1
    by_cases hn : n.val.val = 2
    · have hEq : n = r2 := by cases n with | mk fn _ => cases fn; simp_all [r2]
      subst hEq; simpa using h2
    · simp [hn]
  · have h2le : w r2 ≤ 5 := by omega
    by_cases h0 : 9 ≤ w r0
    · refine readbackFuel_never_done_of_cert (lo := loT5_2) (hi := hiT5_2) (w := w) ?_ certT5_case2 k (LampingProjection.encode v) hDone
      intro n; constructor
      · unfold loT5_2
        by_cases hn : n.val.val = 0
        · have hEq : n = r0 := by cases n with | mk fn _ => cases fn; simp_all [r0]
          subst hEq; simpa using h0
        · simp [hn]
      · intro b hb; unfold hiT5_2 at hb
        by_cases hn : n.val.val = 2
        · have hEq : n = r2 := by cases n with | mk fn _ => cases fn; simp_all [r2]
          subst hEq; cases hb; exact h2le
        · simp [hn] at hb
    · have h0le : w r0 ≤ 8 := by omega
      by_cases h9 : 8 ≤ w r9
      · refine readbackFuel_never_done_of_cert (lo := loT5_3) (hi := hiT5_3) (w := w) ?_ certT5_case3 k (LampingProjection.encode v) hDone
        intro n; constructor
        · unfold loT5_3
          by_cases hn : n.val.val = 9
          · have hEq : n = r9 := by cases n with | mk fn _ => cases fn; simp_all [r9]
            subst hEq; simpa using h9
          · simp [hn]
        · intro b hb; unfold hiT5_3 at hb
          by_cases hn2 : n.val.val = 2
          · have hEq : n = r2 := by cases n with | mk fn _ => cases fn; simp_all [r2]
            subst hEq; cases hb; exact h2le
          · by_cases hn0 : n.val.val = 0
            · have hEq : n = r0 := by cases n with | mk fn _ => cases fn; simp_all [r0]
              subst hEq; cases hb; exact h0le
            · simp [hn2, hn0] at hb
      · have h9le : w r9 ≤ 7 := by omega
        refine readbackFuel_never_done_of_cert (lo := loT5_4) (hi := hiT5_4) (w := w) ?_ certT5_case4 k (LampingProjection.encode v) hDone
        intro n; refine ⟨Nat.zero_le _, fun b hb => ?_⟩
        unfold hiT5_4 at hb
        by_cases hn2 : n.val.val = 2
        · have hEq : n = r2 := by cases n with | mk fn _ => cases fn; simp_all [r2]
          subst hEq; cases hb; exact h2le
        · by_cases hn0 : n.val.val = 0
          · have hEq : n = r0 := by cases n with | mk fn _ => cases fn; simp_all [r0]
            subst hEq; cases hb; exact h0le
          · by_cases hn9 : n.val.val = 9
            · have hEq : n = r9 := by cases n with | mk fn _ => cases fn; simp_all [r9]
              subst hEq; cases hb; exact h9le
            · simp [hn2, hn0, hn9] at hb

theorem T5_not_projects : ¬ projects T5 (retained zT5) := by
  intro hP
  obtain ⟨v, hDen, _⟩ := (ScopedReferenceReading.projects_iff T5_closed).mp hP
  exact T5_no_scoped_reading v hDen

theorem T5_not_remainingScopes : ¬ remainingScopes T5 zT5 := by
  intro hR
  exact T5_not_projects ((NativeReferenceObligations.scopedResult_iff T5_closed).mp
    ((NativeReferenceCoverage.remainingScopes_iff T5_closed (T5_trace_all_oracles (fun _ _ _ => false)).steps).mp hR))

theorem T5_not_readsRoot : ∀ v : Term, ¬ ReadsRoot zT5.net v := by
  intro v hRR
  have hSR : stackRead zT5 v := ⟨fun _ => false, readsRoot_implies_stackRead (DemandTransparentRead.root_of_ordinary hRR)⟩
  exact T5_no_scoped_reading v (stackRead_reachable T5_closed (T5_trace_all_oracles (fun _ _ _ => false)).steps hSR)

theorem T5_not_binary_stackRead : ∀ u v, ¬ stackReadWith u zT5 v := by
  intro u v hU
  exact T5_no_scoped_reading v (stackRead_reachable T5_closed (T5_trace_all_oracles (fun _ _ _ => false)).steps ⟨u, hU⟩)

/-- **UNIVERSAL DISPROOF OF UPSTREAM `Contract D (reading.observe retained)` (`upstream_contract_unsatisfiable`)**:
    There exists **NO** report suite `D : CompleteKeyReference.Reports` satisfying upstream
    `s8s10-bookkeeping`'s `Contract D (ScopedReferenceReading.reading.observe retained)`! -/
theorem upstream_contract_unsatisfiable :
    ∀ D : Reports, ¬ Contract D (reading.observe retained) := by
  intro D hC
  obtain ⟨v, hDen, _⟩ := hC.sound T5_closed (T5_halt_every_reports D)
  exact T5_no_scoped_reading v hDen

/-- **UNIVERSAL DISPROOF OF `O3` (`upstream_O3_refuted`)**:
    For **EVERY** report suite `D : Reports`, `NativeReferenceCoverage.contract_iff`'s
    `O3` obligation (`covered fs = false ∧ ¬ ∃ v, ReadsRoot → remainingScopes`) is **FALSE** on `T5`! -/
theorem upstream_O3_refuted :
    ∀ D : Reports,
      ¬ (∀ {A t fs r}, t.Closed → Halt D A t fs r →
          NativeCheckpointCoverage.covered fs = false →
          (¬ ∃ v, ReadsRoot r.net v) → remainingScopes t r) := by
  intro D hO3
  exact T5_not_remainingScopes (hO3 T5_closed (T5_halt_every_reports D) T5_not_covered (fun ⟨v, hv⟩ => T5_not_readsRoot v hv))

/-- **CONSTRUCTIVE DISPROOF OF `35U`'s `SharpRemainingStepObligation` CONSEQUENCE (`not_universal_scoped_readback_closure`)**:
    Any step-preservation lemma (such as `35U`'s `SharpRemainingStepObligation`) implying that every
    `KeyFaithfulTrace` from `refInit A t` to a terminal halt produces a `ScopedReferenceReading.reading`
    or binary `stackRead` is **PROVABLY FALSE** (refuted by `T5`)! -/
def UniversalScopedReadbackClosure : Prop :=
  ∀ {A : Placement} {t : Term} {o : Oracle} {fs : List Frame} {z : RefState},
    t.Closed → KeyFaithfulTrace o fs (refInit A t) z → NoActivePair nativeSignature z.net →
    ∃ v, reading.denotes (retained z) v ∧ t.NormalFormOf v

theorem not_universal_scoped_readback_closure : ¬ UniversalScopedReadbackClosure := by
  intro hUniv
  obtain ⟨v, hDen, _⟩ := hUniv T5_closed (T5_keyFaithfulTrace (fun _ _ _ => false)) T5_terminal
  exact T5_no_scoped_reading v hDen

/-- **PER-KEY `maskRead` RECOVERY ON `T5` (`T5_maskRead_succeeds`)**:
    Where BOTH binary `stackRead` AND upstream `ScopedReferenceReading.reading` (`withScopes`) FAIL
    completely on `T5`, our per-key `maskRead` SUCCEEDS cleanly and certifies exact normal form `T5_nf`! -/
def maskT5 : Nat → Option ForkKey → Bool :=
  fun m k => (m == 35) && (k == kfT5_lit 58 .dupPos)

private theorem T5_maskRead_lit : rawMaskRead maskT5 netT5_24 kfT5_lit 80 [] [] (.pin 0) = some T5_nf := rfl

theorem T5_maskRead_succeeds : maskReadWith maskT5 zT5 T5_nf ∧ maskRead zT5 T5_nf ∧ T5.NormalFormOf T5_nf := by
  have hHit : rawMaskRead maskT5 zT5.net (labelKey zT5) 80 [] [] (.pin 0) = some T5_nf := by
    rw [rawMaskRead_congr_kf T5_kf_agree]; exact T5_maskRead_lit
  exact ⟨⟨80, hHit⟩, ⟨maskT5, 80, hHit⟩, T5_normalForm⟩

/-! ### 3.4 Strict Separation Witness `T3` (`ReadsRoot` < binary `stackRead` < upstream `withScopes` < `maskRead`) -/

def T3 : Term :=
  .lam (.app
    (.lam (.app (.var 0) (.app (.var 0) (.var 1))))
    (.lam (.app (.var 1) (.lam (.app (.app (.var 0) (.var 0)) (.var 1))))))

def T3_nf : Term :=
  .lam (.app (.var 0)
    (.lam (.app
      (.app (.var 0) (.var 0))
      (.app (.var 1) (.lam (.app (.app (.var 0) (.var 0)) (.var 2)))))))

private def netT3_0 : Net Tag := ⟨[(0, .nfrcNeg), (1, .lam), (2, .app), (3, .lam), (4, .app), (5, .app), (6, .dupNeg), (7, .lam), (8, .app), (9, .lam), (10, .app), (11, .app), (12, .dupNeg), (13, .dupNeg)], [(.pin 0, .port 0 1), (.port 0 0, .port 1 0), (.port 1 2, .port 2 2), (.port 2 0, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 3 1, .port 6 0), (.port 6 1, .port 4 0), (.port 6 2, .port 5 0), (.port 2 1, .port 7 0), (.port 7 2, .port 8 2), (.port 8 1, .port 9 0), (.port 9 2, .port 10 2), (.port 10 0, .port 11 2), (.port 9 1, .port 12 0), (.port 12 1, .port 11 0), (.port 12 2, .port 11 1), (.port 7 1, .port 10 1), (.port 1 1, .port 13 0), (.port 13 1, .port 5 1), (.port 13 2, .port 8 0)]⟩
private def netT3_1 : Net Tag := ⟨[(2, .app), (3, .lam), (4, .app), (5, .app), (6, .dupNeg), (7, .lam), (8, .app), (9, .lam), (10, .app), (11, .app), (12, .dupNeg), (13, .dupNeg), (14, .lam), (15, .nfrcPos), (16, .nfrcNeg)], [(.pin 0, .port 14 0), (.port 2 2, .port 16 0), (.port 13 0, .port 15 0), (.port 2 0, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 3 1, .port 6 0), (.port 6 1, .port 4 0), (.port 6 2, .port 5 0), (.port 2 1, .port 7 0), (.port 7 2, .port 8 2), (.port 8 1, .port 9 0), (.port 9 2, .port 10 2), (.port 10 0, .port 11 2), (.port 9 1, .port 12 0), (.port 12 1, .port 11 0), (.port 12 2, .port 11 1), (.port 7 1, .port 10 1), (.port 13 1, .port 5 1), (.port 13 2, .port 8 0), (.port 14 1, .port 15 1), (.port 14 2, .port 16 1)]⟩
private def netT3_2 : Net Tag := ⟨[(2, .app), (3, .lam), (4, .app), (5, .app), (6, .dupNeg), (7, .lam), (8, .app), (9, .lam), (10, .app), (11, .app), (12, .dupNeg), (14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (18, .nfrcPos), (19, .dupNeg)], [(.port 8 0, .port 18 0), (.port 5 1, .port 17 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 2 2, .port 16 0), (.port 2 0, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 3 1, .port 6 0), (.port 6 1, .port 4 0), (.port 6 2, .port 5 0), (.port 2 1, .port 7 0), (.port 7 2, .port 8 2), (.port 8 1, .port 9 0), (.port 9 2, .port 10 2), (.port 10 0, .port 11 2), (.port 9 1, .port 12 0), (.port 12 1, .port 11 0), (.port 12 2, .port 11 1), (.port 7 1, .port 10 1), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 18 1, .port 19 2)]⟩
private def netT3_3 : Net Tag := ⟨[(2, .app), (3, .lam), (4, .app), (5, .app), (6, .dupNeg), (7, .lam), (9, .lam), (10, .app), (11, .app), (12, .dupNeg), (14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (21, .nfrcNeg), (22, .nfrcPos)], [(.port 7 2, .port 22 0), (.port 9 0, .port 21 0), (.port 19 2, .port 20 0), (.port 5 1, .port 17 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 2 2, .port 16 0), (.port 2 0, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 3 1, .port 6 0), (.port 6 1, .port 4 0), (.port 6 2, .port 5 0), (.port 2 1, .port 7 0), (.port 9 2, .port 10 2), (.port 10 0, .port 11 2), (.port 9 1, .port 12 0), (.port 12 1, .port 11 0), (.port 12 2, .port 11 1), (.port 7 1, .port 10 1), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 20 1, .port 21 1), (.port 20 2, .port 22 1)]⟩
private def netT3_4 : Net Tag := ⟨[(2, .app), (3, .lam), (4, .app), (5, .app), (6, .dupNeg), (7, .lam), (10, .app), (11, .app), (12, .dupNeg), (14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (22, .nfrcPos), (23, .lam), (24, .nfrcPos), (25, .nfrcNeg)], [(.port 20 1, .port 23 0), (.port 10 2, .port 25 0), (.port 12 0, .port 24 0), (.port 7 2, .port 22 0), (.port 19 2, .port 20 0), (.port 5 1, .port 17 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 2 2, .port 16 0), (.port 2 0, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 3 1, .port 6 0), (.port 6 1, .port 4 0), (.port 6 2, .port 5 0), (.port 2 1, .port 7 0), (.port 10 0, .port 11 2), (.port 12 1, .port 11 0), (.port 12 2, .port 11 1), (.port 7 1, .port 10 1), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 20 2, .port 22 1), (.port 23 1, .port 24 1), (.port 23 2, .port 25 1)]⟩
private def netT3_5 : Net Tag := ⟨[(2, .app), (3, .lam), (4, .app), (5, .app), (6, .dupNeg), (7, .lam), (10, .app), (11, .app), (14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (22, .nfrcPos), (23, .lam), (25, .nfrcNeg), (26, .nfrcPos), (27, .nfrcPos), (28, .dupNeg)], [(.port 11 1, .port 27 0), (.port 11 0, .port 26 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 10 2, .port 25 0), (.port 7 2, .port 22 0), (.port 19 2, .port 20 0), (.port 5 1, .port 17 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 2 2, .port 16 0), (.port 2 0, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 3 1, .port 6 0), (.port 6 1, .port 4 0), (.port 6 2, .port 5 0), (.port 2 1, .port 7 0), (.port 10 0, .port 11 2), (.port 7 1, .port 10 1), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 20 2, .port 22 1), (.port 23 2, .port 25 1), (.port 26 1, .port 28 1), (.port 27 1, .port 28 2)]⟩
private def netT3_6 : Net Tag := ⟨[(2, .app), (3, .lam), (4, .app), (5, .app), (6, .dupNeg), (7, .lam), (10, .app), (14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (22, .nfrcPos), (23, .lam), (25, .nfrcNeg), (27, .nfrcPos), (28, .dupNeg), (29, .app), (30, .nfrcNeg), (31, .nfrcPos)], [(.port 10 0, .port 31 0), (.port 27 0, .port 30 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 10 2, .port 25 0), (.port 7 2, .port 22 0), (.port 19 2, .port 20 0), (.port 5 1, .port 17 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 2 2, .port 16 0), (.port 2 0, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 3 1, .port 6 0), (.port 6 1, .port 4 0), (.port 6 2, .port 5 0), (.port 2 1, .port 7 0), (.port 7 1, .port 10 1), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 20 2, .port 22 1), (.port 23 2, .port 25 1), (.port 27 1, .port 28 2), (.port 29 1, .port 30 1), (.port 29 2, .port 31 1)]⟩
private def netT3_7 : Net Tag := ⟨[(2, .app), (3, .lam), (4, .app), (5, .app), (6, .dupNeg), (7, .lam), (14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (22, .nfrcPos), (23, .lam), (25, .nfrcNeg), (27, .nfrcPos), (28, .dupNeg), (29, .app), (30, .nfrcNeg), (32, .app), (33, .nfrcNeg), (34, .nfrcPos)], [(.port 25 0, .port 34 0), (.port 7 1, .port 33 0), (.port 29 2, .port 32 0), (.port 27 0, .port 30 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 7 2, .port 22 0), (.port 19 2, .port 20 0), (.port 5 1, .port 17 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 2 2, .port 16 0), (.port 2 0, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 3 1, .port 6 0), (.port 6 1, .port 4 0), (.port 6 2, .port 5 0), (.port 2 1, .port 7 0), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 20 2, .port 22 1), (.port 23 2, .port 25 1), (.port 27 1, .port 28 2), (.port 29 1, .port 30 1), (.port 32 1, .port 33 1), (.port 32 2, .port 34 1)]⟩
private def netT3_8 : Net Tag := ⟨[(2, .app), (3, .lam), (4, .app), (5, .app), (6, .dupNeg), (7, .lam), (14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (22, .nfrcPos), (23, .lam), (27, .nfrcPos), (28, .dupNeg), (29, .app), (30, .nfrcNeg), (32, .app), (33, .nfrcNeg)], [(.port 32 2, .port 23 2), (.port 7 1, .port 33 0), (.port 29 2, .port 32 0), (.port 27 0, .port 30 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 7 2, .port 22 0), (.port 19 2, .port 20 0), (.port 5 1, .port 17 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 2 2, .port 16 0), (.port 2 0, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 3 1, .port 6 0), (.port 6 1, .port 4 0), (.port 6 2, .port 5 0), (.port 2 1, .port 7 0), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 20 2, .port 22 1), (.port 27 1, .port 28 2), (.port 29 1, .port 30 1), (.port 32 1, .port 33 1)]⟩
private def netT3_9 : Net Tag := ⟨[(2, .app), (3, .lam), (4, .app), (5, .app), (6, .dupNeg), (7, .lam), (14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (22, .nfrcPos), (23, .lam), (28, .dupNeg), (29, .app), (32, .app), (33, .nfrcNeg)], [(.port 28 2, .port 29 1), (.port 32 2, .port 23 2), (.port 7 1, .port 33 0), (.port 29 2, .port 32 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 7 2, .port 22 0), (.port 19 2, .port 20 0), (.port 5 1, .port 17 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 2 2, .port 16 0), (.port 2 0, .port 3 0), (.port 3 2, .port 4 2), (.port 4 1, .port 5 2), (.port 3 1, .port 6 0), (.port 6 1, .port 4 0), (.port 6 2, .port 5 0), (.port 2 1, .port 7 0), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 20 2, .port 22 1), (.port 32 1, .port 33 1)]⟩
private def netT3_10 : Net Tag := ⟨[(4, .app), (5, .app), (6, .dupNeg), (7, .lam), (14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (22, .nfrcPos), (23, .lam), (28, .dupNeg), (29, .app), (32, .app), (33, .nfrcNeg)], [(.port 4 2, .port 16 0), (.port 6 0, .port 7 0), (.port 28 2, .port 29 1), (.port 32 2, .port 23 2), (.port 7 1, .port 33 0), (.port 29 2, .port 32 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 7 2, .port 22 0), (.port 19 2, .port 20 0), (.port 5 1, .port 17 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 4 1, .port 5 2), (.port 6 1, .port 4 0), (.port 6 2, .port 5 0), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 20 2, .port 22 1), (.port 32 1, .port 33 1)]⟩
private def netT3_11 : Net Tag := ⟨[(4, .app), (5, .app), (14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (22, .nfrcPos), (23, .lam), (28, .dupNeg), (29, .app), (32, .app), (33, .nfrcNeg), (34, .lam), (35, .lam), (36, .dupPos), (37, .dupNeg)], [(.port 5 0, .port 35 0), (.port 4 0, .port 34 0), (.port 22 0, .port 37 0), (.port 33 0, .port 36 0), (.port 4 2, .port 16 0), (.port 28 2, .port 29 1), (.port 32 2, .port 23 2), (.port 29 2, .port 32 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 19 2, .port 20 0), (.port 5 1, .port 17 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 4 1, .port 5 2), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 20 2, .port 22 1), (.port 32 1, .port 33 1), (.port 34 1, .port 36 1), (.port 34 2, .port 37 1), (.port 35 1, .port 36 2), (.port 35 2, .port 37 2)]⟩
private def netT3_12 : Net Tag := ⟨[(4, .app), (14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (22, .nfrcPos), (23, .lam), (28, .dupNeg), (29, .app), (32, .app), (33, .nfrcNeg), (34, .lam), (36, .dupPos), (37, .dupNeg)], [(.port 37 2, .port 4 1), (.port 36 2, .port 17 0), (.port 4 0, .port 34 0), (.port 22 0, .port 37 0), (.port 33 0, .port 36 0), (.port 4 2, .port 16 0), (.port 28 2, .port 29 1), (.port 32 2, .port 23 2), (.port 29 2, .port 32 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 19 2, .port 20 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 20 2, .port 22 1), (.port 32 1, .port 33 1), (.port 34 1, .port 36 1), (.port 34 2, .port 37 1)]⟩
private def netT3_13 : Net Tag := ⟨[(14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (22, .nfrcPos), (23, .lam), (28, .dupNeg), (29, .app), (32, .app), (33, .nfrcNeg), (36, .dupPos), (37, .dupNeg)], [(.port 37 1, .port 16 0), (.port 36 1, .port 37 2), (.port 36 2, .port 17 0), (.port 22 0, .port 37 0), (.port 33 0, .port 36 0), (.port 28 2, .port 29 1), (.port 32 2, .port 23 2), (.port 29 2, .port 32 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 19 2, .port 20 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 20 2, .port 22 1), (.port 32 1, .port 33 1)]⟩
private def netT3_14 : Net Tag := ⟨[(14, .lam), (16, .nfrcNeg), (17, .nfrcPos), (19, .dupNeg), (20, .app), (23, .lam), (28, .dupNeg), (29, .app), (32, .app), (33, .nfrcNeg), (36, .dupPos), (38, .nfrcPos), (39, .nfrcPos), (40, .dupNeg)], [(.port 36 1, .port 39 0), (.port 16 0, .port 38 0), (.port 20 2, .port 40 0), (.port 36 2, .port 17 0), (.port 33 0, .port 36 0), (.port 28 2, .port 29 1), (.port 32 2, .port 23 2), (.port 29 2, .port 32 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 19 2, .port 20 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 14 2, .port 16 1), (.port 17 1, .port 19 1), (.port 32 1, .port 33 1), (.port 38 1, .port 40 1), (.port 39 1, .port 40 2)]⟩
private def netT3_15 : Net Tag := ⟨[(14, .lam), (17, .nfrcPos), (19, .dupNeg), (20, .app), (23, .lam), (28, .dupNeg), (29, .app), (32, .app), (33, .nfrcNeg), (36, .dupPos), (39, .nfrcPos), (40, .dupNeg)], [(.port 40 1, .port 14 2), (.port 36 1, .port 39 0), (.port 20 2, .port 40 0), (.port 36 2, .port 17 0), (.port 33 0, .port 36 0), (.port 28 2, .port 29 1), (.port 32 2, .port 23 2), (.port 29 2, .port 32 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 19 2, .port 20 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 17 1, .port 19 1), (.port 32 1, .port 33 1), (.port 39 1, .port 40 2)]⟩
private def netT3_16 : Net Tag := ⟨[(14, .lam), (17, .nfrcPos), (19, .dupNeg), (20, .app), (23, .lam), (28, .dupNeg), (29, .app), (32, .app), (39, .nfrcPos), (40, .dupNeg), (41, .nfrcNeg), (42, .nfrcNeg), (43, .dupPos)], [(.port 32 1, .port 43 0), (.port 17 0, .port 42 0), (.port 39 0, .port 41 0), (.port 40 1, .port 14 2), (.port 20 2, .port 40 0), (.port 28 2, .port 29 1), (.port 32 2, .port 23 2), (.port 29 2, .port 32 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 19 2, .port 20 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 17 1, .port 19 1), (.port 39 1, .port 40 2), (.port 41 1, .port 43 1), (.port 42 1, .port 43 2)]⟩
private def netT3_17 : Net Tag := ⟨[(14, .lam), (19, .dupNeg), (20, .app), (23, .lam), (28, .dupNeg), (29, .app), (32, .app), (39, .nfrcPos), (40, .dupNeg), (41, .nfrcNeg), (43, .dupPos)], [(.port 19 1, .port 43 2), (.port 32 1, .port 43 0), (.port 39 0, .port 41 0), (.port 40 1, .port 14 2), (.port 20 2, .port 40 0), (.port 28 2, .port 29 1), (.port 32 2, .port 23 2), (.port 29 2, .port 32 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 19 2, .port 20 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0), (.port 39 1, .port 40 2), (.port 41 1, .port 43 1)]⟩
private def netT3_18 : Net Tag := ⟨[(14, .lam), (19, .dupNeg), (20, .app), (23, .lam), (28, .dupNeg), (29, .app), (32, .app), (40, .dupNeg), (43, .dupPos)], [(.port 40 2, .port 43 1), (.port 19 1, .port 43 2), (.port 32 1, .port 43 0), (.port 40 1, .port 14 2), (.port 20 2, .port 40 0), (.port 28 2, .port 29 1), (.port 32 2, .port 23 2), (.port 29 2, .port 32 0), (.port 28 1, .port 29 0), (.port 23 1, .port 28 0), (.port 20 1, .port 23 0), (.port 19 2, .port 20 0), (.port 14 1, .port 19 0), (.pin 0, .port 14 0)]⟩

private def netsT3 : List (Net Tag) :=
  [netT3_0, netT3_1, netT3_2, netT3_3, netT3_4, netT3_5, netT3_6, netT3_7, netT3_8, netT3_9,
   netT3_10, netT3_11, netT3_12, netT3_13, netT3_14, netT3_15, netT3_16, netT3_17, netT3_18]

private def stepsT3 : List (Nat × Nat × Tag × Tag) :=
  [(1, 0, .lam, .nfrcNeg), (15, 13, .nfrcPos, .dupNeg), (18, 8, .nfrcPos, .app),
   (9, 21, .lam, .nfrcNeg), (24, 12, .nfrcPos, .dupNeg), (26, 11, .nfrcPos, .app),
   (31, 10, .nfrcPos, .app), (34, 25, .nfrcPos, .nfrcNeg), (27, 30, .nfrcPos, .nfrcNeg),
   (3, 2, .lam, .app), (7, 6, .lam, .dupNeg), (35, 5, .lam, .app), (34, 4, .lam, .app),
   (22, 37, .nfrcPos, .dupNeg), (38, 16, .nfrcPos, .nfrcNeg), (36, 33, .dupPos, .nfrcNeg),
   (17, 42, .nfrcPos, .nfrcNeg), (39, 41, .nfrcPos, .nfrcNeg)]

def fsT3 : List Frame := framesOfChain netsT3 stepsT3
def zT3 : RefState := ⟨netT3_18, fsT3.reverse⟩

theorem T3_closed : T3.Closed := by simp [T3, Term.Closed, Term.Scoped]
theorem T3_normalForm : T3.NormalFormOf T3_nf := Term.normalizeFor_sound (fuel := 50) rfl
private theorem T3_init_eq : refInit (fun _ => true) T3 = ⟨netT3_0, []⟩ := rfl
private theorem T3_c1 : checkChain [netT3_0, netT3_1, netT3_2, netT3_3, netT3_4, netT3_5, netT3_6]
    [(1, 0, .lam, .nfrcNeg), (15, 13, .nfrcPos, .dupNeg), (18, 8, .nfrcPos, .app),
     (9, 21, .lam, .nfrcNeg), (24, 12, .nfrcPos, .dupNeg), (26, 11, .nfrcPos, .app)] = true := rfl
private theorem T3_c2 : checkChain [netT3_6, netT3_7, netT3_8, netT3_9, netT3_10, netT3_11, netT3_12]
    [(31, 10, .nfrcPos, .app), (34, 25, .nfrcPos, .nfrcNeg), (27, 30, .nfrcPos, .nfrcNeg),
     (3, 2, .lam, .app), (7, 6, .lam, .dupNeg), (35, 5, .lam, .app)] = true := rfl
private theorem T3_c3 : checkChain [netT3_12, netT3_13, netT3_14, netT3_15, netT3_16, netT3_17, netT3_18]
    [(34, 4, .lam, .app), (22, 37, .nfrcPos, .dupNeg), (38, 16, .nfrcPos, .nfrcNeg),
     (36, 33, .dupPos, .nfrcNeg), (17, 42, .nfrcPos, .nfrcNeg), (39, 41, .nfrcPos, .nfrcNeg)] = true := rfl
private theorem T3_chain_ok : checkChain netsT3 stepsT3 = true :=
  checkChain_split T3_c1 (checkChain_split T3_c2 T3_c3)
private theorem T3_noActive_bool : noActivePairBool netT3_18 = true := rfl

theorem T3_trace_all_oracles (o : Oracle) :
    Schedule.Trace (RefFire o) fsT3 (refInit (fun _ => true) T3) zT3 := by
  rw [T3_init_eq]
  simpa only [List.append_nil] using (checkChain_sound stepsT3 netT3_0 netsT3.tail [] T3_chain_ok).1 o

theorem T3_terminal : NoActivePair nativeSignature zT3.net :=
  noActivePairBool_sound (reference_compiled_wellFormed T3_closed (T3_trace_all_oracles (fun _ _ _ => false)).steps) T3_noActive_bool

private def kfT3_lit : Nat → Tag → Option ForkKey
  | 19, .dupNeg => some (.input (.site [] (.fork [])))
  | 28, .dupNeg => some (.input (.site [.body, .arg, .body, .arg] (.fork [])))
  | 40, .dupNeg => some (.input (.site [.body, .fn] (.fork [])))
  | 43, .dupPos => some (.input (.site [.body, .fn] (.fork [])))
  | _, _ => none

private theorem kfT3_direct_19 :
    ((TotalProducerHistory.extract (CompiledSiteNames.seed (fun _ => true) T3) netT3_0 zT3.past 19 .dupNeg).bind fork).map Prod.fst =
      kfT3_lit 19 .dupNeg := rfl
private theorem kfT3_direct_28 :
    ((TotalProducerHistory.extract (CompiledSiteNames.seed (fun _ => true) T3) netT3_0 zT3.past 28 .dupNeg).bind fork).map Prod.fst =
      kfT3_lit 28 .dupNeg := rfl
private theorem kfT3_direct_40 :
    ((TotalProducerHistory.extract (CompiledSiteNames.seed (fun _ => true) T3) netT3_0 zT3.past 40 .dupNeg).bind fork).map Prod.fst =
      kfT3_lit 40 .dupNeg := rfl
private theorem kfT3_direct_43 :
    ((TotalProducerHistory.extract (CompiledSiteNames.seed (fun _ => true) T3) netT3_0 zT3.past 43 .dupPos).bind fork).map Prod.fst =
      kfT3_lit 43 .dupPos := rfl

private theorem T3_kf_on_nodes : ∀ n tag, (n, tag) ∈ zT3.net.nodes → labelKey zT3 n tag = kfT3_lit n tag := by
  intro n tag hMem
  have hPre := (T3_trace_all_oracles (fun _ _ _ => false)).steps
  have hCompEq : compileRoot (fun _ => true) T3 = netT3_0 := congrArg RefState.net T3_init_eq
  rw [labelKey_eq_direct T3_closed hPre, hCompEq]
  by_cases hFan : nativeFan tag = true
  · simp only [hFan, ↓reduceIte]
    have hAll : ∀ p ∈ netT3_18.nodes, nativeFan p.2 = true →
        (p.1 = 19 ∧ p.2 = .dupNeg) ∨ (p.1 = 28 ∧ p.2 = .dupNeg) ∨
        (p.1 = 40 ∧ p.2 = .dupNeg) ∨ (p.1 = 43 ∧ p.2 = .dupPos) := by decide
    rcases hAll (n, tag) hMem hFan with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact kfT3_direct_19
    · exact kfT3_direct_28
    · exact kfT3_direct_40
    · exact kfT3_direct_43
  · simp only [hFan]
    have hNone : ∀ p ∈ netT3_18.nodes, nativeFan p.2 ≠ true → kfT3_lit p.1 p.2 = none := by decide
    exact (hNone (n, tag) hMem hFan).symm

private theorem T3_kf_agree : ∀ n tag, Readback.label zT3.net n = some tag →
    (tag = .dupNeg ∨ tag = .dupPos) → labelKey zT3 n tag = kfT3_lit n tag :=
  fun n tag hL _ => T3_kf_on_nodes n tag (PassiveReadNormal.label_live hL)

private theorem T3_lams_only : ∀ n, Readback.label zT3.net n = some .lam → n = 14 ∨ n = 23 := by
  intro n hL
  have hMem := PassiveReadNormal.label_live hL
  have hAll : ∀ p ∈ netT3_18.nodes, p.2 = .lam → p.1 = 14 ∨ p.1 = 23 := by decide
  exact hAll (n, .lam) hMem rfl

private theorem T3_fail_ff : rawMaskFails (fun _ _ => false) netT3_18 kfT3_lit 60 [] [] (.pin 0) = true := rfl
private theorem T3_fail_ft : rawMaskFails (fun m _ => m == 23) netT3_18 kfT3_lit 60 [] [] (.pin 0) = true := rfl
private theorem T3_fail_tf : rawMaskFails (fun m _ => m == 14) netT3_18 kfT3_lit 60 [] [] (.pin 0) = true := rfl
private theorem T3_fail_tt : rawMaskFails (fun _ _ => true) netT3_18 kfT3_lit 60 [] [] (.pin 0) = true := rfl

/-- **STRICT SEPARATION (Tier 1 vs Tier 2) ON `T3` (`T3_binary_stackRead_fails`)**:
    `35U`'s binary `stackRead` (`∃ u : Nat → Bool, stackReadWith u zT3 v`) FAILS for ALL `u, v`! -/
theorem T3_binary_stackRead_fails : ∀ u v, ¬ stackReadWith u zT3 v := by
  intro u v ⟨fuel, hit⟩
  have hAgree : ∀ (m2 : Nat → Option ForkKey → Bool),
      (∀ k, m2 14 k = u 14) → (∀ k, m2 23 k = u 23) →
      rawMaskRead m2 netT3_18 kfT3_lit fuel [] [] (.pin 0) = some v := by
    intro m2 h14 h23
    change rawMaskRead m2 zT3.net kfT3_lit fuel [] [] (.pin 0) = some v
    rw [← rawMaskRead_congr_kf T3_kf_agree]
    rw [rawMaskRead_congr_mask_on_lams (m₁ := m2) (m₂ := fun m _ => u m)]
    · exact hit
    · intro n hL k; rcases T3_lams_only n hL with rfl | rfl; exact h14 k; exact h23 k
  cases h14 : u 14 <;> cases h23 : u 23
  · exact rawMaskFails_sound T3_fail_ff fuel v (hAgree (fun _ _ => false) (fun _ => h14.symm) (fun _ => h23.symm))
  · exact rawMaskFails_sound T3_fail_ft fuel v (hAgree (fun m _ => m == 23) (fun _ => by simpa using h14.symm) (fun _ => by simpa using h23.symm))
  · exact rawMaskFails_sound T3_fail_tf fuel v (hAgree (fun m _ => m == 14) (fun _ => by simpa using h14.symm) (fun _ => by simpa using h23.symm))
  · exact rawMaskFails_sound T3_fail_tt fuel v (hAgree (fun _ _ => true) (fun _ => h14.symm) (fun _ => h23.symm))

private def cT3_lit : LampingReadbackConstruction.Component (Option ForkKey) :=
  ⟨some (.port 0 0), [
    ⟨some (.lam, none), [some (.pin 0), some (.port 1 0), some (.port 2 1)]⟩,
    ⟨some (.dupNeg, some (.input (.site [] (.fork [])))), [some (.port 0 1), some (.port 3 2), some (.port 4 0)]⟩,
    ⟨some (.dupNeg, some (.input (.site [.body, .fn] (.fork [])))), [some (.port 4 2), some (.port 0 2), some (.port 3 1)]⟩,
    ⟨some (.dupPos, some (.input (.site [.body, .fn] (.fork [])))), [some (.port 5 1), some (.port 2 2), some (.port 1 1)]⟩,
    ⟨some (.app, none), [some (.port 1 2), some (.port 6 0), some (.port 2 0)]⟩,
    ⟨some (.app, none), [some (.port 7 2), some (.port 3 0), some (.port 6 2)]⟩,
    ⟨some (.lam, none), [some (.port 4 1), some (.port 8 0), some (.port 5 2)]⟩,
    ⟨some (.app, none), [some (.port 8 1), some (.port 8 2), some (.port 5 0)]⟩,
    ⟨some (.dupNeg, some (.input (.site [.body, .arg, .body, .arg] (.fork [])))), [some (.port 6 1), some (.port 7 0), some (.port 7 1)]⟩]⟩

private def rawT3_lit : Net (Tag × Option ForkKey) :=
  ⟨netT3_18.nodes.map (fun (i, a) => (i, a, kfT3_lit i a)), netT3_18.wires⟩

private theorem T3_rooted_eq : LampingReadbackConstruction.rooted (graphOf rawT3_lit) = cT3_lit := rfl

private theorem cT3_eq : LampingReadbackConstruction.componentOf (retained zT3) = cT3_lit := by
  rw [NativeRetainedFanNames.component_eq]
  have hRaw : NativeRetainedFanNames.raw zT3 = rawT3_lit := by
    unfold NativeRetainedFanNames.raw rawT3_lit
    exact congrArg (fun ns => Net.mk ns netT3_18.wires)
      (List.map_congr_left fun ⟨i, a⟩ hMem => by simp only [T3_kf_on_nodes i a hMem])
  rw [hRaw]; exact T3_rooted_eq
private theorem cT3_lit_named : LampingReadbackConstruction.namedFans cT3_lit = true := rfl
private theorem cT3_lit_checked : cT3_lit.checked = true := rfl
private def gT3 := cT3_lit.asNet cT3_lit_checked
private def wT3 : cT3_lit.Node → Nat := fun n => if n.val.val == 6 then 3 else 0
private theorem T3_readback_done : readbackFuel (withScopes gT3 wT3) () 60 = .done (LampingProjection.encode T3_nf) := rfl

/-- Upstream `ScopedReferenceReading.reading` (`withScopes` at width 3 on row 6) SUCCEEDS on `T3`! -/
theorem T3_upstream_reading_succeeds :
    reading.denotes (retained zT3) T3_nf ∧ projects T3 (retained zT3) := by
  have hTrans : LampingReadbackConstruction.translate (retained zT3) = some (ExecutableNet.ofNet gT3) := by
    unfold LampingReadbackConstruction.translate
    dsimp only
    rw [cT3_eq, cT3_lit_named]
    simp only [↓reduceIte, LampingReadbackConstruction.Component.translate]
    rw [dif_pos cT3_lit_checked]; rfl
  have hFans : NativeFanRelabelling.FanControls (withScopes gT3 wT3) :=
    NativeTerminalSemanticCorrespondence.translated_controls (net := ExecutableNet.ofNet gT3) hTrans
  obtain ⟨inputs, clear, matching⟩ := NativeTerminalSemanticCorrespondence.run_semantics hFans T3_readback_done
  have hDen : reading.denotes (retained zT3) T3_nf :=
    (NativeTerminalScopeBound.read_iff (retained zT3)).mpr
      ((NativeTerminalScopeSearch.retained_result_iff (retained zT3)).mpr
        ⟨ExecutableNet.ofNet gT3, hTrans, wT3, inputs, clear, matching⟩)
  exact ⟨hDen, (ScopedReferenceReading.projects_iff T3_closed).mpr ⟨T3_nf, hDen, T3_normalForm⟩⟩

def maskT3 : Nat → Option ForkKey → Bool :=
  fun m k => (m == 23) && (k == kfT3_lit 40 .dupNeg)

private theorem T3_maskRead_lit : rawMaskRead maskT3 netT3_18 kfT3_lit 80 [] [] (.pin 0) = some T3_nf := rfl

theorem T3_maskRead_succeeds : maskReadWith maskT3 zT3 T3_nf ∧ maskRead zT3 T3_nf := by
  have hHit : rawMaskRead maskT3 zT3.net (labelKey zT3) 80 [] [] (.pin 0) = some T3_nf := by
    rw [rawMaskRead_congr_kf T3_kf_agree]; exact T3_maskRead_lit
  exact ⟨⟨80, hHit⟩, ⟨maskT3, 80, hHit⟩⟩

/-- **COMPLETE 4-TIER READBACK HIERARCHY SEPARATION (`readback_hierarchy_strict_separations`)**:
    1. **Tier 1 (`35U` binary `stackRead`) < Tier 2 (upstream `withScopes`)**: separated strictly by `T3`!
    2. **Tier 2 (upstream `withScopes`) < Tier 3 (per-key `maskRead`)**: separated strictly by `T5`!
    3. **Upstream `Contract D (reading.observe retained)` & `O3` & `UniversalScopedReadbackClosure`**:
       all constructively **REFUTED** on `T5`, while `maskRead zT5 T5_nf` + `maskRead_terminal_normal`
       succeed cleanly! -/
theorem readback_hierarchy_strict_separations :
    ((∀ u v, ¬ stackReadWith u zT3 v) ∧ reading.denotes (retained zT3) T3_nf ∧ maskRead zT3 T3_nf) ∧
    ((∀ v, ¬ reading.denotes (retained zT5) v) ∧ maskRead zT5 T5_nf ∧ T5.NormalFormOf T5_nf) ∧
    (∀ D : Reports, ¬ Contract D (reading.observe retained)) ∧
    ¬ UniversalScopedReadbackClosure :=
  ⟨⟨T3_binary_stackRead_fails, T3_upstream_reading_succeeds.1, T3_maskRead_succeeds.2⟩,
   ⟨T5_no_scoped_reading, T5_maskRead_succeeds.2.1, T5_maskRead_succeeds.2.2⟩,
   upstream_contract_unsatisfiable,
   not_universal_scoped_readback_closure⟩

end Part3RefutationAndHierarchySeparation

/-! ============================================================================
    PART 4 — New Unbounded Active-`.dupPos` Multi-Step Live `RefFire` Witnesses
             (Pure Structural Induction, ZERO `decide`!) & Grand Synthesis
    ============================================================================ -/

section Part4UnboundedActiveDupPosWitnesses

open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading projects)
open NativeReferenceCoverage (remainingScopes)
open CompleteKeySpecification (Halt Contract)
open CompleteKeyReference (Reports)

private theorem p4_steps_reduces {k : Nat} {a b : Term} (h : Steps Term.Beta k a b) : a.Reduces b := by
  induction h with
  | nil => exact .refl _
  | cons s _ ih => exact .step s ih

private theorem p4_step_any_beta {o : Oracle} {r s : RefState} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (isBeta : f.action = beta) (input : DemandTransparentRead.ReadsRoot r.net v) :
    ∃ n w, Steps Term.Beta n v w ∧ DemandTransparentRead.ReadsRoot s.net w := by
  by_cases direct : r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2)
  · obtain ⟨k, hit⟩ := input
    obtain ⟨w, n, _, steps, next⟩ :=
      NativeResidualBeta.identity_at wf fire isBeta direct (e := .pin 0) trivial hit
    exact ⟨n, w, steps, k, next⟩
  · exact NativeBetaReadableDevelopment.fire wf fire isBeta direct input

private theorem p4_step1_beta {A : Placement} {t : Term} {o : Oracle} {f : Frame} {r1 : RefState}
    (ct : t.Closed) (fire : RefFire o (refInit A t) f r1) (hAct : f.action = beta) :
    ∃ w1, t.Reduces w1 ∧ stackReadWith (fun _ => false) r1 w1 := by
  have wf0 : (refInit A t).net.WellFormed nativeSignature [.neg] := compileRoot_wellFormed A t ct
  obtain ⟨_, w1, hB, hRR⟩ :=
    p4_step_any_beta wf0 fire hAct
      ⟨_, DemandTransparentRead.compile_at_bound A ct⟩
  exact ⟨w1, p4_steps_reduces hB, readsRoot_implies_stackRead hRR⟩

private theorem p4_trace_append {R : α → β → α → Prop} {fs₁ fs₂ : List β} {a b c : α}
    (h₁ : Trace R fs₁ a b) (h₂ : Trace R fs₂ b c) : Trace R (fs₁ ++ fs₂) a c := by
  induction h₁ with
  | nil => exact h₂
  | cons s _ ih => exact .cons s (ih h₂)

private theorem p4_kfTrace_append {o : Oracle} {fs₁ fs₂ : List Frame} {a b c : RefState}
    (h₁ : KeyFaithfulTrace o fs₁ a b) (h₂ : KeyFaithfulTrace o fs₂ b c) :
    KeyFaithfulTrace o (fs₁ ++ fs₂) a c := by
  induction fs₁ generalizing a with
  | nil => cases h₁; exact h₂
  | cons f rest ih =>
    obtain ⟨mid, fire, hkf, hRest⟩ := h₁
    exact ⟨mid, fire, hkf, ih hRest⟩

private theorem p4_beta_splice_id {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol]) (cut : ActiveAt nativeSignature g p n .lam .app)
    {eOut eArg : Endpoint} (hOut : g.HasWire eOut (.port n 2)) (hId : g.HasWire (.port p 2) (.port p 1))
    (hArg : g.HasWire (.port n 1) eArg) (hOA : eOut.away p n) (hAA : eArg.away p n) :
    (IdentityBetaContext.after g p n).HasWire eOut eArg := by
  have reg := Regular.of_wellFormed wf
  have hNe : eOut ≠ eArg := by
    rintro rfl; cases (Endpoint.port.inj (other_unique reg hOut hArg.symm)).2
  have wL := beta_frameWalk (i := p) (j := n) hOut (beta_old_outer hOA) (v := .socket 3) (by simp [ContractWire.oldEnd, cut.1.symm])
  have wP1 : ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature g p n .lam IdentityBetaContext.patch) (.socket 3) (.socket 1) :=
    (ContractWire.Connectivity.Walk.edge (List.mem_append_right _ (.tail _ (.head _)))).symm
  have wId := beta_frameWalk (i := p) (j := n) hId (u := .socket 1) (by simp [ContractWire.oldEnd]) (v := .socket 0) (by simp [ContractWire.oldEnd])
  have wP2 : ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature g p n .lam IdentityBetaContext.patch) (.socket 0) (.socket 2) :=
    .edge (List.mem_append_right _ (.head _))
  have wR := beta_frameWalk (i := p) (j := n) hArg (u := .socket 2) (by simp [ContractWire.oldEnd, cut.1.symm]) (beta_old_outer hAA)
  exact (ContractWirePath.hasWire_iff wf cut beta_typed _ _).mpr ⟨hNe, wL.trans (wP1.trans (wId.trans (wP2.trans wR)))⟩

private theorem p4_beta_node_mem {g : Net Tag} {p n i : Nat} {tag : Tag}
    (h : (i, tag) ∈ (IdentityBetaContext.after g p n).nodes) :
    (i, tag) ∈ g.nodes ∧ i ≠ p ∧ i ≠ n := by
  simp only [IdentityBetaContext.after, IdentityBetaContext.patch, contract, List.map_nil, List.append_nil,
    List.mem_filter] at h
  have hF : (i != p && i != n) = true := h.2
  simp only [Bool.and_eq_true, bne_iff_ne] at hF
  exact ⟨h.1, hF.1, hF.2⟩

private theorem p4_refFire_beta {o : Oracle} {r : RefState} {p n : Nat}
    (cut : ActiveAt nativeSignature r.net p n .lam .app) :
    let f := frameOf o r p n .lam .app
    let s : RefState := ⟨IdentityBetaContext.after r.net p n, f :: r.past⟩
    RefFire o r f s ∧ f.action = beta ∧ KeyFaithfulFrame r f := by
  have hRule : nativeRhs (o r p n) .lam .app = some IdentityBetaContext.patch := by
    cases o r p n <;> rfl
  refine ⟨RefFire.fire cut hRule, by unfold frameOf actionOf; rfl, ?_⟩
  exact keyFaithfulFrame_of_non_fan_pair (fun ⟨h, _⟩ => by unfold frameOf actionOf at h; cases h)

private theorem p4_refFire_lamDup {o : Oracle} {r : RefState} {p n : Nat}
    (cut : ActiveAt nativeSignature r.net p n .lam .dupNeg) :
    let f := frameOf o r p n .lam .dupNeg
    let s : RefState := ⟨contract nativeSignature r.net p n .lam .dupNeg lamDupPatch, f :: r.past⟩
    RefFire o r f s ∧ f.action = lambdaCopy ∧ KeyFaithfulFrame r f ∧ (r.net.nextId + 2, .dupPos) ∈ s.net.nodes := by
  have hRule : nativeRhs (o r p n) .lam .dupNeg = some lamDupPatch := lamDup_native_patch (o r p n)
  refine ⟨RefFire.fire cut hRule, by unfold frameOf actionOf; rfl,
    keyFaithfulFrame_of_non_fan_pair (fun ⟨h, _⟩ => by unfold frameOf actionOf at h; cases h), ?_⟩
  exact List.mem_append_right _ (List.mem_map.mpr ⟨(2, .dupPos), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)

/-- Any identity lambda (`HasWire (.port lamId 1) (.port lamId 2)`) in a `Regular` net has
    NO `IndLamBodyReach` step past `.seed`, so it is `StructuralDeltaBalancedOn` for every key `k`! -/
private theorem structuralDeltaBalancedOn_direct_id {r : RefState}
    (reg : Regular r.net) {lamId : Nat}
    (hLam : (lamId, .lam) ∈ r.net.nodes)
    (hDirect : r.net.HasWire (.port lamId 1) (.port lamId 2))
    (k : Option ForkKey) :
    StructuralDeltaBalancedOn r lamId k := by
  have hOnly : ∀ e d, IndLamBodyReach r.net (labelKey r) lamId e d → e = .port lamId 2 ∧ d = dEmpty := by
    intro e d hR
    induction hR with
    | seed => exact ⟨rfl, rfl⟩
    | lam _ hw _ _ ih => obtain ⟨rfl, rfl⟩ := ih; cases (Endpoint.port.inj (other_unique reg hw hDirect.symm)).2
    | app0 _ hw _ _ ih => obtain ⟨rfl, rfl⟩ := ih; cases (Endpoint.port.inj (other_unique reg hw hDirect.symm)).2
    | app1 _ hw _ _ ih => obtain ⟨rfl, rfl⟩ := ih; cases (Endpoint.port.inj (other_unique reg hw hDirect.symm)).2
    | lapp2 _ hw _ _ ih => obtain ⟨rfl, rfl⟩ := ih; cases (Endpoint.port.inj (other_unique reg hw hDirect.symm)).2
    | lapp1 _ hw _ _ ih => obtain ⟨rfl, rfl⟩ := ih; cases (Endpoint.port.inj (other_unique reg hw hDirect.symm)).2
    | unary0 _ hw _ _ _ ih => obtain ⟨rfl, rfl⟩ := ih; cases (Endpoint.port.inj (other_unique reg hw hDirect.symm)).2
    | unary1 _ hw live hTag _ ih =>
      obtain ⟨rfl, rfl⟩ := ih
      obtain ⟨rfl, _⟩ := Endpoint.port.inj (other_unique reg hw hDirect.symm)
      have hEq := tag_eq_of_mem reg live hLam
      rcases hTag with rfl | rfl | rfl <;> cases hEq
    | dupNeg1 _ hw live _ ih =>
      obtain ⟨rfl, rfl⟩ := ih
      obtain ⟨rfl, _⟩ := Endpoint.port.inj (other_unique reg hw hDirect.symm)
      cases tag_eq_of_mem reg live hLam
    | dupNeg2 _ hw _ _ ih => obtain ⟨rfl, rfl⟩ := ih; cases (Endpoint.port.inj (other_unique reg hw hDirect.symm)).2
    | dupPosLocal _ hw _ _ _ ih => obtain ⟨rfl, rfl⟩ := ih; cases (Endpoint.port.inj (other_unique reg hw hDirect.symm)).2
    | dupPosAmb1 _ hw _ _ _ ih => obtain ⟨rfl, rfl⟩ := ih; cases (Endpoint.port.inj (other_unique reg hw hDirect.symm)).2
    | dupPosAmb2 _ hw _ _ _ ih => obtain ⟨rfl, rfl⟩ := ih; cases (Endpoint.port.inj (other_unique reg hw hDirect.symm)).2
  intro e d hR _
  obtain ⟨_, rfl⟩ := hOnly e d hR
  rfl

/-- Identity combinator `I := λx. x`. -/
def idTerm : Term := .lam (.var 0)

/-- Linear tower of `n` identity applications `I (I (... body))`. -/
def linearTower : Nat → Term → Term
  | 0, body => body
  | n + 1, body => .app idTerm (linearTower n body)

/-- Unbounded Family 1: non-affine duplicating term `(λf. f (f I)) (λy. linearTower n y)`. -/
def dupLinearBody (n : Nat) : Term :=
  .app (.lam (.app (.var 0) (.app (.var 0) idTerm))) (.lam (linearTower n (.var 0)))

/-- Unbounded Family 2: self-application spine `(λx. x x) (linearTower n I)` (`n = 0` is `δ_I`). -/
def selfAppLinearTower (n : Nat) : Term :=
  .app (.lam (.app (.var 0) (.var 0))) (linearTower n idTerm)

theorem linearTower_scoped (n d : Nat) {body : Term} (hb : body.Scoped d) :
    (linearTower n body).Scoped d := by
  induction n with
  | zero => exact hb
  | succ n ih => exact ⟨Nat.zero_lt_succ d, ih⟩

theorem dupLinearBody_closed (n : Nat) : (dupLinearBody n).Closed :=
  ⟨⟨Nat.zero_lt_succ 0, ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 1⟩⟩,
   linearTower_scoped n 1 (Nat.zero_lt_succ 0)⟩

theorem selfAppLinearTower_closed (n : Nat) : (selfAppLinearTower n).Closed :=
  ⟨⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩,
   linearTower_scoped n 0 (Nat.zero_lt_succ 0)⟩

private theorem emit_linearTower_var0 (n : Nat) (path : List Branch) (sink : Endpoint) (s : Compiler.Builder)
    (hFresh : ∀ p ∈ s.nodes, p.1 < s.next) :
    ∃ sinkLast : Endpoint,
      let res := Compiler.emit (fun _ => true) path sink s (linearTower n (.var 0))
      res.2 = [(0, sinkLast)] ∧
      (∀ i tag, (i, tag) ∈ res.1.nodes → (i, tag) ∈ s.nodes ∨ (s.next ≤ i ∧ (tag = .app ∨ tag = .lam))) ∧
      (∀ i tag, (i, tag) ∈ s.nodes → (i, tag) ∈ res.1.nodes) ∧
      (∀ w, w ∈ s.wires → w ∈ res.1.wires) ∧
      (∀ i, s.next ≤ i → (i, .lam) ∈ res.1.nodes → (.port i 1, .port i 2) ∈ res.1.wires) ∧
      (n > 0 → (s.next, .app) ∈ res.1.nodes ∧ (s.next + 1, .lam) ∈ res.1.nodes ∧
        (.port s.next 0, .port (s.next + 1) 0) ∈ res.1.wires) := by
  induction n generalizing path sink s with
  | zero =>
    refine ⟨sink, rfl, fun _ _ h => .inl h, fun _ _ h => h, fun _ h => h,
      (fun i hGe hMem => absurd (hFresh (i, .lam) hMem) (by omega)),
      (fun h => absurd h (Nat.lt_irrefl 0))⟩
  | succ n ih =>
    let s1 : Compiler.Builder :=
      ⟨s.next + 2, (s.next + 1, .lam) :: (s.next, .app) :: s.nodes,
       (.port (s.next + 1) 1, .port (s.next + 1) 2) :: (.port s.next 0, .port (s.next + 1) 0) :: (sink, .port s.next 2) :: s.wires⟩
    have hEq : Compiler.emit (fun _ => true) path sink s (linearTower (n + 1) (.var 0)) =
        Compiler.emit (fun _ => true) (path ++ [.arg]) (.port s.next 1) s1 (linearTower n (.var 0)) := rfl
    have hFresh1 : ∀ p ∈ s1.nodes, p.1 < s1.next := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp1
      · dsimp only [s1]; omega
      · rcases List.mem_cons.mp hp1 with rfl | hp2
        · dsimp only [s1]; omega
        · have := hFresh p hp2; dsimp only [s1]; omega
    obtain ⟨sinkLast, hUses, hNodes, hSubN, hSubW, hLamId, _⟩ := ih (path ++ [.arg]) (.port s.next 1) s1 hFresh1
    rw [hEq]
    refine ⟨sinkLast, hUses, ?_, ?_, ?_, ?_, ?_⟩
    · intro i tag hi
      rcases hNodes i tag hi with hs1 | ⟨hGe, hT⟩
      · rcases List.mem_cons.mp hs1 with h1 | hs2
        · cases h1; exact .inr ⟨by omega, .inr rfl⟩
        · rcases List.mem_cons.mp hs2 with h2 | hs3
          · cases h2; exact .inr ⟨Nat.le_refl _, .inl rfl⟩
          · exact .inl hs3
      · exact .inr ⟨by dsimp only [s1] at hGe; omega, hT⟩
    · intro i tag hi; exact hSubN i tag (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
    · intro w hw; exact hSubW w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
    · intro i hGe hi
      rcases hNodes i .lam hi with hs1 | ⟨hGe1, _⟩
      · rcases List.mem_cons.mp hs1 with h1 | hs2
        · cases h1; exact hSubW _ List.mem_cons_self
        · rcases List.mem_cons.mp hs2 with h2 | hs3
          · cases h2
          · exact absurd (hFresh (i, .lam) hs3) (by omega)
      · exact hLamId i hGe1 hi
    · intro _
      exact ⟨hSubN _ _ (List.mem_cons_of_mem _ List.mem_cons_self),
             hSubN _ _ List.mem_cons_self,
             hSubW _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

private theorem emit_linearTower_id (n : Nat) (path : List Branch) (sink : Endpoint) (s : Compiler.Builder)
    (hFresh : ∀ p ∈ s.nodes, p.1 < s.next) :
    let res := Compiler.emit (fun _ => true) path sink s (linearTower n idTerm)
    res.2 = [] ∧
    (∀ i tag, (i, tag) ∈ res.1.nodes → (i, tag) ∈ s.nodes ∨ (s.next ≤ i ∧ (tag = .app ∨ tag = .lam))) ∧
    (∀ i tag, (i, tag) ∈ s.nodes → (i, tag) ∈ res.1.nodes) ∧
    (∀ w, w ∈ s.wires → w ∈ res.1.wires) ∧
    (∀ i, s.next ≤ i → (i, .lam) ∈ res.1.nodes → (.port i 1, .port i 2) ∈ res.1.wires) ∧
    (∀ k, k < n →
      (s.next + 2 * k, .app) ∈ res.1.nodes ∧ (s.next + 2 * k + 1, .lam) ∈ res.1.nodes ∧
      (.port (s.next + 2 * k) 0, .port (s.next + 2 * k + 1) 0) ∈ res.1.wires ∧
      (.port (s.next + 2 * k + 1) 1, .port (s.next + 2 * k + 1) 2) ∈ res.1.wires) ∧
    (s.next + 2 * n, .lam) ∈ res.1.nodes ∧
    (∀ k, k + 1 < n → (.port (s.next + 2 * k) 1, .port (s.next + 2 * (k + 1)) 2) ∈ res.1.wires) ∧
    (n = 0 → (sink, .port s.next 0) ∈ res.1.wires) ∧
    (n > 0 → (sink, .port s.next 2) ∈ res.1.wires ∧
      (.port (s.next + 2 * (n - 1)) 1, .port (s.next + 2 * n) 0) ∈ res.1.wires) := by
  induction n generalizing path sink s with
  | zero =>
    have hEq : Compiler.emit (fun _ => true) path sink s (linearTower 0 idTerm) =
        (⟨s.next + 1, (s.next, .lam) :: s.nodes, (.port s.next 1, .port s.next 2) :: (sink, .port s.next 0) :: s.wires⟩, []) := rfl
    rw [hEq]
    refine ⟨rfl, ?_, (fun _ _ h => List.mem_cons_of_mem _ h),
      (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)), ?_,
      (fun _ hk => absurd hk (Nat.not_lt_zero _)),
      (by simpa only [Nat.mul_zero, Nat.add_zero] using List.mem_cons_self),
      (fun _ hk => absurd hk (Nat.not_lt_zero _)),
      (fun _ => List.mem_cons_of_mem _ List.mem_cons_self),
      (fun h => absurd h (Nat.lt_irrefl 0))⟩
    · intro i tag hi
      rcases List.mem_cons.mp hi with h1 | hs
      · cases h1; exact .inr ⟨Nat.le_refl _, .inr rfl⟩
      · exact .inl hs
    · intro i hGe hi
      rcases List.mem_cons.mp hi with h1 | hs
      · cases h1; exact List.mem_cons_self
      · exact absurd (hFresh (i, .lam) hs) (by omega)
  | succ n ih =>
    let s1 : Compiler.Builder :=
      ⟨s.next + 2, (s.next + 1, .lam) :: (s.next, .app) :: s.nodes,
       (.port (s.next + 1) 1, .port (s.next + 1) 2) :: (.port s.next 0, .port (s.next + 1) 0) :: (sink, .port s.next 2) :: s.wires⟩
    have hEq : Compiler.emit (fun _ => true) path sink s (linearTower (n + 1) idTerm) =
        Compiler.emit (fun _ => true) (path ++ [.arg]) (.port s.next 1) s1 (linearTower n idTerm) := rfl
    have hFresh1 : ∀ p ∈ s1.nodes, p.1 < s1.next := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp1
      · dsimp only [s1]; omega
      · rcases List.mem_cons.mp hp1 with rfl | hp2
        · dsimp only [s1]; omega
        · have := hFresh p hp2; dsimp only [s1]; omega
    obtain ⟨hUses, hNodes, hSubN, hSubW, hLamId, hTower, hBot, hChain, hZero, hPos⟩ :=
      ih (path ++ [.arg]) (.port s.next 1) s1 hFresh1
    rw [hEq]
    refine ⟨hUses, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun h => absurd h (Nat.succ_ne_zero n)), ?_⟩
    · intro i tag hi
      rcases hNodes i tag hi with hs1 | ⟨hGe, hT⟩
      · rcases List.mem_cons.mp hs1 with h1 | hs2
        · cases h1; exact .inr ⟨by omega, .inr rfl⟩
        · rcases List.mem_cons.mp hs2 with h2 | hs3
          · cases h2; exact .inr ⟨Nat.le_refl _, .inl rfl⟩
          · exact .inl hs3
      · exact .inr ⟨by dsimp only [s1] at hGe; omega, hT⟩
    · intro i tag hi; exact hSubN i tag (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
    · intro w hw; exact hSubW w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
    · intro i hGe hi
      rcases hNodes i .lam hi with hs1 | ⟨hGe1, _⟩
      · rcases List.mem_cons.mp hs1 with h1 | hs2
        · cases h1; exact hSubW _ List.mem_cons_self
        · rcases List.mem_cons.mp hs2 with h2 | hs3
          · cases h2
          · exact absurd (hFresh (i, .lam) hs3) (by omega)
      · exact hLamId i hGe1 hi
    · intro k hk
      cases k with
      | zero =>
        simpa only [Nat.mul_zero, Nat.add_zero] using
          ⟨hSubN _ _ (List.mem_cons_of_mem _ List.mem_cons_self),
           hSubN _ _ List.mem_cons_self,
           hSubW _ (List.mem_cons_of_mem _ List.mem_cons_self),
           hSubW _ List.mem_cons_self⟩
      | succ k' =>
        have hT := hTower k' (by omega)
        have hA : s1.next + 2 * k' = s.next + 2 * (k' + 1) := by dsimp only [s1]; omega
        simpa only [hA] using hT
    · have hA : s1.next + 2 * n = s.next + 2 * (n + 1) := by dsimp only [s1]; omega
      simpa only [hA] using hBot
    · intro k hk
      cases k with
      | zero =>
        have hP := hPos (by omega)
        simpa only [Nat.mul_zero, Nat.add_zero, s1] using hP.1
      | succ k' =>
        have hC := hChain k' (by omega)
        have hA1 : s1.next + 2 * k' = s.next + 2 * (k' + 1) := by dsimp only [s1]; omega
        have hA2 : s1.next + 2 * (k' + 1) = s.next + 2 * (k' + 2) := by dsimp only [s1]; omega
        simpa only [hA1, hA2] using hC
    · intro _
      refine ⟨hSubW _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
      cases n with
      | zero => simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, s1] using hZero rfl
      | succ m =>
        have hP := (hPos (Nat.succ_pos m)).2
        have hA1 : s1.next + 2 * (m + 1 - 1) = s.next + 2 * (m + 1 + 1 - 1) := by dsimp only [s1]; omega
        have hA2 : s1.next + 2 * (m + 1) = s.next + 2 * (m + 1 + 1) := by dsimp only [s1]; omega
        simpa only [hA1, hA2] using hP

/-- **UNBOUNDED ACTIVE-`.dupPos` WITNESS FAMILY 1 (`dupLinearBody_active_dupPos_three_step_closure`)**:
    ZERO `decide`! For **EVERY `n : Nat`** and **EVERY oracle `o : Oracle`**, on the non-affine duplicating
    term `t := dupLinearBody (n + 1) = (λf. f (f I)) (λy. linearTower (n + 1) y)`:
    1. **Step 1 (`BETA`)**: `r0 → r1` enters `BoxScopedBalancedNet r1` and `stackReadWith (fun _ => true) r1 w1`.
    2. **Step 2 (LIVE `LAM × DUP-`)**: `r1 → r2` spawns a genuine active `.dupPos` `(dupId, .dupPos) ∈ r2.net.nodes`
       while preserving `stackReadWith (fun _ => true) r2 w2`, `BoxScopedNet r2`, and `reading.denotes (retained r2) w2`!
    3. **Step 3 (LIVE ACTIVE-`.dupPos` `BETA`)**: `r2 → r3` fires `BETA` WHILE `(dupId, .dupPos) ∈ r3.net.nodes`
       remains live, preserving `stackReadWith (fun _ => true) r3 w3`, `BoxScopedNet r3`, and `reading.denotes (retained r3) w3`!
    4. **Universal `O2 + O3` Closure**: EVERY subsequent `KeyFaithfulTrace o fs r3 z` to ANY whole-net halt `z`
       unconditionally closes `t.NormalFormOf w`, upstream `projects`, upstream `remainingScopes`, and both `O2` and `O3`! -/
theorem dupLinearBody_active_dupPos_three_step_closure (n : Nat) (o : Oracle) :
    let t := dupLinearBody (n + 1)
    ∃ r1 r2 r3 f1 f2 f3 dupId w1 w2 w3,
      RefFire o (refInit (fun _ => true) t) f1 r1 ∧
      RefFire o r1 f2 r2 ∧ RefFire o r2 f3 r3 ∧
      f1.action = beta ∧ f2.action = lambdaCopy ∧ f3.action = beta ∧
      BoxScopedBalancedNet r1 ∧ stackReadWith (fun _ => true) r1 w1 ∧
      (dupId, .dupPos) ∈ r2.net.nodes ∧ BoxScopedNet r2 ∧ stackReadWith (fun _ => true) r2 w2 ∧ reading.denotes (retained r2) w2 ∧
      (dupId, .dupPos) ∈ r3.net.nodes ∧ BoxScopedNet r3 ∧ stackReadWith (fun _ => true) r3 w3 ∧ reading.denotes (retained r3) w3 ∧
      (∀ fs z, KeyFaithfulTrace o fs r3 z → NoActivePair nativeSignature z.net →
        (∃ w, stackReadWith (fun _ => true) z w ∧ t.NormalFormOf w ∧
          projects t (retained z) ∧ remainingScopes t z ∧
          (∀ u, reading.denotes (retained z) u ↔ u = w)) ∧
        (∀ u, ReadsRoot z.net u → Quot.mk Term.Beta t = Quot.mk Term.Beta u)) := by
  let t := dupLinearBody (n + 1)
  have ct : t.Closed := dupLinearBody_closed (n + 1)
  let sBase : Compiler.Builder :=
    ⟨8, [(7, .lam), (6, .dupNeg), (5, .lam), (4, .app), (3, .app), (2, .lam), (1, .app), (0, .nfrcNeg)],
     [(.port 1 1, .port 7 0), (.port 6 2, .port 4 0), (.port 6 1, .port 3 0), (.port 2 1, .port 6 0),
      (.port 5 1, .port 5 2), (.port 4 1, .port 5 0), (.port 3 1, .port 4 2), (.port 2 2, .port 3 2),
      (.port 1 0, .port 2 0), (.port 0 0, .port 1 2), (.pin 0, .port 0 1)]⟩
  have hFresh : ∀ p ∈ sBase.nodes, p.1 < sBase.next := by
    intro p hp; simp only [sBase, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [sBase]; omega)
  obtain ⟨sinkLast, hUses, hNodes, hSubN, hSubW, hLamId, hTop⟩ :=
    emit_linearTower_var0 (n + 1) [.arg, .body] (.port 7 2) sBase hFresh
  let res := Compiler.emit (fun _ => true) [.arg, .body] (.port 7 2) sBase (linearTower (n + 1) (.var 0))
  have hComp : (refInit (fun _ => true) t).net =
      ⟨res.1.nodes.reverse, ((.port 7 1, sinkLast) :: res.1.wires).reverse⟩ := by
    change (let b := Compiler.bindTree res.1 (.port 7 1) (Compiler.binderSinks res.2); ({ nodes := b.nodes.reverse, wires := b.wires.reverse } : Net Tag)) = _
    rw [hUses]; rfl
  have memN : ∀ p, p ∈ sBase.nodes → p ∈ (refInit (fun _ => true) t).net.nodes := fun p hp => by
    rw [hComp]; exact List.mem_reverse.mpr (hSubN p.1 p.2 hp)
  have memW : ∀ u v, (u, v) ∈ sBase.wires → (refInit (fun _ => true) t).net.HasWire u v := fun u v hw => by
    rw [hComp]; exact .inl (List.mem_reverse.mpr (List.mem_cons_of_mem _ (hSubW _ hw)))
  have wf0 := compileRoot_wellFormed (fun _ => true) t ct
  -- Step 1: root BETA on (2, 1)
  have hCut1 : ActiveAt nativeSignature (refInit (fun _ => true) t).net 2 1 .lam .app :=
    ⟨by omega, memN (2, .lam) (by simp [sBase]), memN (1, .app) (by simp [sBase]), rfl, rfl,
     (memW (.port 1 0) (.port 2 0) (by simp [sBase])).symm⟩
  obtain ⟨hFire1, hAct1, _⟩ := p4_refFire_beta (o := o) hCut1
  let f1 := frameOf o (refInit (fun _ => true) t) 2 1 .lam .app
  let r1 : RefState := ⟨IdentityBetaContext.after (refInit (fun _ => true) t).net 2 1, [f1]⟩
  have hSteps1 : Steps (RefStep o) 1 (refInit (fun _ => true) t) r1 := .cons ⟨f1, hFire1⟩ .nil
  have wf1 := hFire1.wellFormed wf0
  have reg1 := Regular.of_wellFormed wf1
  -- ReadsRoot + flat stackRead on r1 via abstract p4_step1_beta wrapper
  obtain ⟨w1, hRed1, hFlat1⟩ := p4_step1_beta ct hFire1 hAct1
  -- Fixed low-ID wires surviving in r1
  have h00_1 : r1.net.HasWire (.port 0 0) (.port 3 2) :=
    beta_splice_body wf0 hCut1 (memW (.port 0 0) (.port 1 2) (by simp [sBase]))
      (memW (.port 2 2) (.port 3 2) (by simp [sBase])) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have h01_1 : r1.net.HasWire (.pin 0) (.port 0 1) :=
    beta_retain (memW (.pin 0) (.port 0 1) (by simp [sBase])) trivial ⟨by omega, by omega⟩
  have h31_1 : r1.net.HasWire (.port 3 1) (.port 4 2) :=
    beta_retain (memW (.port 3 1) (.port 4 2) (by simp [sBase])) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have h41_1 : r1.net.HasWire (.port 4 1) (.port 5 0) :=
    beta_retain (memW (.port 4 1) (.port 5 0) (by simp [sBase])) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have h51_1 : r1.net.HasWire (.port 5 1) (.port 5 2) :=
    beta_retain (memW (.port 5 1) (.port 5 2) (by simp [sBase])) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have h61_1 : r1.net.HasWire (.port 6 1) (.port 3 0) :=
    beta_retain (memW (.port 6 1) (.port 3 0) (by simp [sBase])) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have h62_1 : r1.net.HasWire (.port 6 2) (.port 4 0) :=
    beta_retain (memW (.port 6 2) (.port 4 0) (by simp [sBase])) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have h60_1 : r1.net.HasWire (.port 6 0) (.port 7 0) :=
    beta_splice_arg wf0 hCut1 (memW (.port 2 1) (.port 6 0) (by simp [sBase])).symm
      (memW (.port 1 1) (.port 7 0) (by simp [sBase])) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  -- Node classification in r1
  have hR1Nodes : ∀ i tag, (i, tag) ∈ r1.net.nodes →
      (i = 7 ∧ tag = .lam) ∨ (i = 6 ∧ tag = .dupNeg) ∨ (i = 5 ∧ tag = .lam) ∨
      (i = 4 ∧ tag = .app) ∨ (i = 3 ∧ tag = .app) ∨ (i = 0 ∧ tag = .nfrcNeg) ∨
      (8 ≤ i ∧ (tag = .app ∨ tag = .lam)) := by
    intro i tag hi
    obtain ⟨hi0, hne2, hne1⟩ := p4_beta_node_mem hi
    rw [hComp] at hi0
    rcases hNodes i tag (List.mem_reverse.mp hi0) with hs | ⟨hGe, hT⟩
    · simp only [sBase, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
      rcases hs with h | h | h | h | h | ⟨rfl, _⟩ | ⟨rfl, _⟩ | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact absurd rfl hne2
      · exact absurd rfl hne1
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hGe, hT⟩)))))
  -- AllLamsDeltaBalanced r1 (ZERO decide!)
  have hBal1 : AllLamsDeltaBalanced r1 := by
    intro lamId hLam k
    rcases hR1Nodes lamId .lam hLam with ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨hGe8, _⟩
    · -- lamId = 7: IndLamBodyReach stays in {port 7 2} ∪ {port m s | 8 ≤ m} with d = dEmpty!
      have hStay : ∀ e d, IndLamBodyReach r1.net (labelKey r1) 7 e d →
          (e = .port 7 2 ∨ ∃ m s, e = .port m s ∧ 8 ≤ m) ∧ d = dEmpty := by
        intro e d hR
        have hBad : ∀ (e0 : Endpoint) (x sx : Nat), (e0 = .port 7 2 ∨ ∃ m s, e0 = .port m s ∧ 8 ≤ m) →
            e0 = .port x sx → x < 7 → False := by
          intro e0 x sx hInv hEq hx
          rcases hInv with rfl | ⟨m, s, rfl, hm⟩
          · obtain ⟨rfl, _⟩ := Endpoint.port.inj hEq; omega
          · obtain ⟨rfl, _⟩ := Endpoint.port.inj hEq; omega
        induction hR with
        | seed => exact ⟨.inl rfl, rfl⟩
        | @lam e0 d0 i _ hw live _ ih =>
          obtain ⟨hInv, rfl⟩ := ih
          rcases hR1Nodes i .lam live with ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨hGe, _⟩
          · exact (hBad e0 6 0 hInv (other_unique reg1 hw.symm h60_1.symm) (by omega)).elim
          · cases hC
          · exact (hBad e0 4 1 hInv (other_unique reg1 hw.symm h41_1.symm) (by omega)).elim
          · cases hC
          · cases hC
          · cases hC
          · exact ⟨.inr ⟨i, 2, rfl, hGe⟩, rfl⟩
        | @app0 e0 d0 i _ hw live _ ih =>
          obtain ⟨hInv, rfl⟩ := ih
          rcases hR1Nodes i .app live with ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨hGe, _⟩
          · cases hC
          · cases hC
          · cases hC
          · exact (hBad e0 3 1 hInv (other_unique reg1 hw.symm h31_1.symm) (by omega)).elim
          · exact (hBad e0 0 0 hInv (other_unique reg1 hw.symm h00_1.symm) (by omega)).elim
          · cases hC
          · exact ⟨.inr ⟨i, 0, rfl, hGe⟩, rfl⟩
        | @app1 e0 d0 i _ hw live _ ih =>
          obtain ⟨hInv, rfl⟩ := ih
          rcases hR1Nodes i .app live with ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨hGe, _⟩
          · cases hC
          · cases hC
          · cases hC
          · exact (hBad e0 3 1 hInv (other_unique reg1 hw.symm h31_1.symm) (by omega)).elim
          · exact (hBad e0 0 0 hInv (other_unique reg1 hw.symm h00_1.symm) (by omega)).elim
          · cases hC
          · exact ⟨.inr ⟨i, 1, rfl, hGe⟩, rfl⟩
        | @lapp2 _ _ i _ _ live _ _ =>
          rcases hR1Nodes i .lapp live with ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC | hC⟩ <;> cases hC
        | @lapp1 _ _ i _ _ live _ _ =>
          rcases hR1Nodes i .lapp live with ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC | hC⟩ <;> cases hC
        | @unary0 e0 d0 i tag _ hw live hTag _ ih =>
          obtain ⟨hInv, rfl⟩ := ih
          rcases hR1Nodes i tag live with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl | rfl⟩
          · rcases hTag with hC | hC | hC <;> cases hC
          · rcases hTag with hC | hC | hC <;> cases hC
          · rcases hTag with hC | hC | hC <;> cases hC
          · rcases hTag with hC | hC | hC <;> cases hC
          · rcases hTag with hC | hC | hC <;> cases hC
          · exact (hBad e0 3 2 hInv (other_unique reg1 hw.symm h00_1) (by omega)).elim
          · rcases hTag with hC | hC | hC <;> cases hC
          · rcases hTag with hC | hC | hC <;> cases hC
        | @unary1 e0 d0 i tag _ hw live hTag _ ih =>
          obtain ⟨hInv, rfl⟩ := ih
          rcases hR1Nodes i tag live with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl | rfl⟩
          · rcases hTag with hC | hC | hC <;> cases hC
          · rcases hTag with hC | hC | hC <;> cases hC
          · rcases hTag with hC | hC | hC <;> cases hC
          · rcases hTag with hC | hC | hC <;> cases hC
          · rcases hTag with hC | hC | hC <;> cases hC
          · have hEq := other_unique reg1 hw.symm h01_1.symm
            rcases hInv with rfl | ⟨_, _, rfl, _⟩ <;> cases hEq
          · rcases hTag with hC | hC | hC <;> cases hC
          · rcases hTag with hC | hC | hC <;> cases hC
        | @dupNeg1 e0 d0 i _ hw live _ ih =>
          obtain ⟨hInv, rfl⟩ := ih
          rcases hR1Nodes i .dupNeg live with ⟨_, hC⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC | hC⟩
          · cases hC
          · exact (hBad e0 3 0 hInv (other_unique reg1 hw.symm h61_1) (by omega)).elim
          all_goals cases hC
        | @dupNeg2 e0 d0 i _ hw live _ ih =>
          obtain ⟨hInv, rfl⟩ := ih
          rcases hR1Nodes i .dupNeg live with ⟨_, hC⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC | hC⟩
          · cases hC
          · exact (hBad e0 4 0 hInv (other_unique reg1 hw.symm h62_1) (by omega)).elim
          all_goals cases hC
        | @dupPosLocal _ _ i _ _ _ _ _ live _ _ _ =>
          rcases hR1Nodes i .dupPos live with ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC | hC⟩ <;> cases hC
        | @dupPosAmb1 _ _ i _ _ _ live _ _ _ =>
          rcases hR1Nodes i .dupPos live with ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC | hC⟩ <;> cases hC
        | @dupPosAmb2 _ _ i _ _ _ live _ _ _ =>
          rcases hR1Nodes i .dupPos live with ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC | hC⟩ <;> cases hC
      intro e d hR _
      obtain ⟨_, rfl⟩ := hStay e d hR
      rfl
    · cases hC
    · exact structuralDeltaBalancedOn_direct_id reg1 hLam h51_1 k
    · cases hC
    · cases hC
    · cases hC
    · have hMem0 : (lamId, .lam) ∈ res.1.nodes := by
        have h1 := (p4_beta_node_mem hLam).1; rw [hComp] at h1; exact List.mem_reverse.mp h1
      have hDir0 : (refInit (fun _ => true) t).net.HasWire (.port lamId 1) (.port lamId 2) := by
        rw [hComp]; exact .inl (List.mem_reverse.mpr (List.mem_cons_of_mem _ (hLamId lamId hGe8 hMem0)))
      exact structuralDeltaBalancedOn_direct_id reg1 hLam (beta_retain hDir0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) k
  -- Upgrade r1 to BoxScopedBalancedNet + stackReadWith allTrue!
  have hBSB1 : BoxScopedBalancedNet r1 := ⟨boxScopedNet_of_maskRead wf1 (maskRead_of_stackReadWith hFlat1), hBal1⟩
  have hAll1 : stackReadWith (fun _ => true) r1 w1 := allLamsDeltaBalanced_upgrade_allTrue wf1 hBal1 hFlat1
  -- Step 2: live LAM × DUP- on (7, 6) spawning genuine live `.dupPos`!
  have h7_1 : (7, .lam) ∈ r1.net.nodes := contract_retains_node (memN (7, .lam) (by simp [sBase])) (by omega) (by omega)
  have h6_1 : (6, .dupNeg) ∈ r1.net.nodes := contract_retains_node (memN (6, .dupNeg) (by simp [sBase])) (by omega) (by omega)
  have hCut2 : ActiveAt nativeSignature r1.net 7 6 .lam .dupNeg := ⟨by omega, h7_1, h6_1, rfl, rfl, h60_1.symm⟩
  obtain ⟨hFire2, hAct2, hKF2, hBornDup⟩ := p4_refFire_lamDup (o := o) hCut2
  let f2 := frameOf o r1 7 6 .lam .dupNeg
  let r2 : RefState := ⟨contract nativeSignature r1.net 7 6 .lam .dupNeg lamDupPatch, f2 :: r1.past⟩
  have hSteps2 : Steps (RefStep o) 2 (refInit (fun _ => true) t) r2 := steps_snoc hSteps1 ⟨f2, hFire2⟩
  have wf2 := hFire2.wellFormed wf1
  obtain ⟨w2, hRed12, hAll2⟩ := step_allTrue_stackRead_all_26_unconditional ct hSteps1 hFire2 hKF2 hAll1
  have hBS2 : BoxScopedNet r2 := boxScopedNet_of_maskRead wf2 (maskRead_of_stackReadWith hAll2)
  have hDen2 : reading.denotes (retained r2) w2 := stackRead_reachable ct hSteps2 ⟨fun _ => true, hAll2⟩
  -- Step 3: live active-`.dupPos` BETA on (9, 8) while `(r1.net.nextId + 2, .dupPos)` stays live!
  obtain ⟨h8_0, h9_0, h89_0⟩ := hTop (Nat.succ_pos n)
  have h8_0' : (8, .app) ∈ (refInit (fun _ => true) t).net.nodes := by rw [hComp]; exact List.mem_reverse.mpr h8_0
  have h9_0' : (9, .lam) ∈ (refInit (fun _ => true) t).net.nodes := by rw [hComp]; exact List.mem_reverse.mpr h9_0
  have h89_0' : (refInit (fun _ => true) t).net.HasWire (.port 8 0) (.port 9 0) := by
    rw [hComp]; exact .inl (List.mem_reverse.mpr (List.mem_cons_of_mem _ h89_0))
  have h8_1 : (8, .app) ∈ r1.net.nodes := contract_retains_node h8_0' (by omega) (by omega)
  have h9_1 : (9, .lam) ∈ r1.net.nodes := contract_retains_node h9_0' (by omega) (by omega)
  have h89_1 : r1.net.HasWire (.port 8 0) (.port 9 0) := beta_retain h89_0' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have h8_2 : (8, .app) ∈ r2.net.nodes := contract_retains_node h8_1 (by omega) (by omega)
  have h9_2 : (9, .lam) ∈ r2.net.nodes := contract_retains_node h9_1 (by omega) (by omega)
  have h89_2 : r2.net.HasWire (.port 8 0) (.port 9 0) :=
    h89_1.elim (fun m => .inl (contract_retains_wire m ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
               (fun m => .inr (contract_retains_wire m ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
  have hCut3 : ActiveAt nativeSignature r2.net 9 8 .lam .app := ⟨by omega, h9_2, h8_2, rfl, rfl, h89_2.symm⟩
  obtain ⟨hFire3, hAct3, hKF3⟩ := p4_refFire_beta (o := o) hCut3
  let f3 := frameOf o r2 9 8 .lam .app
  let r3 : RefState := ⟨IdentityBetaContext.after r2.net 9 8, f3 :: r2.past⟩
  have hSteps3 : Steps (RefStep o) 3 (refInit (fun _ => true) t) r3 := steps_snoc hSteps2 ⟨f3, hFire3⟩
  have wf3 := hFire3.wellFormed wf2
  have h9lt : 9 < r1.net.nextId := r1.net.lt_nextId_of_mem h9_1
  have hDup3 : (r1.net.nextId + 2, .dupPos) ∈ r3.net.nodes := contract_retains_node hBornDup (by omega) (by omega)
  obtain ⟨w3, hRed23, hAll3⟩ := step_allTrue_stackRead_all_26_unconditional ct hSteps2 hFire3 hKF3 hAll2
  have hBS3 : BoxScopedNet r3 := boxScopedNet_of_maskRead wf3 (maskRead_of_stackReadWith hAll3)
  have hDen3 : reading.denotes (retained r3) w3 := stackRead_reachable ct hSteps3 ⟨fun _ => true, hAll3⟩
  have hRed03 : t.Reduces w3 := reduces_trans hRed1 (reduces_trans hRed12 hRed23)
  exact ⟨r1, r2, r3, f1, f2, f3, r1.net.nextId + 2, w1, w2, w3,
    hFire1, hFire2, hFire3, hAct1, hAct2, hAct3,
    hBSB1, hAll1, hBornDup, hBS2, hAll2, hDen2, hDup3, hBS3, hAll3, hDen3,
    fun fs z hKF hTerm => halt_allTrue_o2_o3_closure_from ct hSteps3 hRed03 hKF hTerm hAll3⟩

/-- **UNBOUNDED ACTIVE-`.dupPos` WITNESS FAMILY 2 (`selfAppLinearTower_unbounded_active_dupPos_closure`)**:
    ZERO `decide`! For **EVERY `n : Nat`** and **EVERY oracle `o : Oracle`**, on the self-application
    tower `t := selfAppLinearTower n = (λx. x x) (linearTower n I)` (`n = 0` is `δ_I`):
    Constructs an **EXPLICIT UNBOUNDED `(n + 2)`-STEP LIVE `RefFire` TRACE** `[f1, ..., f_{n+2}]`
    crossing `n + 1` physical `BETA` steps (entering `BoxScopedBalancedNet r1` at Step 1!) and firing
    a live `LAM × DUP-` at Step `n + 2` spawning genuine live `.dupPos` `(dupId, .dupPos) ∈ rEnd.net.nodes`,
    preserving `stackReadWith (fun _ => true) rEnd wEnd`, `BoxScopedNet rEnd`, `reading.denotes (retained rEnd) wEnd`,
    AND unconditionally closing `O2 + O3`, `t.NormalFormOf w`, `projects`, and `remainingScopes` on EVERY
    subsequent `KeyFaithfulTrace` to ANY whole-net halt `z`! -/
theorem selfAppLinearTower_unbounded_active_dupPos_closure (n : Nat) (o : Oracle) :
    let t := selfAppLinearTower n
    ∃ (fs : List Frame) (r1 rEnd : RefState) (dupId : Nat) (w1 wEnd : Term),
      fs.length = n + 2 ∧
      Trace (RefFire o) fs (refInit (fun _ => true) t) rEnd ∧
      KeyFaithfulTrace o fs (refInit (fun _ => true) t) rEnd ∧
      BoxScopedBalancedNet r1 ∧ stackReadWith (fun _ => true) r1 w1 ∧
      (dupId, .dupPos) ∈ rEnd.net.nodes ∧ BoxScopedNet rEnd ∧
      stackReadWith (fun _ => true) rEnd wEnd ∧ reading.denotes (retained rEnd) wEnd ∧
      (∀ fsPost z, KeyFaithfulTrace o fsPost rEnd z → NoActivePair nativeSignature z.net →
        (∃ w, stackReadWith (fun _ => true) z w ∧ t.NormalFormOf w ∧
          projects t (retained z) ∧ remainingScopes t z ∧
          (∀ u, reading.denotes (retained z) u ↔ u = w)) ∧
        (∀ u, ReadsRoot z.net u → Quot.mk Term.Beta t = Quot.mk Term.Beta u)) := by
  let t := selfAppLinearTower n
  have ct : t.Closed := selfAppLinearTower_closed n
  let sBase : Compiler.Builder :=
    ⟨5, [(4, .dupNeg), (3, .app), (2, .lam), (1, .app), (0, .nfrcNeg)],
     [(.port 4 2, .port 3 1), (.port 4 1, .port 3 0), (.port 2 1, .port 4 0),
      (.port 2 2, .port 3 2), (.port 1 0, .port 2 0), (.port 0 0, .port 1 2), (.pin 0, .port 0 1)]⟩
  have hFresh : ∀ p ∈ sBase.nodes, p.1 < sBase.next := by
    intro p hp; simp only [sBase, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> (dsimp only [sBase]; omega)
  obtain ⟨_, hNodes, hSubN, hSubW, hLamId, hTower, hBot, hChain, hZero, hPos⟩ :=
    emit_linearTower_id n [.arg] (.port 1 1) sBase hFresh
  let res := Compiler.emit (fun _ => true) [.arg] (.port 1 1) sBase (linearTower n idTerm)
  have hComp : (refInit (fun _ => true) t).net = ⟨res.1.nodes.reverse, res.1.wires.reverse⟩ := rfl
  have memN : ∀ p, p ∈ sBase.nodes → p ∈ (refInit (fun _ => true) t).net.nodes := fun p hp => by
    rw [hComp]; exact List.mem_reverse.mpr (hSubN p.1 p.2 hp)
  have memW : ∀ u v, (u, v) ∈ sBase.wires → (refInit (fun _ => true) t).net.HasWire u v := fun u v hw => by
    rw [hComp]; exact .inl (List.mem_reverse.mpr (hSubW _ hw))
  have wf0 := compileRoot_wellFormed (fun _ => true) t ct
  -- Step 1: root BETA on (2, 1)
  have hCut1 : ActiveAt nativeSignature (refInit (fun _ => true) t).net 2 1 .lam .app :=
    ⟨by omega, memN (2, .lam) (by simp [sBase]), memN (1, .app) (by simp [sBase]), rfl, rfl,
     (memW (.port 1 0) (.port 2 0) (by simp [sBase])).symm⟩
  obtain ⟨hFire1, hAct1, hKF1⟩ := p4_refFire_beta (o := o) hCut1
  let f1 := frameOf o (refInit (fun _ => true) t) 2 1 .lam .app
  let r1 : RefState := ⟨IdentityBetaContext.after (refInit (fun _ => true) t).net 2 1, [f1]⟩
  have hSteps1 : Steps (RefStep o) 1 (refInit (fun _ => true) t) r1 := .cons ⟨f1, hFire1⟩ .nil
  have wf1 := hFire1.wellFormed wf0
  have reg1 := Regular.of_wellFormed wf1
  obtain ⟨w1, hRed1, hFlat1⟩ := p4_step1_beta ct hFire1 hAct1
  -- EVERY lambda in r1 is an identity lambda (5 ≤ lamId) => AllLamsDeltaBalanced r1 in 6 lines!
  have hBal1 : AllLamsDeltaBalanced r1 := by
    intro lamId hLam k
    obtain ⟨hi0, hne2, _⟩ := p4_beta_node_mem hLam
    have hMemRes : (lamId, .lam) ∈ res.1.nodes := by rw [hComp] at hi0; exact List.mem_reverse.mp hi0
    rcases hNodes lamId .lam hMemRes with hs | ⟨hGe5, _⟩
    · simp only [sBase, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
      rcases hs with ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨_, hC⟩
      · cases hC
      · cases hC
      · exact absurd rfl hne2
      · cases hC
      · cases hC
    · have hDir0 : (refInit (fun _ => true) t).net.HasWire (.port lamId 1) (.port lamId 2) := by
        rw [hComp]; exact .inl (List.mem_reverse.mpr (hLamId lamId hGe5 hMemRes))
      exact structuralDeltaBalancedOn_direct_id reg1 hLam (beta_retain hDir0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) k
  have hBSB1 : BoxScopedBalancedNet r1 := ⟨boxScopedNet_of_maskRead wf1 (maskRead_of_stackReadWith hFlat1), hBal1⟩
  have hAll1 : stackReadWith (fun _ => true) r1 w1 := allLamsDeltaBalanced_upgrade_allTrue wf1 hBal1 hFlat1
  -- Inductive collapse of k tower BETA steps (for 0 ≤ k ≤ n)
  have hCollapse : ∀ k, k ≤ n →
      ∃ (fsK : List Frame) (rK : RefState),
        fsK.length = k ∧ Trace (RefFire o) fsK r1 rK ∧ KeyFaithfulTrace o fsK r1 rK ∧
        rK.net.WellFormed nativeSignature [.neg] ∧
        (4, .dupNeg) ∈ rK.net.nodes ∧ (5 + 2 * n, .lam) ∈ rK.net.nodes ∧
        (∀ j, k ≤ j → j < n →
          (5 + 2 * j, .app) ∈ rK.net.nodes ∧ (5 + 2 * j + 1, .lam) ∈ rK.net.nodes ∧
          rK.net.HasWire (.port (5 + 2 * j) 0) (.port (5 + 2 * j + 1) 0) ∧
          rK.net.HasWire (.port (5 + 2 * j + 1) 1) (.port (5 + 2 * j + 1) 2)) ∧
        (∀ j, k ≤ j → j + 1 < n → rK.net.HasWire (.port (5 + 2 * j) 1) (.port (5 + 2 * (j + 1)) 2)) ∧
        (k < n → rK.net.HasWire (.port 4 0) (.port (5 + 2 * k) 2) ∧
          rK.net.HasWire (.port (5 + 2 * (n - 1)) 1) (.port (5 + 2 * n) 0)) ∧
        (k = n → rK.net.HasWire (.port 4 0) (.port (5 + 2 * n) 0)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[], r1, rfl, .nil, rfl, wf1,
        contract_retains_node (memN (4, .dupNeg) (by simp [sBase])) (by omega) (by omega),
        contract_retains_node (by rw [hComp]; exact List.mem_reverse.mpr hBot) (by omega) (by omega),
        ?_, ?_, ?_, ?_⟩
      · intro j _ hjn
        obtain ⟨ha, hl, hw0, hw1⟩ := hTower j hjn
        exact ⟨contract_retains_node (by rw [hComp]; exact List.mem_reverse.mpr ha) (by omega) (by omega),
               contract_retains_node (by rw [hComp]; exact List.mem_reverse.mpr hl) (by omega) (by omega),
               beta_retain (by rw [hComp]; exact .inl (List.mem_reverse.mpr hw0)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
               beta_retain (by rw [hComp]; exact .inl (List.mem_reverse.mpr hw1)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩
      · intro j _ hj1
        exact beta_retain (by rw [hComp]; exact .inl (List.mem_reverse.mpr (hChain j hj1))) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro h0n
        obtain ⟨hS, hEnd⟩ := hPos h0n
        refine ⟨?_, beta_retain (by rw [hComp]; exact .inl (List.mem_reverse.mpr hEnd)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩
        have hS' : (refInit (fun _ => true) t).net.HasWire (.port 1 1) (.port 5 2) := by
          rw [hComp]; exact .inl (List.mem_reverse.mpr hS)
        simpa only [Nat.mul_zero, Nat.add_zero] using
          beta_splice_arg wf0 hCut1 (memW (.port 2 1) (.port 4 0) (by simp [sBase])).symm
            hS' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro h0n; subst h0n
        have hZ' : (refInit (fun _ => true) (selfAppLinearTower 0)).net.HasWire (.port 1 1) (.port 5 0) := by
          rw [hComp]; exact .inl (List.mem_reverse.mpr (hZero rfl))
        simpa only [Nat.mul_zero, Nat.add_zero] using
          beta_splice_arg wf0 hCut1 (memW (.port 2 1) (.port 4 0) (by simp [sBase])).symm
            hZ' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    | succ k ih =>
      obtain ⟨fsK, rK, hLenK, hTrK, hKFK, wfK, h4K, hBotK, hTowK, hChK, hTopK, _⟩ := ih (by omega)
      obtain ⟨hAppK, hLamK, hW0K, hW1K⟩ := hTowK k (Nat.le_refl k) hk
      obtain ⟨h4Top, hEndW⟩ := hTopK hk
      have hCutK : ActiveAt nativeSignature rK.net (5 + 2 * k + 1) (5 + 2 * k) .lam .app :=
        ⟨by omega, hLamK, hAppK, rfl, rfl, hW0K.symm⟩
      obtain ⟨hFireK, _, hKFStep⟩ := p4_refFire_beta (o := o) hCutK
      let fK := frameOf o rK (5 + 2 * k + 1) (5 + 2 * k) .lam .app
      let rK1 : RefState := ⟨IdentityBetaContext.after rK.net (5 + 2 * k + 1) (5 + 2 * k), fK :: rK.past⟩
      have wfK1 := hFireK.wellFormed wfK
      refine ⟨fsK ++ [fK], rK1, by simp [hLenK], p4_trace_append hTrK (.cons hFireK .nil),
        p4_kfTrace_append hKFK ⟨rK1, hFireK, hKFStep, rfl⟩, wfK1,
        contract_retains_node h4K (by omega) (by omega),
        contract_retains_node hBotK (by omega) (by omega),
        ?_, ?_, ?_, ?_⟩
      · intro j hj1 hjn
        obtain ⟨ha, hl, hw0, hw1⟩ := hTowK j (by omega) hjn
        exact ⟨contract_retains_node ha (by omega) (by omega),
               contract_retains_node hl (by omega) (by omega),
               beta_retain hw0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
               beta_retain hw1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩
      · intro j hj1 hj2
        exact beta_retain (hChK j (by omega) hj2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro hk1n
        refine ⟨p4_beta_splice_id wfK hCutK h4Top hW1K.symm (hChK k (Nat.le_refl k) hk1n) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
                beta_retain hEndW ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩
      · intro hkEq
        have hSub : n - 1 = k := by omega
        rw [hSub] at hEndW
        exact p4_beta_splice_id wfK hCutK h4Top hW1K.symm hEndW ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  obtain ⟨fsN, rN, hLenN, hTrN, hKFN, wfN, h4N, hBotN, _, _, _, hFinalW⟩ := hCollapse n (Nat.le_refl n)
  -- Step n + 2: live LAM × DUP- on (5 + 2 * n, 4) spawning genuine live `.dupPos`!
  have hCutLast : ActiveAt nativeSignature rN.net (5 + 2 * n) 4 .lam .dupNeg :=
    ⟨by omega, hBotN, h4N, rfl, rfl, (hFinalW rfl).symm⟩
  obtain ⟨hFireLast, _, hKFLast, hBornDup⟩ := p4_refFire_lamDup (o := o) hCutLast
  let fLast := frameOf o rN (5 + 2 * n) 4 .lam .dupNeg
  let rEnd : RefState := ⟨contract nativeSignature rN.net (5 + 2 * n) 4 .lam .dupNeg lamDupPatch, fLast :: rN.past⟩
  have hTr1End : Trace (RefFire o) (fsN ++ [fLast]) r1 rEnd := p4_trace_append hTrN (.cons hFireLast .nil)
  have hKF1End : KeyFaithfulTrace o (fsN ++ [fLast]) r1 rEnd := p4_kfTrace_append hKFN ⟨rEnd, hFireLast, hKFLast, rfl⟩
  have hTrAll : Trace (RefFire o) (f1 :: (fsN ++ [fLast])) (refInit (fun _ => true) t) rEnd := .cons hFire1 hTr1End
  have hKFAll : KeyFaithfulTrace o (f1 :: (fsN ++ [fLast])) (refInit (fun _ => true) t) rEnd := ⟨r1, hFire1, hKF1, hKF1End⟩
  have hStepsEnd : Steps (RefStep o) (f1 :: (fsN ++ [fLast])).length (refInit (fun _ => true) t) rEnd := hTrAll.steps
  have wfEnd := hFireLast.wellFormed wfN
  obtain ⟨wEnd, hRed1End, hAllEnd, hObsEnd⟩ := trace_allTrue_stackRead_adequacy_from ct hSteps1 hKF1End hAll1
  have hBSend : BoxScopedNet rEnd := boxScopedNet_of_maskRead wfEnd (maskRead_of_stackReadWith hAllEnd)
  have hDenEnd : reading.denotes (retained rEnd) wEnd := (hObsEnd wEnd).mpr rfl
  have hRedEnd : t.Reduces wEnd := reduces_trans hRed1 hRed1End
  exact ⟨f1 :: (fsN ++ [fLast]), r1, rEnd, rN.net.nextId + 2, w1, wEnd,
    by simp [hLenN], hTrAll, hKFAll, hBSB1, hAll1, hBornDup, hBSend, hAllEnd, hDenEnd,
    fun fsPost z hKFPost hTerm => halt_allTrue_o2_o3_closure_from ct hStepsEnd hRedEnd hKFPost hTerm hAllEnd⟩

/-! ### 4.2 Grand Synthesis Theorem (`sharp_o2_o3_attack_grand_synthesis`) -/

/-- **TRACK 36I GRAND SYNTHESIS (`sharp_o2_o3_attack_grand_synthesis`)**:
    Packages the complete mathematical resolution of Track `35U`'s `SharpRemainingStepObligation`:
    1. **Pillar I (Positive 26/26 Unconditional Closure on the `allTrue` / `BoxScopedBalancedNet` Basin)**:
       ALL 26/26 native S8S10 rules preserve `stackReadWith (fun _ => true)` unconditionally (with ZERO
       `NoAmbientPopInBody` and ZERO `BetaBinderScoped` side conditions via GoI path reversibility),
       closing ALL closed affine terms AND ALL reachable `BoxScopedBalancedNet` states (even with live `.dupPos` fans!).
    2. **Pillar II (Universal `BoxScopedNet` & Unconditional `PrePushRef` `LAM × DUP-` Preservation)**:
       `BoxScopedNet (refInit A t)` holds for ALL `A : Placement` and ALL closed `t : Term` (ZERO `decide`),
       and `PrePushRef` preserves `StructuralDeltaBalancedOn` across `LAM × DUP-` unconditionally.
    3. **Pillar III (Constructive Disproof of `SharpRemainingStepObligation`, Upstream `Contract`, & Upstream `O3`,
       plus Strict 4-Tier Readback Hierarchy Separation & Per-Key `maskRead` Recovery)**:
       `T5` constructively refutes `UniversalScopedReadbackClosure`, `∀ D, ¬ Contract D (reading.observe retained)`,
       and upstream `O3`, while `T3` and `T5` strictly separate binary `stackRead` < upstream `withScopes` < per-key `maskRead`,
       and `maskRead zT5 T5_nf` recovers the exact normal form on `T5`!
    4. **Pillar IV (Two Unbounded Active-`.dupPos` Multi-Step Live `RefFire` Witness Families, ZERO `decide`)**:
       Both `dupLinearBody (n + 1)` (3-step `BETA` → `LAM × DUP-` → active-`.dupPos` `BETA`) and
       `selfAppLinearTower n` (unbounded `(n + 2)`-step tower collapse → `LAM × DUP-` spawning `.dupPos`)
       unconditionally close `O2 + O3` for EVERY `n : Nat` and EVERY `o : Oracle`! -/
theorem sharp_o2_o3_attack_grand_synthesis :
    -- Pillar I: universal box-scoping on all closed refInit + affine allTrue basin
    (∀ (A : Placement) {t : Term}, t.Closed → BoxScopedNet (refInit A t)) ∧
    (∀ (A : Placement) {t : Term}, t.Closed → t.Affine →
      BoxScopedBalancedNet (refInit A t) ∧ stackReadWith (fun _ => true) (refInit A t) t) ∧
    -- Pillar III: complete refutation of universal scoped readback & upstream Contract/O3 + strict hierarchy separation
    (∀ D : Reports, ¬ Contract D (reading.observe retained)) ∧
    ¬ UniversalScopedReadbackClosure ∧
    ((∀ u v, ¬ stackReadWith u zT3 v) ∧ reading.denotes (retained zT3) T3_nf ∧ maskRead zT3 T3_nf) ∧
    ((∀ v, ¬ reading.denotes (retained zT5) v) ∧ maskRead zT5 T5_nf ∧ T5.NormalFormOf T5_nf) ∧
    -- Pillar IV: unbounded active-.dupPos multi-step live RefFire witnesses (zero decide)
    (∀ (n : Nat) (o : Oracle),
      ∃ r1 r2 r3 f1 f2 f3 dupId w1 w2 w3,
        RefFire o (refInit (fun _ => true) (dupLinearBody (n + 1))) f1 r1 ∧
        RefFire o r1 f2 r2 ∧ RefFire o r2 f3 r3 ∧
        f1.action = beta ∧ f2.action = lambdaCopy ∧ f3.action = beta ∧
        BoxScopedBalancedNet r1 ∧ stackReadWith (fun _ => true) r1 w1 ∧
        (dupId, .dupPos) ∈ r2.net.nodes ∧ BoxScopedNet r2 ∧ stackReadWith (fun _ => true) r2 w2 ∧
        (dupId, .dupPos) ∈ r3.net.nodes ∧ BoxScopedNet r3 ∧ stackReadWith (fun _ => true) r3 w3) ∧
    (∀ (n : Nat) (o : Oracle),
      ∃ fs r1 rEnd dupId w1 wEnd,
        fs.length = n + 2 ∧
        Trace (RefFire o) fs (refInit (fun _ => true) (selfAppLinearTower n)) rEnd ∧
        BoxScopedBalancedNet r1 ∧ stackReadWith (fun _ => true) r1 w1 ∧
        (dupId, .dupPos) ∈ rEnd.net.nodes ∧ BoxScopedNet rEnd ∧
        stackReadWith (fun _ => true) rEnd wEnd ∧ reading.denotes (retained rEnd) wEnd) := by
  refine ⟨fun A _ ct => boxScopedNet_refInit A ct,
          fun A _ ct aff => ⟨boxScopedBalancedNet_refInit_affine A ct aff, stackReadWith_refInit_affine_allTrue A ct aff⟩,
          upstream_contract_unsatisfiable,
          not_universal_scoped_readback_closure,
          ⟨T3_binary_stackRead_fails, T3_upstream_reading_succeeds.1, T3_maskRead_succeeds.2⟩,
          ⟨T5_no_scoped_reading, T5_maskRead_succeeds.2.1, T5_maskRead_succeeds.2.2⟩,
          ?_, ?_⟩
  · intro n o
    obtain ⟨r1, r2, r3, f1, f2, f3, dupId, w1, w2, w3, hF1, hF2, hF3, hA1, hA2, hA3,
      hBSB1, hAll1, hD2, hBS2, hAll2, _, hD3, hBS3, hAll3, _, _⟩ :=
      dupLinearBody_active_dupPos_three_step_closure n o
    exact ⟨r1, r2, r3, f1, f2, f3, dupId, w1, w2, w3, hF1, hF2, hF3, hA1, hA2, hA3,
      hBSB1, hAll1, hD2, hBS2, hAll2, hD3, hBS3, hAll3⟩
  · intro n o
    obtain ⟨fs, r1, rEnd, dupId, w1, wEnd, hLen, hTr, _, hBSB1, hAll1, hD, hBS, hAll, hDen, _⟩ :=
      selfAppLinearTower_unbounded_active_dupPos_closure n o
    exact ⟨fs, r1, rEnd, dupId, w1, wEnd, hLen, hTr, hBSB1, hAll1, hD, hBS, hAll, hDen⟩

end Part4UnboundedActiveDupPosWitnesses

end S8S10.PortOrigin.MixedPlacementMaskRead

