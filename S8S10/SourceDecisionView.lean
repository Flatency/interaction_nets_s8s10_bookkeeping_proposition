import S8S10.SourceTableReference

namespace S8S10.PortOrigin.SourceDecisionView

open Schedule (Trace)
open SourceTableSemantics (Reader Fires Justifies)

abbrev Inputs := Placement → Term → Prop
abbrev View (K : Type u) := RefState → Nat → Nat → K

/-- A waiting pair reached solely by steps with source evidence. The last
    pair need not have a source window yet; coverage must prove that. -/
structure Site (R : Reader) (P : Inputs) where
  placement : Placement
  term : Term
  allowed : P placement term
  frames : List Frame
  state : RefState
  positive : Nat
  negative : Nat
  path : Trace (Fires R term) frames (refInit placement term) state
  live : HistoryOracle.LiveFan state positive negative

def Site.key (s : Site R P) (v : View K) := v s.state s.positive s.negative
def Site.allows (s : Site R P) := Justifies R s.term s.state s.positive s.negative

def Exact (R : Reader) (P : Inputs) (v : View K) (choose : K → Bool) :=
  ∀ (s : Site R P) b, s.allows b ↔ choose (s.key v) = b

def Covered (R : Reader) (P : Inputs) := ∀ s : Site R P, ∃ b, s.allows b

/-- A collision has two positive finite source witnesses, one for each
    patch. Both sites may be the same waiting pair. -/
structure Collision (R : Reader) (P : Inputs) (v : View K) where
  ann : Site R P
  comm : Site R P
  same : ann.key v = comm.key v
  annWindow : ann.allows true
  commWindow : comm.allows false

theorem Collision.no_exact {v : View K} (c : Collision R P v) (choose : K → Bool) : ¬ Exact R P v choose := by
  intro ok
  have left := (ok c.ann _).mp c.annWindow
  have right := (ok c.comm _).mp c.commWindow
  rw [c.same,right] at left
  contradiction

/-- Postprocessing the observed key cannot separate a colliding pair. -/
def Collision.map {v : View K} (c : Collision R P v) (project : K → L) :
    Collision R P (fun r p n => project (v r p n)) :=
  ⟨c.ann,c.comm,congrArg project c.same,c.annWindow,c.commWindow⟩

/-- At simultaneous meetings any extra observation shared by the entire
    state is identical, even if it inspects the full schedule history. -/
def Collision.withState {v : View K} (c : Collision R P v) (same : c.ann.state = c.comm.state) :
    Collision R P (fun r p n => (r,v r p n)) :=
  ⟨c.ann,c.comm,Prod.ext same c.same,c.annWindow,c.commWindow⟩

/-- Feasibility criterion for the information visible to a decoder.
    The reverse direction gives mathematical existence; it assigns no
    cost or implementation to computing the view or searching its fibers. -/
theorem exists_exact_iff :
    (∃ choose, Exact R P v choose) ↔ Covered R P ∧ ¬ Nonempty (Collision R P v) := by
  classical
  constructor
  · rintro ⟨choose,ok⟩
    exact ⟨fun s => ⟨_,(ok s _).mpr rfl⟩,fun ⟨c⟩ => c.no_exact choose ok⟩
  · rintro ⟨cover,clean⟩
    let choose := fun k => decide (∃ s : Site R P, s.key v = k ∧ s.allows true)
    refine ⟨choose,fun s b => ?_⟩
    have noBoth (yes : choose (s.key v) = true) (neg : s.allows false) : False := by
      obtain ⟨a,eq,pos⟩ := of_decide_eq_true yes
      exact clean ⟨a,s,eq,pos,neg⟩
    have supported (d) (why : s.allows d) : choose (s.key v) = d := by
      cases d with
      | true => exact decide_eq_true ⟨s,rfl,why⟩
      | false => cases h : choose (s.key v) <;> first | rfl | exact (noBoth h why).elim
    refine ⟨supported b,fun found => ?_⟩
    obtain ⟨d,why⟩ := cover s
    exact (supported d why).symm.trans found ▸ why

/-- Separate decoders can be supplied at each finite depth. A failure of
    coverage is seen at one prefix; conflicting decisions are seen by the
    maximum of the lengths of the two witnessed prefixes. -/
theorem finite_depth_iff :
    (∀ k : Nat, ∃ choose : K → Bool, ∀ s : Site R P, s.frames.length ≤ k →
      ∀ b, s.allows b ↔ choose (s.key v) = b) ↔ ∃ choose, Exact R P v choose := by
  constructor
  · intro bounded
    apply exists_exact_iff.mpr
    constructor
    · intro s
      obtain ⟨d,h⟩ := bounded s.frames.length
      exact ⟨_,(h s (Nat.le_refl _) _).mpr rfl⟩
    · rintro ⟨c⟩
      obtain ⟨d,h⟩ := bounded (max c.ann.frames.length c.comm.frames.length)
      have left := (h c.ann (Nat.le_max_left ..) _).mp c.annWindow
      have right := (h c.comm (Nat.le_max_right ..) _).mp c.commWindow
      rw [c.same,right] at left
      contradiction
  · rintro ⟨d,ok⟩ k
    exact ⟨d,fun s _ => ok s⟩

/-- A decoder may choose any source-justified patch at each reached pair.
    Other source-justified patches may exist at that same pair. -/
def Sound (R : Reader) (P : Inputs) (v : View K) (d : K → Bool) :=
  ∀ s : Site R P, s.allows (d (s.key v))

/-- For a binary choice, simultaneous admissibility over a whole key is
    equivalent to this two-site test. Taking identical sites includes
    coverage. The two histories need not belong to the same input. -/
theorem exists_sound_iff :
    (∃ d, Sound R P v d) ↔ ∀ a b : Site R P, a.key v = b.key v → a.allows true ∨ b.allows false := by
  classical
  constructor
  · rintro ⟨d,ok⟩ a b same
    cases bit : d (a.key v) with
    | true => exact Or.inl (bit ▸ ok a)
    | false => exact Or.inr ((same ▸ bit : d (b.key v) = false) ▸ ok b)
  · intro pairs
    let d := fun k => decide (∀ a : Site R P, a.key v = k → a.allows true)
    refine ⟨d,fun s => ?_⟩
    cases bit : d (s.key v) with
    | true => exact of_decide_eq_true bit s rfl
    | false =>
      apply Classical.byContradiction
      intro no
      have all : ∀ a : Site R P, a.key v = s.key v → a.allows true :=
        fun a same => (pairs a s same).resolve_right no
      exact Bool.noConfusion (bit.symm.trans (decide_eq_true all))

theorem sound_iff_exact (coherent : SourceTableReference.Coherent R) :
    Sound R P v d ↔ Exact R P v d := by
  constructor
  · intro ok s b
    exact ⟨fun why => coherent s.live (ok s) why,fun eq => eq ▸ ok s⟩
  · exact fun ok s => (ok s _).mpr rfl

def oracle (v : View K) (choose : K → Bool) : Oracle := fun r p n => choose (v r p n)

theorem sound_suffix (ok : Sound R P v d) (input : P A t)
    (pre : Trace (Fires R t) hs (refInit A t) r)
    (path : Trace (RefFire (oracle v d)) fs r u) : Trace (Fires R t) fs r u := by
  induction path generalizing hs with
  | nil => exact .nil
  | cons edge _ ih =>
    have strict := SourceTableSemantics.of_justified edge (R := R) (t := t) (by
      intro b bit
      exact SourceTableReference.recorded edge bit ▸
        (ok ⟨A,t,input,_,_,_,_,pre,SourcePrefixReplay.fan_active edge bit⟩))
    exact .cons strict (ih (pre.append (.cons strict .nil)))

private theorem suffix (ok : Exact R P v d) (input : P A t)
    (pre : Trace (Fires R t) hs (refInit A t) r) :
    Trace (RefFire (oracle v d)) fs r u ↔ Trace (Fires R t) fs r u := by
  constructor
  · exact sound_suffix (fun s => (ok s _).mpr rfl) input pre
  · intro path
    induction path generalizing hs with
    | nil => exact .nil
    | cons edge _ ih =>
      obtain ⟨_,native⟩ := edge.1
      exact .cons (SourcePrefixReplay.switch_step native (fun b bit =>
        (ok ⟨A,t,input,_,_,_,_,pre,SourcePrefixReplay.fan_active native bit⟩ b).mp (edge.2 b bit)))
        (ih (pre.append (.cons edge .nil)))

theorem last_edge {E : α → β → α → Prop} (h : Trace E (fs ++ [f]) s t) :
    ∃ r, E r f t := by
  induction fs generalizing s with
  | nil => cases h with | cons e tail => cases tail; exact ⟨_,e⟩
  | cons g gs ih => cases h with | cons _ tail => exact ih tail

theorem before (h : RefFire o r f u) : r = ⟨f.before,u.past.tail⟩ := by cases h; rfl

/-- Exact source decisions are equivalent to equality of *all native
    finite traces from compilation*, including their frames and endpoints.
    The reverse implication tests the two candidate patches at a waiting
    pair using the same source-justified prefix. -/
theorem exact_iff_traces : Exact R P v d ↔
    ∀ {A t}, P A t → ∀ fs u, Trace (RefFire (oracle v d)) fs (refInit A t) u ↔
      Trace (Fires R t) fs (refInit A t) u := by
  constructor
  · intro ok A t admitted fs u
    exact suffix ok admitted .nil
  · intro traces s b
    let o := oracle v d
    let m : Trace.Move := ⟨s.positive,s.negative,.dupPos,.dupNeg⟩
    have enabled : m ∈ First.moves s.state.net := (First.mem_moves ..).mpr s.live
    constructor
    · intro why
      have native := NativeCoverageTree.next_fire (o := fun _ _ _ => b) enabled
      have strict := SourceTableSemantics.of_justified native (R := R) (t := s.term) (by
        intro bit sel
        have eq : b = bit := Option.some.inj sel
        exact eq ▸ why)
      obtain ⟨r,last⟩ := last_edge ((traces s.allowed _ _).mpr (s.path.append (.cons strict .nil)))
      have same := (before last).trans (before native).symm
      cases same
      exact SourceTableReference.recorded last (show (frameOf _ _ _ _ _ _).action.pairing = some b from rfl)
    · intro chosen
      have native := NativeCoverageTree.next_fire (o := o) enabled
      have prefixRun := (traces s.allowed _ _).mpr s.path
      obtain ⟨r,last⟩ := last_edge ((traces s.allowed _ _).mp (prefixRun.append (.cons native .nil)))
      obtain ⟨_,raw⟩ := last.1
      have same := (before raw).trans (before native).symm
      cases same
      exact last.2 b (congrArg some chosen)

end S8S10.PortOrigin.SourceDecisionView
