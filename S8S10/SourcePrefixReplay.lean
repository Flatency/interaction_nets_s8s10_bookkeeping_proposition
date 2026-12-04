import S8S10.FanBindingSearch
import S8S10.SourceCoverageTrace

namespace S8S10.PortOrigin.SourcePrefixReplay

open Schedule (Trace)

abbrev Lookup := RefState → Nat → Nat → Option Bool

def completeWith (q : Lookup) (fallback : Oracle) : Oracle := fun r p n =>
  (q r p n).getD (fallback r p n)

/-- Check each fan commitment in its own pre-state. Ordinary frames still
    enter the history used at subsequent crossings. -/
def accepts (q : Lookup) (past : List Frame) : List Frame → Bool
  | [] => true
  | f :: fs =>
    f.action.pairing.all (fun b => q ⟨f.before,past⟩ f.positiveId f.negativeId == some b) &&
      accepts q (f :: past) fs

theorem accepts_append (q : Lookup) (past xs ys : List Frame) :
    accepts q past (xs ++ ys) = (accepts q past xs && accepts q (xs.reverse ++ past) ys) := by
  induction xs generalizing past with
  | nil => simp [accepts]
  | cons f fs ih => simp [accepts,ih,Bool.and_assoc,List.append_assoc]

private theorem obligation (step : RefFire o r f u) (bit : f.action.pairing = some d) :
    o r f.positiveId f.negativeId = d := by
  cases step with
  | fire active patch =>
    simp only [frameOf,actionOf] at bit ⊢
    split at bit <;> cases bit <;> rfl

theorem fan_active (step : RefFire o r f u) (bit : f.action.pairing = some d) :
    HistoryOracle.LiveFan r f.positiveId f.negativeId := by
  cases step with
  | @fire i j a b rhs active patch =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan; exact active
    · simp [frameOf,actionOf,fan] at bit

theorem switch_step (step : RefFire o r f u)
    (agrees : ∀ b, f.action.pairing = some b → other r f.positiveId f.negativeId = b) :
    RefFire other r f u := by
  cases h : f.action.pairing with
  | none => exact FixedReference.switch_nonfan step h other
  | some b =>
    have eq := (agrees b h).trans (obligation step h).symm
    cases step with
    | fire active patch =>
      simp only [frameOf] at eq
      simpa only [frameOf,eq] using (RefFire.fire (oracle := other) active (eq.symm ▸ patch))

private theorem replay (path : Trace (RefFire o) fs r u) (ok : accepts q r.past fs = true)
    (fallback : Oracle) : Trace (RefFire (completeWith q fallback)) fs r u := by
  induction path with
  | nil => exact .nil
  | @cons r f v fs u edge tail ih =>
    have before : f.before = r.net := by cases edge; rfl
    have after_ : v.past = f :: r.past := by cases edge; rfl
    rw [accepts,before,← after_] at ok
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine .cons (switch_step edge ?_) (ih rest)
    intro d bit
    have hit : q r f.positiveId f.negativeId = some d := by simpa [bit] using head
    simp [completeWith,hit]

/-- Following the same frames under both constant defaults forces a source
    answer at every fan. This direction uses neither determinism of the
    scheduler nor uniqueness of the intermediate physical representatives. -/
private theorem forced (lo : Trace (RefFire (completeWith q (fun _ _ _ => false))) fs r v)
    (hi : Trace (RefFire (completeWith q (fun _ _ _ => true))) fs s w)
    (past : r.past = s.past) : accepts q r.past fs = true := by
  induction lo generalizing s with
  | nil => rfl
  | @cons r f t fs v low _ ih =>
    cases hi with
    | cons high tail =>
      rename_i next
      have left : f.before = r.net := by cases low; rfl
      have right : f.before = s.net := by cases high; rfl
      have same : r = s := by cases r; cases s; congr 1; exact left.symm.trans right
      subst s
      have lhist : t.past = f :: r.past := by cases low; rfl
      have rhist : next.past = f :: r.past := by cases high; rfl
      rw [accepts,left,← lhist,Bool.and_eq_true_iff]
      refine ⟨?_,ih tail (lhist.trans rhist.symm)⟩
      cases h : f.action.pairing with
      | none => rfl
      | some b =>
        have a := obligation low h
        have z := obligation high h
        cases hit : q r f.positiveId f.negativeId with
        | none => simp [completeWith,hit] at a z; simp_all
        | some d => simpa [completeWith,hit] using a

theorem accepts_iff (path : Trace (RefFire o) fs r u) :
    accepts q r.past fs = true ↔ ∀ fallback, Trace (RefFire (completeWith q fallback)) fs r u :=
  ⟨fun ok fallback => replay path ok fallback,
   fun all => forced (all (fun _ _ _ => false)) (all (fun _ _ _ => true)) rfl⟩

/-- The finite search returns an actual beta script. Other source
    recognizers can certify either ANN or COMM before this search. -/
def bounded (base : Lookup) (fuel : Nat) : Lookup := fun r p n =>
  base r p n <|> FanBindingSearch.answer r p n fuel

noncomputable def semantic (base : Lookup) : Lookup := fun r p n =>
  base r p n <|> FanBindingSearch.support r p n

theorem enlarge_hit (hit : bounded base k r p n = some d) (le : k ≤ l) :
    bounded base l r p n = some d := by
  cases h : base r p n with
  | some b => simpa [bounded,h] using hit
  | none =>
    simp only [bounded,h] at hit ⊢
    obtain ⟨moves,len,answer⟩ := FanBindingSearch.answer_iff.mp hit
    exact FanBindingSearch.answer_iff.mpr ⟨moves,Nat.le_trans len le,answer⟩

theorem enlarge (ok : accepts (bounded base k) past fs = true) (le : k ≤ l) :
    accepts (bounded base l) past fs = true := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih =>
    simp only [accepts,Bool.and_eq_true_iff] at ok ⊢
    refine ⟨?_,ih ok.2⟩
    cases h : f.action.pairing with
    | none => rfl
    | some b =>
      simpa only [Option.all_some,beq_iff_eq] using
        enlarge_hit (by simpa only [h,Option.all_some,beq_iff_eq] using ok.1) le

theorem finite_hit :
    semantic base r p n = some d ↔ ∃ k, ∀ l ≥ k, bounded base l r p n = some d := by
  cases h : base r p n with
  | some b =>
    simp [semantic,bounded,h]
    exact ⟨fun eq => ⟨0,fun _ _ => eq⟩,fun ⟨k,all⟩ => all k (Nat.le_refl _)⟩
  | none =>
    simp only [semantic,bounded,h]
    constructor
    · intro hit
      obtain ⟨moves,answer⟩ := FanBindingSearch.support_iff.mp hit
      exact ⟨moves.length,fun _ bound => FanBindingSearch.answer_iff.mpr ⟨moves,bound,answer⟩⟩
    · rintro ⟨k,hk⟩
      obtain ⟨moves,_,answer⟩ := FanBindingSearch.answer_iff.mp (hk k (Nat.le_refl _))
      exact FanBindingSearch.support_iff.mpr ⟨moves,answer⟩

/-- One uniform finite budget suffices for all fan crossings in a finite
    trace, although each may need a different source development. -/
theorem finite_prefix (base : Lookup) (past fs : List Frame) :
    accepts (semantic base) past fs = true ↔
      ∃ k, ∀ l ≥ k, accepts (bounded base l) past fs = true := by
  induction fs generalizing past with
  | nil => exact ⟨fun _ => ⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  | cons f fs ih =>
    simp only [accepts,Bool.and_eq_true_iff]
    cases bit : f.action.pairing with
    | none => simpa using ih (f :: past)
    | some b =>
      simp only [Option.all_some,beq_iff_eq]
      rw [finite_hit,ih]
      constructor
      · rintro ⟨⟨k,head⟩,⟨j,tail⟩⟩
        exact ⟨max k j,fun l h => ⟨head l (Nat.le_trans (Nat.le_max_left ..) h),
          tail l (Nat.le_trans (Nat.le_max_right ..) h)⟩⟩
      · rintro ⟨k,all⟩
        exact ⟨⟨k,fun l h => (all l h).1⟩,⟨k,fun l h => (all l h).2⟩⟩

open Schedule (Steps)
open FrontCopyFanHistory (compareRequests)

/-- For any sound partial lookup, all reachable fan pairs are covered
    precisely when every finite schedule has a finite source certificate.
    A waiting pair is tested by appending its own contraction to the prefix. -/
theorem coverage_iff_prefixes (q : Lookup) (A : Placement) (t : Term)
    (sound : ∀ {k r p n b}, Steps (RefStep compareRequests) k (refInit A t) r →
      HistoryOracle.LiveFan r p n → semantic q r p n = some b → compareRequests r p n = b) :
    (∀ {k r p n}, Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
      (semantic q r p n).isSome = true) ↔
    ∀ {fs u}, Trace (RefFire compareRequests) fs (refInit A t) u →
      ∃ m, accepts (bounded q m) [] fs = true := by
  constructor
  · intro covered fs u path
    have ok : accepts (semantic q) (refInit A t).past fs = true := by
      apply (accepts_iff path).mpr
      intro fallback
      apply OracleTransport.trace path (.nil : Steps (RefStep compareRequests) 0 _ _)
      intro k r pre p n live
      obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (covered pre live)
      simp [completeWith,hit,sound pre live hit]
    obtain ⟨m,all⟩ := (finite_prefix q [] fs).mp ok
    exact ⟨m,all m (Nat.le_refl _)⟩
  · intro all k r p n pre live
    obtain ⟨xs,path,_⟩ := pre.labels
    obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl (compareRequests r p n))
    have edge := RefFire.fire (oracle := compareRequests) live rule
    obtain ⟨m,ok⟩ := all (path.append (.cons edge .nil))
    have yes := (finite_prefix q [] _).mpr ⟨m,fun _ h => enlarge ok h⟩
    have late := (Bool.and_eq_true_iff.mp ((accepts_append ..) ▸ yes)).2
    have hist : r.past = xs.reverse ++ [] := FixedReference.past_of_trace path
    change ((semantic q ⟨r.net,xs.reverse ++ []⟩ p n == some (compareRequests r p n)) && true) = true at late
    have hit : semantic q r p n = some (compareRequests r p n) := by simpa [← hist] using late
    simp [hit]

end S8S10.PortOrigin.SourcePrefixReplay
