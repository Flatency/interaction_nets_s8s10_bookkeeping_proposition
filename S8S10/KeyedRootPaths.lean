import S8S10.LampingNormalResult
import S8S10.KeyedTerminalNormal

namespace S8S10.PortOrigin.KeyedRootPaths

open Lamping
open LampingProjection (encode)
open LineageRootObservation (Cursor visit read)

variable {K : Type} [DecidableEq K] (g : Net Tag) (keys : Nat → Option K)

/-- Follow just one syntax address. A fan hop spends fuel without consuming
    a direction. A variable returns the binder index found by the real cursor. -/
def probe : Nat → Cursor K → Lambda.Path → Option AG.AccessShape
  | 0,_,_ => none
  | fuel+1,c,p =>
    match visit g keys c, p with
    | some (.hop u), _ => probe fuel u p
    | some (.var i), [] => some (.var i)
    | some (.lam _), [] => some .lam
    | some (.app ..), [] => some .app
    | some (.lam b), .body :: q => probe fuel b q
    | some (.app f _), .fn :: q => probe fuel f q
    | some (.app _ a), .arg :: q => probe fuel a q
    | _,_ => none

variable {g keys}

theorem probe_mono (hit : probe g keys k c p = some shape) (le : k ≤ m) :
    probe g keys m c p = some shape := by
  induction k generalizing m c p with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have bound := Nat.le_of_succ_le_succ le
    cases next : visit g keys c with
    | none => simp [probe,next] at hit
    | some v =>
      cases v <;> cases p with
      | nil => simp only [probe,next] at hit ⊢ <;> first | exact hit | exact ih hit bound
      | cons d p => cases d <;> simp only [probe,next] at hit ⊢ <;> first | exact hit | exact ih hit bound

/-- A complete read determines every query, including invalid addresses. -/
theorem probe_of_read (seen : read g keys k c = some t) (p : Lambda.Path) :
    probe g keys k c p = (Lambda.subtermAt (encode t) p).map AG.syntaxShape := by
  induction k generalizing c t p with
  | zero => contradiction
  | succ k ih =>
    cases next : visit g keys c with
    | none => simp [LineageRootObservation.read,next] at seen
    | some v =>
      cases v <;> simp only [LineageRootObservation.read,next] at seen
      case var i =>
        cases seen
        cases p with
        | nil => simp [probe,next,encode,Lambda.subtermAt,AG.syntaxShape]
        | cons d p => cases d <;> simp [probe,next,encode,Lambda.subtermAt]
      case lam b =>
        obtain ⟨u,body,rfl⟩ := Option.map_eq_some_iff.mp seen
        cases p with
        | nil => simp [probe,next,encode,Lambda.subtermAt,AG.syntaxShape]
        | cons d p => cases d <;> simp [probe,next,encode,Lambda.subtermAt,ih body]
      case app f a =>
        obtain ⟨u,fn,rest⟩ := Option.bind_eq_some_iff.mp seen
        obtain ⟨v,arg,rfl⟩ := Option.map_eq_some_iff.mp rest
        cases p with
        | nil => simp [probe,next,encode,Lambda.subtermAt,AG.syntaxShape]
        | cons d p => cases d <;> simp [probe,next,encode,Lambda.subtermAt,ih fn,ih arg]
      case hop u => simpa only [probe,next] using ih seen p

private theorem read_of_probes {g : Net Tag} {keys : Nat → Option K}
    (all : ∀ p sub, Lambda.subtermAt (encode t) p = some sub →
      probe g keys k c p = some (AG.syntaxShape sub)) : read g keys k c = some t := by
  induction k generalizing c t with
  | zero => have h := all [] (encode t) (by simp [Lambda.subtermAt]); contradiction
  | succ k ih =>
    have root := all [] (encode t) (by simp [Lambda.subtermAt])
    cases next : visit g keys c with
    | none => simp [probe,next] at root
    | some v =>
      cases v <;> simp only [LineageRootObservation.read,next]
      case var i =>
        cases t <;> simp_all [probe,encode,AG.syntaxShape]
      case lam b =>
        cases t with
        | var | app => simp [probe,next,encode,AG.syntaxShape] at root
        | lam t =>
          have body : read g keys k b = some t := ih fun p u found => by
            simpa only [probe,next] using all (.body::p) u found
          simp [body]
      case app f a =>
        cases t with
        | var | lam => simp [probe,next,encode,AG.syntaxShape] at root
        | app l r =>
          have fn : read g keys k f = some l := ih fun p u found => by
            simpa only [probe,next] using all (.fn::p) u found
          have arg : read g keys k a = some r := ih fun p u found => by
            simpa only [probe,next] using all (.arg::p) u found
          simp [fn,arg]
      case hop u =>
        exact ih fun p v found => by simpa only [probe,next] using all p v found

/-- Each path may have its own fuel. Finiteness of the syntax tree yields
    a common bound even when the underlying net has cycles. -/
theorem read_iff_paths {g : Net Tag} {keys : Nat → Option K} {c : Cursor K} (t : Term) :
    (∃ k, read g keys k c = some t) ↔ ∀ p sub, Lambda.subtermAt (encode t) p = some sub →
      ∃ k, probe g keys k c p = some (AG.syntaxShape sub) := by
  constructor
  · rintro ⟨k,seen⟩ p sub found
    exact ⟨k,by rw [probe_of_read seen,found]; rfl⟩
  · intro paths
    have bound (ps : List Lambda.Path) : ∃ k, ∀ p ∈ ps, ∀ sub,
        Lambda.subtermAt (encode t) p = some sub → probe g keys k c p = some (AG.syntaxShape sub) := by
      induction ps with
      | nil => exact ⟨0,by simp⟩
      | cons p ps ih =>
        obtain ⟨k,tail⟩ := ih
        cases found : Lambda.subtermAt (encode t) p with
        | none =>
          exact ⟨k,fun q mem sub h => (List.mem_cons.mp mem).elim
            (fun eq => by simp [eq,found] at h) (fun rest => tail q rest sub h)⟩
        | some node =>
          obtain ⟨j,head⟩ := paths p node found
          refine ⟨max j k,fun q mem sub h => ?_⟩
          rcases List.mem_cons.mp mem with rfl | rest
          · cases Option.some.inj (found.symm.trans h)
            exact probe_mono head (Nat.le_max_left ..)
          · exact probe_mono (tail q rest sub h) (Nat.le_max_right ..)
    obtain ⟨k,all⟩ := bound (Lambda.positions (encode t))
    exact ⟨k,read_of_probes fun p sub found =>
      all p ((Lambda.mem_positions _ _).mpr ⟨_,found⟩) sub found⟩

end S8S10.PortOrigin.KeyedRootPaths
