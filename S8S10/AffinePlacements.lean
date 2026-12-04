import S8S10.AffineSchedules

namespace S8S10.AffinePlacements

open Schedule
open PortOrigin.SourcePlacementRecovery (Agrees)

/-- Application occurrences in the same root-to-leaf address convention
    used by the compiler's placement argument. -/
def appPaths (path : List Branch) : Term → List (List Branch)
  | .var _ => []
  | .lam b => appPaths (path ++ [.body]) b
  | .app f a => path :: (appPaths (path ++ [.fn]) f ++ appPaths (path ++ [.arg]) a)

private def subsets : List α → List (List α)
  | [] => [[]]
  | x::xs => let rest := subsets xs; rest ++ rest.map (x :: ·)

private theorem filter_mem (keep : α → Bool) (xs : List α) : xs.filter keep ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    cases h : keep x with
    | false => exact List.mem_append_left _ (by simpa [List.filter,h] using ih)
    | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,by simp [List.filter,h]⟩)

def markings (t : Term) := subsets (appPaths [] t)

def place (marked : List (List Branch)) : Placement := fun path => decide (path ∈ marked)

theorem markings_length (t : Term) : (markings t).length = 2 ^ (appPaths [] t).length := by
  have count (xs : List (List Branch)) : (subsets xs).length = 2 ^ xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]
  exact count _

private theorem agrees_of_paths {A B : Placement} (t : Term) (path : List Branch)
    (eq : ∀ p ∈ appPaths path t, A p = B p) : Agrees A B path t := by
  induction t generalizing path with
  | var => trivial
  | lam _ ih => exact ih _ eq
  | app f a hf ha =>
    exact ⟨eq _ (.head _),hf _ (fun p h => eq p (.tail _ (List.mem_append_left _ h))),
      ha _ (fun p h => eq p (.tail _ (List.mem_append_right _ h)))⟩

/-- Even a placement that assigns arbitrary values to nonexistent paths
    produces the same labeled net as an enumerated marking. -/
theorem filtered_marking (t : Term) (A : Placement) :
    let m := (appPaths [] t).filter A
    m ∈ markings t ∧ compileRoot (place m) t = compileRoot A t := by
  let paths := appPaths [] t
  refine ⟨filter_mem A paths,?_⟩
  have same : Agrees (place (paths.filter A)) A [] t := by
    apply agrees_of_paths
    intro p hp
    change p ∈ paths at hp
    simp [place,hp]
  change compileRoot (place (paths.filter A)) t = compileRoot A t
  simp only [compileRoot,rootFragment,PortOrigin.SourcePlacementRecovery.emit_eq t _ _ _ same]

theorem covers (t : Term) (A : Placement) :
    ∃ m ∈ markings t, compileRoot (place m) t = compileRoot A t :=
  ⟨_,filtered_marking t A⟩

def check (t : Term) : Bool := (markings t).all (fun marked => AffineSchedules.check (place marked) t)

theorem check_iff_placements (t : Term) :
    check t = true ↔ ∀ A, AffineSchedules.check A t = true := by
  constructor
  · intro allMarks A
    obtain ⟨m,member,eq⟩ := covers t A
    have ok := List.all_eq_true.mp allMarks m member
    simpa only [AffineSchedules.check,AffineSchedules.finish,refInit,eq] using ok
  · intro allPlacements
    exact List.all_eq_true.mpr fun m _ => allPlacements (place m)

theorem check_iff (closed : t.Closed) (aff : t.Affine) :
    check t = true ↔ ∀ A o out, MaximalRun (RefStep o) (refInit A t) out →
      ∃ n u v, out = some (n,u) ∧ PortOrigin.FrontCopyTerminal.fanObservation.denotes u v ∧ t.NormalFormOf v := by
  simp only [check_iff_placements,AffineSchedules.check_iff closed aff]

theorem physical_iff (closed : t.Closed) (aff : t.Affine) :
    check t = true ↔ ∀ A out, MaximalRun (RunStep PortOrigin.FrontCopyMachine.implementation)
      (start PortOrigin.FrontCopyMachine.implementation A t closed) out →
      ∃ n h v, out = some (n,h) ∧ PortOrigin.RetainedRoot.physical h.val v ∧ t.NormalFormOf v := by
  rw [check_iff_placements]
  constructor
  · intro allPlacements A out run
    obtain ⟨n,_,h,_,_,outcome,reads⟩ := AffineSchedules.physical closed aff A
    obtain ⟨v,root,nf⟩ := reads.mp (allPlacements A)
    exact ⟨n,h,v,outcome out run,root,nf⟩
  · intro complete A
    obtain ⟨n,_,h,path,stop,_,reads⟩ := AffineSchedules.physical closed aff A
    obtain ⟨_,_,v,eq,root,nf⟩ := complete A _ (.finite path stop)
    cases eq
    exact reads.mpr ⟨v,root,nf⟩

/-- The outer function retains its first argument. Its second argument
    contains two nested beta redexes, both on the erased branch. -/
def erasingExample : Term :=
  let identity := Term.lam (.var 0)
  .app (.app (.lam (.lam (.var 1))) identity) (.app identity (.app identity identity))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem erasing_all_markings :
    erasingExample.Closed ∧ erasingExample.Affine ∧ (markings erasingExample).length = 16 ∧
    erasingExample.NormalFormOf (.lam (.var 0)) ∧ check erasingExample = true := by
  refine ⟨by simp [erasingExample,Term.Closed,Term.Scoped],?_,by decide,
    Term.normalizeFor_sound (fuel := 4) (by decide),by decide +kernel⟩
  simp [erasingExample,Term.Affine,Compiler.lexicalSites]

end S8S10.AffinePlacements
