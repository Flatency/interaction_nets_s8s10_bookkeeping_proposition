import S8S10.PrefixResultCertificate
import S8S10.NonAffineResultCertificate

namespace S8S10.PortOrigin.NonJoiningSourceCopies

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (run initial Reach reach_of_run run_append)
open IncompatibleSourceWindows (source witness closed)
open NonAffineIdentityReadback (identity)

private def branch (later : Bool) : Marked :=
  (run (initial source) (witness later)).get (by cases later <;> decide)

private theorem entered (i : Bool) : run (initial source) (witness i) = some (branch i) :=
  (Option.some_get _).symm

def binderCopies (u : Marked) := (RepeatedSource.markAt u []).map (·.copies.length)

private def terminalReport (later : Bool) (u : Marked) : Bool :=
  !u.erase.normal || (u.erase == identity &&
    (RepeatedSource.markAt u []).map (·.origin) == some [.arg,.arg] &&
    (RepeatedSource.markAt u [.body]).map (·.origin) == some [.arg,.arg,.body] &&
    (if later then binderCopies u == some 7 || binderCopies u == some 11 else binderCopies u == some 5))

private theorem checked (i : Bool) : FiniteSourceHistory.check (terminalReport i) 4 (branch i) = true := by
  cases i <;> decide +kernel

/-- Both paths retain the lexical owner and the same two original source
    addresses. The length of the copy history separates all their normal
    marked endpoints, including those reached by other orders in the tail. -/
theorem terminal_histories (leg : run (initial source) (witness i ++ ys) = some u)
    (nf : u.erase.normal = true) :
    u.erase = identity ∧
    (RepeatedSource.markAt u []).map (·.origin) = some [.arg,.arg] ∧
    (RepeatedSource.markAt u [.body]).map (·.origin) = some [.arg,.arg,.body] ∧
    (if i then binderCopies u = some 7 ∨ binderCopies u = some 11 else binderCopies u = some 5) := by
  have tail : run (branch i) ys = some u := by simpa [run_append,entered] using leg
  have ok := FiniteSourceHistory.check_sound (checked i) (reach_of_run tail)
  cases i <;> simpa [terminalReport,nf,and_assoc] using ok

/-- Neither prefix can acquire exactly the other's marked state at any
    subsequent time, even before the endpoints become beta normal. -/
theorem no_marked_join :
    ¬ ∃ left right u, run (initial source) (witness false ++ left) = some u ∧
      run (initial source) (witness true ++ right) = some u := by
  rintro ⟨ls,rs,u,left,right⟩
  have nf : (initial source).erase.NormalFormOf identity := by
    simpa only [FiniteSourceHistory.initial_erase] using NonAffineIdentityReadback.normalizes
  obtain ⟨tail,z,full,eq⟩ := SourceHistoryJoin.ends_at_normal left nf
  have rest : run u tail = some z := by simpa only [run_append,left,Option.bind_some] using full
  have first : run (initial source) (witness false ++ (ls ++ tail)) = some z := by
    simpa only [List.append_assoc] using full
  have second : run (initial source) (witness true ++ (rs ++ tail)) = some z := by
    rw [← List.append_assoc,run_append,right]
    exact rest
  have normal : z.erase.normal = true := eq ▸ nf.2
  have lo := (terminal_histories first normal).2.2.2
  have hi := (terminal_histories second normal).2.2.2
  simp_all

/-- For either incompatible prefix the very same all-schedule certificate
    budgets suffice, for every marking and every set of public observers. -/
theorem certificates (v : PublicPrefixReplay.Observers) (A : Placement) (i : Bool) :
    ∃ fuel ys, PrefixResultCertificate.search (fun _ _ _ => none) v 0 15 0 A source
      (witness i) fuel = some (ys,identity) :=
  (PrefixResultCertificate.exists_search_iff closed (entered i)).mpr
    ⟨_,NonAffineResultCertificate.certificate v A⟩

end S8S10.PortOrigin.NonJoiningSourceCopies
