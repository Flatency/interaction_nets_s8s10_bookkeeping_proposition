import S8S10.UniqueSourceUse
import S8S10.SourceWordLength

namespace S8S10.PortOrigin.FirstBetaSocketLookup

open Source (Addr binderAt)
open Development (Mark Marked)
open FiniteSourceHistory (addresses initial run step)
open GroupedLambdaSockets (Shell accepts shells unique)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open SourceMarkWords (code words)

theorem accepts_single (bound : binderAt t use = some b) (short : actual.copies.length ≤ 1) :
    accepts t ⟨obj,[use]⟩ actual = true ↔ actual = ⟨obj,[use]⟩ := by
  constructor
  · intro test
    obtain ⟨orig,keep⟩ : obj = actual.origin ∧ GroupedLambdaSockets.fork t use actual.copies = true := by simpa [accepts] using test
    obtain ⟨_,_,eq⟩ := GroupedLambdaSockets.fork_iff.mp keep
    have inside : use ∈ actual.copies := by
      have m := eq.symm ▸ List.mem_cons_self (a := use) (l := [])
      exact of_decide_eq_true (List.mem_filter.mp m).2
    obtain ⟨o,trail⟩ := actual
    cases trail with
    | nil => contradiction
    | cons u us =>
      cases us with
      | cons => simp at short
      | nil => simp_all
  · rintro rfl; simp [accepts,UniqueSourceUse.own_fork bound]

/-- A finite port scan cannot emit two records for the same address. -/
theorem shells_nodup (s : Marked) (t : Term) (w : Mark) (region : Addr) : (shells t s w region).Nodup := by
  let f (a : Addr) : Option Shell := do
    guard (region.isPrefixOf a)
    let .lam m body ← subtree s a | none
    guard (accepts t w m)
    return (a,m,body)
  change ((addresses s).filterMap f).Nodup
  have first {q sh} (hit : f q = some sh) : sh.1 = q := by
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨obj,_,last⟩ := Option.bind_eq_some_iff.mp next
    cases obj <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp last
    cases eq; rfl
  exact (UniqueSourceUse.addresses_nodup s).filterMap f (fun _ _ diff _ h _ h' eq =>
    diff ((first h).symm.trans ((congrArg Prod.fst eq).trans (first h'))))

theorem lookup (ran : run (initial t) xs = some s) (cap : SourceWordLength.Cap 2 s)
    (bound : binderAt t use = some b) (atLambda : subtree s addr = some (.lam ⟨obj,[use]⟩ body))
    (prefix_ : region <+: addr) : unique t s ⟨obj,[use]⟩ region = some (addr,⟨obj,[use]⟩,body) := by
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
  have marked {p m z} (h : subtree s p = some (.lam m z)) : markAt s p = some m := by
    simpa using (DynamicBinderPorts.under h []).trans (show markAt (.lam m z) [] = some m from rfl)
  apply GroupedSocketDomain.unique_iff.mpr
  apply UniqueSourceUse.only_one (shells_nodup ..)
  · exact GroupedSocketDomain.shell_iff.mpr ⟨List.isPrefixOf_iff_prefix.mpr prefix_,atLambda,
      (accepts_single bound (by simp)).mpr rfl⟩
  · rintro ⟨p,m,z⟩ hit
    obtain ⟨_,sub,accept⟩ := GroupedSocketDomain.shell_iff.mp hit
    have small : m.copies.length ≤ 1 := by
      have lim := cap (code m) (SourceMarkWords.word_mem (marked sub))
      simp [code] at lim; omega
    obtain rfl := (accepts_single bound small).mp accept
    have eq := Option.some.inj ((SourceMarkWords.address_of_read free (marked sub)).symm.trans
      (SourceMarkWords.address_of_read free (marked atLambda)))
    subst p
    cases sub.symm.trans atLambda; rfl

theorem first (fire : step (initial t) cut = some s) (bound : binderAt t use = some b)
    (atLambda : subtree s addr = some (.lam ⟨obj,[use]⟩ body)) :
    unique t s ⟨obj,[use]⟩ [] = some (addr,⟨obj,[use]⟩,body) := by
  have ran : run (initial t) [cut] = some s := by simp [run,fire]
  exact lookup ran (SourceWordLength.one fire (SourceWordLength.start t)) bound atLambda List.nil_prefix

end S8S10.PortOrigin.FirstBetaSocketLookup
