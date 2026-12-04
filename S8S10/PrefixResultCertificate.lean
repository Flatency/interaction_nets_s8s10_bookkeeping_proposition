import S8S10.TraceSourceJoin
import S8S10.AmbientResultCertificate

namespace S8S10.PortOrigin.PrefixResultCertificate

open Source (Addr)
open FiniteSourceHistory (run initial run_append findScript)
open AmbientResultCertificate (certify verify readAt)
open FrontCopyFanHistory (compareRequests)
open SourcePrefixReplay (Lookup)
open PublicPrefixReplay (Observers)

/-- Keep the supplied source prefix. Search the remaining source beta steps
    for the actual terminal readback, returning the suffix for independent replay. -/
def search (q : Lookup) (v : Observers) (src native depth : Nat) (A : Placement) (t : Term)
    (xs : List Addr) (fuel : Nat) : Option (List Addr × Term) := do
  guard (FinitePublicCoverage.audit q v src native A t)
  let r ← ReferenceDriver.finish? compareRequests native (refInit A t)
  let w ← readAt r depth
  guard w.normal
  let u ← run (initial t) xs
  let ys ← findScript (fun z => z.erase == w) fuel u
  return (ys,w)

private theorem certify_iff (ct : t.Closed) : certify q v m n d ps A t = some w ↔
    FinitePublicCoverage.audit q v m n A t = true ∧
    (∃ r, ReferenceDriver.finish? compareRequests n (refInit A t) = some r ∧ readAt r d = some w) ∧
    (∃ u, run (initial t) ps = some u ∧ u.erase = w) ∧ w.normal = true := by
  cases check : FinitePublicCoverage.audit q v m n A t with
  | false => simp [certify,check,guard,failure]
  | true =>
    cases done_ : ReferenceDriver.finish? compareRequests n (refInit A t) with
    | none => simp [certify,check,done_,guard]
    | some r =>
      obtain ⟨⟨_,_,path⟩,halt⟩ := ReferenceDriver.sound done_
      simp [certify,check,done_,guard,AmbientResultCertificate.verify_iff (RefState.source_of_steps ct path),
        (ReferenceCertificate.stopped_iff compareRequests r).mpr halt]
      grind

theorem search_sound (ct : t.Closed) (hit : search q v m n d A t xs fuel = some (ys,w)) :
    ys.length ≤ fuel ∧ certify q v m n d (xs ++ ys) A t = some w := by
  cases audit : FinitePublicCoverage.audit q v m n A t with
  | false => simp [search,audit,guard,failure] at hit
  | true =>
    obtain ⟨r,done_,rest⟩ := Option.bind_eq_some_iff.mp (by simpa [search,audit,guard] using hit)
    obtain ⟨z,read,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases norm : z.normal with
    | false => simp [norm,failure] at rest
    | true =>
      obtain ⟨u,pre,rest⟩ := Option.bind_eq_some_iff.mp (by simpa [norm,guard] using rest)
      obtain ⟨suffix,found,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨bound,end_,tail,erase⟩ := FiniteSourceHistory.findScript_sound found
      exact ⟨bound,(certify_iff ct).mpr ⟨audit,⟨r,done_,read⟩,
        ⟨end_,by simp [run_append,pre,tail],by simpa using erase⟩,norm⟩⟩

/-- The source budget counts only contractions after the prescribed prefix. -/
theorem search_iff (ct : t.Closed) :
    (∃ ys, search q v m n d A t xs fuel = some (ys,w)) ↔
      ∃ ys, ys.length ≤ fuel ∧ certify q v m n d (xs ++ ys) A t = some w := by
  constructor
  · rintro ⟨ys,hit⟩
    exact ⟨ys,search_sound ct hit⟩
  · rintro ⟨ys,len,cert⟩
    obtain ⟨audit,⟨r,done_,read⟩,⟨end_,path,erase⟩,norm⟩ := (certify_iff ct).mp cert
    rw [run_append] at path
    obtain ⟨u,pre,tail⟩ := Option.bind_eq_some_iff.mp path
    obtain ⟨other,found⟩ := Option.isSome_iff_exists.mp
      (FiniteSourceHistory.findScript_complete (test := fun z => z.erase == w) len tail (by simp [erase]))
    exact ⟨other,by simp [search,audit,done_,read,norm,pre,found,guard]⟩

/-- Changing the prescribed legal source history preserves existence of a
    certificate at the same native, fan-search and terminal-read budgets. -/
theorem exists_search_iff (ct : t.Closed) (pre : run (initial t) xs = some u) :
    (∃ fuel ys, search q v m n d A t xs fuel = some (ys,w)) ↔
      ∃ ps, certify q v m n d ps A t = some w := by
  constructor
  · rintro ⟨fuel,ys,found⟩
    exact ⟨_,(search_sound ct found).2⟩
  · rintro ⟨ps,cert⟩
    obtain ⟨audit,reads,⟨end_,legal,erase⟩,norm⟩ := (certify_iff ct).mp cert
    have nf : (initial t).erase.NormalFormOf w := ⟨erase ▸ (FiniteSourceHistory.reach_of_run legal).erase,norm⟩
    obtain ⟨ys,z,path,eq⟩ := SourceHistoryJoin.ends_at_normal pre nf
    exact ⟨ys.length,(search_iff ct).mpr ⟨ys,Nat.le_refl _,(certify_iff ct).mpr
      ⟨audit,reads,⟨z,path,eq⟩,norm⟩⟩⟩

/-- For a terminal with a checked result, every crossing still requiring
    source search can be witnessed on a script that verifies that same
    terminal at the given read depth. Different crossings may use different
    scripts. The supplied result certificate handles a trace with no fans. -/
theorem verified_trace_iff (sound : SourceWindowExtension.Sound q) (ct : t.Closed)
    (pre : Schedule.Steps (RefStep compareRequests) k (refInit A t) r)
    (tr : Schedule.Trace (RefFire compareRequests) fs r z) (result : verify z d ps = some w) :
    (∀ rem, Schedule.Trace (RefFire (SourceWindowExtension.reference q v rem)) fs r z) ↔
      ∀ c ∈ TraceSourceJoin.contacts r.past fs,
        SourceWindowExtension.base q v c.state c.positive c.negative = some c.answer ∨
        (SourceWindowExtension.base q v c.state c.positive c.negative = none ∧
          ∃ xs, c.seen xs ∧ verify z d xs = some w) := by
  obtain ⟨_,earlier,_⟩ := pre.labels
  have src := RefState.source_of_steps ct (earlier.append tr).steps
  obtain ⟨stop,read,end_,leg,erase,norm⟩ := (AmbientResultCertificate.verify_iff src).mp result
  have nf : (initial t).erase.NormalFormOf w := ⟨erase ▸ (FiniteSourceHistory.reach_of_run leg).erase,norm⟩
  rw [TraceSourceJoin.replay_iff sound ct pre tr]
  constructor
  · rintro ⟨_,_,covered⟩ c mem
    rcases covered c mem with old | ⟨miss,xs,u,path,_,seen⟩
    · exact Or.inl old
    · obtain ⟨tail,z',extended,eq⟩ := SourceHistoryJoin.ends_at_normal path nf
      exact Or.inr ⟨miss,xs ++ tail,FanBindingPrefix.retained (TraceSourceJoin.source_at ct pre tr c mem) extended seen,
        (AmbientResultCertificate.verify_iff src).mpr ⟨stop,read,z',extended,eq,norm⟩⟩
  · intro covered
    refine ⟨w,by simpa only [FiniteSourceHistory.initial_erase] using nf.1,fun c mem => ?_⟩
    rcases covered c mem with old | ⟨miss,xs,seen,hit⟩
    · exact Or.inl old
    · obtain ⟨_,_,u,path,eq,_⟩ := (AmbientResultCertificate.verify_iff src).mp hit
      exact Or.inr ⟨miss,xs,u,path,eq,seen⟩

end S8S10.PortOrigin.PrefixResultCertificate
