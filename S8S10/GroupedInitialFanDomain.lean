import S8S10.GroupedRequestMachine

namespace S8S10.PortOrigin.GroupedInitialFanDomain

open Compiler
open GroupedRequestOrigins (Label)
open GroupedRequestMachine (Record init seed decorate rootRequest rootRequest_domain)

private def NoPositive (s : Builder) := ∀ n, (n,Tag.dupPos) ∉ s.nodes

private theorem NoPositive.cell (clean : NoPositive s) (safe : tag ≠ .dupPos) :
    NoPositive (s.cell tag) := by
  intro n mem
  rcases List.mem_cons.mp mem with eq | tail
  · exact safe (congrArg Prod.snd eq).symm
  · exact clean n tail

private theorem bindTreeAux_clean (s : Builder) (clean : NoPositive s)
    (budget : Nat) (dest : Endpoint) (uses : List Endpoint) (fits : uses.length ≤ budget) :
    NoPositive (bindTreeAux budget s dest uses fits) := by
  induction budget generalizing s dest uses with
  | zero =>
    have empty : uses = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    subst uses
    exact clean.cell (by decide : Tag.eraNeg ≠ .dupPos)
  | succ fuel ih =>
    cases uses with
    | nil => exact clean.cell (by decide : Tag.eraNeg ≠ .dupPos)
    | cons a tail =>
      cases tail with
      | nil => exact clean
      | cons b rest =>
        simp only [bindTreeAux]
        apply ih
        apply ih
        exact clean.cell (by decide : Tag.dupNeg ≠ .dupPos)

private theorem emit_clean (A : Placement) (t : Term) (path : List Branch) (dest : Endpoint)
    (s : Builder) (clean : NoPositive s) : NoPositive (emit A path dest s t).1 := by
  induction t generalizing path dest s with
  | var => exact clean
  | lam b ih =>
    simp only [emit,bindTree]
    apply bindTreeAux_clean
    apply ih
    exact clean.cell (by decide : Tag.lam ≠ .dupPos)
  | app f a left right =>
    simp only [emit]
    apply right
    apply left
    apply clean.cell
    split <;> decide

/-- The compiler creates only negative fans, for every placement and every
    source, including those with unresolved free occurrences. -/
theorem compile_no_dupPos (A : Placement) (t : Term) (id : Nat) :
    (id,.dupPos) ∉ (compileRoot A t).nodes := by
  intro live
  have clean : NoPositive ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ := by
    intro n; simp
  exact emit_clean A t [] (.port 0 0) _ clean id (List.mem_reverse.mp live)

/-- Every fan record in the initialized physical net resolves to a request. -/
theorem init_fan_request {A : Placement} {t : Term} {id : Nat} {tag : Tag} {record : Record}
    (live : (id,.core tag record) ∈ (init A t).nodes) (fan : tag = .dupPos ∨ tag = .dupNeg) :
    (record.bind Label.request).isSome := by
  obtain ⟨⟨n,a⟩,mem,eq⟩ := List.mem_map.mp live
  cases eq
  rcases fan with rfl | rfl
  · exact (compile_no_dupPos A t id mem).elim
  · obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp ((rootRequest_domain A t id).mpr mem)
    simp [seed,found,Label.request]

end S8S10.PortOrigin.GroupedInitialFanDomain
