import S8S10.LastBranchSourceCoverage

namespace S8S10.PortOrigin.LastCopyBindingAgreement

open LastCopyEagerContact (cell witnesses Read extended extendedSearch extended_compatible)
open SourceBindingAgreement (binderTable)
open OnePrincipalCorrespondence (fanPrincipal)
open FrontCopyFanHistory (compareRequests)
open HistoryOracle (LiveFan)
open Schedule (Steps)

private theorem complete_cells (total : ∀ i j, (cell d c s i j).isSome = true) :
    cell d c s = fun i j => some (if i = j then witnesses d c i else []) := by
  funext i j
  obtain ⟨ws,h⟩ := Option.isSome_iff_exists.mp (total i j)
  exact h.trans (congrArg some (LastCopyEagerContact.cell_value h))

/-- Independent marked source scripts at an eager APP recover the same
    ordered variable/owner pairs, including both uses at a body return. -/
theorem eager_table (first : Read t r p n xs one) (second : extended t r p n ys two) :
    one = two := by
  obtain ⟨c,d,s,found,_,total,rfl⟩ := first
  rcases second with old | ⟨c',d',u,there,_,full,rfl⟩
  · exact (LastCopyEagerContact.prior_excluded found old).elim
  · cases Option.some.inj (found.symm.trans there)
    exact (complete_cells total).trans (complete_cells full).symm

theorem binders (live : LiveFan r p n) (first : extended t r p n xs one)
    (second : extended t r p n ys two) : binderTable one = binderTable two := by
  rcases first with old | fresh
  · rcases second with prior | app
    · exact funext fun i => funext fun j => SourceBindingAgreement.agreement rfl live live rfl rfl old prior i j
    · exact congrArg binderTable (eager_table app (.inl old)).symm
  · exact congrArg binderTable (eager_table fresh second)

/-- A single producing principal identifies the encounter across schedules.
    A source script that worked on the first remains a witness on the second.
    Other successful scripts there have the same ordered binder observations. -/
theorem transfer (ct : t.Closed)
    (l : Steps (RefStep compareRequests) k (refInit A t) r)
    (h : Steps (RefStep compareRequests) j (refInit A t) u)
    (left : LiveFan r p n) (right : LiveFan u a b)
    (first : fanPrincipal pol r p n = some tree) (second : fanPrincipal pol u a b = some tree)
    (read : extended t r p n xs one) :
    extended t u a b xs one ∧ ∀ ys two, extended t u a b ys two →
      binderTable one = binderTable two ∧ (Read t r p n xs one → one = two) := by
  obtain ⟨both,_⟩ := OnePrincipalCorrespondence.waiting ct l h left right first second
  have moved := extended_compatible.transport ct l h left right (both .pos) (both .neg) read
  refine ⟨moved,fun _ _ other => ⟨binders right moved other, fun eager => ?_⟩⟩
  exact eager_table (LastCopyEagerContact.compatible.transport ct l h left right (both .pos) (both .neg) eager) other

open LastCopyCollision (source closed)

/-- For every marking of the example and every waiting pair, construct the
    source script and the selected principal's producer tree. The script
    length bound applies only to the constructed witness. The second
    scheduler and its independently chosen source scripts are unrestricted. -/
theorem all_placements (A : Placement) (pol : Polarity)
    (pre : Steps (RefStep compareRequests) k (refInit A source) r) (live : LiveFan r p n) :
    ∃ xs one tree, xs.length ≤ 1 ∧ extended source r p n xs one ∧
      BindingChoice.select one = some (compareRequests r p n) ∧ fanPrincipal pol r p n = some tree ∧
      ∀ {j u a b}, Steps (RefStep compareRequests) j (refInit A source) u → LiveFan u a b →
        fanPrincipal pol u a b = some tree →
        extended source u a b xs one ∧ ∀ ys two, extended source u a b ys two →
          binderTable one = binderTable two ∧ (Read source r p n xs one → one = two) := by
  have hit := ((LastBranchSourceCoverage.coverage A).1 1).mpr (by decide) pre live
  obtain ⟨xs,one,len,read,pick⟩ := (extendedSearch.exact_iff closed pre).mp hit
  obtain ⟨key,found⟩ := Option.isSome_iff_exists.mp (extended_compatible.named closed pre read pick)
  obtain ⟨pos,neg⟩ := ProducerBindingTransport.key_iff.mp found
  have named : ∃ tree, fanPrincipal pol r p n = some tree := by
    cases pol with
    | pos => exact ⟨_,pos⟩
    | neg => exact ⟨_,neg⟩
  obtain ⟨tree,first⟩ := named
  exact ⟨xs,one,tree,len,read,pick,first,fun h right second => transfer closed pre h live right first second read⟩

open LocalFanPatch (lastBranch)
open GroupedReferenceProjection (charge)
open SourceTableSemantics (Fires)
open Schedule (Trace)

/-- Start with a charged physical fan firing. Recover its source window,
    actual successor and one producing principal. A second scheduler needs
    only the latter to compare independently reconstructed source bindings. -/
theorem physical (A : Placement) (pol : Polarity)
    (before : Trace (Fire (LocalFanPatch.machine lastBranch)) cs
      (graphOf ((LocalFanPatch.implementation lastBranch).initial A source)) g)
    (edge : Fire (LocalFanPatch.machine lastBranch) g c h) (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ fs r f u xs one tree, Trace (Fires extended source) fs (refInit A source) r ∧
      cs = fs.map charge ∧ graphOf (LocalFanPatch.decode lastBranch r) = g ∧
      Fires extended source r f u ∧ c = charge f ∧ graphOf (LocalFanPatch.decode lastBranch u) = h ∧
      xs.length ≤ 1 ∧ extended source r f.positiveId f.negativeId xs one ∧
      BindingChoice.select one = c.commit.bind Action.pairing ∧
      fanPrincipal pol r f.positiveId f.negativeId = some tree ∧
      ∀ {gs v a b}, Trace (Fires extended source) gs (refInit A source) v → LiveFan v a b →
        fanPrincipal pol v a b = some tree →
        extended source v a b xs one ∧ ∀ ys two, extended source v a b ys two →
          binderTable one = binderTable two ∧ (Read source r f.positiveId f.negativeId xs one → one = two) := by
  obtain ⟨fs,r,prior,fees,here⟩ := (LastBranchSourceCoverage.prefixes A cs g).mp before
  have pre := ((SourceTableSemantics.explained_iff extended_compatible closed (.nil (s := refInit A source))).mp prior).1
  obtain ⟨f,u,native,paid,target⟩ := LocalFanPatch.physical_step lastBranch
    (reference_compiled_wellFormed closed pre.steps) (here ▸ edge)
  have strict := SourceTableSemantics.of_justified native (R := extended) (t := source) (by
    intro d bit
    apply (LastBranchSourceCoverage.exact_at A
      ⟨A,source,⟨rfl,rfl⟩,fs,r,f.positiveId,f.negativeId,prior,SourcePrefixReplay.fan_active native bit⟩ d).mpr
    exact SourceTableReference.recorded native bit)
  obtain ⟨d,bit⟩ := Option.isSome_iff_exists.mp
    (show f.action.pairing.isSome = true by simpa [paid,charge] using fan)
  have live := SourcePrefixReplay.fan_active native bit
  obtain ⟨xs,one,tree,len,read,pick,first,others⟩ := all_placements A pol pre.steps live
  obtain ⟨_,_,window,answer⟩ := strict.2 d bit
  have same := extended_compatible.agrees closed pre.steps window answer
  refine ⟨fs,r,f,u,xs,one,tree,prior,fees,here,strict,paid,target,len,read,?_,first,?_⟩
  · simpa only [paid,charge,Option.bind_some,bit,same] using pick
  · intro gs v a b other
    exact others ((SourceTableSemantics.explained_iff extended_compatible closed (.nil (s := refInit A source))).mp other).1.steps

end S8S10.PortOrigin.LastCopyBindingAgreement
