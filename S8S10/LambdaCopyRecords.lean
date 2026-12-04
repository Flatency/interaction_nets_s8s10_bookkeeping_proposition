import S8S10.IdentityForkPhysicalPorts
import S8S10.ForkChainLabels
import S8S10.LambdaCopyAncestry

namespace S8S10.PortOrigin.LambdaCopyRecords

open FrontCopyReplay (records)
open LambdaCopyAncestry (NativeAncestry Away)
open GroupedRequestOrigins (Label localNewborn)
open GroupedRequestMachine (seed rootRequest)
open ForkChainLabels (foldCopies lamPatch)
open Compiler.CompiledForks (rootLookup)

private theorem initial_records (closed : t.Closed) :
    records (refInit A t) = seed A t := by
  rw [records, FrontCopySeed.seed_eq (r := refInit A t) rfl closed]
  rfl

/-- A lexical fork that has survived every earlier firing still carries its
    original compiler request, even after unrelated allocations. -/
theorem fork_record (closed : t.Closed) (run : Schedule.Trace (RefFire o) fs (refInit A t) s)
    (forkMem : (n, Tag.dupNeg) ∈ (compileRoot A t).nodes)
    (untouched : ∀ f ∈ s.past, Away n f) :
    records s n .dupNeg = (rootRequest A t n).map Label.fork := by
  have hist : s.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace run
  have kept := (IdentityForkPhysicalPorts.retained run forkMem (fun e he =>
    untouched e (hist ▸ List.mem_reverse.mpr he))).2
  rw [initial_records closed] at kept
  exact kept

/-- All four allocated slots use the actual two input records and native RHS. -/
theorem spread_record (edge : RefFire o s f u) (lam : f.action.positive = .lam)
    (dup : f.action.negative = .dupNeg) (slot : Nat) (tag : Tag) :
    records u (f.before.nextId + slot) tag =
      localNewborn .lam .dupNeg (records s f.positiveId .lam) (records s f.negativeId .dupNeg)
        lamPatch slot := by
  rw [IdentityForkPhysicalPorts.records_next edge]
  have fresh : ¬ f.before.nextId + slot < f.before.nextId := by omega
  simp [FrontCopyReplay.advance, fresh, lam, dup, IdentityNativeMeeting.native_patch,
    FrontCopyMachine.newborn]
  rfl

private theorem traced {start : RefState} (a : NativeAncestry o start fs s n root choices) :
    Schedule.Trace (RefFire o) fs start s := by
  induction a with
  | initial => exact .nil
  | retain pre edge _ ih | spread pre edge _ _ _ _ ih => exact ih.append (.cons edge .nil)

private theorem fold_append (xs ys : List (Nat × Bool)) (rec : Option Label) :
    foldCopies A t (xs ++ ys) rec = foldCopies A t ys (foldCopies A t xs rec) := by
  induction xs generalizing rec with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- A copied lambda's replay record is the chronological fold of its actual
    native birth slots, starting with the original lambda's compiler record. -/
theorem ancestry_record (closed : t.Closed)
    (a : NativeAncestry o (refInit A t) fs s n root chain)
    (original : ∀ z ∈ chain, (z.1, Tag.dupNeg) ∈ (compileRoot A t).nodes) :
    records s n .lam = foldCopies A t chain (seed A t root .lam) := by
  induction a with
  | initial live => rw [initial_records closed]; rfl
  | retain pre edge apart ih =>
    have kept := IdentityForkPhysicalPorts.retained (.cons edge .nil) pre.live
      (fun e h => (List.mem_singleton.mp h) ▸ apart)
    exact kept.2.trans (ih original)
  | @spread fs s root chain f u pre edge lam dup untouched b ih =>
    have fan := fork_record closed (traced pre) (original (f.negativeId,b) (by simp)) untouched
    have parent := ih (fun z hz => original z (List.mem_append_left _ hz))
    rw [spread_record edge lam dup, fan, parent, fold_append]
    rfl

/-- On an identified compiler-tree path the lambda record is determined by
    the original object's source location and the selected branches alone. -/
theorem linked_record (closed : t.Closed)
    (a : NativeAncestry o (refInit A t) fs s n root chain)
    (linked : CompilerForkPath.linked (compileRoot A t) (rootLookup A t) chain last = true)
    (location : (syntaxLocations (compileRoot A t) [] (.port 0 0) t).lookup (.lambda root) = some object) :
    records s n .lam = foldCopies A t chain (some (.syntax (.source object))) := by
  obtain ⟨leaf, hit⟩ := CompilerForkPath.linked_last linked
  have original : ∀ z ∈ chain, (z.1, Tag.dupNeg) ∈ (compileRoot A t).nodes := by
    rintro ⟨id, b⟩ mem
    obtain ⟨d, found, _, _⟩ := CompilerForkPath.linked_ancestor linked hit mem
    exact (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨d, found⟩)
  rw [ancestry_record closed a original, (IdentityForkPhysicalPorts.seed_lam location).2]

end S8S10.PortOrigin.LambdaCopyRecords
