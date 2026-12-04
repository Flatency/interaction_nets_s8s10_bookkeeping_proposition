import S8S10.PrunedNativeCoverage
import S8S10.PublicPrefixReplay
import S8S10.IncompatibleSourceWindows
import S8S10.AffinePlacements

namespace S8S10.PortOrigin.FiniteCoverageExample

open IncompatibleSourceWindows (source closed)
open NativeCoverageTree (Bounded Covered check gap)
open FrontCopyFanHistory (compareRequests)
open PublicPrefixReplay (Observers base)
open Schedule (Trace Steps)

theorem nonaffine : ¬ source.Affine := by
  simp [source,Term.Affine,Compiler.lexicalSites]

/-- Public source observers, with the empty scripts supplied to both
    spread-copy probes. No dynamic source search is appended to this lookup. -/
def observers : Observers := ⟨HistoryOracle.witness,fun _ => ⟨[],[]⟩,fun _ => ⟨[],[],[]⟩⟩

def allApp : RefState := refInit (fun _ => true) source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allApp_check : check (base observers) compareRequests 7 allApp = true := by decide +kernel

theorem allApp_coverage :
    Bounded compareRequests 7 allApp ∧ Covered (base observers) compareRequests allApp :=
  NativeCoverageTree.check_iff.mp allApp_check

/-- Replay the sibling-origin lookup with the known compilation as its seed.
    The enclosing tree supplies the active pair. -/
private def siblingAt (A : Placement) (t : Term) (r : RefState) (p n : Nat) :
    Option SpreadCopyMeeting.Site := do
  let g := compileRoot A t
  let fork := Compiler.CompiledForks.rootLookup A t
  let hist := SpreadCopyOrigins.history (SpreadCopyOrigins.initial g t fork) r.past
  let left ← SpreadCopyMeeting.Tip.get (hist p .dupPos) .binder
  let right ← SpreadCopyMeeting.Tip.get (hist n .dupNeg) .body
  let d ← fork left.leaf
  let cut := d.owner.dropLast
  let .app _ arg ← Source.subtermAt t cut | none
  let .lam b ← Source.subtermAt arg (left.obj.location.drop (cut.length+1)) | none
  let m : SpreadCopyMeeting.Site := ⟨left,right,d,arg,b⟩
  if SpreadCopyMeeting.Check g t fork m then some m else none

private theorem sibling_eq (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) : SpreadCopyMeeting.locate r p n = siblingAt A t r p n := by
  have src := RefState.source_of_steps ct pre
  have init := RefState.initialNet_of_steps pre
  have fork := funext (SourcePlacementRecovery.fork_of_steps ct pre)
  simp [SpreadCopyMeeting.locate,SpreadCopyOrigins.atNode,src,init,fork,live,siblingAt]
  repeat first | rfl | congr 1 | funext x | split <;> rfl

private def sibling (A : Placement) : SourcePrefixReplay.Lookup :=
  fun r p n => (siblingAt A source r p n).map (fun _ => true)

private theorem public_of_siblings (sites : Covered (sibling A) compareRequests (refInit A source)) :
    Covered (base observers) compareRequests (refInit A source) := by
  intro k r p n pre live
  obtain ⟨m,loc,_⟩ := Option.map_eq_some_iff.mp (sites pre live)
  have found := (sibling_eq closed pre live).trans loc
  have arm : SpreadCopyPairingSpec.query observers.ann observers.comm r p n = some true :=
    (SpreadCopyPairingSpec.query_iff closed pre).mpr (.inl ⟨rfl,by simp [found]⟩)
  have present : (base observers r p n).isSome = true := by
    simp [base,OmegaSocketSpec.query,arm]
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp present
  exact hit.trans (congrArg some (PublicPrefixReplay.sound observers closed pre live
    (by simp [SourcePrefixReplay.semantic,hit])).symm)

private def marking (root body arg : Bool) : Placement
  | [] => root
  | [.fn,.body] => body
  | [.arg] => arg
  | _ => false

private def audit (a b c : Bool) :=
  let A := marking a b c
  PrunedNativeCoverage.check (sibling A) 15 A source

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem m000 : audit false false false = true := by decide +kernel
private theorem m001 : audit false false true = true := by decide +kernel
private theorem m010 : audit false true false = true := by decide +kernel
private theorem m011 : audit false true true = true := by decide +kernel
private theorem m100 : audit true false false = true := by decide +kernel
private theorem m101 : audit true false true = true := by decide +kernel
private theorem m110 : audit true true false = true := by decide +kernel
private theorem m111 : audit true true true = true := by decide +kernel
end

private theorem markings_checked : ∀ a b c : Bool, audit a b c = true
  | false,false,false => m000
  | false,false,true => m001
  | false,true,false => m010
  | false,true,true => m011
  | true,false,false => m100
  | true,false,true => m101
  | true,true,false => m110
  | true,true,true => m111

theorem placement_coverage (A : Placement) :
    Bounded compareRequests 15 (refInit A source) ∧
      Covered (base observers) compareRequests (refInit A source) := by
  let B := marking (A []) (A [.fn,.body]) (A [.arg])
  have agrees : SourcePlacementRecovery.Agrees B A [] source := by
    simp [source,SourcePlacementRecovery.Agrees,B,marking]
  have same : refInit B source = refInit A source := by
    simp only [refInit,compileRoot,rootFragment,SourcePlacementRecovery.emit_eq source _ _ _ agrees]
  have checked : PrunedNativeCoverage.check (sibling B) 15 B source = true := markings_checked ..
  rw [PrunedNativeCoverage.check_eq closed] at checked
  obtain ⟨bound,rows⟩ := NativeCoverageTree.check_iff.mp checked
  exact same ▸ ⟨bound,public_of_siblings rows⟩

/-- This narrower lookup searches only the dynamic binder and frozen contact
    predicates. Four is an exhaustive source budget for this particular term. -/
def narrow : SourcePrefixReplay.Lookup := fun r p n => FanBindingSearch.answer r p n 4

set_option maxRecDepth 100000 in
private theorem found : (gap narrow compareRequests 5 allApp).isSome = true := by decide +kernel

def contact : RefState × Nat × Nat := (gap narrow compareRequests 5 allApp).get found

theorem narrow_gap : ∃ fs, Trace (RefFire compareRequests) fs allApp contact.1 ∧ fs.length = 4 ∧
    contact.2 = (10,11) ∧ HistoryOracle.LiveFan contact.1 10 11 ∧
    compareRequests contact.1 10 11 = true ∧
    OmegaSocketSpec.query observers.ann observers.comm contact.1 10 11 = some true ∧
    ∀ moves b, ¬ FanBindingSearch.Witness contact.1 10 11 moves b := by
  have hit : gap narrow compareRequests 5 allApp = some contact := (Option.some_get _).symm
  obtain ⟨fs,path,_,live,_⟩ := NativeCoverageTree.gap_sound hit
  have ids : contact.2 = (10,11) := by decide +kernel
  have len : fs.length = 4 := by
    have hist := congrArg List.length (FixedReference.past_of_trace path)
    have four : contact.1.past.length = 4 := by decide +kernel
    simpa [allApp,refInit,four,eq_comm] using hist
  refine ⟨fs,path,len,ids,?_,by decide +kernel,by decide +kernel,?_⟩
  · simpa only [congrArg Prod.fst ids,congrArg Prod.snd ids] using live
  · intro moves b w
    have src : contact.1.source? = some source := by decide +kernel
    obtain ⟨_,legal,_⟩ := (FanBindingSearch.witness_iff src).mp w
    have bound := SourceExhaustion.length_of_check (accept := fun _ => true)
      (by decide +kernel : FiniteSourceHistory.check _ 4 (FiniteSourceHistory.initial source) = true) legal
    have yes := FanBindingSearch.answer_iff.mpr ⟨moves,bound,w⟩
    have none : narrow contact.1 10 11 = none := by decide +kernel
    exact Option.noConfusion (none.symm.trans yes)

def siblingSite := (SpreadCopyMeeting.locate contact.1 10 11).get (by decide +kernel)

def siblingWindow :=
  (SpreadCopyDevelopment.expose siblingSite source [] [] [.arg] []).get (by decide +kernel)

/-- The argument's right child is the copied identity. At the root beta its
    two copies go to the function and argument sockets of x x. Decode all four
    physical cells against that substitution before selecting ANN. -/
theorem sibling_cells :
    SpreadCopyMeeting.locate contact.1 10 11 = some siblingSite ∧
    OmegaSocketCoverage.query contact.1 10 11 = none ∧
    ∃ u, FiniteSourceHistory.run (FiniteSourceHistory.initial source) [[]] = some u ∧
      (∀ i j, SpreadCopyDevelopment.targetTable siblingWindow (FrontCopyReplay.decode contact.1) u 10 11 i j =
        some (if i = j then [[if i then Branch.arg else .fn]] else [])) ∧
      BindingChoice.select (SpreadCopyDevelopment.targetTable siblingWindow
        (FrontCopyReplay.decode contact.1) u 10 11) = some true := by
  have hit : SpreadCopyMeeting.locate contact.1 10 11 = some siblingSite := (Option.some_get _).symm
  obtain ⟨_,path,_⟩ := narrow_gap
  obtain ⟨u,_,legal,table,choice⟩ := SpreadCopyDevelopment.observed closed path.steps hit siblingWindow
  have groups (i : Bool) : SpreadCopyDevelopment.groups siblingWindow i = [[if i then Branch.arg else .fn]] := by
    cases i <;> decide +kernel
  exact ⟨hit,by decide +kernel,u,legal,(fun i j => by rw [table,groups]),by simpa [groups] using choice⟩

end S8S10.PortOrigin.FiniteCoverageExample
