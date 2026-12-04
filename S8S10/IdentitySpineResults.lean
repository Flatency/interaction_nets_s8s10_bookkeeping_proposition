import S8S10.IdentitySpineComposition
import S8S10.FanFreeResultSpec
import S8S10.IdentityOperandCells
import S8S10.ReplicaOperandStrictExample

namespace S8S10.IdentitySpineResults

open IdentitySpineComposition
open IdentitySpineDriver (spine)
open IdentityOperandTransport (FanFreeResult)
open PortOrigin
open IdentityOperandCells (Candidates mapCells report choice)
open IdentityOperandMarks (encode decode)
open OrdinaryPrefixFanWords (Admits)
open Schedule (Steps Trace Terminal MaximalRun)
open FrontCopyMachine (implementation)

def rootScript : Nat → List Source.Addr → List Source.Addr
  | 0, xs => xs
  | n+1, xs => [] :: rootScript n xs

def encodeRows : Nat → FanJointWitness.Cells → FanJointWitness.Cells
  | 0, rows => rows
  | n+1, rows => mapCells encode (encodeRows n rows)

theorem injective_rows (k : Nat) : Function.Injective (encodeRows k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih =>
    intro a b eq
    exact ih ((IdentityOperandCells.mapCells_decode _).symm.trans
      ((congrArg (mapCells decode) eq).trans (IdentityOperandCells.mapCells_decode _)))

/-- The physical fan-word language and the source lookup use independent
    constructions. The latter acts on ordered candidate occurrence lists.
    No equality of source tables or ANN/COMM decision is supplied. -/
theorem source_report (k : Nat) (t : Term) (xs : List Source.Addr) (ps : Candidates) :
    report (spine k t) (rootScript k xs) ps = (report t xs ps).map (encodeRows k) ∧
      choice (spine k t) (rootScript k xs) ps = choice t xs ps := by
  induction k with
  | zero => simp [spine,rootScript,encodeRows]
  | succ k ih =>
    change report (IdentityOperandMarks.applied _) ([] :: rootScript k xs) ps = _ ∧
      choice (IdentityOperandMarks.applied _) ([] :: rootScript k xs) ps = _
    rw [IdentityOperandCells.report_wrapped,IdentityOperandCells.choice_wrapped,ih.1,ih.2]
    exact ⟨by cases report t xs ps <;> rfl,rfl⟩

/-- A closed normal operand can contain arbitrarily branching binder forks.
    Mixed APP/LAPP wrappers add their exact number of beta and rotation steps. -/
theorem normal (k : Nat) (A : Placement) (ct : t.Closed) (nf : t.normal = true) :
    ∃ n ≤ 6 * (compileRoot (operandPlacement k A) t).nodes.length,
      FanFreeResult (graphOf (compileRoot A (spine k t))) t (k + rotations k A + n) ∧
      SourceTableDriverCriterion.DriverSound A (spine k t) := by
  obtain ⟨n,bound,base⟩ := IdentitySpineSeeds.normal ct nf (operandPlacement k A)
  have cert := prepend ct k A base
  rw [length] at cert
  exact ⟨_,bound,cert,FanFreeResultSpec.driver_sound (IdentitySpineDriver.closed ct k) cert
    ⟨reduces k t,nf⟩⟩

open ErasingIdentityPrefix (source)
open ReferenceExamples (idTerm)
open FrozenDiscardIdentity (cost)

/-- Arbitrarily many frozen identities surrounding a discard of an arbitrary
    closed operand. Garbage work and every applied identity are counted. -/
theorem discard (ct : t.Closed) (k : Nat) :
    let src := spine k (source t)
    let sz := 2*k + cost t
    (∀ R, SourceTableReference.Covered R allLAPP src) ∧
    SourceTableDriverCriterion.DriverSound allLAPP src ∧
    ∃ h, Steps (RunStep implementation) sz
      (start implementation allLAPP src (IdentitySpineDriver.closed (ErasingIdentityPrefix.closed ct) k)) h ∧
      Terminal (RunStep implementation) h ∧
      (∀ out, MaximalRun (RunStep implementation)
        (start implementation allLAPP src (IdentitySpineDriver.closed (ErasingIdentityPrefix.closed ct) k)) out →
        out = some (sz,h)) ∧
      (∀ v, AmbientCopySpec.physical h.val v ↔ v = idTerm) ∧
      ∀ {cs z}, Trace (LiveFire implementation) cs
          (start implementation allLAPP src (IdentitySpineDriver.closed (ErasingIdentityPrefix.closed ct) k)) z →
        Terminal (RunStep implementation) z → Cost.work (managerCount (implementation.initial allLAPP src)) cs = sz := by
  have child := ErasingIdentityPrefix.closed ct
  have closed := IdentitySpineDriver.closed child k
  have base := IdentitySpineSeeds.discard ct
  have cert := prepend child k allLAPP ((frozen k).1.symm ▸ base)
  rw [(frozen k).2] at cert
  have nf := (source_nf k).mpr (FrozenDiscardIdentity.all_schedules ct).1
  obtain ⟨h,path,stop,_,obs,all,paid⟩ := FanFreeResultSpec.all_schedules closed cert
  exact ⟨FanFreeResultSpec.covered closed cert,FanFreeResultSpec.driver_sound closed cert nf,
    h,path,stop,all,obs,paid⟩

/-- The six actual choices in the checked T D prefix remain a structural
    trace of every frozen wrapper, even though none of these terms has a NF. -/
theorem divergent_words (k : Nat) :
    (∀ v, ¬ (spine k GroupedOperandExample.source).NormalFormOf v) ∧
    Admits (compiled allLAPP _ (IdentitySpineDriver.closed GroupedOperandExample.closed k))
      [false,true,true,false,true,true] := by
  have closed := GroupedOperandExample.closed
  have strict := ReplicaOperandStrictExample.twenty.1
  have path := ((SourceTableSemantics.explained_iff ReplicaOperandMachine.compatible closed
    (.nil (s := refInit allLAPP GroupedOperandExample.source))).mp strict).1
  refine ⟨fun v nf => ReplicaStrictExample.no_normal_form v ((source_nf k).mp nf),(words k allLAPP closed).mpr ?_⟩
  rw [(frozen k).1]
  apply (OrdinaryPrefixFanWords.native_iff (compileRoot_wellFormed allLAPP _ closed)).mpr
  exact ⟨_,_,_,path,by simpa only [OrdinaryPrefixFanWords.word,List.filterMap_map] using ReplicaPublicExample.twenty.2.1⟩

end S8S10.IdentitySpineResults
