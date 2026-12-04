import S8S10.LampingContactTransport
import S8S10.SpreadCopyOmega

namespace S8S10.PortOrigin.NestedLampingFamily

open Lamping
open Source (Addr)
open FiniteSourceHistory (step run initial)
open LampingProjection (encode direction address FamilyAccess familyAt)
open LampingResidualOrigins (wire)
open ReferenceExamples (dupTerm omega)

/-- D = λa.a a, C = λz.D z. After the two head steps of D C, the
    original redex D z occurs both at the root and inside its argument. -/
def callee : Term := .lam (.app dupTerm (.var 0))
def source : Term := .app dupTerm callee
theorem source_closed : source.Closed := by simp [source,callee,dupTerm,Term.Closed,Term.Scoped]
def middle := (run (initial source) [[],[]]).get (by decide)
def inner : Addr := [.arg,.body]
def members : List Lambda.Path := [[],inner.map direction]
private def target := (Lambda.Marked.mark members (encode middle.erase)).dev.erase

theorem diverges (v : Term) : ¬ source.NormalFormOf v := by
  intro nf
  have reduces : source.Reduces omega :=
    .step (.arg (.body (.contract (.app (.var 0) (.var 0)) (.var 0)))) (.refl _)
  obtain ⟨z,left,right⟩ := reduces.confluent nf.1
  obtain rfl := SourceHistoryContext.omega_reduces left
  cases right with
  | refl => exact SpreadCopyOmega.no_nf _ ⟨.refl _,nf.2⟩
  | step first _ => exact (Term.normal_iff_no_beta _).mp nf.2 _ first

private def middle₁ := (step (initial source) []).get (by decide)
private theorem first : Lambda.BetaAt (encode source) [] (encode middle₁.erase) := ⟨_,_,rfl,rfl⟩
private theorem second : Lambda.BetaAt (encode middle₁.erase) [] (encode middle.erase) := ⟨_,_,rfl,rfl⟩
private def one := Lambda.ParallelHistory.single (Lambda.singleContraction first)
private def past := one.append (.single (Lambda.singleContraction second))

private theorem complete : Lambda.CompleteDerivation past := by
  apply Lambda.CompleteDerivation.step (.step (.nil _) (LampingProjection.initial_family first))
  let r : Lambda.RedexOcc (encode middle₁.erase) := ⟨[],second.redex⟩
  obtain ⟨members₁,atR,valid,same⟩ := LampingProjection.familyAt_spec one r
  have singleton : familyAt (encode source) one.derivation.paths r.val = some [[]] := by decide
  cases Option.some.inj (atR.symm.trans singleton)
  exact ⟨fun p mem => (Lambda.mem_redexPositions _ _).mp (valid p mem),r,by simp [r],same⟩

theorem nested_fibre : familyAt (encode source) [[],[]] [] = some members ∧
    ¬ LampingFamilyWindow.Isolated members [] [] ∧ ¬ LampingFamilyWindow.Isolated members inner inner := by decide

/-- The outside-first development contracts both residuals of the inner
    member. The inside-first development needs only the remaining root. -/
def outerFirst : Lambda.ParallelStep members (encode middle.erase) target := by
  refine ⟨[[],[.fn,.body],[.arg,.body]],(Lambda.Marked.mark members (encode middle.erase)).dev,
    (Lambda.Marked.completeOld_iff ..).mpr ⟨?_,Lambda.Marked.normal_dev _⟩,rfl⟩
  · exact .cons (.root ..) (.cons (.appL (.lam (.root ..))) (.cons (.appR (.lam (.root ..))) (.nil _)))

def innerFirst : Lambda.ParallelStep members (encode middle.erase) target := by
  refine ⟨[inner.map direction,[]],(Lambda.Marked.mark members (encode middle.erase)).dev,
    (Lambda.Marked.completeOld_iff ..).mpr ⟨?_,Lambda.Marked.normal_dev _⟩,rfl⟩
  · exact .cons (.redR (.lam (.root ..))) (.cons (.root ..) (.nil _))

def arm (b : Bool) : Branch := if b then .arg else .fn
def use (i j : Bool) : Addr := [arm i,.body,arm j]
def owner (i : Bool) : Addr := [arm i]

private def trail (schedule : Lambda.ParallelStep members (encode middle.erase) target) :=
  (run middle (schedule.paths.map address)).bind fun result =>
    (RepeatedSource.markAt result (use false true)).map (·.copies.length)

theorem different_trails : trail outerFirst = some 11 ∧ trail innerFirst = some 9 := by decide

/-- Every output variable descends from z and both output lambdas from C.
    Dynamic binding still discriminates the left lambda from the right. -/
theorem nested_wires :
    ∃ before after_, FamilyAccess (encode source) (encode middle.erase) target members before after_ ∧
      ∀ {dst} (schedule : Lambda.ParallelStep members (encode middle.erase) dst),
        wire middle (schedule.paths.map address) = wire middle (outerFirst.paths.map address) ∧
        ∀ i j k, ((wire middle (schedule.paths.map address) (use i j) (owner k)).map
            (fun (v,b) => (v.1,b.1))) =
              (if i = k then some (inner ++ [.arg],[.arg]) else none) ∧
          (LampingProjection.AccessBinds after_.net (.inl ()) (use i j) (owner k) ↔ i = k) := by
  let r : Lambda.RedexOcc (encode middle.erase) := ⟨[],_,rfl,by trivial⟩
  obtain ⟨ps,before,after_,computed,stage⟩ := LampingProjection.realize_current
    ((LampingProjection.index_scoped source 0).mpr source_closed) past complete r
  obtain rfl := Option.some.inj (computed.symm.trans nested_fibre.1)
  refine ⟨before,after_,stage,?_⟩
  intro dst schedule
  have e := schedule.endpoint outerFirst
  subst dst
  have equiv : wire middle (schedule.paths.map address) = wire middle (outerFirst.paths.map address) := by
    simpa only [Lambda.ParallelHistory.single_derivation] using
      LampingResidualOrigins.wire_permutation (s := middle) (.development schedule outerFirst)
  obtain ⟨image,ran,out⟩ := LampingProjection.replay_history (s := initial middle.erase)
    outerFirst.derivation.valid (congrArg encode (FiniteSourceHistory.initial_erase _))
  refine ⟨equiv,fun i j k => ?_⟩
  have access := LampingResidualOrigins.wire_domain (v := use i j) (b := owner k)
    after_.net (.inl ()) ran (out.symm ▸ stage.after_matches)
  change (wire middle (outerFirst.paths.map address) (use i j) (owner k)).isSome = true ↔ _ at access
  rw [equiv,← access]
  cases i <;> cases j <;> cases k <;> decide

private def placement : Placement := fun p => p.isEmpty
private def moves : List Trace.Move := [⟨2,1,.lam,.app⟩,⟨3,0,.lapp,.nfrcNeg⟩,⟨5,4,.lam,.dupNeg⟩,
  ⟨6,15,.lapp,.dupNeg⟩,⟨7,19,.lam,.dupNeg⟩]
def encounter := Trace.runScript (refInit placement source) moves
theorem reached (o : Oracle) : Schedule.Steps (RefStep o) 5 (refInit placement source) encounter :=
  Trace.script_reachable o _ moves (by decide +kernel)

def site := (SpreadCopyCrossing.locate encounter 22 9).get (by decide +kernel)

theorem contact (o : Oracle) : HistoryOracle.LiveFan encounter 22 9 ∧
    LampingForkIncidence.Realized source encounter 22 9 site.cut site.owner site.outer.body site.arg false := by
  have hit : SpreadCopyCrossing.locate encounter 22 9 = some site := (Option.some_get _).symm
  exact ⟨(SpreadCopyCrossing.located source_closed (reached o) hit).2.2.2.2.1,
    LampingForkIncidence.crossing_reference source_closed (reached o) hit⟩

private def oldCell := fun paths =>
  LampingResidualOrigins.Cell (initial source) middle₁ paths encounter 22 9

/-- The positive front coming from the first duplication faces the use tree
    of the D inside C. Each cell has an actual early source-wire witness. -/
theorem early_crossing :
    (∀ i j, oldCell [] i j ([arm i,.body,.fn,.body,arm j]) ([arm i,.body,.fn])) ∧
    ∀ d, PreservesBinding (fun i j => ∃ v b, oldCell [] i j v b) d ↔ d = false := by
  have cells (i j : Bool) : oldCell [] i j [arm i,.body,.fn,.body,arm j] [arm i,.body,.fn] := by
    apply LampingResidualOrigins.check_iff.mp
    cases i <;> cases j <;> decide +kernel
  refine ⟨cells,fun d => ?_⟩
  have populated (i j : Bool) : ∃ v b, oldCell [] i j v b := ⟨_,_,cells i j⟩
  cases d with
  | false => simp [PreservesBinding,Patch.supports_comm,populated]
  | true =>
    constructor
    · intro h
      exact False.elim ((by decide : ¬ Patch.supports true false true = true) ((h false true).mpr (populated ..)))
    · simp

private def finalPaths := [] :: outerFirst.paths.map address
private def finalImage := (run (initial middle₁.erase) finalPaths).get (by decide)
private theorem empty_checks :
    [false,true].all (fun i => [false,true].all (fun j =>
      (FiniteSourceHistory.addresses finalImage).all (fun v =>
        (FiniteSourceHistory.addresses finalImage).all (fun b =>
          !(LampingResidualOrigins.check (initial source) middle₁ finalPaths encounter 22 9 i j v b))))) = true := by
  decide +kernel

/-- The family successor still has four lexical wires but none originates
    at both auxiliaries of this earlier contact. This tests *all* proposed
    addresses, in *every* complete development of the nested family. -/
theorem no_late_witness (schedule : Lambda.ParallelStep members (encode middle.erase) dst) (i j : Bool) (v b : Addr) :
    ¬ oldCell ([] :: schedule.paths.map address) i j v b := by
  have e := schedule.endpoint outerFirst
  subst dst
  have same := LampingResidualOrigins.cell_permutation (s := initial source) (u := middle₁)
    ((Lambda.PermEq.development schedule outerFirst).prepend (.single (Lambda.singleContraction second)))
  have eq : oldCell ([] :: schedule.paths.map address) = oldCell finalPaths := by
    simpa [oldCell,finalPaths,Lambda.ParallelHistory.derivation_append,Lambda.ParallelHistory.single_derivation,
      Lambda.Derivation.append,address] using congrArg (fun test => test encounter 22 9) same
  rw [eq]
  intro h
  have checked := LampingResidualOrigins.check_iff.mpr h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,wireHit,_⟩ := h
  have pos := LampingResidualOrigins.wire_positions (show run (initial middle₁.erase) finalPaths = some finalImage from
    (Option.some_get _).symm) wireHit
  have bits (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  have no := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp empty_checks i (bits i)) j (bits j)) v pos.1) b pos.2
  simp [checked] at no

theorem late_unresolved (schedule : Lambda.ParallelStep members (encode middle.erase) dst) (d : Bool) :
    ¬ PreservesBinding (fun i j => ∃ v b, oldCell ([] :: schedule.paths.map address) i j v b) d := by
  intro ok
  have diag : Patch.supports d false false = true := by cases d <;> decide
  obtain ⟨v,b,hit⟩ := (ok false false).mp diag
  exact no_late_witness schedule false false v b hit

/-- The source and native origins in this name are looked up before the
    contact fires. Its type contains no runtime node handles or decision. -/
def contactName := (ProducerBindingTransport.key encounter 22 9).get (by decide +kernel)

private theorem named : ProducerBindingTransport.key encounter 22 9 = some contactName :=
  (Option.some_get _).symm

private def deferredMoves : List Trace.Move :=
  [⟨2,1,.lam,.app⟩,⟨5,4,.lam,.dupNeg⟩,⟨6,13,.lapp,.dupNeg⟩,⟨7,17,.lam,.dupNeg⟩]

/-- Deferring the root demand exposes the same two producers one native
    step earlier. The positive fan occupies a different allocation slot. -/
theorem deferred (o : Oracle) :
    ∃ r, Schedule.Steps (RefStep o) 4 (refInit placement source) r ∧ HistoryOracle.LiveFan r 20 9 ∧
      ProducerBindingTransport.key r 20 9 = some contactName := by
  let r := Trace.runScript (refInit placement source) deferredMoves
  refine ⟨r,Trace.script_reachable o _ deferredMoves (by decide +kernel),?_,?_⟩
  · exact (by decide +kernel : ActiveAt nativeSignature r.net 20 9 .dupPos .dupNeg)
  · decide +kernel

/-- Quantify over all prefixes exposing these producers and independently
    over all full developments of the nested source family. -/
theorem at_exposure (pre : Schedule.Steps (RefStep o) k (refInit placement source) r)
    (live : HistoryOracle.LiveFan r p n) (found : ProducerBindingTransport.key r p n = some contactName) :
    SpreadCopyCrossing.locate r p n = some site ∧
    (∀ choice, LampingForkIncidence.Explains source r p n choice ↔ choice = false) ∧
    (∀ i j, LampingResidualOrigins.Cell (initial source) middle₁ [] r p n i j
      [arm i,.body,.fn,.body,arm j] [arm i,.body,.fn]) ∧
    ∀ {dst} (schedule : Lambda.ParallelStep members (encode middle.erase) dst) i j v b,
      ¬ LampingResidualOrigins.Cell (initial source) middle₁ ([] :: schedule.paths.map address) r p n i j v b := by
  have base := reached o
  have same : ProducerBindingTransport.Same encounter 22 9 r p n := ⟨_,named,found⟩
  have here : SpreadCopyCrossing.locate encounter 22 9 = some site := (Option.some_get _).symm
  have siteAt := (LampingContactTransport.locate source_closed base pre (contact o).1 live same).2.symm.trans here
  obtain ⟨pos,neg⟩ := LampingContactTransport.pins source_closed base pre same
  have rel xs i j v b : oldCell xs i j v b ↔ LampingResidualOrigins.Cell (initial source) middle₁ xs r p n i j v b := by
    simp only [oldCell,LampingResidualOrigins.Cell,pos,neg]
  refine ⟨siteAt,?_,fun i j => (rel ..).mp (early_crossing.1 i j),fun s i j v b h => ?_⟩
  · intro choice
    constructor
    · rintro (⟨_,hit,_⟩ | ⟨_,hit,obs⟩)
      · exact (SpreadCopyPairingSpec.exclusive source_closed pre hit siteAt).elim
      · cases Option.some.inj (hit.symm.trans siteAt)
        exact LampingForkIncidence.realized_unique obs (LampingForkIncidence.crossing_reference source_closed pre hit)
    · rintro rfl
      exact Or.inr ⟨site,siteAt,LampingForkIncidence.crossing_reference source_closed pre siteAt⟩
  · exact no_late_witness s i j v b ((rel ..).mpr h)

end S8S10.PortOrigin.NestedLampingFamily
