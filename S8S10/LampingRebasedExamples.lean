import S8S10.LampingRebasedHistory
import S8S10.LampingForkSourceSquare
import S8S10.LampingContactPrefixes
import S8S10.LampingAmbientFan

namespace S8S10.PortOrigin.LampingRebasedExamples

open Lamping
open LampingRebasedHistory (resume AtContact)
open LampingProjection (encode direction address)
open LampingPrefixObservation (Stage)
open FiniteSourceHistory (run initial step)
open Source (Addr)

namespace MissingCrossing
open LampingReadingObstructions.MissingCrossing (source contact pair named closed)
private abbrev g := contact.initialNet
private abbrev table := LampingForkSourceSquare.cells
private def firstCut (innerFirst : Bool) : Addr := if innerFirst then [.fn,.arg] else [.fn]
private def secondCut : Addr := [.fn]
def order (innerFirst : Bool) : List Lambda.Path := [(firstCut innerFirst).map direction,secondCut.map direction]

theorem legal (innerFirst : Bool) : LampingContactAudit.Legal source (order innerFirst) := by
  let mid := (step (initial source) (firstCut innerFirst)).get (by cases innerFirst <;> decide +kernel)
  let dst := (step mid secondCut).get (by cases innerFirst <;> decide +kernel)
  have first := LampingProjection.beta_at (show step (initial source) (firstCut innerFirst) = some mid from (Option.some_get _).symm)
  rw [FiniteSourceHistory.initial_erase] at first
  have next := LampingProjection.beta_at (show step mid secondCut = some dst from (Option.some_get _).symm)
  let past := Lambda.ParallelHistory.single (Lambda.singleContraction first)
  have whole : Lambda.CompleteDerivation past := .step (.nil _) (LampingProjection.initial_family first)
  have fam : LampingProjection.familyAt (encode source) [(firstCut innerFirst).map direction]
      (secondCut.map direction) = some [secondCut.map direction] := by cases innerFirst <;> decide +kernel
  have last := LampingProjection.whole_of_familyAt past ⟨_,next.redex⟩ fam (Lambda.singleContraction next)
  exact ⟨_,_,.step whole last,rfl⟩

def view (innerFirst : Bool) := (resume source (order innerFirst) [] g pair).get (by cases innerFirst <;> decide +kernel)

theorem different_words :
    run (initial source) ((order false).map address) ≠ run (initial source) ((order true).map address) := by decide +kernel

private def exactCells (st : Stage) := decide (∀ i j, st.cells g pair i j = table i j)

/-- Exposure forces this matrix for every source history and every
    position at which its copy words were shortened, even on infinite-β inputs. -/
theorem all_histories (hit : resume source pre post g pair = some st) : st.cells g pair = table := by
  have pass : LampingRebasedHistory.audit source g pair 3 exactCells = true := by decide +kernel
  exact funext fun i => funext fun j => of_decide_eq_true (p := ∀ a b, st.cells g pair a b = table a b)
    (LampingRebasedHistory.all_splits pass hit) i j

theorem observed_iff (base : r.initialNet = g) (name : ProducerBindingTransport.key r p n = some pair) :
    AtContact source r p n xs ↔ xs = table := by
  constructor
  · rintro ⟨key,pre,post,st,found,_,hit,rfl⟩
    cases Option.some.inj (name.symm.trans found)
    rw [base] at hit ⊢
    exact all_histories hit
  · rintro rfl
    have hit : resume source (order false) [] g pair = some (view false) := (Option.some_get _).symm
    exact ⟨pair,order false,[],view false,name,by simpa using legal false,base ▸ hit,base ▸ all_histories hit⟩

theorem comm (hit : AtContact source contact 14 11 xs) :
    BindingChoice.select xs = some false := by
  rw [(observed_iff rfl named).mp hit]
  decide +kernel

/-- For either development the four crossings are lexical loops on a
    graph reached from the original source. The projected histories keep
    the actual source words of their respective orders. -/
theorem four_loops (innerFirst : Bool) :
    ∃ target : AG.ActualNet (AG.Boundary (encode source)),
      AG.GraphReachable (AG.ActualNet.initial (encode source)) target ∧
      ∀ i j, ∃ edges, LampingBindingCursor.LexicalLoop target.net (.inl ())
        (LampingForkSourceSquare.variableAt i j) (LampingForkSourceSquare.binder i) edges := by
  have hit : resume source (order innerFirst) [] g pair = some (view innerFirst) := (Option.some_get _).symm
  obtain ⟨_,_,_,_,_,_,_,_,target,_,_,_,_,reach,rows⟩ :=
    LampingRebasedHistory.graph closed (by simpa using legal innerFirst) hit
  refine ⟨target,reach,fun i j => ((rows i j _ _).mp ?_).1⟩
  rw [all_histories hit]
  exact ⟨_,rfl,.head _⟩

end MissingCrossing

namespace Open
open Source (openSource openPlace)
open OpenLampingPinHistories (name)
open LampingContactPrefixes.Open (coords)
private abbrev g := compileRoot openPlace openSource

theorem all_histories (hit : resume openSource pre post g name = some st) : st.cells g name = coords := by
  let exactCells := fun (x : Stage) => decide (∀ i j, x.cells g name i j = coords i j)
  have pass : LampingRebasedHistory.audit openSource g name 6 exactCells = true := by decide +kernel
  exact funext fun i => funext fun j => of_decide_eq_true (p := ∀ a b, st.cells g name a b = coords a b)
    (LampingRebasedHistory.all_splits pass hit) i j

/-- The native identifier is recovered from this particular live contact.
    The iff includes existence of a legal source history for every prefix. -/
theorem first (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (early : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : AtContact openSource r p n xs ↔ xs = coords := by
  have named := OpenLampingPinHistories.named_at_first pre early live
  have base : r.initialNet = g := RefState.initialNet_of_steps pre
  constructor
  · rintro ⟨key,_,_,st,id,_,hit,rfl⟩
    cases Option.some.inj (named.symm.trans id)
    rw [base] at hit ⊢
    exact all_histories hit
  · rintro rfl
    let st := (resume openSource [] [] g name).get (by decide +kernel)
    have hit : resume openSource [] [] g name = some st := (Option.some_get _).symm
    exact ⟨name,[],[],st,named,⟨_,.nil _,.nil _,rfl⟩,base ▸ hit,base ▸ all_histories hit⟩

end Open

namespace Erased
open LampingReadingObstructions.ErasedArgument (source closed)
open LampingContextCoverage (Domain Visible Covers)
open LampingBindingCursor (LexicalLoop)

private def afterErase := (step (initial source) []).get (by decide +kernel)

/-- Identify precisely the two source occurrences still available to a
    rooted lexical observer after the enclosing constant beta. -/
theorem surviving_loop :
    ∃ target : AG.ActualNet (AG.Boundary (encode source)),
      AG.GraphReachable (AG.ActualNet.initial (encode source)) target ∧
      (∀ v b, (∃ edges, LexicalLoop target.net (.inl ()) v b edges) ↔
        v = [.body] ∧ b = []) ∧
      SourceEventOrigins.read (initial source) afterErase [.body] = some [[.fn,.body,.body]] ∧
      SourceEventOrigins.read (initial source) afterErase [] = some [[.fn,.body]] := by
  have fire : step (initial source) [] = some afterErase := (Option.some_get _).symm
  obtain ⟨target,_,_,path,matching⟩ := LampingProjection.realize_first closed fire
  refine ⟨target,⟨_,path⟩,?_,by decide +kernel,by decide +kernel⟩
  intro v b
  rw [← LampingBindingCursor.binding_iff matching]
  constructor
  · intro h
    obtain ⟨m,atV⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total afterErase h).1
    have pos := SourceMarkWords.address_mem atV
    change v ∈ [[],[Branch.body]] at pos
    rcases List.mem_cons.mp pos with rfl | pos
    · contradiction
    · obtain rfl := List.mem_singleton.mp pos
      exact ⟨rfl,Option.some.inj h.symm⟩
  · rintro ⟨rfl,rfl⟩; rfl

/-- Immediately following the erasing beta, no reachable lexical wire
    at this readback has an endpoint originating in the erased argument.
    In particular it cannot cover even one diagonal of a free fan pair. -/
theorem erased_domain :
    ∃ target : AG.ActualNet (AG.Boundary (encode source)),
      AG.GraphReachable (AG.ActualNet.initial (encode source)) target ∧
      ∀ (i j : Nat) (D : Domain) (x : Bool),
        (Visible D i j x x → ∃ v b edges endpoint old trail,
          LexicalLoop target.net (.inl ()) v b edges ∧ (endpoint = v ∨ endpoint = b) ∧
          SourceEventOrigins.read (initial source) afterErase endpoint = some trail ∧
          Branch.arg :: old ∈ trail) → ¬ Covers D i j x x := by
  obtain ⟨target,reach,only,atVar,atLam⟩ := surviving_loop
  refine ⟨target,reach,?_⟩
  intro i j D x observed cover
  obtain ⟨a,c,route⟩ := (LampingFanRoutes.crosses_iff i j x x).mpr (.inr rfl)
  obtain ⟨v,b,es,e,old,trail,path,side,orig,mem⟩ := observed (cover a c route)
  obtain ⟨rfl,rfl⟩ := (only v b).mp ⟨es,path⟩
  rcases side with rfl | rfl
  · cases Option.some.inj (orig.symm.trans atVar); simp at mem
  · cases Option.some.inj (orig.symm.trans atLam); simp at mem

end Erased

namespace Repeated
open LampingContactPrefixes.Repeated (coords origins key graph)
open RepeatedSource (source innerAfter)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked (call : Bool) :
    LampingRebasedHistory.onlyOriginal source graph (key call) 7 = true := by
  cases call <;> decide +kernel

/-- Both possible residual positions have the same full variable and
    binder histories. The call bit identifies the dynamic copy. -/
theorem histories (hit : resume source pre post graph (key call) = some st) :
    (st.cells graph (key call) = coords (RepeatedLocalHistory.underLambda call) ∨
      st.cells graph (key call) = coords (innerAfter call)) ∧ st.parents graph (key call) = origins call := by
  have old := LampingRebasedHistory.original_stage (checked call) hit
  obtain ⟨ran,_,_,events⟩ := LampingPrefixObservation.stage_inputs old
  obtain ⟨_,found,whereAt,rows,parents⟩ := LampingContactPrefixes.Repeated.at_exposure ran events
  cases Option.some.inj (old.symm.trans found)
  exact ⟨whereAt.elim (fun h => Or.inl (h ▸ rows)) (fun h => Or.inr (h ▸ rows)),parents⟩

theorem contact (path : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (name : ProducerBindingTransport.key r p n = some (key call)) :
    AtContact source r p n xs ↔ xs = coords (RepeatedLocalHistory.underLambda call) ∨ xs = coords (innerAfter call) := by
  have base : r.initialNet = graph := RefState.initialNet_of_steps path
  rw [LampingRebasedHistory.original_contacts name (base ▸ checked call)]
  simp [LampingContactPrefixes.Repeated.contact path name]

theorem ann (path : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (name : ProducerBindingTransport.key r p n = some (key call)) (seen : AtContact source r p n xs) :
    BindingChoice.select xs = some true := by
  rcases (contact path name).mp seen with rfl | rfl <;> cases call <;> decide +kernel

end Repeated
end S8S10.PortOrigin.LampingRebasedExamples
