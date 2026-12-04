import S8S10.GeneralIdentityBindings
import S8S10.ErasedEagerSockets
import S8S10.OmegaPrefixReplay

namespace S8S10.PortOrigin.GenericIdentityOmegaExample

open Source (Addr)
open Development (Mark Marked)
open ReferenceExamples (omega dupTerm idTerm)
open FiniteSourceHistory (initial step run firstEvent)
open GeneralIdentityBindings (Description Window locate expose query answer)
open FrontCopyFanHistory (compareRequests)

/-- (λf. (f Ω) f) (λz. (λx. x x) I). The two f occurrences request
    distinct copies of the same argument, including its inner identity. -/
def source : Term :=
  .app (.lam (.app (.app (.var 0) omega) (.var 0))) (.lam (.app dupTerm idTerm))

theorem closed : source.Closed := by simp [source,omega,dupTerm,idTerm,Term.Closed,Term.Scoped]

theorem infinite_source : Schedule.InfiniteRun Term.Beta source :=
  ⟨fun _ => source,rfl,fun _ => .fn (.body (.fn (.arg (Term.Beta.contract _ _))))⟩

def placement (p : Addr) : Bool := p == [] || p == [.fn,.body] || p == [.fn,.body,.fn]
def depth (right : Bool) : Nat := if right then 24 else 16
def positive (right : Bool) : Nat := if right then 53 else 48
def negative (right : Bool) : Nat := positive right + 1
def state (right : Bool) := Nat.repeat (ReferenceDriver.tick compareRequests) (depth right) (refInit placement source)

/-- Original f occurrence, then the current cut in the corresponding
    copy immediately after the root beta. -/
def useOfF (right : Bool) : Addr := if right then [.fn,.body,.arg] else [.fn,.body,.fn,.fn]
def cut (right : Bool) : Addr := if right then [.arg,.body] else [.fn,.fn,.body]
def copied (right : Bool) (path : Addr) : Mark := ⟨path,[useOfF right]⟩
def description (right : Bool) : Description :=
  let m := copied right
  let binder : Addr := [.arg,.body,.fn]
  ⟨m [.arg,.body,.arg],m binder,m (binder ++ [.body,.fn]),m (binder ++ [.body,.arg])⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recognized (right : Bool) :
    locate (state right) (positive right) (negative right) = some (description right) := by
  cases right <;> decide +kernel

theorem reached (right : Bool) :
    Schedule.Steps (RefStep compareRequests) (depth right) (refInit placement source) (state right) := by
  obtain ⟨k,path⟩ := ReferenceDriver.repeat_prefix compareRequests (depth right) (refInit placement source)
  obtain ⟨fs,tr,len⟩ := path.labels
  have hist := congrArg List.length (FixedReference.past_of_trace tr)
  have count : (state right).past.length = depth right := by cases right <;> decide +kernel
  have physical : (state right).past.length = k := by simpa [refInit,len] using hist
  exact (physical.symm.trans count) ▸ path

theorem live_ann (right : Bool) :
    HistoryOracle.LiveFan (state right) (positive right) (negative right) ∧
      compareRequests (state right) (positive right) (negative right) = true :=
  ⟨(GeneralIdentityBindings.locate_iff.mp (recognized right)).1,
    GeneralIdentityBindings.physical_ann closed (reached right) (recognized right)⟩

def afterRoot := (run (initial source) [[]]).get (by decide)

theorem exposed (right : Bool) : (expose (description right) afterRoot (cut right)).isSome = true := by
  cases right <;> decide

/-- One root beta supplies a common pre-state for the two copied requests. -/
theorem shared_prefix (right : Bool) :
    query (state right) (positive right) (negative right) [[]] = some true := by
  obtain ⟨w,_⟩ := Option.isSome_iff_exists.mp (exposed right)
  exact (GeneralIdentityBindings.query_iff (RefState.source_of_steps closed (reached right))).mpr
    ⟨⟨description right,afterRoot,cut right,recognized right,rfl,⟨w⟩⟩,rfl⟩

/-- The source pre-state must include a reduction. At every positive
    budget the two physical contacts can both reuse the same prefix. -/
theorem budget_iff (right : Bool) :
    answer (state right) (positive right) (negative right) fuel = some true ↔ 1 ≤ fuel := by
  constructor
  · intro ok
    obtain ⟨ms,len,seen⟩ := GeneralIdentityBindings.answer_iff.mp ok
    cases ms with
    | nil =>
      have src := RefState.source_of_steps closed (reached right)
      have no : GeneralIdentityBindings.probe (description right) (initial source) = none := by cases right <;> decide
      simp [query,recognized right,src,run,no] at seen
    | cons => simp at len; omega
  · intro enough
    exact GeneralIdentityBindings.answer_iff.mpr ⟨[[]],enough,shared_prefix right⟩

def wire (right i : Bool) : Mark × Mark :=
  let d := description right
  let leaf := copied right [.arg,.body,.arg,.body]
  (Lineage.inserted (d.request.uses.get i) leaf,Lineage.inserted (d.request.uses.get i) d.object)

def record (right i j : Bool) (s : Marked) (where_ : Addr) (u : Marked) : Option (List (Mark × Mark)) := do
  let w ← expose (description right) s where_
  w.cell u i j

def script (rightFirst : Bool) : List Addr := [[],cut rightFirst,cut (!rightFirst)]

/-- Both orders actually contract the two disjoint source redexes. Each
    complete script retains the same lexical binding table for each copy. -/
theorem joint (rightFirst right i j : Bool) :
    firstEvent (record right i j) (initial source) (script rightFirst) =
      some (some (if i = j then [wire right i] else [])) := by
  cases rightFirst <;> cases right <;> cases i <;> cases j <;> decide +kernel

theorem same_marked_reduct :
    ∃ u, run (initial source) (script false) = some u ∧ run (initial source) (script true) = some u :=
  ⟨(run (initial source) (script false)).get (by decide),rfl,by decide⟩

private def previous := SourceWindowExtension.base ErasedEagerSockets.query OmegaPrefixReplay.observers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem misses (right : Bool) :
    previous (state right) (positive right) (negative right) = none ∧
    DynamicBinderMeeting.locate (state right) (positive right) (negative right) = none ∧
    FrozenFanContact.locate (state right) (positive right) (negative right) = none := by
  cases right <;> decide +kernel

/-- Even the earlier observer with the erased-Ω repair and an unbounded
    dynamic/frozen search cannot answer either copied-identity contact. -/
theorem old_unresolved (right : Bool) (v : PublicPrefixReplay.Observers) :
    SourcePrefixReplay.semantic (SourceWindowExtension.base ErasedEagerSockets.query v)
      (state right) (positive right) (negative right) = none := by
  obtain ⟨prior,dynamic,frozen⟩ := misses right
  have same : SourceWindowExtension.base ErasedEagerSockets.query v
      (state right) (positive right) (negative right) = none := by
    simpa only [previous,SourceWindowExtension.base,ForkOperandReplay.base,ForkChildSearch.base,
      PublicPrefixReplay.base_eq v OmegaPrefixReplay.observers closed (reached right)] using prior
  have no : FanBindingSearch.support (state right) (positive right) (negative right) = none := by
    cases h : FanBindingSearch.support (state right) (positive right) (negative right) with
    | none => rfl
    | some b =>
      obtain ⟨ms,w⟩ := FanBindingSearch.support_iff.mp h
      cases b <;> simp [FanBindingSearch.Witness,DynamicBinderMeeting.query,FrozenFanContact.query,dynamic,frozen] at w
  simp [SourcePrefixReplay.semantic,same,no]

end S8S10.PortOrigin.GenericIdentityOmegaExample
