import S8S10.LampingGroupedForks
import S8S10.FrontCopyControls

namespace S8S10.PortOrigin.LampingChurchForks

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open TwoCommReadbackExample (source eager closed reference frames)
open LampingGroupedForks (ready permits)
open SourceHistoryJoin (Contact)
open ProducerBindingTransport (Same key)
open Schedule (Steps Terminal)
open LampingProjection (encode)
open CompilerForkPath (arm)

private abbrev seed := refInit eager source
def contacts := TraceSourceJoin.contacts [] frames
private theorem six : contacts.length = 6 := by decide +kernel
def sample (i : Fin 6) := contacts[i.val]'(by rw [six]; exact i.isLt)
def crossing (child : Bool) := sample (if child then 1 else 0)

private theorem mem (i : Fin 6) : sample i ∈ contacts := List.getElem_mem ..
private def native := ResidualRequestReadback.native_frames closed TwoCommReadbackExample.physical_frames

private theorem prior (c : Contact) (hc : c ∈ contacts) :
    ∃ k, Steps (RefStep ResidualRequestAlignment.compareRequests) k seed c.state :=
  TraceSourceJoin.reached .nil native c hc

private theorem live (c : Contact) (hc : c ∈ contacts) : HistoryOracle.LiveFan c.state c.positive c.negative :=
  (TraceContactCommit.realized native c hc).1

private theorem tests : contacts.all (fun c =>
    !((key c.state c.positive c.negative).any (ready c.state.initialNet))) := by decide +kernel

/-- The old two source views yield no level observation on any of the six
    actual contacts, irrespective of the source history or Lamping graph. -/
theorem silent (hc : c ∈ contacts) : ¬ LampingReferencePaths.Observed closed c.state c.positive c.negative xs i j := by
  have off := List.all_eq_true.mp tests c hc
  intro seen
  simp [LampingGroupedForks.observed_ready seen] at off

/-- Two distinct failure modes on the consecutive COMM sites: no source
    window at the parent; an actual root-beta window with four unresolved
    cells at the child. Neither result depends on an exposure budget. -/
theorem old_windows :
    (∀ xs u, ¬ LampingReferencePaths.SourceView source (crossing false).state
      (crossing false).positive (crossing false).negative xs u) ∧
    ∃ u, FiniteSourceHistory.step (FiniteSourceHistory.initial source) [] = some u ∧
      LampingReferencePaths.SourceView source (crossing true).state
        (crossing true).positive (crossing true).negative (fun _ _ => none) u.erase := by
  constructor
  · intro xs u view
    have impossible := LampingGroupedForks.source_requests view
    have off : (key (crossing false).state (crossing false).positive (crossing false).negative).any
        (fun k => (LampingPrefixSearch.requests (crossing false).state.initialNet k).isSome) = false := by decide +kernel
    rw [off] at impossible
    contradiction
  · let c := crossing true
    let k := (key c.state c.positive c.negative).get (by decide +kernel)
    let st := (LampingRebasedHistory.resume source [] [] c.state.initialNet k).get (by decide +kernel)
    let u := (FiniteSourceHistory.step (FiniteSourceHistory.initial source) []).get (by decide +kernel)
    have legal : LampingContactAudit.Legal source ([] ++ []) := ⟨_,.nil _,.nil _,rfl⟩
    exact ⟨u,(Option.some_get _).symm,.inl ⟨k,[],[],st,(Option.some_get _).symm,legal,
      (Option.some_get _).symm,funext fun i => funext fun j => by cases i <;> cases j <;> decide +kernel,by decide +kernel⟩⟩

private abbrev fstKey (c : Contact) := SocketCausality.atNode c.state c.positive .dupPos
private abbrev sndKey (c : Contact) := SocketCausality.atNode c.state c.negative .dupNeg

/-- A reference policy for this scheduling test, specified by the two
    observed producer keys at COMM. All other answers are ANN. -/
def policy : ProducerPolicySchedules.Policy := fun x y =>
  !([false,true].any fun child => x == fstKey (crossing child) && y == sndKey (crossing child))

private theorem replay : Schedule.Trace (RefFire (ProducerPolicySchedules.oracle policy)) frames seed reference := by
  have answers : contacts.all (fun c => ProducerPolicySchedules.oracle policy c.state c.positive c.negative == c.answer) := by
    decide +kernel
  exact (LampingReferenceTraces.replay_iff (LampingReferenceTraces.forget native)).mpr
    (fun c hc => beq_iff_eq.mp (List.all_eq_true.mp answers c hc))

private theorem stop : Terminal (RefStep (ProducerPolicySchedules.oracle policy)) reference := by
  have clear : (First.moves reference.net).isEmpty = true := by decide +kernel
  exact (ReferenceDriver.sound (k := 0) (r := reference) (s := reference)
    (by simp only [ReferenceDriver.finish?,clear,if_true])).2

/-- For this terminating reference policy the absence of a successful
    level reading extends to every prefix, including a live pair not fired yet. -/
theorem silent_every_schedule (pre : Steps (RefStep (ProducerPolicySchedules.oracle policy)) k seed r)
    (here : HistoryOracle.LiveFan r p n) : ¬ LampingReferencePaths.Observed closed r p n xs i j := by
  intro seen
  obtain ⟨pair,named⟩ := Option.isSome_iff_exists.mp (show (key r p n).isSome = true by
    cases h : key r p n with
    | none => simpa [h] using LampingGroupedForks.observed_ready seen
    | some => rfl)
  obtain ⟨c,hc,same⟩ := ProducerPolicySchedules.matches_named closed replay stop pre here named
  obtain ⟨_,before⟩ := TraceSourceJoin.reached .nil replay c hc
  exact silent hc ((LampingReferencePaths.same_contact closed before pre same) ▸ seen)

private theorem found (child : Bool) :
    (GroupedForkSearch.find (crossing child).state (crossing child).positive (crossing child).negative).isSome := by
  cases child <;> decide +kernel

def proposal (child : Bool) := (GroupedForkSearch.find (crossing child).state
  (crossing child).positive (crossing child).negative).get (found child)

theorem located (child : Bool) : GroupedForkRead.Located (crossing child).state (crossing child).positive
    (crossing child).negative source (proposal child) := by
  obtain ⟨_,loc⟩ := GroupedForkSearch.sound (Option.some_get (found child)).symm
  obtain ⟨_,pre⟩ := prior _ (mem _)
  cases Option.some.inj (loc.source.symm.trans (RefState.source_of_steps closed pre))
  exact loc

private def sizes (c : Contact) := (GroupedForkSearch.report c.state c.positive c.negative).map fun table =>
  [false,true].flatMap fun i => [false,true].map fun j => (table i j).map List.length

/-- Each new column contains one of the two old right-hand uses, in
    order. Both calls still select the same outer use groups. -/
theorem split :
    (∀ i, arm (proposal true).outer.origin i = arm (proposal false).outer.origin i) ∧
    arm (proposal true).inner.origin false ++ arm (proposal true).inner.origin true =
      arm (proposal false).inner.origin true ∧
    sizes (crossing false) = some [some 1,some 2,some 1,some 2] ∧
    sizes (crossing true) = some [some 1,some 1,some 1,some 1] := by decide +kernel

/-- Test a proposed outer-call binder on any graph matching the first
    source successor, so this graph can be shared with other contacts. -/
theorem crossing_loops {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
    [Lamping.Graph.FiniteNames W] {g : Lamping.Graph.Net Lamping.AG.signature N B W} {root : B}
    (step : FiniteSourceHistory.step (FiniteSourceHistory.initial source) [] = some u)
    (matching : Lamping.AG.Matches g root (encode u.erase)) (child i j k : Bool) (v w q : Source.Addr) :
    let m := proposal child
    v ∈ arm m.outer.origin i → w ∈ arm m.outer.origin k → q ∈ arm m.inner.origin j →
      ((∃ es, LampingBindingCursor.LexicalLoop g root
        (LampingGroupedForks.leafAt [] m v q) (LampingGroupedForks.ownerAt [] m w) es) ↔ v = w) := by
  dsimp only
  intro hv hw hq
  obtain ⟨_,pre⟩ := prior (crossing child) (mem _)
  obtain ⟨win⟩ := GroupedForkRead.initial_window closed pre (located child)
  have cut : (proposal child).cut = [] := by cases child <;> decide +kernel
  rw [cut] at win
  exact (LampingBindingCursor.binding_iff matching).symm.trans (LampingGroupedForks.lexical win step hv hw hq)

/-- Both native contacts can be checked on one common Lamping graph
    replaying the initial beta. Rival outer-call binders are tested too. -/
theorem common_graph :
    ∃ (target : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode source))) (fs : List Lamping.AG.Schema),
      Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial (encode source)) target fs ∧
      ∀ child i j k v w q, let m := proposal child
        v ∈ arm m.outer.origin i → w ∈ arm m.outer.origin k → q ∈ arm m.inner.origin j →
          ((∃ es, LampingBindingCursor.LexicalLoop target.net (.inl ())
            (LampingGroupedForks.leafAt [] m v q) (LampingGroupedForks.ownerAt [] m w) es) ↔ v = w) := by
  let u := (FiniteSourceHistory.step (FiniteSourceHistory.initial source) []).get (by decide +kernel)
  have step : FiniteSourceHistory.step (FiniteSourceHistory.initial source) [] = some u := (Option.some_get _).symm
  obtain ⟨g,fs,_,path,matching⟩ := LampingProjection.realize_first closed step
  exact ⟨g,fs,path,crossing_loops step matching⟩

private theorem recorded_answer (child : Bool) : GroupedForkSearch.answer (crossing child).state
    (crossing child).positive (crossing child).negative = some false := by
  cases child <;> decide +kernel

/-- This result uses the geometry of the exposing native prefix only.
    It applies to different reference oracles or independent schedules. -/
theorem crossing_iff (child : Bool) (pre : Steps (RefStep o) k seed r) (here : HistoryOracle.LiveFan r p n)
    (same : Same (crossing child).state (crossing child).positive (crossing child).negative r p n) :
    permits closed r p n d ↔ d = false := by
  obtain ⟨_,before⟩ := prior (crossing child) (mem _)
  rw [← LampingGroupedForks.permits_same closed before pre (live _ (mem _)) here same,
    LampingGroupedForks.permits_iff closed before]
  have no : LampingReferencePaths.Permits closed (crossing child).state (crossing child).positive
      (crossing child).negative d := fun _ _ _ seen => (silent (mem _) seen).elim
  rw [recorded_answer]
  simp only [no,true_and,Option.all_some,beq_iff_eq]
  exact eq_comm

/-- All four remaining contacts on this completed run leave both bits
    admissible under these two observations, in any matching schedule. -/
theorem last_four (tail : c ∈ contacts.drop 2) (pre : Steps (RefStep o) k seed r)
    (here : HistoryOracle.LiveFan r p n) (same : Same c.state c.positive c.negative r p n) (d : Bool) :
    permits closed r p n d := by
  have mem := List.mem_of_mem_drop tail
  obtain ⟨_,before⟩ := prior c mem
  have misses : (contacts.drop 2).all (fun x => (GroupedForkSearch.answer x.state x.positive x.negative).isNone) := by
    decide +kernel
  have off : GroupedForkSearch.answer c.state c.positive c.negative = none :=
    Option.isNone_iff_eq_none.mp (List.all_eq_true.mp misses c tail)
  apply (LampingGroupedForks.permits_same closed before pre (live c mem) here same).mp
  exact (LampingGroupedForks.permits_iff closed before).mpr ⟨fun _ _ _ seen => (silent mem seen).elim,by simp [off]⟩

namespace Placements
open FrontCopyControls (Marking)

private def firstDepth : Marking → Nat
  | .eager => 7
  | .mixed => 11
  | .frozen => 13

def state (a : Marking) (child : Bool) := Nat.repeat (ReferenceDriver.tick FrontCopyFanHistory.compareRequests)
  (firstDepth a + child.toNat) (refInit a.placement source)

def move (a : Marking) (child : Bool) := ((First.moves (state a child).net).head?).get
  (by cases a <;> cases child <;> decide +kernel)

theorem reached (a : Marking) (child : Bool) : ∃ k, Steps (RefStep FrontCopyFanHistory.compareRequests) k
    (refInit a.placement source) (state a child) := ReferenceDriver.repeat_prefix ..

private theorem geometry (a : Marking) (child : Bool) :
    let r := state a child
    let m := move a child
    let c := crossing child
    HistoryOracle.LiveFan r m.i m.j ∧ key r m.i m.j = key c.state c.positive c.negative ∧
      (key r m.i m.j).any (ready r.initialNet) = false := by
  cases a <;> cases child <;> unfold HistoryOracle.LiveFan ActiveAt Net.HasWire <;> decide +kernel

theorem exposes (a : Marking) (child : Bool) : let c := crossing child
    let m := move a child
    HistoryOracle.LiveFan (state a child) m.i m.j ∧ Same c.state c.positive c.negative (state a child) m.i m.j := by
  obtain ⟨here,keys,_⟩ := geometry a child
  have loc := located child
  have named : key (crossing child).state (crossing child).positive (crossing child).negative =
      some ((proposal child).positive,(proposal child).inner.tree) :=
    ProducerBindingTransport.key_iff.mpr ⟨loc.positive,loc.negative⟩
  exact ⟨here,_,named,keys.trans named⟩

private def equalRows (left right : Option FanJointWitness.Cells) : Bool := match left,right with
  | some a,some b => decide (∀ i j, a i j = b i j)
  | _,_ => false

private theorem report_eq {lhs rhs : Option FanJointWitness.Cells} (hit : equalRows lhs rhs = true) : lhs = rhs := by
  cases lhs with
  | none => contradiction
  | some rows => cases rhs with
    | none => contradiction
    | some ws => exact congrArg some (funext fun i => funext ((of_decide_eq_true hit) i))

private theorem audited (a : Marking) (child : Bool) :
    let m := move a child
    let c := crossing child
    equalRows (GroupedForkSearch.report (state a child) m.i m.j)
      (GroupedForkSearch.report c.state c.positive c.negative) := by
  cases a <;> cases child <;> decide +kernel

/-- At each of the three placements, transport from a reachable exposure
    to any prefix with the same compiler-fork producers. The full ordered
    marked entries agree with the eager report, not just their sizes. -/
theorem matched (a : Marking) (child : Bool) (pre : Steps (RefStep o) k (refInit a.placement source) r)
    (live : HistoryOracle.LiveFan r p n) (same : Same (crossing child).state
      (crossing child).positive (crossing child).negative r p n) :
    GroupedForkSearch.report r p n = GroupedForkSearch.report (crossing child).state
        (crossing child).positive (crossing child).negative ∧
      (permits closed r p n d ↔ d = false) := by
  obtain ⟨_,before⟩ := reached a child
  obtain ⟨here,keys,off⟩ := geometry a child
  obtain ⟨id,h,h'⟩ := same
  have eq : Same (state a child) (move a child).i (move a child).j r p n := ⟨id,keys.trans h,h'⟩
  have tables := report_eq (audited a child)
  refine ⟨(LampingGroupedForks.same_report closed before pre here live eq).symm.trans tables,?_⟩
  rw [← LampingGroupedForks.permits_same closed before pre here live eq,LampingGroupedForks.permits_iff closed before]
  have silent : LampingReferencePaths.Permits closed (state a child) (move a child).i (move a child).j d := by
    intro xs i j seen
    exact Bool.noConfusion (off.symm.trans (LampingGroupedForks.observed_ready seen))
  have answer : GroupedForkSearch.answer (state a child) (move a child).i (move a child).j = some false :=
    (congrArg (fun rows : Option FanJointWitness.Cells => rows.bind BindingChoice.select) tables).trans (recorded_answer child)
  rw [answer]
  simp only [silent,true_and,Option.all_some,beq_iff_eq]
  exact eq_comm

end Placements
end S8S10.PortOrigin.LampingChurchForks
