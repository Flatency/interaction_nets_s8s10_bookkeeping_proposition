import S8S10.OpenSourceSearch

namespace S8S10.PortOrigin.OpenResidualSource

open SocketCausality (Tree groups)
open ProducerBindingTransport (key)
open OpenCopyCoordinates (branch)
open OpenLocalHistory (Exposes)
open Trace (openStart openMeet)
open FrontCopyFanHistory (compareRequests)
open GroupedRequestOrigins (route)
open Schedule (Steps)

private def axis (g : Net Tag) (site : Bool → Source.Addr) (tree : Tree) (arm : Bool) := do
  let [use] ← groups g tree arm | none
  branch site [use]

/-- On the positive side the COMM output takes its principal from an arm
    of the negative parent. On the opposing side trace the copied lambda to
    the copy arm of its spread. Follow the two outer arms independently. -/
def coordinates (g : Net Tag) (pair : ProducerBindingTransport.Key) (i j : Bool) := do
  let .output comm slot _ neg := pair.1 | none
  guard (comm == actionOf .dupPos .dupNeg false)
  let some rhs := nativeRhs false .dupPos .dupNeg | none
  let .pin old ← Readback.mate rhs (.port slot 0) | none
  guard (old == 2 || old == 3)
  let .output spread front lam _ := pair.2 | none
  guard (spread == actionOf .lam .dupNeg false)
  let some copyRhs := nativeRhs false .lam .dupNeg | none
  let some (.front body _) := route copyRhs false .lam front | none
  guard (body == 1)
  let .output clone copy obj inner := lam | none
  guard (clone == spread && obj == Tree.input (.lambda Source.originalZ))
  let some (.copy b) := route copyRhs false .lam copy | none
  return ((← axis g Source.outerSite pair.1 i, ← axis g Source.innerSite neg (old == 3)),
    (← axis g Source.outerSite pair.2 j, ← axis g Source.innerSite inner b))

/-- Each proposal comes from a saved source occurrence. Accept it only when
    the actual owner of the proposed variable equals the proposed binder. -/
def table (g : Net Tag) (pair : ProducerBindingTransport.Key) (xs : List Source.Addr) : FanJointWitness.Cells :=
  fun i j => do
    let (v,b) ← coordinates g pair i j
    let [leaf] ← OpenSourceTable.table xs openMeet 18 23 v.1 v.2 | none
    let [owner] ← OpenSourceTable.table xs openMeet 18 23 b.1 b.2 | none
    return if leaf.2 = owner.2 then [(leaf.1,owner.2)] else []

def driver := (ReferenceDriver.finish? compareRequests 34 openStart).getD openStart
def contacts := TraceSourceJoin.contacts [] driver.past.reverse

def report (xs : List Source.Addr) (c : SourceHistoryJoin.Contact) : Option FanJointWitness.Cells := do
  let pair ← key c.state c.positive c.negative
  return table c.state.initialNet pair xs

def Column (g : Net Tag) (pair : ProducerBindingTransport.Key) (col : Bool) : Prop :=
  ∀ i j, coordinates g pair i j = some ((i,col),(j,col))

private instance (g pair col) : Decidable (Column g pair col) := by unfold Column; infer_instance

private theorem owner_arm (seen : Exposes xs) (i col : Bool) :
    ∃ m, OpenSourceTable.table xs openMeet 18 23 i col = some [m] ∧ branch Source.outerSite m.2.copies = some i := by
  obtain ⟨w,m,win,labels,cell⟩ := OpenSourceTable.entry (Trace.open_reachable compareRequests)
    Trace.open_no_earlier Trace.open_active seen i col
  have coords := OpenCopyCoordinates.read_window win col
  obtain ⟨b,bound,rest⟩ := Option.bind_eq_some_iff.mp coords
  obtain ⟨bm,binder,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨vm,leaf,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨row,hr,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,ident⟩ := Option.bind_eq_some_iff.mp rest
  have rowEq := congrArg Prod.fst (Option.some.inj ident)
  have eq : (vm,bm) = m := by simpa [OpenSourceTable.marks,bound,binder,leaf] using labels
  exact ⟨m,cell,eq ▸ hr.trans (congrArg some rowEq)⟩

/-- Keep the variable mark and its owner as witnesses. The two rows are
    distinguished by the outer use found in the binder's actual copy trail. -/
theorem column_cells (h : Column g pair col) (seen : Exposes xs) (i j : Bool) :
    ∃ wire, OpenSourceTable.table xs openMeet 18 23 i col = some [wire] ∧
      table g pair xs i j = some (if i = j then [wire] else []) := by
  obtain ⟨a,left,la⟩ := owner_arm seen i col
  obtain ⟨b,right,rb⟩ := owner_arm seen j col
  refine ⟨a,left,?_⟩
  by_cases same : i = j
  · subst j
    simp [table,h i i,left]
  · have apart : a.2 ≠ b.2 := fun eq => same (Option.some.inj (la.symm.trans (eq ▸ rb)))
    simp [table,h i j,left,right,same,apart]

theorem column_ann (h : Column g pair col) (seen : Exposes xs) : BindingChoice.select (table g pair xs) = some true := by
  apply BindingChoice.select_by_occupancy
  · intro i j
    obtain ⟨_,_,entry⟩ := column_cells h seen i j
    simp [entry]
  · intro i j
    obtain ⟨_,_,entry⟩ := column_cells h seen i j
    unfold BindingChoice.binding
    rw [entry]
    cases i <;> cases j <;> rfl

private theorem closed : Source.openSource.Closed :=
  (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finished : ReferenceDriver.finish? compareRequests 34 openStart = some driver := by
  have found : (ReferenceDriver.finish? compareRequests 34 openStart).isSome = true := by decide +kernel
  unfold driver
  cases h : ReferenceDriver.finish? compareRequests 34 openStart <;> simp_all

private theorem native : Schedule.Trace (RefFire compareRequests) driver.past.reverse openStart driver := by
  obtain ⟨⟨_,_,pre⟩,_⟩ := ReferenceDriver.sound finished
  obtain ⟨fs,tr,_⟩ := pre.labels
  simpa only [FixedReference.past_of_trace tr,List.append_nil,List.reverse_reverse,Trace.openStart] using tr

private def checked (c : SourceHistoryJoin.Contact) : Bool :=
  (key c.state c.positive c.negative).any fun pair =>
    if c.answer then decide (Column openStart.net pair false ∨ Column openStart.net pair true)
    else (coordinates openStart.net pair false false).isNone && key openMeet 18 23 == some pair

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_all : contacts.all checked = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem driver_observations : driver.past.length = 34 ∧ contacts.map (·.answer) = [false,true,true] ∧
    (contacts.map fun c => (report OpenLocalHistory.innerFirst c).bind BindingChoice.select) =
      [none,some true,some true] := by decide +kernel

private theorem named (c) (mem : c ∈ contacts) : (key c.state c.positive c.negative).isSome = true := by
  have ok := List.all_eq_true.mp checked_all c mem
  cases hit : key c.state c.positive c.negative <;> simp_all [checked]

/-- The reader recognizes the two residual principals by their producing
    patches. It asks for neither the current action nor a recorded choice. -/
def Read : SourceTableSemantics.Reader := fun t r p n xs rows =>
  t = Source.openSource ∧ r.initialNet = openStart.net ∧ HistoryOracle.LiveFan r p n ∧ Exposes xs ∧
    ∃ pair, key r p n = some pair ∧ (coordinates r.initialNet pair false false).isSome = true ∧
      rows = table r.initialNet pair xs

theorem compatible : SourceTableSemantics.Compatible Read where
  named _ _ h _ := by
    obtain ⟨_,_,_,_,pair,hit,_,_⟩ := h
    simp [hit]
  transport _ pre post _ live pos neg h := by
    obtain ⟨t,base,_,seen,pair,hit,on,rows⟩ := h
    have same := (RefState.initialNet_steps post).trans (RefState.initialNet_steps pre).symm
    obtain ⟨px,nx⟩ := ProducerBindingTransport.key_iff.mp hit
    exact ⟨t,same.trans base,live,seen,pair,ProducerBindingTransport.key_iff.mpr
      ⟨pos.symm.trans px,neg.symm.trans nx⟩,same.symm ▸ on,same.symm ▸ rows⟩
  agrees _ pre h pick := by
    obtain ⟨rfl,base,live,seen,pair,hit,on,rfl⟩ := h
    have initEq := (RefState.initialNet_of_steps pre).symm.trans base
    have start : refInit _ Source.openSource = openStart := congrArg (fun g => RefState.mk g []) initEq
    have reached := start ▸ pre
    have halt := (ReferenceDriver.sound finished).2
    obtain ⟨c,mem,k,donor,here⟩ := ProducerScheduleCoverage.matches_live (A := Source.openPlace) closed native halt named reached live
    cases Option.some.inj (here.symm.trans hit)
    obtain ⟨_,old⟩ := TraceSourceJoin.reached (.nil (s := openStart)) native c mem
    obtain ⟨active,recorded⟩ := TraceContactCommit.realized native c mem
    have equal := (OnePrincipalCorrespondence.waiting (side := .pos) (A := Source.openPlace) closed reached old live active
      (ProducerBindingTransport.key_iff.mp here).1 (ProducerBindingTransport.key_iff.mp donor).1).2
    have check := List.all_eq_true.mp checked_all c mem
    rw [base] at on pick
    cases bit : c.answer with
    | false =>
      have miss := (show (coordinates openStart.net pair false false).isNone = true ∧ key openMeet 18 23 = some pair
        by simpa [checked,donor,bit] using check).1
      cases e : coordinates openStart.net pair false false <;> simp_all
    | true =>
      have layout : Column openStart.net pair false ∨ Column openStart.net pair true := by simpa [checked,donor,bit] using check
      have ann := layout.elim (fun a => column_ann a seen) (fun a => column_ann a seen)
      exact equal.trans (recorded.trans (bit.trans (Option.some.inj (ann.symm.trans pick))))

abbrev reader := SourceTableSemantics.union OpenSourceTable.withOpen Read
theorem reader_compatible : SourceTableSemantics.Compatible reader := OpenSourceTable.union_compatible.union compatible

/-- On any native schedule, an arbitrary exposing source script supplies all
    four cells at the waiting pair. The donor trace identifies the producers;
    its recorded bit does not occur in either source reader. -/
theorem all_sites (pre : Steps (RefStep compareRequests) k openStart r) (live : HistoryOracle.LiveFan r p n)
    (seen : Exposes xs) : ∃ rows, reader Source.openSource r p n xs rows ∧
      BindingChoice.select rows = some (compareRequests r p n) := by
  obtain ⟨c,mem,pair,donor,here⟩ := ProducerScheduleCoverage.matches_live (A := Source.openPlace) closed native
    (ReferenceDriver.sound finished).2 named pre live
  obtain ⟨_,old⟩ := TraceSourceJoin.reached (.nil (s := openStart)) native c mem
  obtain ⟨active,recorded⟩ := TraceContactCommit.realized native c mem
  have same := (OnePrincipalCorrespondence.waiting (side := .pos) (A := Source.openPlace) closed pre old live active
    (ProducerBindingTransport.key_iff.mp here).1 (ProducerBindingTransport.key_iff.mp donor).1).2.trans recorded
  have base := RefState.initialNet_of_steps pre
  have cert := List.all_eq_true.mp checked_all c mem
  rw [same]
  cases bit : c.answer with
  | false =>
    have shape : (coordinates openStart.net pair false false).isNone = true ∧ key openMeet 18 23 = some pair := by
      simpa only [checked,donor,Option.any_some,bit,Bool.false_eq_true,if_false,Bool.and_eq_true,beq_iff_eq] using cert
    exact ⟨_,Or.inl (Or.inr ⟨rfl,base,live,⟨pair,here,shape.2⟩,seen,rfl⟩),
      OpenSourceTable.selects (Trace.open_reachable compareRequests) Trace.open_no_earlier Trace.open_active seen⟩
  | true =>
    have shape : Column openStart.net pair false ∨ Column openStart.net pair true := by simpa [checked,donor,bit] using cert
    have col : ∃ b, Column r.initialNet pair b := base ▸ shape.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
    obtain ⟨b,layout⟩ := col
    exact ⟨_,Or.inr ⟨rfl,base,live,seen,pair,here,by rw [layout false false]; rfl,rfl⟩,column_ann layout seen⟩

theorem coverage : SourceTableReference.Covered reader Source.openPlace Source.openSource := by
  intro fs r p n prior live
  have pre := ((SourceTableSemantics.explained_iff reader_compatible closed (.nil (s := openStart))).mp prior).1.steps
  obtain ⟨rows,src,pick⟩ := all_sites pre live OpenLocalHistory.orders_expose.1
  exact ⟨_,_,rows,src,pick⟩

theorem every_crossing (pre : Schedule.Trace (SourceTableSemantics.Fires reader Source.openSource) fs openStart r)
    (live : HistoryOracle.LiveFan r p n) (seen : Exposes xs) :
    ∃ rows d f u, reader Source.openSource r p n xs rows ∧
      (∀ choice, PreservesBinding (BindingChoice.binding rows) choice ↔ choice = d) ∧
      SourceTableCrossing.Crosses reader Source.openSource r p n d f u := by
  have history := ((SourceTableSemantics.explained_iff reader_compatible closed (.nil (s := openStart))).mp pre).1
  obtain ⟨rows,read,pick⟩ := all_sites history.steps live seen
  obtain ⟨f,u,crossing⟩ := (SourceTableCrossing.crosses_iff reader_compatible closed pre live).mpr ⟨xs,rows,read,pick⟩
  exact ⟨rows,_,f,u,read,((BindingChoice.select_eq_some_iff ..).mp pick).2,crossing⟩

end S8S10.PortOrigin.OpenResidualSource
