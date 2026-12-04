import S8S10.BinderSocketReports
import S8S10.BinderSocketExclusion
import S8S10.FrozenCheckpointGraphs
import S8S10.FrozenBinderProducers

namespace S8S10.PortOrigin.FrozenBinderWitness

open TwoCommReadbackExample (source closed numeral)
open LampingFrozenAdmission (seed)
open SourceReportSchedules (reader Selects)
open ProducerBindingTransport (key Key)
open BinderSocketReports (Method test search equal)
open NativeBinderSocketRead (Arms)
open FiniteSourceHistory (initial run check)
open Development (Marked Mark)
open FanJointWitness (Cells)
open Source (Addr)
open Schedule (Trace Steps Terminal)
open SourceHistoryJoin (Contact)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

abbrev g := compileRoot allLAPP source

/-- A cheap choice of one witness path. Its bits are audited against
    unconditional source evidence below. It is not used by any reader. -/
private def witness : Oracle := fun r _ _ => ![13,14,36,37,41,42].contains r.past.length
def stop := Nat.repeat (ReferenceDriver.tick witness) 89 seed
abbrev fs := stop.past.reverse
def sites := TraceSourceJoin.contacts [] fs
theorem count : sites.length = 18 := by decide +kernel
def event (i : Fin 18) := sites[i.val]'(by rw [count]; exact i.isLt)
abbrev id := FrozenBinderProducers.get
theorem named : ∀ i : Fin 18, key (event i).state (event i).positive (event i).negative = some (id i) := by decide +kernel

theorem raw : ∃ o, Trace (RefFire o) fs seed stop := by
  obtain ⟨_,path⟩ := ReferenceDriver.repeat_prefix witness 89 seed
  obtain ⟨labels,tr,_⟩ := path.labels
  change Trace (RefFire witness) labels seed stop at tr
  refine ⟨witness,?_⟩
  unfold fs
  rw [FixedReference.past_of_trace tr]
  simpa only [seed,refInit,List.append_nil,List.reverse_reverse] using tr

theorem endpoint : fs.length = 89 ∧ NoActivePair nativeSignature stop.net ∧
    Readback.graphRoot? (graphOf stop.net) = some (numeral 9) := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  apply (ref_terminal_iff witness stop).mp
  apply ReferenceDriver.next_none.mp
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

def tries : List (List Addr × Addr × Method) :=
  ([([],[]),([[]],[.body])] : List (List Addr × Addr)).flatMap fun (pre,cut) =>
    [Method.sockets,.cut,.interval,.child].map (pre,cut,·)

private theorem witnesses : ∀ i : Fin 18, (search source g (id i) tries).isSome := by decide +kernel
def report (i : Fin 18) := (search source g (id i) tries).get (witnesses i)
abbrev rows (i : Fin 18) := (report i).2

theorem witnessed (i : Fin 18) : BinderSocketReports.computed source g (id i) (report i).1 (rows i) :=
  (BinderSocketReports.reports_iff closed).mpr (BinderSocketReports.certifies (Option.some_get _).symm)

theorem records : ∀ i : Fin 18, BindingChoice.select (rows i) = some (event i).answer := by decide +kernel

def direct (i : Fin 18) := NativeBinderSocketRead.decode source g (id i)
private theorem decoded : ∀ i : Fin 18, (direct i).isSome := by decide +kernel
def arms (i : Fin 18) := (direct i).get (decoded i)
theorem decoded_eq (i : Fin 18) : direct i = some (arms i) := (Option.some_get _).symm

def variables (a : Arms) := a.variables.first ++ a.variables.second
/-- A small superset of the names used by the native decoders. -/
private def leftUse : Addr := [.fn,.body,.body,.fn]
private def rightUse : Addr := [.fn,.body,.body,.arg,.fn]
private def u0 : Addr := [.arg,.body,.body,.fn]
private def u1 : Addr := [.arg,.body,.body,.arg,.fn]
private def u2 : Addr := [.arg,.body,.body,.arg,.arg,.fn]
private def finalUse : Addr := [.arg,.body,.body,.arg,.arg,.arg]
def needed : List Mark := [u0,u1,u2,finalUse].flatMap fun v =>
  ([[],[leftUse],[rightUse]] ++ [u0,u1,u2].map (fun u => [leftUse,u,rightUse])).map fun trail => ⟨v,trail⟩
private theorem included : ∀ i : Fin 18, (variables (arms i)).all needed.contains := by decide +kernel
def originalOwner (x : Mark) := (Source.binderAt source x.origin).map fun b => (⟨b,x.copies⟩ : Mark)
def correct (s : Marked) := needed.all fun x => (VariablePortReference.owner s x).all fun b => some b == originalOwner x

/-- Compute over syntax and copy histories only. No bound on the length of
    a source script is used, and a missing observation implies no binding. -/
private theorem candidateOwners : needed.all (fun x =>
    (OrderedCopyHistories.candidates source x).all fun b => originalOwner x == some b) = true := by decide +kernel

theorem owners (path : FiniteSourceHistory.Reach (initial source) s) (i : Fin 18)
    (x : Mark) (mem : x ∈ variables (arms i)) (hit : VariablePortReference.owner s x = some b) :
    originalOwner x = some b := by
  have inside := List.contains_iff_mem.mp (List.all_eq_true.mp (included i) x mem)
  exact BinderSocketExclusion.owner_agrees closed path (fun b hb =>
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp candidateOwners x inside) b hb)) hit

/-- Four splitter crossings have no complete direct snapshot even
    though they have a source substitution or parent-column report. -/
def disjoint : List (Fin 18) := [1,2,8,9]
private def obstacles : List (Mark × Mark) :=
  [([leftUse],[]),([leftUse,u0,rightUse],[rightUse])].flatMap fun (before,after_) =>
    [u0,u1].map fun v => (⟨[.arg],before⟩,⟨v,after_⟩)
private theorem conflicts : obstacles.all (fun (b,v) =>
    (OrderedCopyHistories.candidates source v).all (BinderSocketExclusion.conflict b)) = true := by decide +kernel
private theorem required : disjoint.all fun i => obstacles.any fun (b,v) =>
    ((arms i).binders.first ++ (arms i).binders.second).contains b && (variables (arms i)).contains v := by decide +kernel

private theorem not_ready (i : Fin 18) (off : i ∈ disjoint) (path : FiniteSourceHistory.Reach (initial source) s) :
    NativeBinderSocketRead.available (arms i) s (VariablePortReference.owner s) = false := by
  obtain ⟨⟨b,v⟩,mem,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp required i off)
  obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp hit
  exact BinderSocketExclusion.unavailable closed path (List.contains_iff_mem.mp pos)
    (List.contains_iff_mem.mp neg) (List.all_eq_true.mp (List.all_eq_true.mp conflicts (b,v) mem))

private def alternatives (i : Fin 18) :=
  ((i ∈ disjoint) || equal ((arms i).cells originalOwner) (rows i)) &&
  ([false,true].all fun m => (BinderSocketReports.decoder m source g (id i)).all fun p => equal p.cells (rows i)) &&
  (CopiedFanReports.site g (id i)).all fun _ => equal (CommResidualPorts.candidates g (id i).1 (id i).2) (rows i)

private theorem same : ∀ i : Fin 18, alternatives i = true := by decide +kernel

/-- Includes all finite scripts, all successful methods and all four
    marked lists. No supplied decision or equality of scripts is required. -/
theorem determined (i : Fin 18) (read : BinderSocketReports.computed source g (id i) xs w) : w = rows i := by
  obtain ⟨⟨first,wins⟩,child⟩ := (by simpa only [alternatives,Bool.and_eq_true_iff] using same i :
    ((_ || _) = true ∧ _ = true) ∧ _ = true)
  rcases (BinderSocketReports.reports_iff closed).mp read with r | r | r | r
  · obtain ⟨a,s,found,ran,obs⟩ := r
    cases Option.some.inj (found.symm.trans (decoded_eq i))
    have path := FiniteSourceHistory.reach_of_run ran
    rcases Bool.or_eq_true_iff.mp first with off | eq
    · have mem : i ∈ disjoint := by simpa using off
      have no := not_ready i mem path
      simp [NativeBinderSocketRead.observe,no] at obs
    · exact (NativeBinderSocketRead.fixed (model := originalOwner) obs (fun x mem _ hit => owners path i x mem hit)).trans
        (BinderSocketReports.equal_iff.mp eq)
  · obtain ⟨p,hit,dev⟩ := r
    have law := List.all_eq_true.mp wins false (by simp)
    rw [hit] at law
    exact (CopyScopeHistory.value dev).trans (BinderSocketReports.equal_iff.mp law)
  · obtain ⟨p,hit,dev⟩ := r
    have law := List.all_eq_true.mp wins true (by simp)
    rw [hit] at law
    exact (CopyScopeHistory.value dev).trans (BinderSocketReports.equal_iff.mp law)
  · obtain ⟨p,b,s,hit,win,rfl⟩ := r
    rw [hit] at child
    exact (CopiedFanWindow.determined allLAPP closed hit win).trans (BinderSocketReports.equal_iff.mp child)

end S8S10.PortOrigin.FrozenBinderWitness
