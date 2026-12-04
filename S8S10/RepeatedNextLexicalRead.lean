import S8S10.RepeatedNextPhysicalRead
import S8S10.SourceTableCrossing
import S8S10.RepeatedNewbornResidualScan

namespace S8S10.PortOrigin.RepeatedNextLexicalRead

open Source (Addr binderAt)
open Development (Marked)
open FiniteSourceHistory (run)
open RepeatedSource (source markAt innerAfter)
open RepeatedNextOriginTable (Origin Wire rows newbornWire)
open RepeatedNewbornResidualScan (calls occurrence)
open RepeatedNextPhysicalInterval (Phys locate pairing)
open RepeatedNextPhysicalRead (Continues)
open ExtendedSourceMachine (Read Fires)
open Schedule (Trace)
open GroupedReferenceProjection (charge)

/-- Each cell proposes a variable address and a lambda address in the
    same residual term. A failed lexical lookup remains undefined. -/
abbrev Ports := Bool → Bool → Addr × Addr

def cells (s : Marked) (ports : Ports) : FanJointWitness.Cells := fun i j => do
  let (v,b) := ports i j
  let actual ← binderAt s.erase v
  if actual = b then return [(← markAt s v, ← markAt s actual)] else return []

def newbornPorts (use : Bool) : Ports := fun i j =>
  (occurrence i use,innerAfter j ++ [.fn])

def identityPorts (w : GeneralIdentityBindings.Window d s cut) : Ports := fun i j =>
  ((cut ++ (w.uses.get j ++ w.owner)) ++ [.body],cut ++ (w.uses.get i ++ w.owner))

/-- Source coordinates determined by the producer. At a COMM output the
    row supplies the variable. At a lambda copy the column supplies it. -/
inductive Layout (r : RefState) (p n : Nat) : List Addr → Ports → Prop
  | newborn (use : Bool)
      (pin : (SocketCausality.atNode r p .dupPos).bind RepeatedNewbornPin.outputUse = some use)
      (found : FrozenFanContact.locate r p n = some (RepeatedNewbornObservation.sourceSite use)) :
      Layout r p n calls (newbornPorts use)
  | identity (found : GeneralIdentityBindings.locate r p n = some d)
      (before : run (FiniteSourceHistory.initial source) xs = some s)
      (w : GeneralIdentityBindings.Window d s cut) :
      Layout r p n (xs ++ [cut]) (identityPorts w)

theorem newborn_cells (use : Bool) :
    cells RepeatedSource.beforeInner (newbornPorts use) = rows (newbornWire use) := by
  funext i j
  have ⟨bound,wire⟩ := RepeatedNewbornResidualScan.residual_wire i use
  obtain ⟨b,h,vm,bm⟩ := IdentityOperandCells.wire_iff.mp wire
  cases Option.some.inj (h.symm.trans bound)
  by_cases same : i = j
  · subst j
    simp [cells,newbornPorts,bound,vm,bm,rows]
  · have apart : innerAfter i ++ [.fn] ≠ innerAfter j ++ [.fn] := by
      cases i <;> cases j <;> simp_all [innerAfter]
    simp [cells,newbornPorts,bound,apart,rows,same]

/-- Take one actual source snapshot for all four cells. The source script
    can end as soon as the necessary binders exist. -/
theorem snapshot (birth : Origin r p n xs edges) :
    ∃ ys ports s, Layout r p n ys ports ∧ run (FiniteSourceHistory.initial source) ys = some s ∧
      cells s ports = rows edges := by
  cases birth with
  | newborn use pin found =>
    exact ⟨_,_,_,.newborn use pin found,RepeatedNewbornResidualScan.call_steps,newborn_cells use⟩
  | identity d obj req pos neg found before w fired =>
    exact ⟨_,_,_,.identity found before w,(CompiledIdentityBinding.after_script before).trans fired,
      funext fun i => funext fun j => GeneralIdentityBindings.cell_value w fired i j⟩

private theorem lexical_choice (table : cells s ports = rows edges) :
    BindingChoice.select (cells s ports) = some true := by
  rw [table]
  apply BindingChoice.select_by_occupancy
  · intro i j
    simp [rows]
  · intro i j
    cases i <;> cases j <;> simp [rows,BindingChoice.binding,Patch.supports_ann]

/-- Test a proposed variable/owner pair directly against the de Bruijn
    binding relation, including the two crossed proposals. -/
theorem bound_iff (table : cells s ports = rows edges) (i j : Bool) :
    binderAt s.erase (ports i j).1 = some (ports i j).2 ↔ i = j := by
  have entry := congrFun (congrFun table i) j
  rcases h : ports i j with ⟨v,b⟩
  simp only [cells,h,rows] at entry
  cases own : binderAt s.erase v with
  | none => simp [own] at entry
  | some actual =>
    by_cases isOwner : actual = b
    · subst b
      have marks := LexicalWireMarks.total s own
      obtain ⟨vm,hv⟩ := Option.isSome_iff_exists.mp marks.1
      obtain ⟨bm,hb⟩ := Option.isSome_iff_exists.mp marks.2
      by_cases eq : i = j <;> simp_all
    · by_cases eq : i = j <;> simp_all

/-- Locate the next fan by its presence in the physical log. Fetch its
    four bindings from a single reachable source term, then compare the
    unique preserving patch with this firing. The same reference successor
    works for every subsequent finite physical prefix. -/
theorem crossing (path : Trace Phys cs RepeatedNextPhysicalInterval.start target) (cut : locate cs = some (a,b)) :
    ∃ q h fs r f u xs edges ys ports s,
      Trace Phys (a.before ++ a.event :: b.before) RepeatedNextPhysicalInterval.start q ∧ Phys q b.event h ∧
      Trace Phys b.after_ h target ∧
      Trace (Fires source) fs RepeatedTrace.initial r ∧ fs.map charge = a.before ++ a.event :: b.before ∧
      graphOf (FrontCopyReplay.decode r) = q ∧ Fires source r f u ∧ b.event = charge f ∧
      graphOf (FrontCopyReplay.decode u) = h ∧ Origin r f.positiveId f.negativeId xs edges ∧
      Layout r f.positiveId f.negativeId ys ports ∧ run (FiniteSourceHistory.initial source) ys = some s ∧
      cells s ports = rows edges ∧ Read source r f.positiveId f.negativeId xs (cells s ports) ∧
      (∀ i j, binderAt s.erase (ports i j).1 = some (ports i j).2 ↔ i = j) ∧
      (edges false).2 ≠ (edges true).2 ∧
      (∀ d, PreservesBinding (BindingChoice.binding (cells s ports)) d ↔ d = true) ∧
      BindingChoice.select (cells s ports) = pairing b.event ∧ Continues u h := by
  obtain ⟨q,h,fs,r,f,u,xs,edges,pre,step,post,history,fees,here,fire,cost,there,
    birth,read,apart,_,_,ann,tail⟩ := RepeatedNextPhysicalRead.certified path cut
  obtain ⟨ys,ports,s,layout,ran,table⟩ := snapshot birth
  have selected := lexical_choice table
  exact ⟨q,h,fs,r,f,u,xs,edges,ys,ports,s,pre,step,post,history,fees,here,fire,cost,there,
    birth,layout,ran,table,table.symm ▸ read,bound_iff table,apart,((BindingChoice.select_eq_some_iff ..).mp selected).2,
    selected.trans ann.symm,tail⟩

private theorem replay_quiet {R : SourceTableSemantics.Reader}
    (tr : Trace (SourceTableSemantics.Fires R t) hs u z)
    (quiet : FirstCommPhysicalPrefixes.NoMeeting (hs.map charge)) (o : Oracle) :
    Trace (RefFire o) hs u z := by
  induction tr with
  | nil => exact .nil
  | @cons _ f _ _ _ step _ ih =>
    obtain ⟨_,native⟩ := step.1
    exact .cons (FixedReference.switch_nonfan native (quiet (charge f) (by simp)) o)
      (ih (fun c mem => quiet c (List.mem_cons_of_mem _ mem)))

/-- From the predecessor of the selected encounter, a total oracle replays
    its frame and the entire quiet interval iff it supplies the bit forced
    by the lexical wires at this one pair. The successor is fixed before
    the scheduler chooses the length or contents of the interval. -/
theorem quiet_replay_iff (path : Trace Phys cs RepeatedNextPhysicalInterval.start target)
    (cut : locate cs = some (a,b)) :
    ∃ fs r f u h ys ports s edges,
      Trace (Fires source) fs RepeatedTrace.initial r ∧
      fs.map charge = a.before ++ a.event :: b.before ∧
      Fires source r f u ∧ charge f = b.event ∧ graphOf (FrontCopyReplay.decode u) = h ∧
      Trace Phys b.after_ h target ∧ Layout r f.positiveId f.negativeId ys ports ∧
      run (FiniteSourceHistory.initial source) ys = some s ∧ cells s ports = rows edges ∧
      (∀ i j, binderAt s.erase (ports i j).1 = some (ports i j).2 ↔ i = j) ∧
      BindingChoice.select (cells s ports) = some true ∧
      ∀ {ds g}, Trace Phys ds h g → FirstCommPhysicalPrefixes.NoMeeting ds →
        ∃ hs z, ds = hs.map charge ∧ Trace (Fires source) hs u z ∧
          (∀ o, Trace (RefFire o) (f :: hs) r z ↔ o r f.positiveId f.negativeId = true) ∧
          RepeatedNextPhysicalRead.Observes z g := by
  obtain ⟨_,h,fs,r,f,u,_,edges,ys,ports,s,_,_,post,prior,fees,_,edge,cost,there,
    _,layout,ran,table,_,bound,_,_,agrees,tail⟩ := crossing path cut
  have selected := lexical_choice table
  have bit : f.action.pairing = some true := by
    simpa only [cost,pairing,GroupedReferenceProjection.charge,Option.bind_some] using
      agrees.symm.trans selected
  refine ⟨fs,r,f,u,h,ys,ports,s,edges,prior,fees,edge,cost.symm,there,post,layout,ran,table,bound,selected,?_⟩
  intro ds g actual quiet
  obtain ⟨hs,z,steps,paid,_,obs⟩ := tail actual
  refine ⟨hs,z,paid,steps,fun o => ⟨?_,?_⟩,obs⟩
  · intro tr
    cases tr with
    | cons head _ => exact SourceTableReference.recorded head bit
  · intro answer
    obtain ⟨_,native⟩ := edge.1
    exact .cons (SourcePrefixReplay.switch_step native
      (fun _ atFan => answer.trans (Option.some.inj (bit.symm.trans atFan))))
      (replay_quiet steps (paid ▸ quiet) o)

/-- Choose a waiting pair before it fires. Its producing sockets determine a
    reachable source snapshot. The lexical decision constructs a physical step
    at these principals and fixes the reference successor for every quiet tail. -/
theorem from_waiting_pair (past : Trace (Fires source) fs RepeatedTrace.initial r)
    (comm : ∃ f ∈ fs, f.action.pairing = some false) (live : HistoryOracle.LiveFan r p n) :
    ∃ ys ports s f u, Layout r p n ys ports ∧ run (FiniteSourceHistory.initial source) ys = some s ∧
      (∀ i j, binderAt s.erase (ports i j).1 = some (ports i j).2 ↔ i = j) ∧
      (∀ d, PreservesBinding (BindingChoice.binding (cells s ports)) d ↔ d = true) ∧
      f.positiveId = p ∧ f.negativeId = n ∧ f.action = actionOf .dupPos .dupNeg true ∧
      Fires source r f u ∧ Phys (graphOf (FrontCopyReplay.decode r)) (charge f) (graphOf (FrontCopyReplay.decode u)) ∧
      ∀ {ds target}, Trace Phys ds (graphOf (FrontCopyReplay.decode u)) target → FirstCommPhysicalPrefixes.NoMeeting ds →
        ∃ hs z, ds = hs.map charge ∧ Trace (Fires source) hs u z ∧
          (∀ o, Trace (RefFire o) (f :: hs) r z ↔ BindingChoice.select (cells s ports) = some (o r p n)) ∧
          RepeatedNextPhysicalRead.Observes z target := by
  have closed := RepeatedCoverageFrontier.closed
  have prior := ((SourceTableSemantics.explained_iff ExtendedSourceMachine.compatible closed
    (.nil (s := RepeatedTrace.initial))).mp past).1
  obtain ⟨xs,wires,birth,read,_,_,selected⟩ := RepeatedNextOriginTable.recover prior comm live
  obtain ⟨ys,ports,s,layout,ran,table⟩ := snapshot birth
  have pick := table.symm ▸ selected
  obtain ⟨f,u,crossing⟩ := (SourceTableCrossing.crosses_iff ExtendedSourceMachine.compatible closed past live).mpr
    ⟨xs,_,read,selected⟩
  refine ⟨ys,ports,s,f,u,layout,ran,bound_iff table,((BindingChoice.select_eq_some_iff ..).mp pick).2,
    crossing.positive,crossing.negative,crossing.action,crossing.strict,crossing.fire,?_⟩
  intro ds target suffix quiet
  obtain ⟨hs,z,fees,tr,_,replay,fuel,root⟩ := crossing.suffix suffix quiet
  exact ⟨hs,z,fees,tr,fun o => by rw [pick,replay o,Option.some.injEq]; exact eq_comm,fuel,root⟩

end S8S10.PortOrigin.RepeatedNextLexicalRead
