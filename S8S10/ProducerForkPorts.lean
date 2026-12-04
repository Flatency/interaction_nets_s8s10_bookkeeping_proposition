import S8S10.ProducerShellFrontier
import S8S10.ProducerShellRows


namespace S8S10.PortOrigin.ProducerForkPorts

open Source (Addr binderAt)
open Development (Mark Marked)
open RepeatedSource (markAt)
open CompletePortLamping (Arm Ports PortMap ports graphReports table transported lexical)
open CompiledSiteNames (Name)
open TotalProducerHistory (Tree)
open SourceForkRequests (Request lookup)
open FiniteSourceHistory (run initial)
open ReferenceExamples (omega)
open OmegaAuditedOrigins (g seed)
open OmegaPrefixReplay (conservative)
open ProducerShellFrontier (firstKey operandKey)
open SourceTableSemantics (Justifies Fires)

set_option maxRecDepth 100000

/-- Only an original compiler fork can use this interpretation. Resolve its
    source name before reading the two ordered lists of lexical uses. -/
def request (t : Term) (g : Net Tag) : Tree Name → Option Request
  | .input name => do
    let A := SourcePlacementRecovery.fromGraph g
    let (id,.dupNeg) ← CompiledSiteNames.resolve A t name | none
    lookup A t id
  | .output .. => none

theorem request_truth {g : Net Tag} (found : request t g tree = some q) : SourceForkRequests.Truth t q := by
  cases tree with
  | output => cases found
  | input name =>
    unfold request at found
    obtain ⟨⟨id,tag⟩,_,rest⟩ := Option.bind_eq_some_iff.mp found
    cases tag <;> try contradiction
    exact SourceForkRequests.truth rest

/-- Restrict the variable to the body of a surviving occurrence of the
    input binder and to one of the original use sites on this auxiliary arm. -/
def arm (t : Term) (s : Marked) (q : Request) (branch : Bool) : Arm :=
  let owners := (LambdaSocketRows.shells s t ⟨q.owner,[]⟩ []).map Prod.fst
  let sites := if branch then q.right else q.left
  if owners.isEmpty then none else some fun v _ =>
    owners.any (fun p => (p ++ [Branch.body]).isPrefixOf v) &&
      (markAt s v).any (fun m => sites.contains m.origin)

def map : PortMap := fun t g positive tree ps s i =>
  match ProducerShellPorts.fromTree t g positive tree with
  | some _ => ProducerShellPorts.map t g positive tree ps s i
  | none => if positive then none else (request t g tree).bind (fun q => arm t s q i)

/-- Also preserves empty arms whenever the original shell producer was
    recognized but its particular ticket is not present at this checkpoint. -/
theorem shell_arm {g : Net Tag} (matched : ProducerShellPorts.fromTree t g polarity tree = some tickets) :
    map t g polarity tree xs s i = ProducerShellPorts.map t g polarity tree xs s i := by
  simp [map,matched]

theorem shell_reports {g : Net Tag} (pos : ProducerShellPorts.fromTree t g true k.1 = some pt)
    (neg : ProducerShellPorts.fromTree t g false k.2 = some nt) :
    graphReports map t g k xs w ↔ graphReports ProducerShellPorts.map t g k xs w := by
  apply exists_congr
  intro s
  have equal : ports map t g k xs s = ports ProducerShellPorts.map t g k xs s := by
    unfold ports
    congr 1 <;> funext i <;> first | exact shell_arm pos | exact shell_arm neg
  simp only [equal]

abbrev reader := CompleteKeyReference.reader (graphReports map)

private theorem ct : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Scoped,Term.Closed]

def initialRequest : Request :=
  ⟨[.arg],[.arg,.body,.arg],[[.arg,.body,.fn]],[[.arg,.body,.arg]]⟩

theorem first_request : request omega g firstKey.2 = some initialRequest := by decide +kernel

/-- All four lists carry the marks of the actual variable and its lambda in
    that copy. Each of the two source uses occurs in each copied lambda. -/
theorem first_rows :
    graphReports map omega g firstKey [[]] (OmegaGenerationReport.crossingRows 0) := by
  apply (CompletePortLamping.reports_iff map ct).mpr
  refine ⟨(OmegaDynamicSource.call 1).term,OmegaDynamicSource.source_history 1,?_⟩
  rw [ProducerShellRows.fast_eq]
  funext i j
  cases i <;> cases j <;> decide +kernel

theorem first_comm : Justifies reader omega (conservative 7) 14 7 false :=
  ⟨[[]],_,⟨firstKey,ProducerShellFrontier.first_name,first_rows⟩,rfl⟩

private abbrev fnUse : Addr := [.fn,.body,.fn]
private abbrev argUse : Addr := [.fn,.body,.arg]
private abbrev ticket : Mark := ⟨[.arg],[fnUse]⟩
private abbrev mixed (m : Mark) := fnUse ∈ m.copies ∧ argUse ∈ m.copies

/-- After two root betas both uses of the initial function are in the copy
    histories of both remaining lambdas. Further substitutions retain them. -/
private theorem mixed_owners (k : Nat) :
    mixed (OmegaDynamicSource.call (k+2)).fn.ports.owner ∧
      mixed (OmegaDynamicSource.call (k+2)).arg.ports.owner := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have keep (use : Mark) (obj : Mark) (seen : mixed obj) : mixed (Lineage.inserted use obj) :=
      ⟨List.mem_append_right _ seen.1,List.mem_append_right _ seen.2⟩
    exact ⟨keep _ _ ih.2,keep _ _ ih.2⟩

private theorem rejects_mixed (h : mixed m) : LambdaSocketRows.accepts omega ticket m = false := by
  have owner : binderAt omega fnUse = some [.fn] := by decide
  have uses : Source.usesOf omega [.fn] = [fnUse,argUse] := by decide
  simp [LambdaSocketRows.accepts,LambdaSocketRows.fork,owner,uses,h.1,h.2]

private theorem no_shell (c : OmegaDynamicSource.Call)
    (l : LambdaSocketRows.accepts omega ticket c.fn.ports.owner = false)
    (r : LambdaSocketRows.accepts omega ticket c.arg.ports.owner = false) :
    LambdaSocketRows.shells c.term omega ticket [] = [] := by
  simp [LambdaSocketRows.shells,FiniteSourceHistory.addresses,RepeatedLocalHistory.subtree,
    OmegaDynamicSource.Call.term,OmegaDynamicSource.Lambda.term,OmegaDynamicSource.Lambda.body,l,r,guard]

theorem first_positive_missing (k : Nat) (ne : k ≠ 1) :
    (ports map omega g firstKey xs (OmegaDynamicSource.call k).term).positive false = none := by
  cases k with
  | zero => change (ports map omega g firstKey [] (OmegaDynamicSource.call 0).term).positive false = none
            apply Option.isNone_iff_eq_none.mp
            decide +kernel
  | succ k =>
    cases k with
    | zero => contradiction
    | succ k =>
      have ⟨l,r⟩ := mixed_owners k
      have empty := no_shell _ (rejects_mixed l) (rejects_mixed r)
      change map omega g true firstKey.1 xs (OmegaDynamicSource.call (k+2)).term false = none
      rw [shell_arm ProducerShellFrontier.first_arms.1]
      simp only [ProducerShellPorts.map,ProducerShellFrontier.first_arms.1]
      change ProducerShellPorts.arm omega (OmegaDynamicSource.call (k+2)).term true ticket = none
      simp [ProducerShellPorts.arm,empty]

/-- A legal script of any length is eligible at this complete key exactly when
    it contains one root beta, in which case the four marked wires force COMM. -/
theorem first_on_script (xs : List Addr) (d : Bool) :
    (∃ w, graphReports map omega g firstKey xs w ∧ BindingChoice.select w = some d) ↔
      xs = [[]] ∧ d = false := by
  constructor
  · rintro ⟨w,rpt,selected⟩
    obtain ⟨s,ran,rfl⟩ := rpt
    have legal : run (OmegaDynamicSource.call 0).term xs = some s := ran
    obtain ⟨allRoots,snapshot⟩ := OmegaDynamicSource.legal_suffix legal
    simp only [Nat.zero_add] at snapshot
    subst s
    by_cases size : xs.length = 1
    · have script : xs = [[]] := by rw [size] at allRoots; exact allRoots
      subst xs
      obtain ⟨u,other,sameRows⟩ := first_rows
      cases Option.some.inj (other.symm.trans ran)
      rw [sameRows] at selected
      exact ⟨rfl,(Option.some.inj (show some false = some d from selected)).symm⟩
    · have full := ((BindingChoice.select_eq_some_iff ..).mp selected).1 false false
      simp [CompletePortLamping.table,first_positive_missing xs.length size] at full
  · rintro ⟨rfl,rfl⟩; exact ⟨_,first_rows,rfl⟩

/-- Identifying the same complete producer name suffices on any native
    schedule with this input. Neither addresses nor prior answers enter the test. -/
theorem first_at_key (initEq : r.initialNet = g) (id : CompleteMeetingKeys.key omega r p n = some firstKey)
    (d : Bool) : Justifies reader omega r p n d ↔ d = false := by
  constructor
  · rintro ⟨xs,w,⟨nm,actual,rpt⟩,selected⟩
    cases Option.some.inj (actual.symm.trans id)
    exact ((first_on_script xs d).mp ⟨w,initEq ▸ rpt,selected⟩).2
  · rintro rfl
    exact ⟨[[]],_,⟨firstKey,id,initEq.symm ▸ first_rows⟩,rfl⟩

theorem first_choice (d : Bool) : Justifies reader omega (conservative 7) 14 7 d ↔ d = false :=
  first_at_key rfl ProducerShellFrontier.first_name d

theorem first_extension :
    Schedule.Trace (Fires reader omega) (conservative 8).past.reverse seed (conservative 8) := by
  apply SourceTableSemantics.realize (OmegaPrefixReplay.conservative_trace 8)
  intro c member
  have keys : (TraceSourceJoin.contacts [] (conservative 8).past.reverse).map
      (fun a => (CompleteMeetingKeys.key omega a.state a.positive a.negative,a.answer)) =
      [(some firstKey,false)] := by decide +kernel
  change c ∈ TraceSourceJoin.contacts [] (conservative 8).past.reverse at member
  have eq := List.mem_map_of_mem (f := fun a : SourceHistoryJoin.Contact =>
    (CompleteMeetingKeys.key omega a.state a.positive a.negative,a.answer)) member
  rw [keys,List.mem_singleton,Prod.mk.injEq] at eq
  obtain ⟨_,before⟩ := TraceSourceJoin.reached (seed := seed) .nil (OmegaPrefixReplay.conservative_trace 8) c member
  exact ⟨[[]],OmegaGenerationReport.crossingRows 0,⟨firstKey,eq.1,by rw [RefState.initialNet_of_steps before]; exact first_rows⟩,
    by rw [eq.2]; rfl⟩

theorem operand_gap (id : CompleteMeetingKeys.key omega r p n = some (operandKey j))
    (initEq : r.initialNet = g) (d : Bool) : ¬ Justifies reader omega r p n d := by
  rintro ⟨xs,w,⟨other,code,s,_,rfl⟩,pick⟩
  cases Option.some.inj (id.symm.trans code)
  have full := ((BindingChoice.select_eq_some_iff ..).mp pick).1 false false
  simp [CompletePortLamping.table,ports,map,initEq,(ProducerShellFrontier.operand_arms j).1] at full

theorem next_gap (d : Bool) : ¬ Justifies reader omega (conservative 8) 25 18 d :=
  operand_gap ProducerShellFrontier.operand_names.1 rfl d

theorem not_covered : ¬ SourceDecisionView.Covered reader ReachableSourceReference.closedInputs := by
  have live : HistoryOracle.LiveFan (conservative 8) 25 18 := by
    unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
    decide +kernel
  let site : SourceDecisionView.Site reader ReachableSourceReference.closedInputs :=
    ⟨allLAPP,omega,ct,_,conservative 8,25,18,first_extension,live⟩
  intro all_
  obtain ⟨d,h⟩ := all_ site
  exact next_gap d h

end S8S10.PortOrigin.ProducerForkPorts

