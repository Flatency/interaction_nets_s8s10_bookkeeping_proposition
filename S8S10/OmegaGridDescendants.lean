import S8S10.FrozenOperandPortBindings
import S8S10.ProducerPortFamilyExamples

namespace S8S10.PortOrigin.OmegaGridDescendants

open Source (Addr)
open Development (Mark Marked)
open OmegaDynamicSource (call arm)
open OmegaLampingProducerPorts (state leaf)
open OmegaGenerationReport (steps)
open ProducerShellFrontier (firstKey)
open OmegaAuditedOrigins (g)
open ReferenceExamples (omega)
open FiniteSourceHistory (run initial)
open RepeatedSource (markAt)
open LampingResidualOrigins (originAt parent wire)
open CommPortBindings (descendant row column)

/-- At birth the two ends of the first COMM grid expose the same constraint. -/
abbrev savedRow (i j : Bool) :=
  FrozenOperandPortBindings.map omega g false (row firstKey.1 firstKey.2 i) [[]] (state 1) j

abbrev savedColumn (i j : Bool) :=
  FrozenOperandPortBindings.map omega g true (column firstKey.1 firstKey.2 j) [[]] (state 1) i

theorem same_arm (i j : Bool) : savedRow i j = savedColumn i j :=
  (CommPortBindings.row_arm _ i j).trans (CommPortBindings.column_arm _ i j).symm

theorem at_birth (i j side use : Bool) :
    (savedRow i j).map (fun test => test (leaf side use) (arm side)) =
      some ((i == side) && (j == use)) := by
  cases i <;> cases j <;> cases side <;> cases use <;> decide +kernel

private theorem arg_origins (k : Nat) (use : Bool) :
    (call k).arg.ports.owner.origin = arm true ∧
      ((call k).arg.ports.uses.get use).origin = leaf true use := by
  cases use <;> induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact ih

/-- Refreshing the marks at any Omega cut and replaying a positive suffix
    sends each surviving binding to the matching use of that cut's argument.
    The binder guard is tested at the current end of the suffix. -/
theorem wire_after (birth k : Nat) (side use : Bool) (owner : Addr) :
    wire (state birth) (steps (k+1)) (leaf side use) owner =
      if owner = arm side then
        some ((leaf true use,(call birth).arg.ports.uses.get use),(arm true,(call birth).arg.ports.owner))
      else none := by
  have replay : run (initial (state birth).erase) (steps (k+1)) = some (state (k+1)) :=
    OmegaDynamicSource.source_history _
  obtain ⟨mv,mb⟩ := OmegaDynamicSource.bound_marks k side use
  have vo : originAt (state (k+1)) (leaf side use) = some (leaf true use) := by
    unfold originAt leaf
    rw [mv]
    exact congrArg some (arg_origins k use).2
  have bo : originAt (state (k+1)) (arm side) = some (arm true) := by
    unfold originAt
    rw [mb]
    exact congrArg some (arg_origins k use).1
  have ov : markAt (state birth) (leaf true use) = some ((call birth).arg.ports.uses.get use) := by
    cases use <;> rfl
  have ob : markAt (state birth) (arm true) = some (call birth).arg.ports.owner := rfl
  have bound : Source.binderAt (state (k+1)).erase (leaf side use) = some (arm side) :=
    (OmegaDynamicSource.four allLAPP k side use).2
  by_cases eq : owner = arm side
  · subst owner
    simp [wire,replay,bound,parent,vo,bo,ov,ob,guard]
  · simp [wire,replay,bound,eq,Ne.symm eq,guard]

/-- For every later generation and either end of the actual grid edge,
    only the old argument row and the variable's old column accept. A
    query at a different current binder fails before testing the old arms. -/
theorem descendant_grid (k : Nat) (i j side use : Bool) (owner : Addr) :
    let answer := if owner = arm side then some (i && (j == use)) else none
    descendant (state 1) (steps (k+1)) (savedRow i j) (leaf side use) owner = answer ∧
      descendant (state 1) (steps (k+1)) (savedColumn i j) (leaf side use) owner = answer := by
  dsimp only
  rw [← same_arm i j]
  apply and_self_iff.mpr
  have birth := at_birth i j true use
  cases h : savedRow i j with
  | none => simp [h] at birth
  | some test =>
    have bit : (i == true) = i := by cases i <;> rfl
    simp only [h,Option.map_some,Option.some.injEq,bit] at birth
    by_cases eq : owner = arm side <;> simp [descendant,wire_after,eq,birth]

theorem legal_grid (legal : run (state 1) ds = some u) (nonempty : ds ≠ [])
    (i j side use : Bool) (owner : Addr) :
    let answer := if owner = arm side then some (i && (j == use)) else none
    descendant (state 1) ds (savedRow i j) (leaf side use) owner = answer ∧
      descendant (state 1) ds (savedColumn i j) (leaf side use) owner = answer := by
  obtain ⟨roots,_⟩ := OmegaDynamicSource.legal_suffix legal
  cases ds with
  | nil => contradiction
  | cons p ps =>
    rw [show p :: ps = steps (ps.length+1) from roots]
    exact descendant_grid ps.length i j side use owner

/-- Both copies have an ancestor at the same old argument binder, but the
    variable and binder marks in the current crossing are the actual, distinct
    dynamic copies selected by the two current binder addresses. -/
theorem current_binders (k : Nat) (use : Bool) :
    (OmegaGenerationReport.wire (k+1) false use).2 ≠ (OmegaGenerationReport.wire (k+1) true use).2 ∧
      ∀ side, markAt (state (k+2)) (leaf side use) = some (OmegaGenerationReport.wire (k+1) side use).1 ∧
        markAt (state (k+2)) (arm side) = some (OmegaGenerationReport.wire (k+1) side use).2 :=
  ⟨OmegaDynamicSource.different_binders (k+2),fun side => OmegaDynamicSource.bound_marks (k+1) side use⟩

private abbrev ownerAt (k : Nat) (side : Bool) :=
  if side then (call k).arg.ports.owner else (call k).fn.ports.owner

private theorem both_uses (k : Nat) (side use : Bool) :
    leaf false use ∈ (ownerAt (k+2) side).copies := by
  induction k generalizing side with
  | zero => cases side <;> cases use <;> decide
  | succ k ih =>
    have prior := ih true
    cases side <;> exact List.mem_append_right _ prior

/-- Checked at an arbitrary cut, either original positive ticket requires
    exactly one of the initial function's two use sites in a surviving lambda.
    Both use sites occur in every owner after the second beta. -/
theorem reread_positive (k : Nat) (ne : k ≠ 1) (i : Bool) :
    FrozenOperandPortBindings.map omega g true firstKey.1 xs (state k) i = none := by
  change (CompletePortLamping.ports FrozenOperandPortBindings.map omega g firstKey xs (state k)).positive i = none
  rw [FrozenOperandPortBindings.first_ports]
  cases k with
  | zero =>
    change (CompletePortLamping.ports ProducerForkPorts.map omega g firstKey [] (state 0)).positive i = none
    cases i <;> apply Option.isNone_iff_eq_none.mp <;> decide +kernel
  | succ k =>
    cases k with
    | zero => contradiction
    | succ k =>
      let ticket : Mark := ⟨arm true,[leaf false i]⟩
      have bound : Source.binderAt omega (leaf false i) = some (arm false) := by cases i <;> decide
      have uses : Source.usesOf omega (arm false) = [leaf false false,leaf false true] := by decide
      have reject (side : Bool) : LambdaSocketRows.accepts omega ticket (ownerAt (k+2) side) = false := by
        simp [LambdaSocketRows.accepts,ticket,LambdaSocketRows.fork,bound,uses,both_uses]
      have l : LambdaSocketRows.accepts omega ticket (call (k+2)).fn.ports.owner = false := reject false
      have r : LambdaSocketRows.accepts omega ticket (call (k+2)).arg.ports.owner = false := reject true
      have empty : LambdaSocketRows.shells (state (k+2)) omega ticket [] = [] := by
        simp [LambdaSocketRows.shells,FiniteSourceHistory.addresses,RepeatedLocalHistory.subtree,
          OmegaDynamicSource.Call.term,OmegaDynamicSource.Lambda.term,OmegaDynamicSource.Lambda.body,l,r,guard]
      have missing : ProducerShellPorts.arm omega (state (k+2)) true ticket = none := by
        simp [ProducerShellPorts.arm,empty]
      change ProducerForkPorts.map omega g true firstKey.1 xs (state (k+2)) i = none
      rw [ProducerForkPorts.shell_arm ProducerShellFrontier.first_arms.1]
      simp only [ProducerShellPorts.map,ProducerShellFrontier.first_arms.1]
      cases i <;> exact missing

/-- Re-reading the parents at the later cut loses even the old argument row
    on which the saved predicate still accepts every correctly bound copy. -/
theorem reread_grid (k : Nat) (i j : Bool) :
    FrozenOperandPortBindings.map omega g false (row firstKey.1 firstKey.2 i) xs (state (k+2)) j = none ∧
      FrozenOperandPortBindings.map omega g true (column firstKey.1 firstKey.2 j) xs (state (k+2)) i = none := by
  have missing := reread_positive (xs := xs) (k+2) (by omega) i
  change CommPortBindings.map _ _ _ _ _ _ _ _ = none at missing
  change CommPortBindings.map _ _ _ _ _ _ _ _ = none ∧ CommPortBindings.map _ _ _ _ _ _ _ _ = none
  rw [CommPortBindings.row_arm,CommPortBindings.column_arm,missing]
  exact ⟨rfl,rfl⟩

/-- At the next physical crossing the negative producer is precisely the
    retained argument row. Its two auxiliaries distinguish the current use
    under either binder, while querying that same producer afresh is absent. -/
theorem fourth_negative (j side use : Bool) (owner : Addr) :
    let neg := ProducerPortFamilyExamples.fourthKey.2
    descendant (state 1) [[]] (FrozenOperandPortBindings.map omega g false neg [[]] (state 1) j)
      (leaf side use) owner = (if owner = arm side then some (j == use) else none) ∧
      FrozenOperandPortBindings.map omega g false neg (steps 2) (state 2) j = none := by
  have name : ProducerPortFamilyExamples.fourthKey.2 = row firstKey.1 firstKey.2 true :=
    ProducerPortFamilyExamples.fourth_geometry.1
  dsimp only
  rw [name]
  exact ⟨by simpa only [Bool.true_and] using (descendant_grid 0 true j side use owner).1,
    (reread_grid (xs := steps 2) 0 true j).1⟩

/-- Read the positive front at its current event. The negative reads its
    own producer at the birth cut, then follows the intervening suffix. -/
def checkpointPorts (t : Term) (input : Net Tag) (name : CompleteMeetingKeys.Key)
    (birth before after : Marked) (prefix_ suffix_ : List Addr) : CompletePortLamping.Ports :=
  ⟨fun i => do
      let tree ← CompleteMeetingKeys.legacy (SourcePlacementRecovery.fromGraph input) t input name.1
      let pin ← LampingProducerPorts.positive input after tree i
      return fun v a => pin.admits before after v a,
    fun j => CommPortBindings.carry birth suffix_
      (FrozenOperandPortBindings.map t input false name.2 prefix_ birth j)⟩

abbrev fourthPorts (name : CompleteMeetingKeys.Key) :=
  checkpointPorts omega g name (state 1) (state 1) (state 2) [[]] [[]]

/-- The reachable 26/23 contact now has a complete ordered table from its
    two actual producer endpoints, with one marked binding in every cell. -/
theorem fourth_table :
    (CompleteMeetingKeys.key omega ProducerPortFamilyExamples.fourthState 26 23).map (fun name =>
      CompletePortLamping.table (state 2) (CompletePortLamping.transported omega (steps 2) (state 2))
        (fourthPorts name)) = some (OmegaGenerationReport.crossingRows 1) := by
  have closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  have edges : CompletePortLamping.transported omega (steps 2) (state 2) = CompletePortLamping.lexical (state 2) :=
    funext fun _ => funext fun _ => propext (AddressWireTransport.input closed (OmegaDynamicSource.source_history 2))
  rw [ProducerPortFamilyExamples.fourth_name,Option.map_some,edges,ProducerShellRows.fast_eq]
  apply congrArg some
  funext i j
  cases i <;> cases j <;> decide +kernel

/-- A negative COMM row supplies the name of its two parents. Their table
    must select COMM at the birth cut. The current positive front supplies
    its own beta. Both cuts lie on the same legal source history. -/
def reports : CompleteKeyReference.Reports := fun t input name xs w =>
  ∃ pos neg i ps ds cut birth before after past,
    name.2 = row pos neg i ∧ run (initial t) ps = some birth ∧
    CompletePortLamping.table birth (CompletePortLamping.transported t ps birth)
      (CompletePortLamping.ports FrozenOperandPortBindings.map t input (pos,neg) ps birth) = past ∧
    BindingChoice.select past = some false ∧ run birth ds = some before ∧
    (CompleteMeetingKeys.legacy (SourcePlacementRecovery.fromGraph input) t input name.1).bind
      (LampingProducerPorts.event input before) = some (cut,after) ∧
    xs = ps ++ ds ++ [cut] ∧ CompletePortLamping.table after (CompletePortLamping.transported t xs after)
      (checkpointPorts t input name birth before after ps (ds ++ [cut])) = w

/-- The moving binder in the actual positive producer selects the second
    root beta among all finite legal Omega source histories. -/
theorem fourth_event (ran : run (initial omega) ps = some s) :
    (CompleteMeetingKeys.legacy (SourcePlacementRecovery.fromGraph g) omega g
      ProducerPortFamilyExamples.fourthKey.1).bind (LampingProducerPorts.event g s) = some (cut,u) ↔
      ps = [[]] ∧ cut = [] ∧ u = state 2 := by
  have front : CompleteMeetingKeys.legacy (SourcePlacementRecovery.fromGraph g) omega g
      ProducerPortFamilyExamples.fourthKey.1 = some (OmegaDynamicSource.spread (OmegaDynamicSource.parents 1) 2) :=
    by decide +kernel
  rw [front,Option.bind_some]
  exact OmegaLampingProducerPorts.event_iff (OmegaLampingProducerPorts.crossing_mover allLAPP 1) ran

/-- Neither cut is prescribed by this reader. At the fourth full producer
    key, every report must use exactly two root betas and the same four
    ordered singleton cells. -/
theorem fourth_report : reports omega g ProducerPortFamilyExamples.fourthKey xs w ↔
    xs = [[],[]] ∧ w = OmegaGenerationReport.crossingRows 1 := by
  have rows := fourth_table
  rw [ProducerPortFamilyExamples.fourth_name,Option.map_some,Option.some.injEq] at rows
  have older := OmegaDynamicSource.source_history 1
  constructor
  · rintro ⟨p,n,i,ps,ds,cut,birth,before,after,past,shape,captured,seen,comm,advanced,fire,script,contents⟩
    have shape' : row firstKey.1 firstKey.2 true = row p n i :=
      ProducerPortFamilyExamples.fourth_geometry.1.symm.trans shape
    obtain ⟨_,_,hp,hn⟩ := TotalProducerHistory.Tree.output.inj shape'
    subst p; subst n
    have original : CompletePortLamping.graphReports FrozenOperandPortBindings.map omega g firstKey ps past :=
      ⟨birth,captured,seen⟩
    obtain ⟨rfl,_⟩ := (ProducerForkPorts.first_on_script ps false).mp
      ⟨past,FrozenOperandPortBindings.first_report.mp original,comm⟩
    obtain rfl := Option.some.inj (captured.symm.trans older)
    have ran : run (initial omega) ([[]] ++ ds) = some before := by
      rw [FiniteSourceHistory.run_append,show run (initial omega) [[]] = some (state 1) from older]
      exact advanced
    obtain ⟨one,rfl,rfl⟩ := (fourth_event ran).mp fire
    have empty : ds = [] := by simpa using one
    subst ds
    obtain rfl := (Option.some.inj advanced).symm
    subst xs
    exact ⟨rfl,contents.symm.trans rows⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨s,ran,past⟩ := FrozenOperandPortBindings.first_report.mpr ProducerForkPorts.first_rows
    obtain rfl := Option.some.inj (ran.symm.trans older)
    exact ⟨firstKey.1,firstKey.2,true,[[]],[],[],state 1,state 1,state 2,OmegaGenerationReport.crossingRows 0,
      ProducerPortFamilyExamples.fourth_geometry.1,older,past,rfl,rfl,
      (fourth_event older).mpr ⟨rfl,rfl,rfl⟩,rfl,rows⟩

theorem fourth_choice (initEq : r.initialNet = g)
    (named : CompleteMeetingKeys.key omega r p n = some ProducerPortFamilyExamples.fourthKey) (d : Bool) :
    SourceTableSemantics.Justifies (CompleteKeyReference.reader reports) omega r p n d ↔ d = false := by
  constructor
  · rintro ⟨xs,w,⟨name,id,observed⟩,choice⟩
    cases Option.some.inj (id.symm.trans named)
    obtain ⟨_,rfl⟩ := fourth_report.mp (initEq ▸ observed)
    exact Option.some.inj (choice.symm.trans rfl)
  · rintro rfl
    exact ⟨[[],[]],_,⟨_,named,initEq.symm ▸ fourth_report.mpr ⟨rfl,rfl⟩⟩,rfl⟩

/-- Keep the existing operand reader for other negative producers. A COMM
    row is recognized from its output socket in the native rule. -/
def withOperands : CompleteKeyReference.Reports := fun t input name =>
  let oldRow := match name.2 with
    | .input _ => none
    | .output act slot _ _ => BilateralPortGeometry.row act slot
  if oldRow.isSome then reports t input name
  else CompletePortLamping.graphReports FrozenOperandPortBindings.map t input name

abbrev fourContacts := ProducerPortFamilyExamples.three ++ [(ProducerPortFamilyExamples.fourthKey,false)]

/-- The first four named fan contacts each admit precisely their recorded
    decision under the same reader, independently of the native schedule. -/
theorem four_choices (at_ : (nm,d) ∈ fourContacts) (b : Bool) :
    CompleteKeyDecisions.Selects withOperands omega g nm b ↔ b = d := by
  simp only [fourContacts,ProducerPortFamilyExamples.three,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at at_
  rcases at_ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (CompleteKeyDecisions.at_key (D := CompletePortLamping.graphReports ProducerForkPorts.map)
      ProducerShellFrontier.first_name).symm.trans
      (ProducerForkPorts.first_choice b)
  · exact (CompleteKeyDecisions.at_key (D := CompletePortLamping.graphReports FrozenOperandPortBindings.map)
      ProducerShellFrontier.operand_names.1).symm.trans
      (FrozenOperandPortBindings.actual_operands b).1
  · exact (CompleteKeyDecisions.at_key (D := CompletePortLamping.graphReports FrozenOperandPortBindings.map)
      ProducerShellFrontier.operand_names.2).symm.trans
      (FrozenOperandPortBindings.actual_operands b).2
  · exact (CompleteKeyDecisions.at_key (D := reports) ProducerPortFamilyExamples.fourth_name).symm.trans
      (fourth_choice rfl ProducerPortFamilyExamples.fourth_name b)

set_option maxRecDepth 100000 in
/-- This fifteen-interaction prefix actually fires the second COMM after
    the two operand annihilations. The four decisions all use this reader. -/
theorem fifteen_steps :
    let stop := OmegaPrefixReplay.conservative 15
    Schedule.Trace (SourceTableSemantics.Fires (CompleteKeyReference.reader withOperands) omega)
      stop.past.reverse OmegaAuditedOrigins.seed stop := by
  let fs := (OmegaPrefixReplay.conservative 15).past.reverse
  have physical := OmegaPrefixReplay.conservative_trace 15
  apply SourceTableSemantics.realize physical
  intro c mem
  change c ∈ TraceSourceJoin.contacts [] fs at mem
  let named (a : SourceHistoryJoin.Contact) := (CompleteMeetingKeys.key omega a.state a.positive a.negative,a.answer)
  have recorded : (TraceSourceJoin.contacts [] fs).map named = fourContacts.map (fun p => (some p.1,p.2)) := by
    decide +kernel
  have inside := List.mem_map_of_mem (f := named) mem
  rw [recorded] at inside
  obtain ⟨⟨nm,d⟩,listed,both⟩ := List.mem_map.mp inside
  have id : CompleteMeetingKeys.key omega c.state c.positive c.negative = some nm := (congrArg Prod.fst both).symm
  obtain ⟨_,before⟩ := TraceSourceJoin.reached (seed := OmegaAuditedOrigins.seed) .nil physical c mem
  apply (CompleteKeyDecisions.at_key id).mpr
  rw [RefState.initialNet_of_steps before]
  exact (four_choices listed c.answer).mpr (congrArg Prod.snd both).symm

end S8S10.PortOrigin.OmegaGridDescendants
