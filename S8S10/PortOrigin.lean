import S8S10.PortOriginRelation
import S8S10.PortOriginTrace
import S8S10.PortOriginPatch
import S8S10.PortOriginFirst

namespace S8S10.PortOrigin

def idPort (node : Nat) (branch : Bool) :=
  auxOrigin Trace.idStart.net (.port 0 0) Source.idTerm Trace.idMeet
    (.port node (branch.toNat+1))

def openPort (node : Nat) (branch : Bool) :=
  auxOrigin Trace.openStart.net (.port 0 0) Source.openSource Trace.openMeet
    (.port node (branch.toNat+1))

/-- At either slot, both physical fronts of I trace back to the same external
    output, on opposite sides of the source lambda. -/
theorem identity_aux_origins (i : Bool) :
    idPort 4 i = some ⟨[], .binder, .output i.toNat⟩ ∧
    idPort 5 i = some ⟨[], .body, .output i.toNat⟩ := by
  cases i <;> decide +kernel

/-- The positive slots trace to the two *u* uses, the negative slots to the
    two *x* uses. Both paths are obtained by inspecting the same input graph. -/
theorem open_aux_origins (i : Bool) :
    openPort 18 i = some ⟨Source.originalY, .binder, .useSite (Source.outerSite i)⟩ ∧
    openPort 23 i = some ⟨Source.originalZ, .body, .useSite (Source.innerSite i)⟩ := by
  cases i <;> decide +kernel

def identityCut := cutObservation Trace.idStart.net (.port 0 0) Source.idTerm Trace.idMeet 4 5

def openCut (r : RefState) (pos neg : Nat) :=
  cutObservation Trace.openStart.net (.port 0 0) Source.openSource r pos neg

def passiveAddress (i : Bool) (p : Source.Addr) : Address := ⟨some i.toNat, p⟩
def internalAddress (p : Source.Addr) : Address := ⟨none, p⟩

/-- Every occupied cell reports the addresses on *both* ends of its lexical wire. -/
theorem identity_witnesses (i j : Bool) :
    cutWitnesses identityCut i j =
      some (if i == j then [(passiveAddress j [.body], passiveAddress i [])] else []) := by
  cases i <;> cases j <;> decide +kernel

theorem open_witnesses (i j : Bool) :
    cutWitnesses (openCut Trace.openMeet 18 23) i j =
      some [(internalAddress (Source.openOccurrence i j), internalAddress (Source.copyY i))] := by
  cases i <;> cases j <;> decide +kernel

/-- Runs using different allocation orders, including one that also erases and
    sends a normalization wave. Equality here includes all variable and binder
    addresses, not just the support matrix. -/
theorem open_three_schedules :
    openCut Trace.openAltMeet 22 17 = openCut Trace.openMeet 18 23 ∧
    openCut Trace.openDetourMeet 27 17 = openCut Trace.openMeet 18 23 := by
  decide +kernel

/-- Compatibility projections of the common port fibres onto the source's
    output/path conventions used in the original two example statements. -/
private def externalPath (a : Address) : Option Source.OutputAddr := do
  let pin ← a.output
  guard (pin < 2)
  return (pin == 1, a.path)

def identityBinder (i : Bool) : Option Source.OutputAddr := do
  let cut ← identityCut
  let binder ← (cut.binders.get i).head?
  externalPath binder

def identityVariables (j : Bool) : List Source.OutputAddr :=
  identityCut.toList.flatMap fun cut => (cut.variables.get j).filterMap externalPath

def openBinder (i : Bool) : Option Source.Addr := do
  let cut ← openCut Trace.openMeet 18 23
  return (← (cut.binders.get i).head?).path

def openVariables (j : Bool) : List Source.Addr :=
  (openCut Trace.openMeet 18 23).toList.flatMap fun cut => (cut.variables.get j).map Address.path

/-- The earlier single-binder view, for clients that already know one
    positive port represents exactly one binder. -/
def BindingAt {α : Type} (owner : α → Option α) (binder : Option α) (variables : List α) : Prop :=
  ∃ occurrence ∈ variables, ∃ b, binder = some b ∧ owner occurrence = some b

theorem identity_port_fibres (b : Bool) :
    identityBinder b = some (Source.passiveCopy b) ∧
    identityVariables b = [Source.passiveOccurrence b] := by
  cases b <;> decide +kernel

theorem open_port_fibres (b : Bool) :
    openBinder b = some (Source.copyY b) ∧
    openVariables b = [Source.openOccurrence false b, Source.openOccurrence true b] := by
  cases b <;> decide +kernel

def identityBinding := HasBinding identityCut
def openBinding := HasBinding (openCut Trace.openMeet 18 23)

theorem identity_binding_iff (i j : Bool) : identityBinding i j ↔ i = j := by
  unfold identityBinding HasBinding
  rw [identity_witnesses]
  cases i <;> cases j <;> decide

theorem open_binding (i j : Bool) : openBinding i j := by
  unfold openBinding HasBinding
  rw [open_witnesses]
  rfl

/-- Compare all four ordered pairs of auxiliary ports against source binding.
    Both possible native patches are tested against the same observation. -/
def PreservesBinding (binding : Bool → Bool → Prop) (choice : Bool) : Prop :=
  ∀ i j, Patch.supports choice i j = true ↔ binding i j

theorem identity_requires_ann (choice : Bool) :
    PreservesBinding identityBinding choice ↔ choice = true := by
  cases choice
  · constructor
    · intro h
      have bad := (identity_binding_iff false true).mp ((h false true).mp (by decide))
      contradiction
    · intro h; contradiction
  · simp [PreservesBinding, Patch.supports_ann, identity_binding_iff]

theorem open_requires_comm (choice : Bool) :
    PreservesBinding openBinding choice ↔ choice = false := by
  cases choice
  · simp [PreservesBinding, Patch.supports_comm, open_binding]
  · constructor
    · intro h
      have bad := (h false true).mpr (open_binding false true)
      contradiction
    · intro h; contradiction

/-- For this input every path to a first exposed fan pair has the same complete
    source observation. No node number or choice of scheduler occurs in the
    hypotheses. The path predicate excludes an already exposed fan pair. -/
theorem open_first_cut (o : Oracle)
    (pre : Schedule.Steps (RefStep o) n Trace.openStart r) (first : Trace.NoEarlierFan r)
    (active : ActiveAt nativeSignature r.net pos neg .dupPos .dupNeg) :
    openCut r pos neg = openCut Trace.openMeet 18 23 := by
  have origin := (First.open_first o (First.before_of_history pre first) active).2
  have baseline : decode Trace.openStart.net (.port 0 0) Source.openSource Trace.openMeet 18 23 =
      some First.openOrigins := by decide +kernel
  unfold openCut cutObservation
  rw [origin, baseline]

theorem open_first_witnesses (o : Oracle)
    (pre : Schedule.Steps (RefStep o) n Trace.openStart r) (first : Trace.NoEarlierFan r)
    (active : ActiveAt nativeSignature r.net pos neg .dupPos .dupNeg) (i j : Bool) :
    cutWitnesses (openCut r pos neg) i j =
      some [(internalAddress (Source.openOccurrence i j), internalAddress (Source.copyY i))] := by
  rw [open_first_cut o pre first active]
  exact open_witnesses i j

theorem open_first_requires_comm (o : Oracle)
    (pre : Schedule.Steps (RefStep o) n Trace.openStart r) (first : Trace.NoEarlierFan r)
    (active : ActiveAt nativeSignature r.net pos neg .dupPos .dupNeg) (choice : Bool) :
    PreservesBinding (HasBinding (openCut r pos neg)) choice ↔ choice = false := by
  rw [open_first_cut o pre first active]
  exact open_requires_comm choice

/-- At cell (i,j) of the accepted grid, both residual port numbers and the
    lexical owner of the corresponding source occurrence are fixed. -/
theorem open_ordered_transport (i j : Bool) :
    Patch.routes false i j = [.grid j i] ∧
    (openVariables j).filter (fun occ => Source.binderAt Source.developed occ == openBinder i)
      = [Source.openOccurrence i j] := by
  rw [(open_port_fibres i).1, (open_port_fibres j).2]
  exact ⟨Patch.routes_comm .., by cases i <;> cases j <;> decide⟩

/-- The oracle is arbitrary up to this meeting. The observation then forces
    its first answer, if that answer is to preserve the cut's binding. -/
theorem identity_encounter (o : Oracle) :
    Schedule.Steps (RefStep o) 1 Trace.idStart Trace.idMeet ∧
    Trace.NoEarlierFan Trace.idMeet ∧
    ActiveAt nativeSignature Trace.idMeet.net 4 5 .dupPos .dupNeg ∧
    (PreservesBinding identityBinding (o Trace.idMeet 4 5) ↔ o Trace.idMeet 4 5 = true) :=
  ⟨Trace.id_reachable o, Trace.id_no_earlier, Trace.id_active, identity_requires_ann _⟩

theorem open_encounter (o : Oracle) :
    Schedule.Steps (RefStep o) 5 Trace.openStart Trace.openMeet ∧
    Trace.NoEarlierFan Trace.openMeet ∧
    ActiveAt nativeSignature Trace.openMeet.net 18 23 .dupPos .dupNeg ∧
    (PreservesBinding openBinding (o Trace.openMeet 18 23) ↔ o Trace.openMeet 18 23 = false) :=
  ⟨Trace.open_reachable o, Trace.open_no_earlier, Trace.open_active, open_requires_comm _⟩

end S8S10.PortOrigin
