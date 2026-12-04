import S8S10.ProducerForkPorts
import S8S10.ProducerOperandPorts

namespace S8S10.PortOrigin.ProducerPortFamilies

open CompletePortLamping (lexical transported PortMap ports)
open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract)
open ReachableSourceReference (closedInputs Represents)
open ProducerShellPorts (fromTree)
open Source (Addr)
open Development (Marked)
open CompleteMeetingKeys (Key)
open CompiledSiteNames (Name)
open TotalProducerHistory (Tree)

private def shellOrFork (t : Term) (g : Net Tag) (positive : Bool) (tree : Tree Name) : Bool :=
  (fromTree t g positive tree).isSome || (!positive && (ProducerForkPorts.request t g tree).isSome)

/-- A single arm is selected from its producer alone. In particular the
    opposite producer cannot supply a missing source occurrence. -/
def map : PortMap := fun t g positive tree xs s i =>
  if shellOrFork t g positive tree then ProducerForkPorts.map t g positive tree xs s i
  else ProducerOperandPorts.map t g positive tree xs s i

private def twoShells (t : Term) (g : Net Tag) (k : Key) : Bool :=
  (fromTree t g true k.1).isSome && (fromTree t g false k.2).isSome

/-- Two copied lambda fronts admit separate row cuts on the same source
    history. The other producers expose their arms at the script endpoint.
    Neither the choice nor a candidate implementation is an argument. -/
def reportsWith (edges : Term → List Addr → Marked → Addr → Addr → Prop) : Reports := fun t g k xs w =>
  if twoShells t g k then ProducerShellRows.reportsWith edges t g k xs w
  else CompletePortLamping.reports map edges t g k xs w

abbrev reports := reportsWith transported
abbrev sourceReports := reportsWith (fun _ _ => lexical)

theorem shell_pair (pos : fromTree t g true k.1 = some pt) (neg : fromTree t g false k.2 = some nt) :
    reports t g k xs w ↔ ProducerShellRows.reports t g k xs w := by
  simp [reports,reportsWith,twoShells,pos,neg,ProducerShellRows.reports]

theorem fork_pair (pos : fromTree t g true k.1 = some pt) (neg : fromTree t g false k.2 = none)
    (fork : ProducerForkPorts.request t g k.2 = some q) :
    reports t g k xs w ↔ CompletePortLamping.graphReports ProducerForkPorts.map t g k xs w := by
  simp only [reports,reportsWith,twoShells,pos,neg,Option.isSome_some,Option.isSome_none,Bool.and_false,
    Bool.false_eq_true,if_false]
  apply exists_congr
  intro s
  have agree : ports map t g k xs s = ports ProducerForkPorts.map t g k xs s := by
    unfold ports
    congr 1 <;> funext i <;> simp [map,shellOrFork,pos,neg,fork]
  simp only [agree]

theorem operand_pair (pos : fromTree t g true k.1 = none) (neg : fromTree t g false k.2 = none)
    (fork : ProducerForkPorts.request t g k.2 = none) :
    reports t g k xs w ↔ CompletePortLamping.graphReports ProducerOperandPorts.map t g k xs w := by
  simp only [reports,reportsWith,twoShells,pos,neg,Option.isSome_none,Bool.and_false,Bool.false_eq_true,if_false]
  apply exists_congr
  intro s
  have agree : ports map t g k xs s = ports ProducerOperandPorts.map t g k xs s := by
    unfold ports
    congr 1 <;> funext i <;> simp [map,shellOrFork,pos,neg,fork]
  simp only [agree]

/-- If the negative producer matches none of the interpreted native births,
    both columns stay unresolved on every script, regardless of the other arm. -/
theorem missing_negative (neg : fromTree t g false k.2 = none)
    (fork : ProducerForkPorts.request t g k.2 = none) (operand : ProducerOperandPorts.recognized t g false k.2 = false)
    (seen : reports t g k xs w) (i j : Bool) : w i j = none := by
  simp only [reports,reportsWith,twoShells,neg,Option.isSome_none,Bool.and_false,Bool.false_eq_true,if_false] at seen
  obtain ⟨s,_,rfl⟩ := seen
  have arm : map t g false k.2 xs s j = none := by
    simp only [map,shellOrFork,neg,fork,Option.isSome_none,Bool.not_false,Bool.and_false,Bool.or_self,
      Bool.false_eq_true,if_false,ProducerOperandPorts.map]
    cases read : ProducerOperandPorts.oldTree t g k.2 with
    | none => rfl
    | some tree =>
      simp only [ProducerOperandPorts.recognized,read,Option.any_some] at operand
      simp [ProducerOperandPorts.fromNative,operand,guard]
  cases pos : map t g true k.1 xs s i <;> simp [CompletePortLamping.table,ports,pos,arm]

/-- Equality of whole ordered reports even when their rows refer to different
    prefixes; no totality, termination, or scheduling hypothesis. -/
theorem reports_iff (ct : t.Closed) : reports t g k xs w ↔ sourceReports t g k xs w := by
  unfold reports sourceReports reportsWith
  split
  · exact ProducerShellRows.reports_iff ct
  · exact CompletePortLamping.reports_iff map ct

/-- Recover the source cut responsible for a whole reported row. Both columns
    use that same cut and the independently computed producer arms. -/
theorem row_origin (ct : t.Closed) (seen : reports t g k xs w) (i : Bool) :
    ∃ pre rest s, xs = pre ++ rest ∧ FiniteSourceHistory.run (FiniteSourceHistory.initial t) pre = some s ∧
      ∀ j, w i j = CompletePortLamping.table s (lexical s) (ports map t g k pre s) i j := by
  have src := (reports_iff ct).mp seen
  unfold sourceReports reportsWith at src
  split at src
  · obtain ⟨tickets,pos,neg,_,rows⟩ := src
    obtain ⟨pre,rest,s,row,split,ran,_,cells⟩ := rows i
    have arms : ports map t g k pre s = ports ProducerShellPorts.map t g k pre s := by
      unfold ports
      congr 1 <;> funext j <;> simp only [map,shellOrFork,pos,neg,Option.isSome_some,Bool.true_or,if_true]
      · exact ProducerForkPorts.shell_arm pos
      · exact ProducerForkPorts.shell_arm neg
    exact ⟨pre,rest,s,split,ran,by rw [arms,ProducerShellPorts.ports pos neg]; exact cells⟩
  · obtain ⟨s,ran,rfl⟩ := src
    exact ⟨xs,[],s,(List.append_nil _).symm,ran,fun _ => rfl⟩

/-- Every listed variable and binder are actual dynamic occurrences joined
    by a lexical binding at this row's cut. Conversely every such admitted
    wire occurs in the cell. No normal form or decidable patch is required. -/
theorem bindings (ct : t.Closed) (seen : reports t g k xs w) (i : Bool) :
    ∃ pre rest s, xs = pre ++ rest ∧ FiniteSourceHistory.run (FiniteSourceHistory.initial t) pre = some s ∧
      ∀ j x b, (∃ ws, w i j = some ws ∧ (x,b) ∈ ws) ↔ ∃ l r v a,
        map t g true k.1 pre s i = some l ∧ map t g false k.2 pre s j = some r ∧
        RepeatedSource.markAt s v = some x ∧ RepeatedSource.markAt s a = some b ∧
        l v a = true ∧ r v a = true ∧ Source.binderAt s.erase v = some a := by
  obtain ⟨pre,rest,s,split,ran,row⟩ := row_origin ct seen i
  refine ⟨pre,rest,s,split,ran,fun j x b => ?_⟩
  rw [row j]
  cases lp : map t g true k.1 pre s i <;> cases rn : map t g false k.2 pre s j <;>
    simp [CompletePortLamping.table,ports,lp,rn,CompletePortLamping.mem_entries,lexical]

private theorem reachable : ReachablePortAgreement.Same (reader reports) (reader sourceReports) closedInputs := by
  intro site d
  change SourceTableSemantics.Justifies _ _ _ _ _ d ↔ SourceTableSemantics.Justifies _ _ _ _ _ d
  unfold SourceTableSemantics.Justifies reader
  simp only [reports_iff site.allowed]

theorem reference_iff (obs : ReferenceObservation) : Contract reports obs ↔ Contract sourceReports obs := by
  rw [← CompleteKeySpecification.specification,← CompleteKeySpecification.specification]
  exact exists_congr fun _ => ReachablePortAgreement.reference reachable

theorem implementation_iff (o : Oracle) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (Represents (reader reports) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader reports)) o B I phys F obs) ↔
    (Represents (reader sourceReports) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader sourceReports)) o B I phys F obs) :=
  ReachablePortAgreement.implementation reachable

end S8S10.PortOrigin.ProducerPortFamilies
