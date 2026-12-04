import S8S10.ProducerPortFamilies
import S8S10.ProducerCrossingPorts

namespace S8S10.PortOrigin.ProducerEventFamilies

open CompleteKeyReference (Reports reader)
open CompletePortLamping (graphReports lexical transported)
open BindingChoice (select)
open SourceTableSemantics (Justifies Fires)
open CompleteMeetingKeys (Key)
open Development (Marked Mark)
open Source (Addr)

/-- Extend the report only on a structurally unread negative producer.
    No source script, selected bit, or candidate BK is consulted here. -/
def enabled (t : Term) (g : Net Tag) (k : Key) : Bool :=
  (ProducerShellPorts.fromTree t g false k.2).isNone && (ProducerForkPorts.request t g k.2).isNone &&
    !(ProducerOperandPorts.recognized t g false k.2) &&
    ProducerCrossingPorts.accepts t g true k.1 && ProducerCrossingPorts.accepts t g false k.2

theorem enabled_iff : enabled t g k = true ↔
    ProducerShellPorts.fromTree t g false k.2 = none ∧ ProducerForkPorts.request t g k.2 = none ∧
    ProducerOperandPorts.recognized t g false k.2 = false ∧
    ProducerCrossingPorts.accepts t g true k.1 = true ∧ ProducerCrossingPorts.accepts t g false k.2 = true := by
  simp only [enabled,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',and_assoc]

theorem old_shell (h : (ProducerShellPorts.fromTree t g false k.2).isSome = true) : enabled t g k = false := by
  obtain ⟨v,at_⟩ := Option.isSome_iff_exists.mp h
  simp [enabled,at_]

theorem old_fork (h : (ProducerForkPorts.request t g k.2).isSome = true) : enabled t g k = false := by
  obtain ⟨v,at_⟩ := Option.isSome_iff_exists.mp h
  simp [enabled,at_]

theorem old_operand (h : ProducerOperandPorts.recognized t g false k.2 = true) : enabled t g k = false := by
  simp [enabled,h]

def reportsWith (edges : Term → List Addr → Marked → Addr → Addr → Prop) : Reports := fun t g k xs w =>
  ProducerPortFamilies.reportsWith edges t g k xs w ∨
    enabled t g k = true ∧ CompletePortLamping.reports ProducerCrossingPorts.map edges t g k xs w

abbrev reports := reportsWith transported
abbrev sourceReports := reportsWith (fun _ _ => lexical)

theorem old_pair (off : enabled t g k = false) :
    reports t g k xs w ↔ ProducerPortFamilies.reports t g k xs w := by
  simp [reports,reportsWith,off,ProducerPortFamilies.reports]

theorem crossing_pair (on : enabled t g k = true) :
    (reports t g k xs w ∧ select w = some d) ↔
      (graphReports ProducerCrossingPorts.map t g k xs w ∧ select w = some d) := by
  constructor
  · rintro ⟨old | ⟨_,added⟩,choice⟩
    · obtain ⟨shell,fork,operand,_⟩ := enabled_iff.mp on
      have hole := ProducerPortFamilies.missing_negative shell fork operand old false false
      have filled := ((BindingChoice.select_eq_some_iff w d).mp choice).1 false false
      simp [hole] at filled
    · exact ⟨added,choice⟩
  · exact fun ⟨added,choice⟩ => ⟨.inr ⟨on,added⟩,choice⟩

/-- At any previously decided producer name the entire report relation is
    unchanged, even on scripts which do not decide a patch. -/
theorem retained (old : CompleteKeyDecisions.Selects ProducerPortFamilies.reports t g k b) :
    reports t g k xs w ↔ ProducerPortFamilies.reports t g k xs w := by
  cases on : enabled t g k
  · exact old_pair on
  · obtain ⟨ps,z,seen,pick⟩ := old
    obtain ⟨shell,fork,operand,_⟩ := enabled_iff.mp on
    have known := ((BindingChoice.select_eq_some_iff z b).mp pick).1 false false
    simp [ProducerPortFamilies.missing_negative shell fork operand seen false false] at known

theorem reports_iff (ct : t.Closed) : reports t g k xs w ↔ sourceReports t g k xs w :=
  or_congr (ProducerPortFamilies.reports_iff ct) (and_congr_right fun _ => CompletePortLamping.reports_iff _ ct)

/-- Every old schedule still runs with the same frames, including garbage. -/
theorem trace (old : Schedule.Trace (Fires (reader ProducerPortFamilies.reports) t) fs r z) :
    Schedule.Trace (Fires (reader reports) t) fs r z :=
  SourceTableSemantics.mono_trace (fun ⟨k,name,seen⟩ => ⟨k,name,Or.inl seen⟩) old

/-- The report keeps the producer interpretation which supplies it. All
    occurrences in each row come from one legal cut on the supplied script.
    In the new case both rows are witnessed at the last contraction. -/
theorem bindings (ct : t.Closed) (seen : reports t g k xs w) :
    ∃ P : CompletePortLamping.PortMap, (P = ProducerPortFamilies.map ∨ P = ProducerCrossingPorts.map) ∧
      ∀ i, ∃ pre rest s, xs = pre ++ rest ∧ FiniteSourceHistory.run (FiniteSourceHistory.initial t) pre = some s ∧
      ∀ j x b, (∃ ws, w i j = some ws ∧ (x,b) ∈ ws) ↔ ∃ l r v a,
        P t g true k.1 pre s i = some l ∧ P t g false k.2 pre s j = some r ∧
        RepeatedSource.markAt s v = some x ∧ RepeatedSource.markAt s a = some b ∧
        l v a = true ∧ r v a = true ∧ Source.binderAt s.erase v = some a := by
  rcases seen with old | ⟨_,newer⟩
  · exact ⟨_,.inl rfl,ProducerPortFamilies.bindings ct old⟩
  · obtain ⟨s,ran,rfl⟩ := (CompletePortLamping.reports_iff _ ct).mp newer
    refine ⟨_,.inr rfl,fun i => ⟨xs,[],s,(List.append_nil _).symm,ran,fun j x b => ?_⟩⟩
    cases p : ProducerCrossingPorts.map t g true k.1 xs s i <;>
      cases n : ProducerCrossingPorts.map t g false k.2 xs s j <;>
      simp [CompletePortLamping.table,CompletePortLamping.ports,p,n,CompletePortLamping.mem_entries,lexical]

/-- When the other endpoint is a recognized input fork, an unresolved
    positive producer leaves every cell absent at every legal source cut. -/
theorem missing_positive {nm : CompleteMeetingKeys.Key} {net : Net Tag} (ct : t.Closed)
    (pos : ProducerShellPorts.fromTree t net true nm.1 = none)
    (operand : ProducerOperandPorts.recognized t net true nm.1 = false)
    (fork : (ProducerForkPorts.request t net nm.2).isSome = true)
    (seen : reports t net nm xs w) (i j : Bool) : w i j = none := by
  have old := (ProducerEventFamilies.old_pair (ProducerEventFamilies.old_fork fork)).mp seen
  obtain ⟨pre,_,s,_,_,row⟩ := ProducerPortFamilies.row_origin ct old i
  have missing : ProducerPortFamilies.map t net true nm.1 pre s i = none := by
    change (if (ProducerShellPorts.fromTree t net true nm.1).isSome || (!true && (ProducerForkPorts.request t net nm.1).isSome)
      then ProducerForkPorts.map t net true nm.1 pre s i else ProducerOperandPorts.map t net true nm.1 pre s i) = none
    simp only [pos,Option.isSome_none,Bool.not_true,Bool.false_and,Bool.or_self,Bool.false_eq_true,if_false,
      ProducerOperandPorts.map]
    cases tree : ProducerOperandPorts.oldTree t net nm.1 with
    | none => rfl
    | some native =>
      simp only [ProducerOperandPorts.recognized,tree,Option.any_some] at operand
      simp [ProducerOperandPorts.fromNative,operand,guard]
  rw [row j]
  simp [CompletePortLamping.table,CompletePortLamping.ports,missing]

end S8S10.PortOrigin.ProducerEventFamilies
