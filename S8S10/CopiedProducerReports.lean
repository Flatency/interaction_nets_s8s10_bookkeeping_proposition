import S8S10.OmegaEagerCopy
import S8S10.SourceReportSchedules

namespace S8S10.PortOrigin.CopiedProducerReports

open Lamping
open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (initial run)
open ProducerBindingTransport (key)
open SourceReportSchedules (Reports Selects)
open LampingProjection (encode address)
open DynamicCopySockets (event cells root)
open LampingSourceTableReader (markings)

/-- The copied-producer report, indexed solely by input graph and producer key.
    Each side must resolve both of its ports at the same marked source event.
    Its lexical table and the complete source script are retained. -/
def reports : Reports := fun t g pair moves rows =>
  ∃ pre s cut u, run (initial t) pre = some s ∧ event g s pair.1 = some (cut,u) ∧ moves = pre ++ [cut] ∧
    (∃ h : Lambda.ParallelHistory (encode t) (encode u.erase),
      Lambda.CompleteDerivation h ∧ h.derivation.paths.map address = moves) ∧
    (∀ i j, (cells g pair s u cut i j).isSome = true) ∧ rows = markings u (cells g pair s u cut)

/-- Recover the original native reader just by looking up the two producers. -/
theorem reader_iff : SourceReportSchedules.reader reports t r p n ps rows ↔
    DynamicCopySockets.reader t r p n ps rows := by
  constructor
  · rintro ⟨k,named,pre,s,cut,u,ran,ev,tail⟩
    exact ⟨k,pre,s,cut,u,named,ran,ev,tail⟩
  · rintro ⟨k,pre,s,cut,u,named,ran,ev,tail⟩
    exact ⟨k,named,pre,s,cut,u,ran,ev,tail⟩

theorem at_key (base : r.initialNet = g) (named : key r p n = some k) :
    reports t g k ps rows ↔ DynamicCopySockets.reader t r p n ps rows := by
  rw [← reader_iff]
  simp [SourceReportSchedules.reader,named,base]

/-- Any report on a closed term replays to the marked successor and has a
    reachable Lamping witness for every lexical binding in its table. -/
theorem checked (closed : t.Closed) (read : reports t g k ps rows) :
    LampingMarkedWireCheck.Checked t ps rows := by
  obtain ⟨prior,s,cut,u,ran,fire,rfl,⟨h,whole,_⟩,_,rfl⟩ := read
  have cl := (LampingProjection.index_scoped t 0).mpr closed
  obtain ⟨graph,real,matching⟩ := LampingProducerPorts.replay cl whole
  apply LampingMarkedWireCheck.of_rows (s := u)
    (by simp [FiniteSourceHistory.run_append,ran,run,DynamicCopySockets.event_step fire]) _
    (LampingMarkedWireCheck.replay_domain cl real).1 matching
  rintro i j v b ⟨ws,cell,mem⟩
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp cell
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨(LampingJoinedPorts.mem_boundRows.mp mem).1,(LampingJoinedPorts.mem_boundRows.mp mem).1⟩

open ReferenceExamples (omega)
open OmegaEagerCopy (pair expected)
open OmegaGenerationReport (steps)
open OmegaLampingProducerPorts (state history)

/-- The keyed report agrees with the known exact native reader wherever
    those principals name this copied producer. -/
theorem omega_at_base (base : r.initialNet = compileRoot A omega) (named : key r p n = some (pair k operand)) :
    reports omega (compileRoot A omega) (pair k operand) ps rows ↔ ps = steps (k+1) ∧ rows = expected k operand :=
  (at_key base named).trans (OmegaEagerCopy.exact_at_base base named)

private theorem omega_event (A : Placement) (ran : run (initial omega) ps = some s) :
    event (compileRoot A omega) s (pair k operand).1 = some (cut,u) ↔
      ps = steps k ∧ cut = [] ∧ u = state (k+1) := by
  let x := OmegaDynamicSource.spread (OmegaDynamicSource.parents k) 2
  have name := OmegaLampingProducerPorts.crossing_mover A k
  have eq : event (compileRoot A omega) s (pair k operand).1 =
      LampingProducerPorts.event (compileRoot A omega) s x := by
    simp [event,OmegaEagerCopy.mover,LampingProducerPorts.event,x,name]
  rw [eq]
  exact OmegaLampingProducerPorts.event_iff name ran

/-- For every generation, placement and port, the script and the ordered
    table are unique. No native execution realizing the key is assumed. -/
theorem omega_exact (A : Placement) (k : Nat) (operand : Bool) :
    reports omega (compileRoot A omega) (pair k operand) ps rows ↔
      ps = steps (k+1) ∧ rows = expected k operand := by
  have runK := OmegaDynamicSource.source_history k
  have fire := (omega_event (operand := operand) A runK).mpr ⟨rfl,rfl,rfl⟩
  constructor
  · rintro ⟨prior,s,cut,u,ran,ev,rfl,_,_,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := (omega_event A ran).mp ev
    cases Option.some.inj (ran.symm.trans runK)
    exact ⟨List.replicate_succ'.symm,OmegaEagerCopy.table A k operand⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨steps k,state k,[],state (k+1),runK,fire,List.replicate_succ',?_,?_,?_⟩
    · refine ⟨history (k+1),OmegaLampingProducerPorts.complete _,?_⟩
      simp [OmegaGenerationReport.history_paths,OmegaGenerationReport.paths,steps,address]
    · intro i j
      simp [cells,(OmegaEagerCopy.roots A k operand i).1,(OmegaEagerCopy.roots A k operand j).2]
    · exact (OmegaEagerCopy.table A k operand).symm

theorem omega_choice (A : Placement) (k : Nat) (operand : Bool) :
    Selects reports omega (compileRoot A omega) (pair k operand) d ↔ d = true := by
  constructor
  · rintro ⟨_,_,read,bit⟩
    obtain ⟨_,rfl⟩ := (omega_exact A k operand).mp read
    exact Option.some.inj (bit.symm.trans (OmegaEagerCopy.selects k operand))
  · rintro rfl
    exact ⟨_,_,(omega_exact A k operand).mpr ⟨rfl,rfl⟩,OmegaEagerCopy.selects k operand⟩

/-- The named eager operand encounter is live after eleven native steps.
    Its only script is two root contractions, and its exact lexical table
    selects ANN. -/
theorem eager_operand :
    let r := OmegaEagerReaderGap.endpoint
    HistoryOracle.LiveFan r 25 28 ∧ key r 25 28 = some (pair 1 true) ∧
    (∀ ps rows, reports omega r.initialNet (pair 1 true) ps rows ↔ ps = [[],[]] ∧ rows = expected 1 true) ∧
    ∀ d, Selects reports omega r.initialNet (pair 1 true) d ↔ d = true := by
  have base := RefState.initialNet_of_steps OmegaEagerReaderGap.native.steps
  exact ⟨OmegaEagerReaderGap.second_gap.1,OmegaEagerCopy.actual_keys.2,
    fun _ _ => base ▸ omega_exact _ 1 true,fun _ => base ▸ omega_choice _ 1 true⟩

end S8S10.PortOrigin.CopiedProducerReports
