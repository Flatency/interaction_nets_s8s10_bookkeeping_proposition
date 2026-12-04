import S8S10.ActualPortReports
import S8S10.LampingExactFamilyReplay
import S8S10.GeneralPortAllPlacements
import S8S10.SparseGroupedReplay

namespace S8S10.PortOrigin.ActualPortAllPlacements

open GroupedSelfLive (src closed nf)
open GatePlacementCoverage (core table cost entries)
open PositiveReportSupport (confirmed OffDiagonal)
open SourceReportSchedules (Selects reader)
abbrev decoder := PortHistoryDecoder.decode
open PortHistory (Plan)
open LampingPortContinuation (Point script)
open GeneralPortSnapshots (atState)
open SourceTableSemantics (Fires)
open Schedule (MaximalRun Unlabelled)
open ResidualRequestReadback (observation)

abbrev extra := ActualPortReports.raw decoder
abbrev raw := DescendantWindowSpec.add SparseAccessSpecification.graphRaw extra
abbrev meaning := confirmed raw

/-- One exact source script, its marked endpoint, and the actual graph
    projection realizing both. -/
structure Snapshot (xs : List Source.Addr) (s : Development.Marked) where
  graph : LampingReferenceFactor.GraphFor src
  schemas : List Lamping.AG.Schema
  label : Lamping.Lambda.Labelled.LTerm
  history : Lamping.Lambda.ParallelHistory (LampingPortContinuation.start src).erase label.erase
  point : Point src graph schemas label history s
  addresses : script history = xs

private theorem of_family (f : RepresentativePortReplay.FamilyScript src xs)
    (r : FiniteSourceHistory.run (FiniteSourceHistory.initial src) xs = some s) :
    Nonempty (Snapshot xs s) := by
  obtain ⟨g,ss,a,x,p,eq⟩ := LampingExactFamilyReplay.point closed f r
  exact ⟨⟨g,ss,a,x,p,eq⟩⟩

abbrev Frozen := Snapshot SparseGroupedSource.script GateOperandSource.snapshot
abbrev Mixed := Snapshot (GroupedSelfLive.script false) GroupedResidualSource.snapshot

theorem snapshots : Nonempty Frozen ∧ Nonempty Mixed :=
  ⟨of_family SparseGroupedReplay.frozen_family SparseGroupedSource.ran,
   of_family SparseGroupedReplay.mixed_family GroupedResidualSource.ran⟩

/-- The entire joint table is observed on this particular physical graph.
    Its chronological beta addresses are exactly the recorded script. -/
theorem Snapshot.report (p : Snapshot xs s) (got : decoder g k = some q) :
    extra src g k xs (atState src s q).visible :=
  p.addresses ▸ ActualPortReports.snapshot p.point closed q got

/-- Both graphs can be chosen before any placement, native key, or plan.
    Every decoded contact has a positive joint table at one of these two
    exact checkpoints. The all-history exclusions are handled separately. -/
theorem decoded_tables (f : Frozen) (m : Mixed)
    (mem : (some k,b) ∈ table (core A)) (got : decoder (compileRoot A src) k = some q) :
    (extra src (compileRoot A src) k SparseGroupedSource.script (atState src GateOperandSource.snapshot q).visible ∧
      BindingChoice.select (atState src GateOperandSource.snapshot q).visible = some b) ∨
    (extra src (compileRoot A src) k (GroupedSelfLive.script false) (atState src GroupedResidualSource.snapshot q).visible ∧
      BindingChoice.select (atState src GroupedResidualSource.snapshot q).visible = some b) := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (GeneralPortProfile.all_masks A)).1).1 (some k,b) mem
  have ok : GeneralPortSnapshots.witness q b = true := by simpa [got] using check
  rcases Bool.or_eq_true_iff.mp ok with first | second
  · exact .inl ⟨f.report got,beq_iff_eq.mp first⟩
  · exact .inr ⟨m.report got,beq_iff_eq.mp second⟩

theorem decoded_positive (mem : (some k,b) ∈ table (core A)) (got : decoder (compileRoot A src) k = some q) :
    Selects extra src (compileRoot A src) k b := by
  obtain ⟨⟨f⟩,⟨m⟩⟩ := snapshots
  rcases decoded_tables f m mem got with ⟨rep,sel⟩ | ⟨rep,sel⟩ <;> exact ⟨_,_,rep,sel⟩

/-- All reports of the combined reader, including partial off-diagonal
    ones, are sound at the same script for the larger source reader. -/
theorem to_source (ct : t.Closed) (report : raw t g k xs w) : GeneralPortReference.raw t g k xs w :=
  report.elim (fun old => .inl ((SparseAccessSpecification.raw_eq ct).mp old))
    (fun actual => .inr (ActualPortReports.to_source ct actual))

theorem no_decode (got : decoder g k = none) : ¬ extra t g k xs w := by
  rintro ⟨q,hit,_⟩
  simp [got] at hit

/-- If the decoder is silent, neither a positive observation nor a
    partial counterexample can come from the actual-window part. -/
theorem silent (ct : t.Closed) (got : decoder g k = none) :
    Selects meaning t g k b ↔ Selects SparseReferenceSchedules.meaning t g k b := by
  have same : ∀ xs w, raw t g k xs w ↔ SparseReferenceSchedules.raw t g k xs w :=
    fun _ _ => (or_iff_left (no_decode got)).trans (SparseAccessSpecification.raw_eq ct)
  simp only [Selects,meaning,SparseReferenceSchedules.meaning,ConfirmedLampingSpec.confirmed_congr same]

theorem decoded (mem : (some k,b) ∈ table (core A)) (got : decoder (compileRoot A src) k = some q) :
    Selects meaning src (compileRoot A src) k b := by
  obtain ⟨xs,w,actual,chosen⟩ := decoded_positive mem got
  have yes : Selects raw src (compileRoot A src) k b := ⟨xs,w,.inr actual,chosen⟩
  cases b with
  | false => exact PositiveReportSupport.comm_iff.mpr yes
  | true =>
    apply PositiveReportSupport.ann_iff.mpr
    refine ⟨yes,?_⟩
    rintro ⟨ys,z,report,bad⟩
    rcases to_source closed report with legacy | new_
    · exact GeneralPortProfile.old_clear mem ⟨ys,z,legacy,bad⟩
    · exact GeneralPortSafety.safe A mem ⟨ys,z,new_,bad⟩

theorem choices (A : Placement) : ∀ e ∈ table (core A), ∃ k, e.1 = some k ∧
    ∀ b, Selects meaning src (compileRoot A src) k b ↔ b = e.2 := by
  rintro ⟨id_,d⟩ mem
  obtain ⟨k,rfl⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp
    (GatePlacementCoverage.table_properties (core A)).2.2 _ mem)
  have picked : Selects meaning src (compileRoot A src) k d := by
    cases got : decoder (compileRoot A src) k with
    | some q => exact decoded mem got
    | none =>
      have missing : (some k,d) ∈ (table (core A)).filter (GeneralPortProfile.missing A) :=
        List.mem_filter.mpr ⟨mem,by simp [GeneralPortProfile.missing,GeneralPortAuditData.missing,got]⟩
      rw [GeneralPortProfile.frontier] at missing
      exact (silent closed got).mpr (GateBaseFrontier.selected A missing)
  exact ⟨k,rfl,fun _ => ⟨fun other => PositiveReportSupport.consistent raw other picked,fun eq => eq ▸ picked⟩⟩

theorem agrees (A : Placement) :
    SourceAllowedRuns.AgreesFrom (refInit A src) (Fires (reader meaning) src) (RefFire FrontCopyFanHistory.compareRequests) :=
  (GatePlacementCoverage.all_choices_iff meaning A).mpr (choices A)

/-- Includes coverage at every live fan along every legal schedule. -/
theorem input_sound (A : Placement) : EagerBodyCriterion.InputSound meaning A src observation :=
  GatePlacementCoverage.input_sound A (choices A)

theorem maximal (A : Placement) (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) (refInit A src) out) :
    ∃ z, out = some (cost A,z) ∧ Readback.graphRoot? (graphOf z.net) = some nf ∧
      (entries z).Perm (table (core A)) ∧ ∀ v, observation.denotes z v ↔ v = nf :=
  GatePlacementCoverage.report_maximal A (choices A) run

/-- The graph endpoint and labelled projection in an individual reading
    are precisely those chosen for this snapshot. -/
def Snapshot.reads (p : Snapshot xs s) (q : Plan) : Prop :=
  ∃ (v : PortHistoryGraphWindows.Visits src q p.graph) (ys : List Source.Addr)
    (h : PortHistory.History src q ys s), PortHistoryGraphWindows.Reading v p.label p.history h (atState src s q)

/-- Two actual graph traces suffice for the positive evidence of *all*
    decoded contacts. The witnesses are fixed before the placement is
    chosen and record the full source addresses of both replays. -/
theorem common_graphs : ∃ (f : Frozen) (m : Mixed), ∀ A k b q,
    (some k,b) ∈ table (core A) → decoder (compileRoot A src) k = some q →
    (f.reads q ∧ extra src (compileRoot A src) k SparseGroupedSource.script
      (atState src GateOperandSource.snapshot q).visible ∧
      BindingChoice.select (atState src GateOperandSource.snapshot q).visible = some b) ∨
    (m.reads q ∧ extra src (compileRoot A src) k (GroupedSelfLive.script false)
      (atState src GroupedResidualSource.snapshot q).visible ∧
      BindingChoice.select (atState src GroupedResidualSource.snapshot q).visible = some b) := by
  obtain ⟨⟨f⟩,⟨m⟩⟩ := snapshots
  refine ⟨f,m,?_⟩
  intro A k b q mem dec
  rcases decoded_tables f m mem dec with yes | yes
  · exact .inl ⟨ActualPortReports.together f.point closed q,yes⟩
  · exact .inr ⟨ActualPortReports.together m.point closed q,yes⟩

/-- Contact occurrences are counted once per marking, including repeated
    producer keys. The two totals use the actual decoder at each marking. -/
theorem counts :
    (AffinePlacements.markings src).length = 64 ∧
    ((AffinePlacements.markings src).map (fun m =>
      let A := AffinePlacements.place m
      ((table (core A)).filter (fun e => !(GeneralPortProfile.missing A e))).length)).sum = 192 ∧
    ((AffinePlacements.markings src).map (fun m =>
      let A := AffinePlacements.place m
      ((table (core A)).filter (GeneralPortProfile.missing A)).length)).sum = 96 := by
  have partition {α : Type} (test : α → Bool) (es : List α) :
      (es.filter (fun e => !(test e))).length + (es.filter test).length = es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => cases h : test e <;> simp [h] <;> omega
  have n (A : Placement) : ((table (core A)).filter (fun e => !(GeneralPortProfile.missing A e))).length =
      GatePlacementCoverage.fanCount (core A) - GeneralPortProfile.missingCount A := by
    have sum := partition (GeneralPortProfile.missing A) (table (core A))
    rw [(GeneralPortProfile.counts A).1,(GeneralPortProfile.counts A).2] at sum
    omega
  simp only [n,(GeneralPortProfile.counts _).1]
  exact ⟨by decide +kernel,by decide +kernel,GeneralPortProfile.total_counts.2⟩

end S8S10.PortOrigin.ActualPortAllPlacements
