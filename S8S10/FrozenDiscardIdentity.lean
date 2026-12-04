import S8S10.ErasingIdentityInventory
import S8S10.EraserArgumentPorts
import S8S10.SourceTableQuietPrefix

namespace S8S10.PortOrigin.FrozenDiscardIdentity

open ReferenceExamples (idTerm)
open FrozenHeadBeta (base)
open ErasingIdentityPrefix (I source resultId after frames)
open FrontCopyFanHistory (compareRequests)
open Schedule (Trace Steps Terminal MaximalRun)

private theorem keep_wire {g rhs : Net Tag} (w : g.HasWire (.port x k) (.port y l))
    (left : x ≠ i ∧ x ≠ j) (right : y ≠ i ∧ y ≠ j) :
    (contract nativeSignature g i j a b rhs).HasWire (.port x k) (.port y l) :=
  w.elim (fun h => .inl (contract_retains_wire h left right)) (fun h => .inr (contract_retains_wire h right left))

private theorem valid_range (ct : t.Closed) :
    5 < base I t ∧ base I t + 1 < resultId t := by
  obtain ⟨_,nd⟩ := EraserArgumentPorts.initial_root ct
  exact ⟨(ErasingIdentityPrefix.start t).net.lt_nextId_of_mem nd,
    (ErasingIdentityPrefix.beta t).net.lt_nextId_of_mem (ErasingIdentityPrefix.spread_active ct).2.2.1⟩

/-- The four head interactions preserve both ends of every original
    internal operand wire, irrespective of its orientation or slots. -/
theorem internal_wire (ct : t.Closed) (ilo : 5 ≤ i) (ihi : i < base I t)
    (jlo : 5 ≤ j) (jhi : j < base I t)
    (wire : (ErasingIdentityPrefix.start t).net.HasWire (.port i s) (.port j l)) :
    (after t).net.HasWire (.port i s) (.port j l) := by
  have high := (valid_range ct).2
  apply keep_wire (i := resultId t+1) (j := resultId t+2) _ (by constructor <;> omega) (by constructor <;> omega)
  apply keep_wire (i := 3) (j := base I t+1) _ (by constructor <;> omega) (by constructor <;> omega)
  apply keep_wire (i := 2) (j := base I t) _ (by constructor <;> omega) (by constructor <;> omega)
  exact keep_wire wire (by constructor <;> omega) (by constructor <;> omega)

theorem only_erasing (ct : t.Closed) : ErasureRegion.OnlyErasing (after t).net := by
  have path := ErasingIdentityPrefix.trace compareRequests ct
  have wf := reference_compiled_wellFormed (ErasingIdentityPrefix.closed ct) path.steps
  have ⟨argLt,baseLt⟩ := valid_range ct
  let b := base I t
  let k := resultId t
  change 5 < b at argLt
  change b + 1 < k at baseLt
  apply ErasingIdentityInventory.only wf (ErasingIdentityPrefix.root_ports ct).output
  · apply contract_retains_node (i := k+1) (j := k+2) _ (by omega) (by omega)
    apply contract_retains_node (i := 3) (j := b+1) _ (by decide) (by omega)
    apply contract_retains_node (i := 2) (j := b) _ (by decide) (by omega)
    exact contract_retains_node (EraserArgumentPorts.initial_eraser ct) (by decide) (by decide)
  · apply keep_wire (i := k+1) (j := k+2) _ (by constructor <;> omega) (by constructor <;> omega)
    exact keep_wire (i := 3) (j := b+1) (EraserArgumentPorts.erasing_edge ct)
      (by constructor <;> omega) (by constructor <;> omega)
  · intro i a nd lo hi
    obtain ⟨j,s,jlo,wire⟩ := EraserArgumentPorts.initial_aux ct nd lo
    have formed := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed allLAPP _ (ErasingIdentityPrefix.closed ct))
    obtain ⟨_,jn,_⟩ := formed.declared (FanNativeWires.end_of_wire wire.symm)
    have jhi : j < b := (ErasingIdentityPrefix.start t).net.lt_nextId_of_mem jn
    change i < b at hi
    exact ⟨j,s,internal_wire ct (by omega) hi jlo jhi wire⟩

/-- The actual conservative translation, including the entire closed
    argument, admits a fan-free witnessed execution for any table reader.
    Every remaining physical interaction is counted by the wire balance. -/
theorem strict_result (R : SourceTableSemantics.Reader) (ct : t.Closed) :
    ∃ fs u, Trace (SourceTableSemantics.Fires R (source t)) fs (refInit allLAPP (source t)) u ∧
      ReferenceCertificate.stopped u.net = true ∧ ReadsRoot u.net idTerm ∧
      (∀ f ∈ fs, f.action.pairing = none) ∧
      fs.length + u.net.wires.length = 4 + (after t).net.wires.length ∧
      Trace (RefFire compareRequests) fs (refInit allLAPP (source t)) u := by
  have run := ErasingIdentityPrefix.trace compareRequests ct
  have wf := reference_compiled_wellFormed (ErasingIdentityPrefix.closed ct) run.steps
  have only := only_erasing ct
  obtain ⟨⟨u,done_⟩,_⟩ := ErasureRegion.terminates wf only compareRequests
  obtain ⟨⟨_,_,steps⟩,halt⟩ := ReferenceDriver.sound done_
  obtain ⟨tail,suffix,_⟩ := steps.labels
  obtain ⟨root,_,_,quiet,balance⟩ := IdentityErasure.finite (ErasingIdentityPrefix.root_ports ct) wf only suffix
  have off : ∀ f ∈ frames t ++ tail, f.action.pairing = none := by
    intro f mem
    exact (List.mem_append.mp mem).elim (ErasingIdentityPrefix.fan_free f) (quiet f)
  refine ⟨_,u,SourceTableSemantics.realize (run.append suffix) ?_,(ReferenceCertificate.stopped_iff ..).mpr halt,
    root.read (reference_wellFormed steps wf),off,?_,run.append suffix⟩
  · intro c mem
    have empty (past : List Frame) {xs : List Frame} (clean : ∀ f ∈ xs, f.action.pairing = none) :
        TraceSourceJoin.contacts past xs = [] := by
      induction xs generalizing past with
      | nil => rfl
      | cons f xs ih =>
        simp only [TraceSourceJoin.contacts,clean f List.mem_cons_self]
        exact ih _ (fun a h => clean a (List.mem_cons_of_mem _ h))
    exact (List.not_mem_nil (empty _ off ▸ mem)).elim
  · have size : (frames t).length = 4 := rfl
    rw [List.length_append,size]
    omega

/-- Every active fan on every justified schedule has a witness, even for
    the empty reader: no schedule of the frozen discard can expose a fan. -/
theorem covered (ok : SourceTableSemantics.Compatible R) (ct : t.Closed) :
    SourceTableReference.Covered R allLAPP (source t) := by
  obtain ⟨_,_,tr,halt,_⟩ := strict_result R ct
  exact SourceTableReference.covered_of_halt ok (ErasingIdentityPrefix.closed ct) tr halt

private abbrev emptyReader : SourceTableSemantics.Reader := fun _ _ _ _ _ _ => False

private theorem empty_compatible : SourceTableSemantics.Compatible emptyReader where
  agrees _ _ h _ := h.elim
  named _ _ h _ := h.elim
  transport _ _ _ _ _ _ _ h := h.elim

private theorem no_native_fan (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit allLAPP (source t)) r) :
    ¬ HistoryOracle.LiveFan r p n := by
  obtain ⟨_,_,path,halt,_⟩ := strict_result emptyReader ct
  intro pair
  obtain ⟨_,_,_,_,no,_⟩ := SourceTableReference.witness_of_halt empty_compatible
    (ErasingIdentityPrefix.closed ct) path halt pre pair
  exact no.elim

/-- Every native schedule is independent even of an arbitrary oracle for
    this family. In particular all-LAPP protects a divergent unused operand
    from speculative beta and fan/fan work until it is erased. -/
theorem no_fan (ct : t.Closed) (pre : Steps (RefStep o) k (refInit allLAPP (source t)) r) :
    ¬ HistoryOracle.LiveFan r p n := by
  have convert {j s fs u} (prior : Steps (RefStep compareRequests) j (refInit allLAPP (source t)) s)
      (path : Trace (RefFire o) fs s u) : Trace (RefFire compareRequests) fs s u := by
    induction path generalizing j with
    | nil => exact .nil
    | cons one _ ih =>
      have edge := SourcePrefixReplay.switch_step (other := compareRequests) one (fun _ bit =>
        (no_native_fan ct prior (SourcePrefixReplay.fan_active one bit)).elim)
      exact .cons edge (ih (prior.snoc ⟨_,edge⟩))
  obtain ⟨_,path,_⟩ := pre.labels
  exact no_native_fan ct (convert (.nil (s := refInit allLAPP (source t))) path).steps

end S8S10.PortOrigin.FrozenDiscardIdentity
