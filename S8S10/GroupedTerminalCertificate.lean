import S8S10.ResidualRequestReadback
import S8S10.GroupedThreeUseRuns

namespace S8S10.PortOrigin.GroupedTerminalCertificate

open GroupedRequestMachine (Node init erase implementation machine)
open ResidualRequestAlignment (compareRequests)
open ResidualRequestReadback (observation)
open Schedule (MaximalRun Terminal Steps)

/-- The same ordinary-first priority as the retained observer, with a
    supplied search depth only for the request-keyed fallback. -/
def read? (raw : Net Node) (readFuel : Nat) : Option Term :=
  (Readback.graphRoot? (graphOf (erase raw))).orElse fun _ =>
    GroupedKeyedObservation.atFuel (graphOf raw) readFuel

theorem read_sound (hit : read? raw readFuel = some v) : RetainedRoot.physical (graphOf raw) v := by
  change RetainedRoot.atRoot (graphOf (erase raw)) _ v
  cases h : Readback.graphRoot? (graphOf (erase raw)) with
  | some w => simpa [RetainedRoot.atRoot,read?,h] using hit
  | none =>
    simp only [RetainedRoot.atRoot,h]
    exact ⟨readFuel,by simpa [read?,h] using hit⟩

/-- Check closedness, a source beta normal form, each scheduled physical
    interaction, whole-net passivity, and a matching retained root read. -/
def check (A : Placement) (t : Term) (script : List (Nat × Nat)) (sourceFuel readFuel : Nat) :
    Option Term := do
  guard ((rootFragment A t).2.isEmpty)
  let nf ← t.normalizeFor sourceFuel
  let (_,raw) ← GroupedThreeUseRuns.replay (init A t) script
  guard (raw.wires.all PassiveGraph.passive && read? raw readFuel == some nf)
  return nf

structure Result (A : Placement) (t : Term) (length : Nat) (nf : Term) : Prop where
  closed : t.Closed
  normalForm : t.NormalFormOf nf
  physical : ∃ h : Live implementation,
    Steps (RunStep implementation) length (start implementation A t closed) h ∧
    Terminal (RunStep implementation) h ∧ RetainedRoot.physical h.val nf ∧
    ∀ out, MaximalRun (RunStep implementation) (start implementation A t closed) out →
      out = some (length,h)
  native : ∀ out, MaximalRun (RefStep compareRequests) (refInit A t) out →
    ∃ r, out = some (length,r) ∧ ∀ v, observation.denotes r v ↔ t.NormalFormOf v

private theorem guard_true {b : Bool} (hit : (guard b : Option Unit) = some u) : b = true := by
  cases b <;> simp_all [guard]

/-- One accepted script suffices for every maximal schedule of the local
    machine and of the corresponding reference oracle. -/
theorem sound (accept : check A t script sourceFuel readFuel = some nf) : Result A t script.length nf := by
  obtain ⟨_,closedCheck,rest⟩ := Option.bind_eq_some_iff.mp accept
  obtain ⟨v,normalized,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨cs,raw⟩,replay,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,finish,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have closed : t.Closed := (no_unresolved_iff_closed A t).mp (by simpa using guard_true closedCheck)
  have checked : raw.wires.all PassiveGraph.passive = true ∧ read? raw readFuel = some nf := by
    simpa only [Bool.and_eq_true,beq_iff_eq] using guard_true finish
  obtain ⟨rawTrace,len⟩ := GroupedThreeUseRuns.replay_trace replay
  have physical := GroupedReferenceProjection.trace_physical rawTrace
  obtain ⟨h,rep,path⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) physical
    (start implementation A t closed) rfl
  have stop : Terminal (RunStep implementation) h := by
    rintro next ⟨c,step⟩
    exact PassiveGraph.terminal_of_passive machine raw checked.1 next.val ⟨c,rep ▸ step⟩
  have seen : RetainedRoot.physical h.val nf := rep ▸ read_sound checked.2
  have normal := Term.normalizeFor_sound normalized
  refine ⟨closed,normal,⟨h,len ▸ path.steps,stop,seen,fun _ run => ?_⟩,?_⟩
  · simpa only [← len] using PhysicalSquare.maximal path.steps stop run
  · intro out run
    obtain ⟨r,equ,agree⟩ := ResidualRequestReadback.maximal_of_physical closed path stop run
    refine ⟨r,by simpa only [len] using equ,fun u => (agree u).trans ?_⟩
    exact ⟨fun also => RetainedRoot.physical_unique seen also ▸ normal,
      fun other => normal.unique other ▸ seen⟩

/-- Project the certified physical halt to exhibit a maximal native run
    together with its actual terminal read. -/
theorem Result.native_halts (ok : Result A t length nf) :
    ∃ r, Steps (RefStep compareRequests) length (refInit A t) r ∧ Terminal (RefStep compareRequests) r ∧
      observation.denotes r nf := by
  obtain ⟨h,steps,stop,_,_⟩ := ok.physical
  obtain ⟨_,trace,_⟩ := steps.labels
  have refines := ResidualRequestReadback.refinement
  obtain ⟨frames,r,native,_,related⟩ := refines.project (refines.initial A t ok.closed) trace
  have term := refines.terminal_reflects related stop
  obtain ⟨u,eq,reads⟩ := ok.native _ (.finite native.steps term)
  obtain ⟨len,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨r,len ▸ native.steps,term,(reads nf).2 ok.normalForm⟩

end S8S10.PortOrigin.GroupedTerminalCertificate
