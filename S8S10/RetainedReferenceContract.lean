import S8S10.EagerCopyPortConstruction

namespace S8S10.PortOrigin.RetainedReferenceContract

open CompletePortLamping (PortMap)
open CompleteKeySpecification (Halt)
open LampingCommCriterion (reports reader GraphCoverage)
open LampingPublicCriterion (TerminalGraph retained)
open LampingReadbackConstruction (retainedRead)
open ReachableSourceReference (Represents closedInputs)

/-- The fuel belongs to a successful run of the graph's own AG readback machine. -/
def Reads (g : TerminalGraph) (v : Term) : Prop :=
  ∃ fuel, retainedRead g fuel = some (LampingProjection.encode v)

theorem Reads.unique (one : Reads g v) (two : Reads g w) : v = w := by
  obtain ⟨i,first⟩ := one
  obtain ⟨j,second⟩ := two
  have ok : LampingReadbackConstruction.Readable g := ⟨i,_,first⟩
  exact LampingProjection.encode_injective ((LampingReadbackConstruction.unbounded_eq ok first).symm.trans
    (LampingReadbackConstruction.unbounded_eq ok second))

def observation : ReferenceObservation :=
  ⟨fun z v => Reads (retained z) v,fun h k => h.unique k⟩

/-- This includes native halts reached using arbitrary eager markings. -/
def TerminalSound (P : PortMap) : Prop :=
  ∀ {A t fs z}, t.Closed → Halt (reports P) A t fs z →
    ∃ v, Reads (retained z) v ∧ t.NormalFormOf v

def FrozenComplete (P : PortMap) : Prop :=
  ∀ {t v}, t.Closed → t.NormalFormOf v → OneTraceReference.HasHalt (reports P) allLAPP t

/-- The three separate statements instantiate the public oracle specification. -/
theorem reference_iff (P : PortMap) :
    (∃ o, Represents (reader P) closedInputs o ∧
      ReferenceAdequate (SourceTableReference.paired (reader P)) o observation) ↔
    GraphCoverage P ∧ TerminalSound P ∧ FrozenComplete P := by
  rw [CompleteKeySpecification.specification, ← LampingCommCriterion.coverage_iff,
    ← CommHistoryCompatibility.determined_iff]
  exact ⟨fun c => ⟨c.choices,c.sound,c.conservative⟩,fun ⟨choices,sound,complete⟩ => ⟨choices,sound,complete⟩⟩

/-- The single-valued confirmed source reports make the retained endpoints of
any two admitted whole-net halts equal, even when no global coverage is available. -/
theorem retained_eq (ct : t.Closed) (one : Halt (reports P) A t fs z)
    (other : Halt (reports P) A t hs u) : retained u = retained z := by
  have single := (SourceTraceDecisions.checks one.1).mp
    (SourceTraceDecisions.checks_of_consistent (fun a b => BindingReportSupport.unique a b) one.1)
  obtain ⟨_,eq,same,_⟩ := SourceTraceMeetings.schedules ct one single
    (.finite other.1.steps (OneTraceReference.terminal other.2))
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  rwa [LampingPublicCriterion.retained_on_prefix ct other.1,LampingPublicCriterion.retained_on_prefix ct one.1]

/-- Checking one terminal observation per halting annotated input is exact.
The witness may take a different schedule from the terminal being observed. -/
theorem terminalSound_iff_sample (P : PortMap) :
    TerminalSound P ↔ ∀ {A t}, t.Closed → OneTraceReference.HasHalt (reports P) A t →
      ∃ fs z, Halt (reports P) A t fs z ∧ ∃ v, Reads (retained z) v ∧ t.NormalFormOf v := by
  constructor
  · rintro sound A t ct ⟨fs,z,halt⟩
    exact ⟨fs,z,halt,sound ct halt⟩
  · intro sample A t fs z ct halt
    obtain ⟨_,u,other,v,seen,nf⟩ := sample ct ⟨fs,z,halt⟩
    exact ⟨v,retained_eq ct other halt ▸ seen,nf⟩

/-- An exact finite-source bound lets the existing deterministic driver test
arbitrary properties of the retained terminal on every admitted schedule.
The predicate may in particular assert a permanent read failure. -/
theorem check_terminals (ct : t.Closed)
    (bounded : FiniteSourceHistory.check (fun _ => true) n (FiniteSourceHistory.initial t) = true)
    (P : PortMap) (A : Placement) (C : TerminalGraph → Prop) :
    (∀ {fs z}, Halt (reports P) A t fs z → C (retained z)) ↔
    ∀ {fuel z}, LampingReferenceSearch.finish? P A t n fuel = some z → C (retained z) := by
  constructor
  · exact fun all _ _ hit => all (LampingReferenceSearch.finish_sound ct hit).1
  · intro checked fs z halt
    obtain ⟨u,hit⟩ := LampingReferenceSearch.finish_of_halt ct bounded halt
    rw [retained_eq ct (LampingReferenceSearch.finish_sound ct hit).1 halt]
    exact checked hit

end S8S10.PortOrigin.RetainedReferenceContract
