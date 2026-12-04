import S8S10.SourceTraceMeetings
import S8S10.CompleteKeyLampingStandard
import S8S10.CompleteLineageObservation

namespace S8S10.PortOrigin.OneTraceReference

open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Halt Contract decorated)
open SourceTraceDecisions (Unambiguous)
open ReachableSourceReference (closedInputs ExpansionClosed)
open LampingProjection (encode)
open Lamping.Lambda (HasNF)
open Schedule (Trace MaximalRun Unlabelled Terminal)
open SourceTableSemantics (Fires)

def HasHalt (D : Reports) (A : Placement) (t : Term) : Prop := ∃ fs z, Halt D A t fs z

/-- The sole coverage obligation left by the finite trace test. Its quantifier
    still includes productive infinite prefixes and genuinely missing reports. -/
def WithoutHalt (D : Reports) : Prop := ∀ c : SourceDecisionView.Site (reader D) closedInputs,
  ¬ HasHalt D c.placement c.term → ∃ d, ∀ b, c.allows b ↔ d = b

/-- A single source-admitted whole-net halt, with witnesses only for this
    run's choices and its root. Normalizability must be supplied by the
    witness whenever a native halt exists, including strict placements. -/
def Samples (D : Reports) (obs : ReferenceObservation) : Prop :=
  ∀ {A t} (ct : t.Closed), HasHalt D A t → ∃ fs z, Halt D A t fs z ∧ Unambiguous D A t fs ∧
    ∃ (has : HasNF (encode t)) (v : Term), obs.denotes z v ∧ NeededResultSpec.result ct has = encode v

/-- The weakest graph comparison used below concerns only actual halts of
    this same annotated input. It makes sense even for observers of histories. -/
def Stable (D : Reports) (obs : ReferenceObservation) : Prop :=
  ∀ {A t fs hs r s}, t.Closed → Halt D A t fs r → Halt D A t hs s →
    decorated A t r = decorated A t s → ∀ v, obs.denotes r v ↔ obs.denotes s v

theorem lineage_stable : Stable D LineageRootObservation.observation :=
  fun ct r s same => (CompleteLineageObservation.reader_across ct r.1 s.1 same).2

theorem bare_stable : Stable D bareReferenceObservation := by
  intro A t fs hs r s _ _ _ same v
  have eq : graphOf r.net = graphOf s.net := by
    simpa only [decorated,TotalProducerPolicy.erase] using congrArg (Graph.mapLabels Cell.coreTag) same
  change GraphReadsRoot (graphOf r.net) v ↔ GraphReadsRoot (graphOf s.net) v
  rw [eq]

theorem terminal (no : NoActivePair nativeSignature z.net) : Terminal (Unlabelled (Fires (reader D) t)) z := by
  intro s ⟨_,⟨⟨o,edge⟩,_⟩⟩
  exact (ref_terminal_iff (fun _ _ _ => o) z).mpr no s ⟨_,edge⟩

/-- The two states can retain different chronological histories and node
    allocations. Both endpoint denotations are compared at their own states. -/
theorem from_one (stable : Stable D obs) (ct : t.Closed) (one : Halt D A t fs z) (ok : Unambiguous D A t fs)
    (other : Halt D A t hs s) : hs.length = fs.length ∧ decorated A t s = decorated A t z ∧
      ∀ v, obs.denotes s v ↔ obs.denotes z v := by
  obtain ⟨u,eq,same,_⟩ := SourceTraceMeetings.schedules ct one ok (.finite other.1.steps (terminal other.2))
  obtain ⟨len,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨len,same,stable ct other one same⟩

private theorem stable_of_contract (c : Contract D obs) : Stable D obs := by
  intro A t fs hs r s ct first second _ v
  obtain ⟨x,l,nx⟩ := c.sound ct first
  obtain ⟨y,r,ny⟩ := c.sound ct second
  cases nx.unique ny
  exact ⟨fun lv => obs.unique lv l ▸ r,fun rv => obs.unique rv r ▸ l⟩

/-- Exact for arbitrary single-valued observers. The per-input halting
    witness is checked once; no infinite-source normalization is assumed
    and actual unfinished schedules retain the original coverage obligation. -/
theorem contract_iff (D : Reports) (obs : ReferenceObservation) :
    Contract D obs ↔ Samples D obs ∧ WithoutHalt D ∧ Stable D obs ∧ ExpansionClosed (reader D) := by
  constructor
  · intro c
    obtain ⟨_,ends,expand⟩ := (CompleteKeyLampingStandard.contract_iff D obs).mp c
    refine ⟨?_,fun site _ => c.choices site,stable_of_contract c,expand⟩
    intro A t ct yes
    obtain ⟨fs,z,stop⟩ := yes
    exact ⟨fs,z,stop,SourceTraceDecisions.unambiguous_of_determined c.choices ct stop.1,ends ct stop⟩
  · rintro ⟨samples,endless,stable,expand⟩
    apply (CompleteKeyLampingStandard.contract_iff D obs).mpr
    refine ⟨?_,?_,expand⟩
    · intro site
      by_cases can : HasHalt D site.placement site.term
      · obtain ⟨fs,z,one,ok,_⟩ := samples site.allowed can
        obtain ⟨_,d,_,law,_⟩ := SourceTraceMeetings.find site.allowed one ok site.path site.live
        exact ⟨d,law⟩
      · exact endless site can
    · intro A t fs z ct halt
      obtain ⟨hs,s,one,ok,has,v,read,eq⟩ := samples ct ⟨fs,z,halt⟩
      exact ⟨has,v,((from_one stable ct one ok halt).2.2 v).mpr read,eq⟩

/-- For the lineage-aware root readback, graph invariance is a theorem even
    at finite nonterminal prefixes. The criterion imposes nothing on the
    cost or local labels of a physical implementation. -/
theorem lineage (D : Reports) : Contract D LineageRootObservation.observation ↔
    Samples D LineageRootObservation.observation ∧ WithoutHalt D ∧ ExpansionClosed (reader D) := by
  rw [contract_iff]
  exact ⟨fun ⟨s,w,_,e⟩ => ⟨s,w,e⟩,fun ⟨s,w,e⟩ => ⟨s,w,lineage_stable,e⟩⟩

end S8S10.PortOrigin.OneTraceReference
