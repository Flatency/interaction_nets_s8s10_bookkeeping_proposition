import S8S10.GridOrigin
import S8S10.FrontCopyFanHistory

namespace S8S10.PortOrigin.GridOrigin

open RepeatedGridPorts (End traceUse birthUse matchesAt)
open ResidualRequests (Descriptor)
open Schedule (Steps)

inductive Machine where
  | grouped | frontCopy
  deriving DecidableEq

def Machine.atNode : Machine → RefState → Nat → Option Descriptor
  | .grouped => ResidualRequests.requestAt
  | .frontCopy => FrontCopyFanHistory.requestAt

private abbrev seed := SourceForkRequests.lookup RepeatedTrace.placement RepeatedSource.source

def Machine.log : Machine → List Frame → Nat → Option Descriptor
  | .grouped => ResidualRequests.history seed
  | .frontCopy => FrontCopyFanHistory.history seed

private theorem closed : RepeatedSource.source.Closed :=
  (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)

theorem computed (mode : Machine) (pre : Steps (RefStep o) k RepeatedTrace.initial r) :
    mode.atNode r = mode.log r.past := by
  cases mode with
  | grouped => exact NativeResidualRequests.requestAt_history closed pre
  | frontCopy =>
    have base : (fun i => (SourcePlacementRecovery.fork? r i).bind SourceForkRequests.fromOrigin) = seed := by
      funext i
      rw [SourcePlacementRecovery.fork_of_steps closed pre]
      rfl
    simp [Machine.atNode,Machine.log,FrontCopyFanHistory.requestAt,base]

private theorem live_descriptor (mode : Machine) (pre : Steps (RefStep o) k RepeatedTrace.initial r)
    (mem : (i,t) ∈ r.net.nodes) (fan : SoleFanAncestry.Fan t) :
    ∃ d, mode.log r.past i = some d := by
  rw [← computed mode pre]
  cases mode with
  | grouped =>
    obtain ⟨d,hd,_⟩ := NativeResidualRequests.live_fan closed pre mem fan
    exact ⟨d,hd⟩
  | frontCopy =>
    obtain ⟨d,hd,_⟩ := FrontCopyFanHistory.represents closed pre mem fan
    exact ⟨d,hd⟩

private theorem keep (mode : Machine) (e : End) {i : Nat}
    (survive : ∀ g ∈ later, e.kept g i = true) :
    mode.log (later ++ past) i = mode.log past i := by
  induction later with
  | nil => rfl
  | cons g gs ih =>
    have one := survive g List.mem_cons_self
    simp only [End.kept,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at one
    have lt := Net.lt_nextId_of_mem one.1.1
    rw [← ih (fun f hf => survive f (List.mem_cons_of_mem _ hf))]
    cases mode <;> simp [Machine.log,ResidualRequests.history,ResidualRequests.advance,
      FrontCopyFanHistory.history,FrontCopyFanHistory.advance,lt,one.1.2,one.2]

private theorem tags (fire : RefFire o s f u) :
    (f.positiveId,f.action.positive) ∈ f.before.nodes ∧
    (f.negativeId,f.action.negative) ∈ f.before.nodes ∧
    (f.action.positive = .dupPos → f.action.negative = .dupNeg → f.action.pairing.isSome = true) ∧
    (f.action.positive = .lapp → f.action.pairing = none) := by
  cases fire with
  | fire live _ =>
    refine ⟨live.2.1,live.2.2.1,?_,?_⟩
    · intro a b
      simp [frameOf,actionOf] at a b ⊢
      simp [a,b]
    · intro a
      simp [frameOf,actionOf] at a ⊢
      simp [a]

/-- IDs are read in the producing frame. The negative front at the
    application and the positive front at COMM follow opposite principals. -/
def moving : End → Frame → Nat
  | .fork,f => f.positiveId
  | .application,f => f.negativeId

/-- Both machine descriptors at an exposed endpoint come from the
    designated producer's moving fan. All intervening firings are unrestricted
    except for physical survival of this endpoint. -/
theorem producer (pre : Steps (RefStep o) k RepeatedTrace.initial r)
    (hit : traceUse e i r.past = some j) :
    ∃ later f older, r.past = later ++ f :: older ∧ birthUse e f older i = some j ∧
      ∀ mode : Machine, ∃ d, mode.atNode ⟨f.before,older⟩ (moving e f) = some d ∧
        mode.atNode r i = some d.asFront := by
  obtain ⟨later,f,older,eq,alive,_,birth⟩ := RepeatedGridPorts.traceUse_iff.mp hit
  obtain ⟨_,_,start,fire⟩ := refFire_at_history pre eq
  obtain ⟨pMem,nMem,pair,off⟩ := tags fire
  refine ⟨later,f,older,eq,birth,?_⟩
  intro mode
  rw [computed mode pre,computed mode start,eq,keep mode e alive]
  cases e with
  | fork =>
    obtain ⟨bound,pos,neg,bit,slot,_⟩ := fork_layout birth
    have pair := pair pos neg
    have paid : f.action.pairing = some false := by
      cases h : f.action.pairing <;> simp_all
    obtain ⟨p,hp⟩ := live_descriptor mode start (pos ▸ pMem) (Or.inl rfl)
    obtain ⟨n,hn⟩ := live_descriptor mode start (neg ▸ nMem) (Or.inr rfl)
    refine ⟨p,hp,?_⟩
    cases mode <;> rcases slot with s|s <;>
      simp_all [Machine.log,ResidualRequests.history,FrontCopyFanHistory.history,
        ResidualRequests.advance,FrontCopyFanHistory.advance,Nat.not_lt.mpr bound,
        ResidualRequests.born,FrontCopyFanHistory.born]
  | application =>
    obtain ⟨bound,pos,neg⟩ := application_layout birth
    obtain ⟨n,hn⟩ := live_descriptor mode start (neg ▸ nMem) (Or.inr rfl)
    refine ⟨n,hn,?_⟩
    have paid := off pos
    cases mode <;>
      simp_all [Machine.log,ResidualRequests.history,FrontCopyFanHistory.history,
        ResidualRequests.advance,FrontCopyFanHistory.advance,Nat.not_lt.mpr bound]

end S8S10.PortOrigin.GridOrigin
