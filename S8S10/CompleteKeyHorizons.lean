import S8S10.SourceTraceDecisions
import S8S10.NativeAuditChain
import S8S10.TotalProducerJoin

namespace S8S10.PortOrigin.CompleteKeyHorizons

open Schedule (Trace Steps)
open CompleteKeyReference (Reports reader)
open CompleteMeetingKeys (key)
open CompleteKeyDecisions (fixed Selects)
open CompleteKeySpecification (seed)
open CompleteKeyTraceCoverage (fan Checked)
open TotalProducerPolicy (events event)
open SourceTableSemantics (Justifies Fires)

abbrev ledger (A : Placement) (t : Term) := events (compileRoot A t) (seed A t) []
abbrev Prefix (D : Reports) (A : Placement) (t : Term) := NativeAuditChain.Prefix (fixed D A t) (refInit A t)

/-- No bound on source search and no normalization hypothesis. A stage
    of the native execution may be arbitrarily long. -/
def Pass (D : Reports) (A : Placement) (t : Term) (stages : Nat → Prefix D A t) : Prop :=
  ∀ n, Checked D A t (stages n).frames

def Cofinal (D : Reports) (A : Placement) (t : Term) (stages : Nat → Prefix D A t) : Prop :=
  ∀ n, NativeAuditChain.Horizon (ledger A t) (stages n) n

variable {D : Reports} {A : Placement} {t : Term} {stages : Nat → Prefix D A t}

theorem checked (cof : Cofinal D A t stages) (pass : Pass D A t stages)
    (run : Trace (RefFire (fixed D A t)) fs (refInit A t) r) : Checked D A t fs :=
  fun name d m => pass fs.length name d ((cof fs.length run (Nat.le_refl _)) (fan name d) m)

/-- Even if the source diverges, a pending native fan has an actual source
    report on the stationary policy, checked at a finite stage. Appending
    one enabled step puts its detailed event within the next horizon. -/
theorem waiting (ct : t.Closed) (cof : Cofinal D A t stages) (pass : Pass D A t stages)
    (run : Trace (RefFire (fixed D A t)) fs (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    ∀ b, Justifies (reader D) t r p n b ↔ fixed D A t r p n = b := by
  obtain ⟨nm,id⟩ := CompleteMeetingKeys.total ct run.steps live
  let o := fixed D A t
  let mv : PortOrigin.Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  let f := frameOf o r p n .dupPos .dupNeg
  have here : RefFire o r f (NativeCoverageTree.next o r mv) :=
    NativeCoverageTree.next_fire (o := o) (r := r) (m := mv) ((First.mem_moves r.net mv).mpr live)
  have ok := checked cof pass (run.append (.cons here .nil))
  have eq : event (compileRoot A t) (seed A t) r.past f = fan nm (o r p n) :=
    (SourceTraceDecisions.event_iff (RefState.initialNet_of_steps run.steps)).mpr ⟨rfl,id⟩
  have mem : fan nm (o r p n) ∈ ledger A t (fs ++ [f]) := by
    suffices add : ledger A t (fs ++ [f]) = ledger A t fs ++ events (compileRoot A t) (seed A t) r.past [f] by
      rw [add]; exact List.mem_append_right _ (List.mem_cons.mpr (.inl eq.symm))
    exact TotalProducerJoin.events_append (g := compileRoot A t) (base := seed A t) run [f]
  intro b
  rw [CompleteKeyDecisions.at_key id,RefState.initialNet_of_steps run.steps]
  exact ok nm _ mem b

theorem agreement (ct : t.Closed) (cof : Cofinal D A t stages) (pass : Pass D A t stages) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires (reader D) t) (RefFire (fixed D A t)) := by
  intro k r pre f u
  obtain ⟨fs,run,_⟩ := pre.labels
  constructor
  · rintro ⟨⟨_,native⟩,allowed⟩
    exact SourcePrefixReplay.switch_step native (fun d hit =>
      (waiting ct cof pass run (SourcePrefixReplay.fan_active native hit) d).mp (allowed d hit))
  · intro edge
    exact SourceTableSemantics.of_justified edge (fun d hit =>
      (waiting ct cof pass run (SourcePrefixReplay.fan_active edge hit) d).mpr (SourceTableReference.recorded edge hit))

theorem at_source (ct : t.Closed) (cof : Cofinal D A t stages) (pass : Pass D A t stages)
    (run : Trace (Fires (reader D) t) fs (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    ∀ b, Justifies (reader D) t r p n b ↔ fixed D A t r p n = b :=
  waiting ct cof pass ((SourceAllowedRuns.AgreesFrom.traces (agreement ct cof pass) .nil).mp run) live

/-- Necessity requires exactness only at reached sites, including cases
    where other keys of the same reporting relation are ambiguous. -/
theorem necessary (allSites : ReachableSourceReference.Determined (reader D) ReachableSourceReference.closedInputs)
    (ct : t.Closed) (stages : Nat → Prefix D A t) : Pass D A t stages := by
  have agree : SourceAllowedRuns.AgreesFrom (refInit A t) (RefFire (fixed D A t)) (Fires (reader D) t) :=
    CompleteKeyDecisions.agrees ct allSites
  intro n
  have src := (SourceAllowedRuns.AgreesFrom.traces agree .nil).mp (stages n).path
  exact (SourceTraceDecisions.checks src).mpr (SourceTraceDecisions.unambiguous_of_determined allSites ct src)

theorem merges (D : Reports) (A : Placement) (ct : t.Closed) :
    NativeAuditChain.Merge (ledger A t) (fixed D A t) (refInit A t) := by
  intro a b
  let g := compileRoot A t
  let base := seed A t
  let choose := CompleteKeyDecisions.choose D t g
  obtain ⟨fs,hs,u,_,left,_,_,perm,_,_⟩ := TotalProducerJoin.detailed (g := g) (base := base) (choose := choose)
    (compileRoot_wellFormed A t ct) a.path b.path
  refine ⟨⟨a.frames ++ fs,u,a.path.append left⟩,⟨fs,left,rfl⟩,?_,?_⟩
  · intro e old
    have ext : ledger A t (a.frames ++ fs) = ledger A t a.frames ++ events g base a.last.past fs :=
      TotalProducerJoin.events_append (g := g) (base := base) a.path fs
    exact ext ▸ List.mem_append_left _ old
  · intro e old
    apply perm.mem_iff.mpr
    rw [TotalProducerJoin.events_append b.path hs]
    exact List.mem_append_left _ old

noncomputable def stagesFor (D : Reports) (A : Placement) (ct : t.Closed) : Nat → Prefix D A t :=
  NativeAuditChain.chain (ledger A t) (merges D A ct)

theorem nested (D : Reports) (A : Placement) (ct : t.Closed) (n : Nat) :
    NativeAuditChain.Extends (stagesFor D A ct n) (stagesFor D A ct (n+1)) :=
  NativeAuditChain.nested (ledger A t) (merges D A ct) n

theorem horizons (D : Reports) (A : Placement) (ct : t.Closed) : Cofinal D A t (stagesFor D A ct) :=
  NativeAuditChain.horizon (ledger A t) (merges D A ct)

/-- Each input has one nested audit sequence; all finite prefixes on all
    native schedules have their events covered there. It is only a proof
    device. Its schedules do not constrain admissible source or physical runs. -/
theorem determined_iff (D : Reports) :
    ReachableSourceReference.Determined (reader D) ReachableSourceReference.closedInputs ↔
      ∀ A t (ct : t.Closed), Pass D A t (stagesFor D A ct) := by
  constructor
  · intro allSites A t ct; exact necessary allSites ct _
  · intro all_ site
    exact ⟨_,at_source site.allowed (horizons D site.placement site.allowed) (all_ _ _ site.allowed) site.path site.live⟩

end S8S10.PortOrigin.CompleteKeyHorizons
