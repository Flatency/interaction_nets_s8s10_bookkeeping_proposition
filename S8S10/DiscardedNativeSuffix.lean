import S8S10.FrozenResidualTransfer
import S8S10.FiniteNativeReplay
import S8S10.DiscardedSourceHistories

namespace S8S10.PortOrigin.DiscardedNativeSuffix

open Schedule (Trace)
open FrozenResidualTransfer (site observation relocate)
open FixedReference (WF)
open LampingReferenceTraces (AnyFire)
open SourceTableSemantics (Reader Fires)
open DiscardedSourceHistories (bodyOrigin)
open IdentityOperandCells (mapCells)
open SourceMarkSubstitution (expand)

/-- Reflect one particular raw event. The old and new frame carry their own
    allocations and logs. The new frame has the same pointed graph and action. -/
private theorem reflect (event : AnyFire r f u) (wf : WF s) (same : graphOf r.net = graphOf s.net) :
    ∃ h v, AnyFire s h v ∧ observation h = observation f ∧ graphOf u.net = graphOf v.net := by
  obtain ⟨o,raw⟩ := event
  cases raw with
  | @fire i j a b rhs active chosen =>
    obtain ⟨i',j',atNew,point,end_⟩ := relocate same (.of_wellFormed wf)
      (.of_wellFormed (nativeRhs_valid _ _ _ _ chosen)) active
    let other := FixedReference.oracle (o r i j)
    exact ⟨_,_,⟨other,RefFire.fire (oracle := other) atNew chosen⟩,
      Prod.ext point rfl,end_.symm⟩

/-- A finite raw suffix can be relocated even when it contains both fan
    actions. Neither the old oracle nor a pre-existing schedule on the new
    graph is needed to select those interactions. -/
theorem raw (path : Trace AnyFire fs r u) (wf : WF s) (same : graphOf r.net = graphOf s.net) :
    ∃ hs z, Trace AnyFire hs s z ∧ hs.map observation = fs.map observation ∧ graphOf u.net = graphOf z.net := by
  induction path generalizing s with
  | nil => exact ⟨[],s,.nil,rfl,same⟩
  | cons ev _ ih =>
    obtain ⟨h,v,⟨o,new⟩,obs,next⟩ := reflect ev wf same
    obtain ⟨hs,z,tail,rest,last⟩ := ih (FixedReference.wellFormed wf new) next
    exact ⟨h :: hs,z,.cons ⟨o,new⟩ tail,by simp [obs,rest],last⟩

/-- Compare concrete four-port reports at reachable pointed sites on the
    body and on the cleaned wrapper. This one-way condition only concerns
    pairs of runs reconstructed from the same earlier pointed interactions.
    The source histories may differ and the report transformation maps marks
    without inspecting a patch choice. -/
def Ports (R : Reader) (b a : Term) (cleaned : RefState) : Prop :=
  ∀ {fs hs r s p n q m}, Trace (Fires R b) fs (refInit allLAPP b) r →
    Trace (Fires R (DiscardedSourceHistories.program b a)) hs cleaned s →
    hs.map observation = fs.map observation → HistoryOracle.LiveFan r p n → HistoryOracle.LiveFan s q m →
    site r.net p n = site s.net q m → ∀ xs rows, R b r p n xs rows →
      ∃ ys, R (DiscardedSourceHistories.program b a) s q m ys (mapCells (expand bodyOrigin) rows)

/-- Source-admitted replay. Every equality of earlier pointed event sequences
    needed by Ports is established by construction. -/
theorem reported (ports : Ports R b a cleaned) (wf : WF cleaned)
    (same : graphOf (compileRoot allLAPP b) = graphOf cleaned.net)
    (path : Trace (Fires R b) fs (refInit allLAPP b) u) :
    ∃ hs z, Trace (Fires R (DiscardedSourceHistories.program b a)) hs cleaned z ∧
      hs.map observation = fs.map observation ∧ graphOf u.net = graphOf z.net := by
  let big := Fires R (DiscardedSourceHistories.program b a)
  suffices loop : ∀ {r s ps qs tail t}, Trace (Fires R b) tail r t →
      Trace (Fires R b) ps (refInit allLAPP b) r → Trace big qs cleaned s →
      qs.map observation = ps.map observation → WF s → graphOf r.net = graphOf s.net →
      ∃ hs z, Trace big hs s z ∧ hs.map observation = tail.map observation ∧ graphOf t.net = graphOf z.net from
    loop path .nil .nil rfl wf same
  intro r s ps qs tail t run
  induction run generalizing s ps qs with
  | nil => exact fun _ _ _ _ e => ⟨[],_,.nil,rfl,e⟩
  | @cons r f v rest end_ old _ ih =>
    intro prior followed past good eq
    obtain ⟨⟨bit,native⟩,supported⟩ := old
    obtain ⟨h,w,⟨o,new⟩,obs,next⟩ := reflect ⟨_,native⟩ good eq
    have action : h.action = f.action := congrArg Prod.snd obs
    have newSupported : big s h w := by
      apply SourceTableSemantics.of_justified new
      intro d atFan
      have before := action ▸ atFan
      have here := SourcePrefixReplay.fan_active native before
      have there := SourcePrefixReplay.fan_active new atFan
      have pointed {oracle : Oracle} {x y : RefState} {frame : Frame} (e : RefFire oracle x frame y) :
          frame.before = x.net := by cases e; rfl
      have siteEq := congrArg Prod.fst obs
      change site h.before h.positiveId h.negativeId = site f.before f.positiveId f.negativeId at siteEq
      rw [pointed new,pointed native] at siteEq
      obtain ⟨xs,rows,src,selected⟩ := supported d before
      obtain ⟨ys,transport⟩ := ports prior followed past here there siteEq.symm xs rows src
      exact ⟨ys,_,transport,(IdentityOperandCells.select_mapCells ..).trans selected⟩
    have more : (qs ++ [h]).map observation = (ps ++ [f]).map observation := by simp [past,obs]
    obtain ⟨hs,z,rest_,match_,last⟩ := ih (prior.append (.cons ⟨⟨bit,native⟩,supported⟩ .nil))
      (followed.append (.cons newSupported .nil)) more (FixedReference.wellFormed good new) next
    exact ⟨h :: hs,z,.cons newSupported rest_,by simp [obs,match_],last⟩

theorem stopped (wfr : WF r) (wfs : WF s) (eq : graphOf r.net = graphOf s.net)
    (stop : NoActivePair nativeSignature r.net) : NoActivePair nativeSignature s.net := by
  let o := FixedReference.oracle false
  have same : FixedReference.state r wfr = FixedReference.state s wfs := Subtype.ext eq
  have h := (FixedReference.terminal_iff wfr false).mpr ((ref_terminal_iff o r).mpr stop)
  exact (ref_terminal_iff o s).mp ((FixedReference.terminal_iff wfs false).mp (same ▸ h))

end S8S10.PortOrigin.DiscardedNativeSuffix
