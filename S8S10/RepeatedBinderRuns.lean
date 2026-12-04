import S8S10.HistoryOracleFirst
import S8S10.RepeatedBinderOffspring

namespace S8S10.PortOrigin.HistoryOracle

/-- A fan may have been waiting during this prefix. Only the actions that
    actually fired need to have an empty pairing field. -/
theorem verified_of_unpaired_history (path : Schedule.Steps (RefStep o) k s t)
    (unpaired : t.past.all (fun f => f.action.pairing.isNone) = true) :
    Schedule.Steps VerifiedStep k s t := by
  suffices lifted : s.past.all (fun f => f.action.pairing.isNone) = true ∧
      Schedule.Steps VerifiedStep k s t from lifted.2
  induction path with
  | nil => exact ⟨unpaired, .nil⟩
  | @cons a b _ _ edge _ ih =>
    obtain ⟨f, fire⟩ := edge
    obtain ⟨clean, tail⟩ := ih unpaired
    have past : b.past = f :: a.past := by cases fire; rfl
    rw [past] at clean
    simp only [List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at clean
    exact ⟨clean.2, .cons ⟨f, ⟨o,fire⟩, fun c bit => by simp [clean.1] at bit⟩ tail⟩

namespace RepeatedBinderRuns

def meeting (alt : Bool) := if alt then RepeatedTrace.alternate else RepeatedTrace.canonical

def positive (alt : Bool) : Nat := if alt then 32 else 28

private theorem physical (alt : Bool) (o : Oracle) :
    Schedule.Steps (RefStep o) 8 RepeatedTrace.initial (meeting alt) := by
  cases alt
  · exact RepeatedTrace.canonical_reachable o
  · exact RepeatedTrace.alternate_reachable o

theorem first_eight (alt : Bool) :
    Schedule.Steps VerifiedStep 8 RepeatedTrace.initial (meeting alt) := by
  have clean := RepeatedTrace.physical_betas.2.2
  rw [List.all_append, Bool.and_eq_true] at clean
  apply verified_of_unpaired_history (physical alt (fun _ _ _ => false))
  cases alt
  · exact clean.1
  · exact clean.2

private theorem live (alt : Bool) : LiveFan (meeting alt) (positive alt) 15 := by
  cases alt
  · exact RepeatedTrace.simultaneous_meetings.1
  · exact RepeatedTrace.simultaneous_meetings.2.2.1

def afterComm (alt : Bool) :=
  (Trace.Move.mk (positive alt) 15 .dupPos .dupNeg).fire (meeting alt)

def commFrame (alt : Bool) : Frame :=
  ⟨(meeting alt).net, positive alt, 15, ⟨.dupPos,.dupNeg,some false⟩⟩

private theorem checked_comm (alt : Bool)
    (hit : query (meeting alt) (positive alt) 15 = some false) :
    VerifiedFire (meeting alt) (commFrame alt) (afterComm alt) := by
  constructor
  · exact ⟨fun _ _ _ => false, RefFire.fire (live alt) rfl⟩
  · intro c selected
    exact hit.trans selected

/-- The ninth frame names the binder front and the original use fork. Each
    schedule starts at the compiled source and fires that pair by COMM. -/
theorem ninth_comm (alt : Bool) :
    SupportedChoice (meeting alt) (positive alt) 15 false ∧
    VerifiedFire (meeting alt) (commFrame alt) (afterComm alt) ∧
    Schedule.Steps VerifiedStep 9 RepeatedTrace.initial (afterComm alt) := by
  have pre := physical alt (fun _ _ _ => false)
  have geometry : RepeatedBinderPorts.matches (meeting alt) (positive alt) 15 = true := by
    cases alt
    · exact RepeatedBinderPorts.original_hits.1
    · exact RepeatedBinderPorts.original_hits.2
  have hit := query_at_binder pre (live alt) geometry
  have fired := checked_comm alt hit
  exact ⟨(query_iff pre).mp hit, fired, (first_eight alt).snoc ⟨_, fired⟩⟩

private instance (g : Net Tag) (u v : Endpoint) : Decidable (g.HasWire u v) := by
  unfold Net.HasWire
  infer_instance

/-- In the actual ninth successor, every returned binder feeds its own
    negative fan, every use front meets a positive fan, and the four middle
    wires connect the call and use slots in their physical order. -/
theorem comm_wires (alt call arg : Bool) :
    let g := (afterComm alt).net
    let lam := (if alt then 30 else 26) + Trace.index call
    let copy := 38 + Trace.index call
    let front := 40 + Trace.index arg
    (copy, .dupNeg) ∈ g.nodes ∧ (front, .dupPos) ∈ g.nodes ∧
    g.HasWire (.port lam 1) (.port copy 0) ∧
    g.HasWire (.port front 0) (.port (if arg then 36 else 37) 0) ∧
    g.HasWire (.port copy (Trace.slot arg)) (.port front (Trace.slot call)) := by
  cases alt <;> cases call <;> cases arg <;> decide +kernel

end RepeatedBinderRuns

/-- A checked prefix may take COMM at the binder crossing. The next
    generation of requests carries both exact marks of *any* source history
    exposing this crossing, in the local coordinates of its own lambda. -/
theorem binder_residuals (pre : Schedule.Steps VerifiedStep k RepeatedTrace.initial r)
    (pair : LiveFan r p n) (hit : RepeatedBinderPorts.matches r p n = true)
    (seen : RepeatedBinderHistory.Exposes moves) :
    ∃ f u, VerifiedFire r f u ∧ f.positiveId = p ∧ f.negativeId = n ∧
      f.action.pairing = some false ∧ Schedule.Steps VerifiedStep (k+1) RepeatedTrace.initial u ∧
      ∀ i j : Bool, ∃ w, RepeatedBinderHistory.window moves (RepeatedBinderHistory.positive i) = some w ∧
        let req := ((Lineage.history RepeatedEveryPrefix.sourceInput u.past).lookup
          (f.before.nextId + i.toNat)).bind Lineage.Label.request
        req.map Lineage.Request.binder = RepeatedSource.markAt w.term [] ∧
        req.map (·.branch j) = RepeatedSource.markAt w.term (RepeatedBinderHistory.expected i j).occurrence := by
  let o : Oracle := fun _ _ _ => false
  have path := replay_verified pre o
  have lookup := query_at_binder path pair hit
  -- This is the COMM native patch; verified below against the source query.
  let patch := (nativeRhs false .dupPos .dupNeg).getD default
  let f := frameOf o r p n .dupPos .dupNeg
  let u : RefState := ⟨contract nativeSignature r.net p n .dupPos .dupNeg patch, f :: r.past⟩
  have fire : RefFire o r f u := .fire pair rfl
  have verified : VerifiedFire r f u := ⟨⟨o,fire⟩, fun _ bit => lookup.trans bit⟩
  refine ⟨f,u,verified,rfl,rfl,rfl,pre.snoc ⟨f,verified⟩,fun i j => ?_⟩
  obtain ⟨w,window⟩ := Option.isSome_iff_exists.mp (seen i)
  obtain ⟨bm,vm⟩ := RepeatedBinderHistory.window_marks window j
  have fork := (RepeatedBinderOffspring.offspring path fire hit rfl i).1
  refine ⟨w,window,?_⟩
  dsimp only
  rw [fork,bm,vm]
  cases j <;> exact ⟨rfl,rfl⟩

end S8S10.PortOrigin.HistoryOracle
