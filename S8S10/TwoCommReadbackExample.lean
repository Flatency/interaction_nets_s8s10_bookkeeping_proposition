import S8S10.ResidualRequestReadback

namespace S8S10.PortOrigin.TwoCommReadbackExample

open GroupedRequestMachine (Node init erase machine implementation)
open GroupedThreeUseRuns (sites sites_spec)
open GroupedReferenceProjection (Framed charge)

private def body : Nat → Term
  | 0 => .var 0
  | n+1 => .app (.var 1) (body n)

def numeral (n : Nat) : Term := .lam (.lam (body n))
def source : Term := .app (numeral 2) (numeral 3)
def eager : Placement := fun _ => true

theorem closed : source.Closed := by simp [source,numeral,body,Term.Closed,Term.Scoped]
theorem normalizes : source.NormalFormOf (numeral 9) :=
  Term.normalizeFor_sound (fuel := 24) (by decide +kernel)

private def run : Nat → Net Node → Option (List Frame × Net Node)
  | 0,g => some ([],g)
  | fuel+1,g => match (sites g).head? with
    | none => some ([],g)
    | some s => do
      let (c,h) ← s.fire g
      let a ← c.commit
      let (fs,t) ← run fuel h
      return (⟨erase g,s.i,s.j,a⟩ :: fs,t)

private theorem run_sound (hit : run fuel g = some (fs,t)) : Schedule.Trace Framed fs g t := by
  induction fuel generalizing g fs t with
  | zero => cases hit; exact .nil
  | succ fuel ih =>
    unfold run at hit
    split at hit
    · cases hit; exact .nil
    next s first =>
      obtain ⟨⟨c,h⟩,fired,tail⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨a,paid,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨rest,last⟩,ok,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      exact .cons (.fire ((sites_spec _ s).mp (List.mem_of_head? first)) fired paid) (ih ok)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def result := run 36 (init eager source)
private theorem success : result.isSome := by decide +kernel
def frames := (result.get success).1
def stopped := (result.get success).2
def reference : RefState := ⟨erase stopped,frames.reverse⟩

theorem physical_frames : Schedule.Trace Framed frames (init eager source) stopped :=
  run_sound (Option.some_get success).symm

theorem physical : Schedule.Trace (Fire machine) (frames.map charge) (graphOf (init eager source)) (graphOf stopped) :=
  GroupedReferenceProjection.trace_physical (GroupedReferenceProjection.frames_raw physical_frames)

/-- Two consecutive COMM decisions create the grid residuals; four ANN
    decisions follow. All 36 physical interactions carry a core charge. -/
theorem charges : frames.length = 36 ∧ frames.filterMap (·.action.pairing) = [false,false,true,true,true,true] ∧
    (frames.map charge).all (fun c => c.commit.isSome && c.managers == 0) = true := by decide +kernel

theorem terminal : Schedule.Terminal (PhysStep machine) (graphOf stopped) :=
  PassiveGraph.terminal_of_passive machine _ (by decide +kernel)

theorem ordinary_blocked : Readback.graphRoot? (graphOf (erase stopped)) = none := by decide +kernel

theorem physical_at_fuel : GroupedKeyedObservation.atFuel (graphOf stopped) 40 = some (numeral 9) := by
  rw [GroupedKeyedObservation.representative stopped (SoleFanTraceProjection.nodeIds physical_frames)]
  decide +kernel

theorem reference_at_fuel : ResidualRequestReadback.atFuel reference 40 = some (numeral 9) :=
  (ResidualRequestReadback.finite_read closed physical_frames 40).trans physical_at_fuel

theorem retained : RetainedRoot.physical (graphOf stopped) (numeral 9) := by
  change RetainedRoot.atRoot (graphOf (erase stopped)) _ _
  simp only [RetainedRoot.atRoot,ordinary_blocked]
  exact ⟨40,physical_at_fuel⟩

theorem reads_source_nf (v : Term) : ResidualRequestReadback.observation.denotes reference v ↔ source.NormalFormOf v := by
  rw [reference,← ResidualRequestReadback.agreement closed physical_frames]
  exact ⟨fun seen => RetainedRoot.physical_unique retained seen ▸ normalizes,
    fun nf => normalizes.unique nf ▸ retained⟩

def liveStart := start implementation eager source closed
def liveStop : Live implementation := ⟨graphOf stopped,eager,source,_,closed,physical.steps⟩

private theorem known : Schedule.Trace (LiveFire implementation) (frames.map charge) liveStart liveStop := by
  obtain ⟨u,out,path⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) physical liveStart rfl
  exact (show u = liveStop from Subtype.ext out) ▸ path

private theorem halted : Schedule.Terminal (RunStep implementation) liveStop := by
  rintro u ⟨c,step⟩
  exact terminal u.val ⟨c,step⟩

/-- From any finite physical prefix, exactly the remaining charges can be
    fired, with unchanged multiplicities, to reach the recorded quotient. -/
theorem every_prefix (pre : Schedule.Trace (LiveFire implementation) cs liveStart u) :
    ∃ rest, Schedule.Trace (LiveFire implementation) rest u liveStop ∧
      (frames.map charge).Perm (cs ++ rest) ∧ cs.length + rest.length = 36 := by
  obtain ⟨rest,path,perm⟩ := Schedule.LabelDiamond.completePrefix (PhysicalSquare.labelDiamond implementation) known halted pre
  exact ⟨rest,path,perm,by simpa [charges.1] using perm.length_eq.symm⟩

private theorem forget_live {u v : Live implementation} (path : Schedule.Trace (LiveFire implementation) cs u v) :
    Schedule.Trace (Fire machine) cs u.val v.val := by
  induction path with
  | nil => exact .nil
  | cons first _ ih => exact .cons first ih

theorem every_quotient_prefix (pre : Schedule.Trace (Fire machine) cs (graphOf (init eager source)) g) :
    ∃ rest, Schedule.Trace (Fire machine) rest g (graphOf stopped) ∧
      (frames.map charge).Perm (cs ++ rest) ∧ cs.length + rest.length = 36 := by
  obtain ⟨u,rfl,path⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) pre liveStart rfl
  obtain ⟨rest,post,perm,len⟩ := every_prefix path
  exact ⟨rest,forget_live post,perm,len⟩

theorem every_completed (path : Schedule.Trace (LiveFire implementation) cs liveStart u)
    (stop : Schedule.Terminal (RunStep implementation) u) :
    u = liveStop ∧ cs.Perm (frames.map charge) ∧ RetainedRoot.physical u.val (numeral 9) := by
  obtain ⟨rfl,perm⟩ := Schedule.LabelDiamond.agrees (PhysicalSquare.labelDiamond implementation) path known stop halted
  exact ⟨rfl,perm,retained⟩

theorem completed_pairings (path : Schedule.Trace (LiveFire implementation) cs liveStart u)
    (stop : Schedule.Terminal (RunStep implementation) u) :
    (cs.filterMap (fun c => c.commit.bind Action.pairing)).Perm [false,false,true,true,true,true] := by
  have p := (every_completed path stop).2.1.filterMap (fun c => c.commit.bind Action.pairing)
  simpa only [List.filterMap_map,Function.comp_def,charge,Option.bind_some,charges.2.1] using p

theorem every_physical_maximal (run : Schedule.MaximalRun (RunStep implementation) liveStart outcome) :
    outcome = some (36,liveStop) := by
  simpa [charges.1] using PhysicalSquare.maximal known.steps halted run

/-- The generic maximal-schedule theorem identifies the observation even
    if different histories reach the final graph. -/
theorem every_native_maximal (run : Schedule.MaximalRun (RefStep ResidualRequestAlignment.compareRequests)
    (refInit eager source) outcome) :
    ∃ r, outcome = some (36,r) ∧
      ∀ v, ResidualRequestReadback.observation.denotes r v ↔ source.NormalFormOf v := by
  obtain ⟨r,finish,reads⟩ := ResidualRequestReadback.maximal_of_physical closed known halted run
  refine ⟨r,by simpa [charges.1] using finish,fun v => (reads v).trans ?_⟩
  exact ⟨fun seen => RetainedRoot.physical_unique retained seen ▸ normalizes,
    fun nf => normalizes.unique nf ▸ retained⟩

end S8S10.PortOrigin.TwoCommReadbackExample
