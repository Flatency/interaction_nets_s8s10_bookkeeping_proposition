import S8S10.GroupedThreeUseRuns
import S8S10.GroupedReferenceObservation
import S8S10.ReadbackBound
import S8S10.MixedFanRead

namespace S8S10.PortOrigin.GroupedChurchCounterexample

open GroupedRequestMachine (Node Record machine implementation erase init)
open GroupedThreeUseRuns (replay replay_trace trace_physical)

def two : Term := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def source : Term := .app two two
def four : Term := .lam (.lam (.app (.var 1) (.app (.var 1) (.app (.var 1) (.app (.var 1) (.var 0))))))
def eager : Placement := fun _ => true

theorem closed : source.Closed := by simp [source,two,Term.Closed,Term.Scoped]
theorem normalizes : source.NormalFormOf four := Term.normalizeFor_sound (fuel := 12) (by decide)

/-- The first enabled pair in wire order was picked at each step. Replay
    validates the recorded addresses against the local rule and actual net. -/
def script : List (Nat × Nat) :=
  [(2,1),(3,0),(7,6),(16,5),(15,4),(8,18),(19,14),(17,11),(29,10),(21,32),
   (28,9),(37,22),(33,36),(13,27),(37,31),(36,35),(41,43),(20,26),(46,30),
   (45,34),(44,48),(49,25),(47,40),(24,53),(50,52)]

private def result := replay (init eager source) script
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem valid : result.isSome := by decide +kernel
def charges := (result.get valid).1
def stopped := (result.get valid).2

theorem physical : Schedule.Trace (Fire machine) charges (graphOf (init eager source)) (graphOf stopped) ∧
    charges.length = 25 := by
  have ok : replay (init eager source) script = some (charges,stopped) := (Option.some_get valid).symm
  obtain ⟨trace,len⟩ := replay_trace ok
  exact ⟨trace_physical trace,len⟩

theorem terminal : Schedule.Terminal (PhysStep machine) (graphOf stopped) :=
  PassiveGraph.terminal_of_passive machine _ (by decide +kernel)

theorem fan_decisions : charges.filterMap (fun c => c.commit.bind (·.pairing)) = [false,true,true,true] := by
  decide +kernel

/-- In the reachable passive graph, reading the argument of APP 39 sees
    the principal of DUP+ 54. This view is outside the current root grammar. -/
theorem blocked_argument :
    Readback.mate (erase stopped) (.port 39 1) = some (.port 54 0) ∧
    Readback.label (erase stopped) 54 = some .dupPos ∧
    Readback.view (erase stopped) (.port 39 1) = .stuck := by
  exact ⟨by decide +kernel,by decide +kernel,rfl⟩

theorem unreadable (v : Term) : ¬ ReadsRoot (erase stopped) v := by
  intro read
  have atBound := Readback.readsRoot_iff_bound.mp read
  have absent : Readback.readAt (erase stopped) (Readback.fuelBound (erase stopped)) [] (.pin 0) = none := by
    decide +kernel
  simp [absent] at atBound

/-- Both visits to the shared body go through APPs 42 and 39. The first
    exit of positive fan 54 returns to the other entry of negative fan 51;
    the second exit reaches the binder. The diagnostic decoder starts with
    no branch choices or addresses prescribed. -/
theorem shared_body :
    let g := erase stopped
    Readback.mate g (.port 23 2) = some (.port 51 1) ∧
    Readback.mate g (.port 51 0) = some (.port 42 2) ∧
    Readback.mate g (.port 42 1) = some (.port 39 2) ∧
    Readback.mate g (.port 54 1) = some (.port 51 2) ∧
    Readback.mate g (.port 54 2) = some (.port 23 1) ∧
    MixedFanRead.read g 18 [] [] (.pin 0) = some four := by decide +kernel

theorem lift_trace {B : Implementation R M} (path : Schedule.Trace (Fire B.toMachine) cs g h) :
    ∀ (s : Live B), s.val = g → ∃ u : Live B, u.val = h ∧ Schedule.Trace (LiveFire B) cs s u := by
  induction path with
  | nil => exact fun s rep => ⟨s,rep,.nil⟩
  | cons step _ ih =>
    rintro s rfl
    obtain ⟨u,rep,live⟩ := live_admits (s := s) step
    obtain ⟨v,out,tail⟩ := ih u rep
    exact ⟨v,out,.cons live tail⟩

/-- The failure is quantified over every independent pairing semantics,
    reference oracle, implementation interpretation, and cost bound. It uses
    the public transparent readback observer on the candidate's actual graph. -/
theorem not_meetsSpec (meaning : Paired) (o : Oracle) (I : Interpretation Record Empty) (F : Cost.Bound) :
    ¬ MeetsSpec meaning o implementation I readsDecorated F := by
  rintro ⟨base,_,sim,_,_⟩
  obtain ⟨u,out,run⟩ := lift_trace (B := implementation) physical.1 (start implementation eager source closed) rfl
  have halt : Schedule.Terminal (RunStep implementation) u := by
    rintro v ⟨c,step⟩
    exact terminal v.val ⟨c,out ▸ (step : Fire machine u.val c v.val)⟩
  obtain ⟨v,seen⟩ := (completed_sound base sim closed run halt).1
  exact unreadable v ((GroupedRequestMachine.observes_erasure u out.symm).mp seen)

/-- The same closed term and the same candidate, with conservative placement,
    do have a completed run that delivers Church four. -/
theorem frozen_control : ∃ cs raw,
    Schedule.Trace (Fire machine) cs (graphOf (init allLAPP source)) (graphOf raw) ∧ cs.length = 47 ∧
    Schedule.Terminal (PhysStep machine) (graphOf raw) ∧ ReadsRoot (erase raw) four := by
  let frozen : List (Nat × Nat) :=
    [(1,0),(2,12),(3,13),(4,16),(7,6),(19,17),(8,22),(23,18),(9,26),(30,29),(10,32),
     (25,38),(21,11),(43,39),(42,33),(5,40),(42,34),(20,45),(48,46),(24,51),(52,47),
     (31,55),(56,35),(37,58),(54,64),(50,41),(69,65),(68,59),(15,44),(68,66),(71,60),
     (76,61),(62,75),(72,76),(80,77),(36,79),(43,80),(49,82),(53,83),(57,81),(69,67),
     (84,82),(89,83),(63,88),(85,89),(93,90),(28,92)]
  let run := replay (init allLAPP source) frozen
  have good : run.isSome := by decide +kernel
  let cs := (run.get good).1
  let raw := (run.getD ([],⟨[],[]⟩)).2
  have ok : replay (init allLAPP source) frozen = some (cs,raw) := by
    have hr : run = some (run.get good) := (Option.some_get good).symm
    have eq : raw = (run.get good).2 :=
      congrArg (fun z : Option (List Charge × Net Node) => (z.getD ([],⟨[],[]⟩)).2) hr
    rw [eq]
    exact hr
  obtain ⟨trace,len⟩ := replay_trace ok
  exact ⟨cs,raw,trace_physical trace,len,PassiveGraph.terminal_of_passive machine _ (by decide +kernel),
    Readback.readsRoot_iff_bound.mpr (by decide +kernel)⟩

end S8S10.PortOrigin.GroupedChurchCounterexample
