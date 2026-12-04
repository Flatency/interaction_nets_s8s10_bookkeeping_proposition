import S8S10.FanContext
import S8S10.RepeatedBinderRuns

namespace S8S10.PortOrigin.ResidualFanContext

open FanContext (Context push Across Along)
open RepeatedBinderPorts (xBinder fBinder)
open RepeatedRecognition (callKey)
open RepeatedEveryPrefix (sourceInput)
open HistoryOracle.RepeatedBinderRuns (afterComm commFrame meeting)
open Development (Mark)

variable {K : Type u} [DecidableEq K]

/-- Exchange two names on one boundary branch. Every other stack is retained. -/
def swap (a b x : K) : K := if x = a then b else if x = b then a else x

theorem swap_twice (a b x : K) : swap a b (swap a b x) = x := by
  by_cases hx : x = a <;> by_cases hy : x = b <;> simp_all [swap]

private theorem rename_push (σ : K → K) (inv : ∀ x, σ (σ x) = x)
    (key : K) (bit : Bool) (s : Context K) :
    (push key bit s) ∘ σ = push (σ key) bit (s ∘ σ) := by
  funext x
  have eq : σ x = key ↔ x = σ key := ⟨fun h => (inv x).symm.trans (congrArg σ h),
    fun h => (congrArg σ h).trans (inv key)⟩
  simp [push,eq]

theorem rename_across (σ : K → K) (inv : ∀ x, σ (σ x) = x) (p n : K)
    (i j : Bool) (s t : Context K) :
    Across p n i j s t ↔ Across (σ p) (σ n) i j (s ∘ σ) (t ∘ σ) := by
  unfold Across
  rw [← rename_push σ inv, ← rename_push σ inv]
  exact ⟨fun h => congrArg (· ∘ σ) h, fun h => funext fun x => by
    simpa only [Function.comp_apply, inv] using congrFun h (σ x)⟩

def residualName (r : RefState) (id : Nat) : Option Mark :=
  (((Lineage.history sourceInput r.past).lookup id).bind Lineage.Label.request).map (·.binder)

/-- A crossing in the physical successor reads both newborn requests and
    requires the middle wire at the actual residual auxiliary slots. -/
def Through (r : RefState) (base : Nat) (i j : Bool) (s t : Context Mark) : Prop :=
  let copy := base + i.toNat
  let front := base + (2 + j.toNat)
  r.net.HasWire (.port copy (1 + j.toNat)) (.port front (1 + i.toNat)) ∧
    ∃ pos neg, residualName r front = some pos ∧ residualName r copy = some neg ∧
      Along pos neg s t (.grid j i)

private theorem middle_wire (fire : RefFire o r f u)
    (comm : f.action = actionOf .dupPos .dupNeg false) (i j : Bool) :
    u.net.HasWire (.port (f.before.nextId + i.toNat) (1 + j.toNat))
      (.port (f.before.nextId + (2 + j.toNat)) (1 + i.toNat)) := by
  cases fire with
  | @fire p n a b rhs active chosen =>
    have ha : a = .dupPos := congrArg Action.positive comm
    have hb : b = .dupNeg := congrArg Action.negative comm
    subst a
    subst b
    have bit : o r p n = false := Option.some.inj (congrArg Action.pairing comm)
    rw [bit] at chosen
    apply contract_internal_wire
    have eq : rhs = (nativeRhs false .dupPos .dupNeg).getD default := by rw [chosen]; rfl
    rw [eq]
    unfold Net.HasWire
    cases i <;> cases j <;> decide

def Grid (u : RefState) (base : Nat) : Prop := ∀ i j s t, Through u base i j s t ↔
  Along fBinder (callKey i).binder s t (.grid j i)

theorem grid_of_fire (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (fired : RefFire o' r f u) (hit : RepeatedBinderPorts.matches r f.positiveId f.negativeId = true)
    (comm : f.action = actionOf .dupPos .dupNeg false) : Grid u f.before.nextId := by
  intro i j s t
  have copy := (RepeatedBinderOffspring.offspring pre fired hit comm i).1
  have front := (RepeatedBinderOffspring.offspring pre fired hit comm j).2
  have middle := middle_wire fired comm i j
  simp [Through,middle,residualName,front,copy,Lineage.Label.request,
    RepeatedBinderOffspring.originalFront,RepeatedBinderOffspring.copiedFork]

/-- Construct the grid from an exposed cut. The source query supplies the COMM
    bit, and the strict prefix actually extends to the claimed successor. -/
theorem exposed_grid (pre : Schedule.Steps HistoryOracle.VerifiedStep k RepeatedTrace.initial r)
    (live : HistoryOracle.LiveFan r p n) (hit : RepeatedBinderPorts.matches r p n = true) :
    ∃ f u, HistoryOracle.VerifiedFire r f u ∧ f.positiveId = p ∧ f.negativeId = n ∧
      Schedule.Steps HistoryOracle.VerifiedStep (k+1) RepeatedTrace.initial u ∧ Grid u f.before.nextId := by
  obtain ⟨f,u,checked,hp,hn,bit,path,_⟩ := HistoryOracle.binder_residuals pre live hit
    RepeatedBinderHistory.defaultSeen
  have fire := checked.1.choose_spec
  have action {oracle : Oracle} {s t frame} (step : RefFire oracle s frame t)
      (bit : frame.action.pairing = some false) :
      frame.action = actionOf .dupPos .dupNeg false := by
    cases step with
    | @fire p n a b rhs live selected =>
      by_cases both : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := both
        have eq := Option.some.inj bit
        simpa [frameOf,actionOf] using congrArg (fun c => actionOf .dupPos .dupNeg c) eq
      · simp [frameOf,actionOf,both] at bit
  refine ⟨f,u,checked,hp,hn,path,grid_of_fire
    (HistoryOracle.replay_verified pre (fun _ _ _ => false)) fire ?_ (action fire bit)⟩
  simpa [hp,hn] using hit

theorem ninth_grid (alt : Bool) : Grid (afterComm alt) (commFrame alt).before.nextId := by
  apply grid_of_fire (HistoryOracle.replay_verified (HistoryOracle.RepeatedBinderRuns.first_eight alt)
    (fun _ _ _ => false)) (HistoryOracle.RepeatedBinderRuns.ninth_comm alt).2.1.1.choose_spec _ rfl
  cases alt
  · exact RepeatedBinderPorts.original_hits.1
  · exact RepeatedBinderPorts.original_hits.2

def inBranch (i : Bool) : Mark → Mark := swap xBinder (callKey i).binder

/-- In the exposed physical grid, retain the entire boundary stack transfer. -/
theorem transported (grid : Grid u base) (i j : Bool) (s t : Context Mark) :
    Across fBinder xBinder i j s t ↔ Through u base i j
      (s ∘ inBranch i) (t ∘ inBranch i) := by
  have keep : inBranch i fBinder = fBinder := by cases i <;> rfl
  have rename : inBranch i xBinder = (callKey i).binder := by simp [inBranch,swap]
  have diff : fBinder ≠ (callKey i).binder := by cases i <;> decide
  rw [grid,← FanContext.different_stacks diff,
    rename_across (inBranch i) (swap_twice _ _) fBinder xBinder,keep,rename]

/-- The parent x stack alone carries the required j bit. The actual child
    tries to pop from its own (empty) stack if boundary names are left intact. -/
theorem unchanged_names_fail (grid : Grid u base) (i j : Bool) :
    ∃ s t, Across fBinder xBinder i j s t ∧
      ¬ Through u base i j s t := by
  let empty : Context Mark := fun _ => []
  refine ⟨push xBinder j empty,push fBinder i empty,
    (FanContext.different_stacks (show fBinder ≠ xBinder by decide) ..).mpr ⟨empty,rfl,rfl⟩,?_⟩
  rw [grid]
  rintro ⟨middle,h,_⟩
  have miss : (callKey i).binder ≠ xBinder := by cases i <;> decide
  have fail := congrFun h (callKey i).binder
  simp [push,empty,miss] at fail

/-- No single injective change of stack names works simultaneously at both
    copies. Each copy has to read the one occupied x stack in this test. -/
theorem no_uniform_renaming (grid : Grid u base) :
    ¬ ∃ σ : Mark → Mark, Function.Injective σ ∧ ∀ i j s t,
      Across fBinder xBinder i j s t →
      Through u base i j (s ∘ σ) (t ∘ σ) := by
  rintro ⟨σ,inj,carry⟩
  let empty : Context Mark := fun _ => []
  have forced (i : Bool) : σ (callKey i).binder = xBinder := by
    let s := push xBinder false empty
    let t := push fBinder i empty
    have before : Across fBinder xBinder i false s t :=
      (FanContext.different_stacks (by decide : fBinder ≠ xBinder) ..).mpr ⟨empty,rfl,rfl⟩
    obtain ⟨mid,entry,_⟩ := (grid ..).mp (carry i false s t before)
    apply Decidable.byContradiction
    intro miss
    have atCopy := congrFun entry (callKey i).binder
    simp [s,push,empty,miss,Function.comp_apply] at atCopy
  have collapse := inj ((forced false).trans (forced true).symm)
  exact (by decide : (callKey false).binder ≠ (callKey true).binder) collapse

end S8S10.PortOrigin.ResidualFanContext
