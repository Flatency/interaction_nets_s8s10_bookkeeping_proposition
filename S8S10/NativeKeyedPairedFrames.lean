import S8S10.NativeKeyedOwnerTransport
import S8S10.NativeOrdinaryArgumentReadyRegression
import S8S10.NativeKeyedInputFanHistory

namespace S8S10.PortOrigin.NativeKeyedPairedFrames
open NativeOrdinaryArgumentReady.Regression (source closed r0 r1 f0 fire0 afterOuter operand)
open NativeAnnLastWitness (oracle advance)
open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (labelKey)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedOwnerTransport

def copy := frameOf oracle r1 7 6 .lam .dupNeg
def r2 := advance r1 7 6 .lam .dupNeg
def beta := frameOf oracle r2 9 8 .lam .app
def r3 := advance r2 9 8 .lam .app

theorem copy_fire : RefFire oracle r1 copy r2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem beta_fire : RefFire oracle r2 beta r3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem pretrace : Schedule.Trace (RefFire oracle) [f0,copy] r0 r2 :=
  .cons fire0 (.cons copy_fire .nil)
theorem wf : r2.net.WellFormed nativeSignature [.neg] :=
  reference_compiled_wellFormed closed pretrace.steps
theorem selected : ActiveAt nativeSignature r2.net 9 8 .lam .app := by
  unfold ActiveAt Net.HasWire; decide +kernel

def originKey : LampingReadbackConstruction.ForkKey := .input (.site [.body,.fn] (.fork []))
def branch (b : Bool) := FanContext.push (some originKey) b (fun _ => [])
abbrev key := labelKey r2
abbrev mv := rawMove r2.net key
abbrev env (b : Bool) := [18+b.toNat,1]
abbrev argFuel (b : Bool) := 23+b.toNat

def swap (n : Nat) := if n = 18 then 19 else if n = 19 then 18 else n
def ownerMap (b : Bool) := if b then swap else id

theorem swap_twice (n : Nat) : swap (swap n) = n := by
  by_cases first : n = 18
  · subst n; rfl
  · by_cases second : n = 19
    · subst n; rfl
    · simp [swap,first,second]
theorem ownerMap_injective (b : Bool) : Function.Injective (ownerMap b) := by
  cases b
  · intro x y eq; exact eq
  · intro x y eq
    have twice := congrArg swap eq
    change swap (swap x) = swap (swap y) at twice
    simpa only [swap_twice] using twice

/-- Actual finite cursor geometry under the paired copied frames. The
internal lambda 14 and h owner 1 stay fixed; z changes 18 to 19. -/
theorem aligned (b : Bool) : Aligned mv mv (ownerMap b) (argFuel b)
    (branch false) (branch b) (.port 8 1) (.port 8 1) := by cases b <;> repeat constructor

theorem base_read (b : Bool) : rawRead r2.net key (argFuel b) (env false)
    (branch false) (.port 8 1) = some operand := by cases b <;> decide +kernel

/-- Exact de Bruijn transport, not equality of physical query IDs. -/
theorem paired_read (b : Bool) : rawRead r2.net key (argFuel b) (env b)
    (branch b) (.port 8 1) = some operand := by
  have moved := read_transfer (ownerMap_injective b) (aligned b) (base_read b)
  have frames : (env false).map (ownerMap b) = env b := by cases b <;> rfl
  simpa only [frames] using moved

theorem base_queries (b : Bool) : NativeKeyedBetaScopeDemand.queried mv (argFuel b)
    (branch false) (.port 8 1) = [1,14,18] := by cases b <;> decide +kernel

theorem paired_avoid (b : Bool) : ∀ n ∈ NativeKeyedBetaScopeDemand.queried mv (argFuel b)
    (branch b) (.port 8 1), n ∉ ([10] : List Nat) := by
  apply avoid_transfer (ownerMap_injective b) (aligned b)
  · intro n mem
    obtain rfl := List.mem_singleton.mp mem
    cases b <;> rfl
  · intro n mem
    rw [base_queries b] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> decide

/-- Under inserted v, the internal q index stays 0; free z/h shift to
2/3. This is an OLD-graph read derived from paired exclusion, not a target
post-beta reading supplied to the installation theorem. -/
theorem inserted_read (b : Bool) : rawRead r2.net key (argFuel b) (10::env b)
    (branch b) (.port 8 1) = some (.lam (.app (.var 3) (.app (.var 0) (.var 2)))) := by
  exact NativeKeyedBetaLeaf.rename_read
    (NativeKeyedBetaScopeDemand.rename_safe (paired_avoid b)) (paired_read b)

/-- The z dependency passes BELOW internal lambda q. Its physical owner
changes with the copied frame, while its lexical occurrence is preserved. -/
theorem paired_dependency (b : Bool) : NativeKeyedCutDependency.Needs mv (18+b.toNat)
    (argFuel b) (branch b) (.port 8 1) := by
  have old : NativeKeyedCutDependency.Needs mv 18 (argFuel b) (branch false) (.port 8 1) := by
    cases b <;> exact .lam rfl (by decide) (.arg rfl (.arg rfl (.follow rfl (.binder rfl))))
  have moved := dependency_transfer (ownerMap_injective b) old (aligned b)
  have owner : ownerMap b 18 = 18+b.toNat := by cases b <;> rfl
  simpa only [owner] using moved

theorem body_syntax : Compiler.SyntaxAt r2.net [9] (.port 9 2)
    (.lam (.app (.var 1) (.var 1))) := by
  apply Compiler.SyntaxAt.lam (id := 10) (by decide +kernel) (by unfold Net.HasWire; decide +kernel)
  apply Compiler.SyntaxAt.app (id := 11) (by decide +kernel) (by unfold Net.HasWire; decide +kernel)
  · exact .var (by decide) rfl (by decide +kernel)
      (.via (id := 13) (by unfold Net.HasWire; decide +kernel) (.inl rfl) (by decide +kernel)
        (.direct (by unfold Net.HasWire; decide +kernel)))
  · exact .var (by decide) rfl (by decide +kernel)
      (.via (id := 13) (by unfold Net.HasWire; decide +kernel) (.inr rfl) (by decide +kernel)
        (.direct (by unfold Net.HasWire; decide +kernel)))

theorem barrier : NativeKeyedSyntaxStack.AppFronts r2.net key (some originKey) := by
  apply NativeKeyedInputFanHistory.compiled_app_fronts (a := 8) closed
    (show Schedule.Trace (RefFire oracle) [f0] r0 r1 from .cons fire0 .nil)
    (by intro f mem; obtain rfl := List.mem_singleton.mp mem; rfl) copy_fire ⟨rfl,rfl⟩
  · decide +kernel
  · decide +kernel
  · unfold Net.HasWire; decide +kernel

theorem observed (b : Bool) : NativeKeyedObservedKeys.observed r2.net key (argFuel b)
    (branch b) (.port 8 1) = [some originKey] := by cases b <;> decide +kernel

/-- The actual producer history protects the only key observed by the
lambda-bearing operand, at every old body descendant. -/
theorem compatible (b : Bool)
    (path : Descends mv Γ (branch b) (.port 9 2) Δ other e) :
    NativeKeyedBetaBody.Compatible mv (argFuel b) (branch b) other (.port 8 1) := by
  have edits := NativeKeyedSyntaxStack.path_silent (.of_wellFormed wf) barrier
    (.inl ⟨_,_,body_syntax⟩) path
  have unchanged : (branch b) (some originKey) = other (some originKey) :=
    Option.some.inj (by simpa only [NativeKeyedStackEffects.run] using edits.exact)
  apply NativeKeyedObservedKeys.compatible_of_observed
  intro name mem
  rw [observed b] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact unchanged

theorem operand_safe (b : Bool) : NativeKeyedBetaLeaf.ReadSafe r2.net key 9 8 (argFuel b)
    (branch b) (.port 8 1) := by cases b <;> decide +kernel

end S8S10.PortOrigin.NativeKeyedPairedFrames
