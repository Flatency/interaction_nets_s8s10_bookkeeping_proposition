import S8S10.MixedLateBinding

namespace S8S10.PortOrigin.MixedPartialExposure

open Branch (body fn arg)
open Source (Addr)
open MixedGroupedCounterexample (source)
open MixedLateBinding (binderPath varPath)
open FiniteSourceHistory (initial run redexAddresses)

/-- Each address refers to the term produced by the preceding source step. -/
def moves : List Addr := [[body,fn,arg],[body,fn],[body,fn],[body],[body,arg],[body,arg,body],[body],[body]]

private def result := run (initial source) moves
private theorem success : result.isSome := by decide +kernel
def exposed := result.get success

theorem legal : run (initial source) moves = some exposed := (Option.some_get success).symm

theorem reachable : source.Reduces exposed.erase := by
  simpa only [FiniteSourceHistory.initial_erase] using (FiniteSourceHistory.reach_of_run legal).erase

private def pendingCall : Term := .app (.lam (.app (.var 2) (.var 0))) (.var 0)
private def innerBody := Term.app pendingCall pendingCall

/-- The two variable arguments in each inner body are visible even though
    both of their functions are lambdas currently applied to those arguments. -/
theorem exposes (row : Bool) :
    ∃ b, Source.subtermAt exposed.erase (binderPath row) = some (.lam b) ∧
      ∀ col : Bool, Source.subtermAt b [if col then arg else fn,arg] = some (.var 0) := by
  refine ⟨innerBody,?_,?_⟩
  · cases row <;> decide +kernel
  · intro col
    cases col <;> rfl

theorem binds (row col : Bool) :
    Source.binderAt exposed.erase (varPath row col) = some (binderPath row) := by
  cases row <;> cases col <;> decide +kernel

/-- All six residual redexes, including those under the two inner lambdas. -/
theorem remaining : redexAddresses exposed =
    [[body,fn],[body,fn,arg,body,fn],[body,fn,arg,body,arg],
     [body,arg],[body,arg,arg,body,fn],[body,arg,arg,body,arg]] := by decide +kernel

theorem can_step : ∃ u, exposed.erase.Beta u := by
  have mem : [body,fn] ∈ redexAddresses exposed := by rw [remaining]; simp
  obtain ⟨v,step⟩ := FiniteSourceHistory.mem_redexAddresses.mp mem
  exact ⟨v.erase,FiniteSourceHistory.step_beta step⟩

end S8S10.PortOrigin.MixedPartialExposure
