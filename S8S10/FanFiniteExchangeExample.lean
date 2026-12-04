import S8S10.FanFiniteExchange
import S8S10.CopyChainTrace

namespace S8S10.PortOrigin.FanFiniteExchangeExample

open FanResidualReplay
open Lineage.Orders (Site)
open FanChainTrace (Path Kept)

/- Three separate occurrences of D = (λx. x x) (λz. z) in λh. h D D D.
   Three β steps expose independent lambda copies A, B, C. -/
private def call : Term := .app (.lam (.app (.var 0) (.var 0))) (.lam (.var 0))
private def source : Term := .lam (.app (.app (.app (.var 0) call) call) call)
private def input : Lineage.Input := ⟨source,.port 0 0,compileRoot (fun _ => true) source,[]⟩
private def initial : RefState := ⟨input.net,[]⟩
private def betas : List Trace.Move := [⟨6,5,.lam,.app⟩,⟨11,10,.lam,.app⟩,⟨16,15,.lam,.app⟩]
private def ready := Trace.runScript initial betas

private def a : Site := ⟨9,8,.lam,.dupNeg⟩
private def b : Site := ⟨14,13,.lam,.dupNeg⟩
private def c : Site := ⟨19,18,.lam,.dupNeg⟩
private def ab : Window := ⟨[],a,b,[c]⟩
private def ac : Window := ⟨[b],a,c,[]⟩
private def birth := CopyChainTrace.spreadEvent (a.frame input ready) .pos

set_option maxRecDepth 10000

private theorem legal : Run input ready [a,b,c] (endpoint input ready [a,b,c]) := by
  have lam {s : Site} {r : RefState} (active : ActiveAt nativeSignature r.net s.p s.n s.a s.b)
      (pos : s.a = .lam) (neg : s.b = .dupNeg) : Enabled input r s := ⟨active,neg,.inr pos⟩
  let first : Enabled input ready a := lam (by unfold ActiveAt Net.HasWire; decide +kernel) rfl rfl
  let second : Enabled input (a.after input ready) b :=
    lam (by unfold ActiveAt Net.HasWire; decide +kernel) rfl rfl
  let third : Enabled input (b.after input (a.after input ready)) c :=
    lam (by unfold ActiveAt Net.HasWire; decide +kernel) rfl rfl
  exact ((Run.nil.snoc first).snoc second).snoc third

/-- Swapping ABC to BAC and then to BCA moves the binder front produced by
    A from 22 through 26 to 30. Both of its branch observations are populated. -/
theorem binder_after_two_swaps :
    ∃ fs, FiniteAgreement input ready [ab,ac] ready.past ⟨8,.neg⟩ ⟨22,.pos⟩
      (endpoint input ready [a,b,c]) (endpoint input ready [b,c,a]) [birth] fs ∧
      (residualCell input ready [ab] ⟨22,.pos⟩).id = 26 ∧
      (residualCell input ready [ab,ac] ⟨22,.pos⟩).id = 30 ∧
      ∀ j, ∃ p, Lineage.atPort input ⟨endpoint input ready [a,b,c]⟩ 22 j = some p ∧
        Lineage.atPort input ⟨endpoint input ready [b,c,a]⟩ 30 j = some p := by
  have pre := Trace.script_reachable (fun _ _ _ => false) initial betas (by decide +kernel)
  have reg := FanNativeWires.Regular.of_wellFormed
    (show ready.net.WellFormed nativeSignature [.neg] by decide +kernel)
  have edits : Exchanges input ready [a,b,c] [ab,ac] [b,c,a] :=
    .cons (w := ab) (by constructor <;> decide +kernel)
      (.cons (w := ac) (by constructor <;> decide +kernel) .nil)
  have routed := CopyChainTrace.spread_routed (f := a.frame input ready) rfl rfl .pos
  have kb : Kept (b.frame input (a.after input ready)) ⟨22,.pos⟩ := by
    unfold Kept; exact ⟨by decide +kernel,by decide,by decide⟩
  have kc : Kept (c.frame input (b.after input (a.after input ready))) ⟨22,.pos⟩ := by
    unfold Kept; exact ⟨by decide +kernel,by decide,by decide⟩
  have path : Path ready.past (endpoint input ready [a,b,c]).past ⟨8,.neg⟩ ⟨22,.pos⟩ [birth] :=
    (((Path.nil (past := ready.past)).fire routed).wait kb).wait kc
  obtain ⟨_,transport⟩ := finite_exchange pre reg edits legal
  obtain ⟨fs,agree⟩ := transport (fun w _ => w.start_le_cut input ready) path
  refine ⟨fs,agree,by decide +kernel,by decide +kernel,?_⟩
  intro j
  have present : (Lineage.atPort input ⟨endpoint input ready [a,b,c]⟩ 22 j).isSome := by
    cases j <;> decide +kernel
  obtain ⟨p,h⟩ := Option.isSome_iff_exists.mp present
  exact ⟨p,h,(agree.port j).symm.trans h⟩

end S8S10.PortOrigin.FanFiniteExchangeExample
