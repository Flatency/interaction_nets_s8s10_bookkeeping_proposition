import S8S10.NativeOrdinaryLexicalAncestry
import S8S10.NativeKeyedBetaDemandGate
import S8S10.NativeKeyedBetaNfrcTrace

namespace S8S10.PortOrigin.NativeBinderArgumentReady
open NativeSemanticLexical (Tree)
open NativeBalancedFanRead (rawMove rawRead positions)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedBetaBody (isCut Compatible)
open NativeKeyedBetaLeaf (ReadSafe)
open NativeKeyedBetaScopeDemand (queried)
open NativeKeyedBetaDemandGate (Sites)

private theorem binder_move [DecidableEq K] {key : Nat → Tag → K}
    (reg : FanNativeWires.Regular g) (wire : g.HasWire e (.port owner 1))
    (node : (owner,.lam) ∈ g.nodes) : rawMove g key e ctx = (.binder owner,ctx) := by
  simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg node]
  rfl

private theorem cut_binder [DecidableEq K] {key : Nat → Tag → K}
    (cut : isCut g key i Γ locals ctx e = true) : (rawMove g key e ctx).1 = .binder i := by
  unfold isCut at cut
  cases h : (rawMove g key e ctx).1 <;> simp only [h] at cut
  all_goals try contradiction
  rename_i owner
  have found : positions (locals ++ i::Γ) owner = [locals.length] := by simpa using cut
  obtain rfl := NativeKeyedBetaBody.cut_owner found
  rfl

/-- A genuine variable operand has no stack demand. Its lexical owner is
obtained from the actual successful old operand read. The semantic body
Tree proves absence from inserted locals and from the consumed binder. -/
theorem sites [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (wire : g.HasWire (.port j 1) (.port owner 1)) (node : (owner,.lam) ∈ g.nodes)
    (tree : Tree g (i::Γ) (.port i 2) t)
    (argument : rawRead g key argFuel Γ ctx (.port j 1) = some a) :
    Sites g key i j bodyFuel argFuel Γ ctx := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have move := fun stack => binder_move (key := key) (ctx := stack) reg wire node
  have member : owner ∈ Γ := by
    cases argFuel with
    | zero => contradiction
    | succ k =>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,move] at argument
      split at argument <;> try contradiction
      rename_i idx found
      exact List.mem_of_getElem? (NativeKeyedBetaBody.positions_at (by rw [found]; exact .head _))
  refine ⟨?_,?_⟩
  · intro locals other e path reentry
    exact NativeSemanticLexical.compatible_all tree
  · intro locals other e path cut
    obtain ⟨fresh,absent⟩ := NativeSemanticLexical.cut_outer_absent tree path (cut_binder cut) member
    have away : owner ≠ i ∧ owner ≠ j := by
      constructor
      · intro eq; exact fresh (eq ▸ member)
      · intro eq; subst owner; cases reg.tag_eq node live.2.2.1
    refine ⟨?_,?_,?_⟩
    · cases argFuel <;> simp [Compatible,move]
    · cases argFuel with
      | zero => trivial
      | succ k =>
        refine ⟨?_,?_⟩
        · intro n slot mate
          rw [ReadbackSockets.mate_of_wire reg wire] at mate
          obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj mate)
          exact away
        · simp only [move]
    · intro n asked
      cases argFuel with
      | zero => cases asked
      | succ k =>
        simp only [queried,move,List.mem_singleton] at asked
        subst n
        exact absent

/-- The complete selected body Core is inferred from a semantic Tree and
one actual variable-argument wire. No cut predicate or target read. -/
theorem core [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (wire : g.HasWire (.port j 1) (.port owner 1)) (node : (owner,.lam) ∈ g.nodes)
    (tree : Tree g (i::Γ) (.port i 2) t)
    (body : rawRead g key bodyFuel (i::Γ) ctx (.port i 2) = some b)
    (argument : rawRead g key argFuel Γ ctx (.port j 1) = some a) :
    NativeKeyedUseSurvival.Core g key i j Γ argFuel ctx bodyFuel [] ctx (.port i 2) := by
  have packet := sites (bodyFuel := bodyFuel) wf live wire node tree argument
  exact NativeKeyedBetaDemandGate.core_of_sites wf live body packet.reentry packet.cut

/-- All shared outermost occurrences of the same physical APP receive
local Trees from the whole old semantic observation. The old reader
supplies each occurrence's operand and its actual remaining fuel. -/
theorem residual [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (wire : g.HasWire (.port j 1) (.port owner 1)) (node : (owner,.lam) ∈ g.nodes)
    (tree : Tree g [] (.pin 0) t)
    (old : rawRead g key fuel [] ctx (.pin 0) = some v) :
    NativeKeyedUseFrontier.Residual g key i j fuel [] ctx (.pin 0) := by
  apply NativeKeyedBetaDemandGate.frontier_residual wf live old
  intro env other q k val path selected hit
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have app : rawMove g key q other = (.application (.port j 0) (.port j 1),other) := by
    simp only [rawMove,selected,ReadbackSockets.label_of_mem reg live.2.2.1]; rfl
  have lam : rawMove g key (.port j 0) other = (.abstraction i,other) := by
    simp only [rawMove,ReadbackSockets.mate_of_wire reg live.2.2.2.2.2.symm,
      ReadbackSockets.label_of_mem reg live.2.1]; rfl
  obtain ⟨u,atApp⟩ := NativeSemanticLexical.descendant tree path
  obtain ⟨b,atBody⟩ := NativeSemanticLexical.descendant atApp (.fn app (.lam lam .here))
  obtain ⟨_,_,_,arg,_,_⟩ := NativeKeyedBetaLeaf.beta_decompose wf live
    (PassiveReadNormal.mate_wire selected) hit
  exact sites wf live wire node atBody arg

/-- Discharge the existing mixed-trace BodyReady interface from actual
closed compilation and allowed history, plus the current operand wire.
No intermediate ordinary/local read, Tree, Core or Residual is supplied. -/
theorem compiled_ready (closed : source.Closed)
    (run : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (allowed : ∀ a ∈ fs, NativeKeyedHistorySupport.Allowed a)
    (live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app)
    (wire : r.net.HasWire (.port f.negativeId 1) (.port owner 1)) (node : (owner,.lam) ∈ r.net.nodes) :
    NativeKeyedBetaNfrcTrace.BodyReady r f ctx := by
  obtain ⟨_,_,_,tree⟩ := NativeOrdinaryLexicalAncestry.compiled closed run allowed
  intro fuel t hit
  exact residual (reference_compiled_wellFormed closed run.steps) live wire node tree hit

end S8S10.PortOrigin.NativeBinderArgumentReady
