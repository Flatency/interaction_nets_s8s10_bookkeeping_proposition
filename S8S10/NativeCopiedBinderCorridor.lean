import S8S10.NativeBinderCorridorPersistence
import S8S10.SourceTableSemanticsCore

/-! Copying the terminal binder need not destroy its existing use
corridors. The actual installer reroutes each of them to the new
positive binder front. A multi-use corridor can expose its last old
negative fan as a real principal-principal contact. -/
namespace S8S10.PortOrigin.NativeCopiedBinderCorridor
open Compiler (BinderReadPath)
open FanNativeWires (Regular route)
open NativeKeyedCopiedOperand (output patch native_patch)

private theorem routed_kept {v p n base slot : Nat} (hp : v ≠ p) (hn : v ≠ n) :
    route .lam p n base (.port v slot) = some (.port v slot) := by
  simp [route,hp,hn]

private theorem binder_route : route .lam p n base (.port p 1) = some (.port (base+2) 0) := by
  simp [route]

theorem copy_path (reg : Regular g) (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (path : BinderReadPath g e (.port p 1)) (entry : route .lam p n g.nextId e = some z) :
    BinderReadPath (output g p n) z (.port (g.nextId+2) 0) := by
  have go {e oldFinish} (corridor : BinderReadPath g e oldFinish) (ends : oldFinish = .port p 1) :
      ∀ {dest}, route .lam p n g.nextId e = some dest →
        BinderReadPath (output g p n) dest (.port (g.nextId+2) 0) := by
    induction corridor with
    | direct wire =>
      intro dest found
      have actual : g.HasWire _ (.port p 1) := ends ▸ wire
      exact .direct ((FanNativeWires.wire_iff reg copy (.inr rfl) (native_patch false) _ _).mpr
        (.inl ⟨_,_,actual,found,binder_route⟩))
    | @via sink source v slot wire aux fan tail ih =>
      intro dest found
      have hp : v ≠ p := by intro eq; subst v; cases reg.tag_eq fan copy.2.1
      have hn : v ≠ n := by
        intro eq; subst v
        exact NativeKeyedOldSyntaxCopy.binder_not_principal reg (ends ▸ tail) copy.2.2.2.2.2.symm
      have moved := (FanNativeWires.wire_iff reg copy (.inr rfl) (native_patch false) _ _).mpr
        (.inl ⟨_,_,wire,found,routed_kept hp hn⟩)
      exact .via moved aux (contract_retains_node fan hp hn) (ih ends (routed_kept hp hn))
  exact go path rfl entry

private theorem final_contact {g : Net Tag}
    (path : BinderReadPath g e dst) :
    g.HasWire e dst ∨ ∃ v, (v,.dupNeg) ∈ g.nodes ∧ g.HasWire (.port v 0) dst := by
  induction path with
  | direct wire => exact .inl wire
  | via head aux tailNode rest ih =>
    rcases ih with direct|⟨v,found,wire⟩
    · exact .inr ⟨_,tailNode,direct⟩
    · exact .inr ⟨v,found,wire⟩

/-- At a non-direct old binder path, the actual new positive binder front
faces the last old negative fan, not the original use socket. This only
exposes the active pair; it does not justify its ANN/COMM choice. -/
theorem copy_exposes_fan (reg : Regular g) (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (path : BinderReadPath g e (.port p 1)) (indirect : ¬ g.HasWire e (.port p 1)) :
    ∃ v, (v,.dupNeg) ∈ g.nodes ∧ g.HasWire (.port v 0) (.port p 1) ∧
      ActiveAt nativeSignature (output g p n) (g.nextId+2) v .dupPos .dupNeg := by
  obtain direct|⟨v,oldFan,oldWire⟩ := final_contact path
  · exact (indirect direct).elim
  · have hp : v ≠ p := by intro same; subst v; cases reg.tag_eq oldFan copy.2.1
    have hn : v ≠ n := by
      intro same; subst v
      have eq := unique_mate reg.unique oldWire copy.2.2.2.2.2.symm
      cases eq
    have retained := contract_retains_node (s := nativeSignature) (a := .lam) (b := .dupNeg)
      (rhs := patch) oldFan hp hn
    have born : (g.nextId+2,Tag.dupPos) ∈ (output g p n).nodes := by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨(2,Tag.dupPos),by decide,rfl⟩
    have newWire : (output g p n).HasWire (.port v 0) (.port (g.nextId+2) 0) :=
      (FanNativeWires.wire_iff reg copy (.inr rfl) (native_patch false) _ _).mpr
      (.inl ⟨_,_,oldWire,routed_kept hp hn,binder_route⟩)
    have before : v < g.nextId := g.lt_nextId_of_mem oldFan
    exact ⟨v,oldFan,oldWire,⟨by omega,born,retained,rfl,rfl,newWire.symm⟩⟩

end S8S10.PortOrigin.NativeCopiedBinderCorridor
