import S8S10.AmbientCopyRead
import S8S10.KeyedTerminalNormal

namespace S8S10.PassiveReadNormal

open Readback (label)
open DemandPhase (Coloring portPhase)

/-- Geometry of a finite syntax read. Branch selection at fans can use
    arbitrary metadata. At a positive fan either auxiliary is available. -/
inductive FanTraversal (g : Net Tag) : Endpoint → Term → Prop where
  | var : FanTraversal g e (.var i)
  | lam (tag : label g n = some .lam) (link : g.HasWire e (.port n 0))
      (body : FanTraversal g (.port n 2) b) : FanTraversal g e (.lam b)
  | app (tag : label g n = some .app) (link : g.HasWire e (.port n 2))
      (fn : FanTraversal g (.port n 0) f) (arg : FanTraversal g (.port n 1) x) :
      FanTraversal g e (.app f x)
  | lapp (tag : label g n = some .lapp) (link : g.HasWire e (.port n 0))
      (fn : FanTraversal g (.port n 2) f) (arg : FanTraversal g (.port n 1) x) :
      FanTraversal g e (.app f x)
  | push (tag : label g n = some .dupNeg) (link : g.HasWire e (.port n j))
      (tail : FanTraversal g (.port n 0) t) : FanTraversal g e t
  | pop {bit : Bool} (tag : label g n = some .dupPos) (link : g.HasWire e (.port n 0))
      (tail : FanTraversal g (.port n (if bit then 2 else 1)) t) : FanTraversal g e t

private theorem along (phase : Coloring g) (wire : g.HasWire u v) :
    phase.color u = phase.color v :=
  wire.elim (phase.wires _ _) (fun backwards => (phase.wires _ _ backwards).symm)

private theorem transmit (phase : Coloring g) (tagged : label g n = some tag)
    (wire : g.HasWire e (.port n j)) (hot : phase.color e = true)
    (same : portPhase tag (phase.nodePhase n) k = portPhase tag (phase.nodePhase n) j) :
    phase.color (.port n k) = true := by
  have slots := phase.ports _ _ (label_live tagged)
  exact (slots k).trans (same.trans ((slots j).symm.trans ((along phase wire).symm.trans hot)))

private theorem no_opposite (stop : NoActivePair nativeSignature g)
    (tagged : label g n = some neg) (other : label g m = some pos)
    (hn : neg.principal = .neg) (hp : pos.principal = .pos)
    (w : g.HasWire (.port n 0) (.port m 0)) : False := by
  have apart : m ≠ n := by
    rintro rfl
    cases Option.some.inj (other.symm.trans tagged)
    rw [hp] at hn
    contradiction
  exact stop _ _ _ _ ⟨apart,label_live other,label_live tagged,hp,hn,w.symm⟩

/-- A hot finite traversal reads a beta-normal term. If it starts at a
    negative principal, the term is also neutral at the outermost constructor. -/
theorem FanTraversal.normal_neutral (path : FanTraversal g e t) (phase : Coloring g)
    (stop : NoActivePair nativeSignature g) (hot : phase.color e = true) :
    t.normal = true ∧ ∀ {n tag}, e = .port n 0 → label g n = some tag →
      tag.principal = .neg → t.isLam = false := by
  induction path with
  | var => exact ⟨rfl,fun _ _ _ => rfl⟩
  | lam tag w _ ih =>
    refine ⟨(ih (transmit phase tag w hot rfl)).1,?_⟩
    rintro n t rfl tagged neg
    exact False.elim (no_opposite stop tagged tag neg rfl w)
  | app tag w _ _ hf hx =>
    obtain ⟨fn,neutral⟩ := hf (transmit phase tag w hot rfl)
    have arg := (hx (transmit phase tag w hot rfl)).1
    exact ⟨by simp [Term.normal,fn,arg,neutral rfl tag rfl],fun _ _ _ => rfl⟩
  | lapp tag w _ _ _ _ =>
    have live := label_live tag
    have cold := (phase.ports _ _ live 0).trans (phase.allowed _ _ live rfl)
    exact False.elim (Bool.false_ne_true (cold.symm.trans ((along phase w).symm.trans hot)))
  | push tag w _ ih =>
    obtain ⟨nf,neutral⟩ := ih (transmit phase tag w hot rfl)
    exact ⟨nf,fun _ _ _ => neutral rfl tag rfl⟩
  | pop tag w _ ih =>
    refine ⟨(ih (transmit phase tag w hot rfl)).1,?_⟩
    rintro n t rfl tagged neg
    exact False.elim (no_opposite stop tagged tag neg rfl w)

end S8S10.PassiveReadNormal

namespace S8S10.PortOrigin.AmbientCopyRead

open GroupedRequestMachine (erase)
open PassiveReadNormal (FanTraversal geometry mate_wire)

/-- Forget the ambient histories and the stacks of a successful read.
    Their choices retain the native syntax and fan port geometry. -/
theorem traversal (hit : read raw k env st sink = some t) :
    FanTraversal (erase raw) sink t := by
  induction k generalizing env st sink t with
  | zero => contradiction
  | succ k ih =>
    have geom := geometry (erase raw) sink
    cases how : Readback.view (erase raw) sink <;> simp only [how] at geom <;> simp only [read,how] at hit
    case binder =>
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact .var
    case abstraction =>
      obtain ⟨_,body,last⟩ := Option.bind_eq_some_iff.mp hit
      cases last
      cases geom with | lam tag wire => exact .lam tag wire (ih body)
    case application =>
      obtain ⟨_,fn,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,arg,last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      cases geom with
      | app tag wire => exact .app tag wire (ih fn) (ih arg)
      | lapp tag wire => exact .lapp tag wire (ih fn) (ih arg)
    case follow =>
      cases geom with
      | follow tag wire =>
        obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp hit
        exact .push tag wire (ih tail)
    case stuck =>
      split at hit <;> try contradiction
      next n found =>
        have tag : Readback.label (erase raw) n = some .dupPos := by
          by_cases h : Readback.label (erase raw) n = some .dupPos
          · exact h
          · simp [h,guard,failure] at hit
        obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨⟨bit,tails⟩,_,tail⟩ := Option.bind_eq_some_iff.mp rest
        exact .pop (bit := bit) tag (mate_wire found) (ih tail)

theorem normal_of_hot (phase : DemandPhase.Coloring (erase raw))
    (stop : NoActivePair nativeSignature (erase raw)) (hot : phase.color sink = true)
    (hit : read raw k env st sink = some t) : t.normal = true :=
  ((traversal hit).normal_neutral phase stop hot).1

end S8S10.PortOrigin.AmbientCopyRead
