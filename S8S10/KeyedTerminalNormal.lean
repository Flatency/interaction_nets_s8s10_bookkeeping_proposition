import S8S10.LineageRootObservation
import S8S10.DemandTerminal

namespace S8S10.PortOrigin.KeyedTerminalNormal

open LineageRootObservation (Cursor Visit visit read atFuel observation)
open Readback (view mate label)
open PassiveReadNormal (geometry label_live mate_wire)
open DemandPhase (Coloring portPhase)

/-- Geometry of a successful cursor transition. The branch key and stack can
    select an auxiliary of DUP+, but cannot change its principal connection. -/
private inductive Shape (g : Net Tag) (e : Endpoint) : Visit K → Prop where
  | var : Shape g e (.var i)
  | lam (tag : label g n = some .lam) (link : g.HasWire e (.port n 0))
      (body : b.sink = .port n 2) : Shape g e (.lam b)
  | app (tag : label g n = some .app) (link : g.HasWire e (.port n 2))
      (fn : f.sink = .port n 0) (arg : x.sink = .port n 1) : Shape g e (.app f x)
  | lapp (tag : label g n = some .lapp) (link : g.HasWire e (.port n 0)) : Shape g e (.app f x)
  | push (tag : label g n = some .dupNeg) (link : g.HasWire e (.port n j))
      (next : u.sink = .port n 0) : Shape g e (.hop u)
  | pop (tag : label g n = some .dupPos) (link : g.HasWire e (.port n 0))
      (next : u.sink = .port n j) : Shape g e (.hop u)

private theorem visit_shape [DecidableEq K] {keys : Nat → Option K} (hit : visit g keys c = some layer) :
    Shape g c.sink layer := by
  have shape := geometry g c.sink
  cases step : view g c.sink <;> simp only [visit,step] at hit <;> simp only [step] at shape
  case binder =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact .var
  case abstraction =>
    cases hit
    cases shape with | lam tag wire => exact .lam tag wire rfl
  case application =>
    cases hit
    cases shape with
    | app tag wire => exact .app tag wire rfl rfl
    | lapp tag wire => exact .lapp tag wire
  case follow =>
    cases shape with
    | follow tag wire =>
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp hit
      split at tail <;> cases tail
      exact .push tag wire rfl
  case stuck =>
    split at hit <;> try contradiction
    next n wire =>
      have node : label g n = some .dupPos := by
        by_cases h : label g n = some .dupPos
        · exact h
        · simp [h,guard,failure] at hit
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.mp tail
      split at selected <;> cases selected
      exact .pop node (mate_wire wire) rfl

private theorem impossible_pair (stop : NoActivePair nativeSignature g)
    (p : label g m = some pos) (q : label g n = some neg)
    (hp : pos.principal = .pos) (hn : neg.principal = .neg)
    (wire : g.HasWire (.port n 0) (.port m 0)) : False := by
  have ne : m ≠ n := by
    rintro rfl
    cases Option.some.inj (p.symm.trans q)
    rw [hp] at hn
    contradiction
  exact stop _ _ _ _ ⟨ne,label_live p,label_live q,hp,hn,wire.symm⟩

private theorem neutral [DecidableEq K] {keys : Nat → Option K}
    (stop : NoActivePair nativeSignature g) (sink : c.sink = .port n 0)
    (tagged : label g n = some tag) (neg : tag.principal = .neg)
    (seen : read g keys k c = some t) : t.isLam = false := by
  induction k generalizing n tag c t with
  | zero => contradiction
  | succ k ih =>
    cases next : visit g keys c with
    | none => simp [LineageRootObservation.read,next] at seen
    | some layer =>
      have sh := visit_shape next
      rw [sink] at sh
      cases layer <;> simp only [LineageRootObservation.read,next] at seen
      case var => cases seen; rfl
      case lam =>
        cases sh with | lam p w _ => exact False.elim (impossible_pair stop p tagged rfl neg w)
      case app =>
        obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp seen
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp tail
        rfl
      case hop =>
        cases sh with
        | push p _ out => exact ih out p rfl seen
        | pop p w _ => exact False.elim (impossible_pair stop p tagged rfl neg w)

private theorem color_along (c : Coloring g) (wire : g.HasWire u v) :
    c.color u = c.color v := wire.elim (c.wires _ _) (fun rev => (c.wires _ _ rev).symm)

private theorem transmit (c : Coloring g) (hot : c.color e = true) (tagged : label g n = some tag)
    (link : g.HasWire e (.port n j))
    (same : portPhase tag (c.nodePhase n) k = portPhase tag (c.nodePhase n) j) :
    c.color (.port n k) = true := by
  have ports := c.ports _ _ (label_live tagged)
  exact (ports k).trans (same.trans ((ports j).symm.trans ((color_along c link).symm.trans hot)))

/-- Normality uses only demand phases, the polarities of native ports, and
    whole-net terminality. The supplied key lookup may be arbitrary. -/
theorem normal_of_hot [DecidableEq K] {keys : Nat → Option K}
    (phase : Coloring g) (stop : NoActivePair nativeSignature g) (hot : phase.color c.sink = true)
    (seen : read g keys k c = some t) : t.normal = true := by
  induction k generalizing c t with
  | zero => contradiction
  | succ k ih =>
    cases next : visit g keys c with
    | none => simp [LineageRootObservation.read,next] at seen
    | some layer =>
      have sh := visit_shape next
      cases layer <;> simp only [LineageRootObservation.read,next] at seen
      case var => cases seen; rfl
      case lam =>
        obtain ⟨_,body,rfl⟩ := Option.map_eq_some_iff.mp seen
        cases sh with
        | lam p w out =>
          simpa only [Term.normal] using ih (out ▸ transmit (k := 2) phase hot p w rfl) body
      case app =>
        obtain ⟨_,fn,tail⟩ := Option.bind_eq_some_iff.mp seen
        obtain ⟨_,arg,rfl⟩ := Option.map_eq_some_iff.mp tail
        cases sh with
        | app p w fnPort argPort =>
          simp only [Term.normal,Bool.and_eq_true,Bool.not_eq_true']
          exact ⟨⟨neutral stop fnPort p rfl fn,ih (fnPort ▸ transmit (k := 0) phase hot p w rfl) fn⟩,
            ih (argPort ▸ transmit (k := 1) phase hot p w rfl) arg⟩
        | lapp p w =>
          have noDemand := (phase.ports _ _ (label_live p) 0).trans (phase.allowed _ _ (label_live p) rfl)
          exact False.elim (Bool.false_ne_true (noDemand.symm.trans ((color_along phase w).symm.trans hot)))
      case hop =>
        cases sh with
        | push p w out => exact ih (by rw [out]; exact transmit phase hot p w rfl) seen
        | pop p w out => exact ih (by rw [out]; exact transmit phase hot p w rfl) seen

theorem terminal_normal (closed : t.Closed) (run : Schedule.Steps (RefStep o) k (refInit A t) r)
    (halt : Schedule.Terminal (RefStep o) r) (seen : observation.denotes r v) : v.normal = true := by
  obtain ⟨fuel,ok⟩ := seen
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨phase⟩ := DemandPhase.reachable closed run
  exact normal_of_hot phase ((ref_terminal_iff o r).mp halt) phase.pin body

end S8S10.PortOrigin.KeyedTerminalNormal
