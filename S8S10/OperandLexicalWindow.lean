import S8S10.GroupedOperandWindow

namespace S8S10.PortOrigin.OperandLexicalWindow

open Source (Addr subtermAt)
open Development (Marked)
open PropagatedSocket (Socket socket table wires)
open FiniteSourceHistory (initial step)

/-- A lexical window in the original term. The two uses belong to the
    function's formal parameter. The focus belongs to the argument lambda. -/
private structure Window where
  src : Term
  fnBody : Term
  argBody : Term
  inside : Addr
  leftUse : Addr
  rightUse : Addr
  successor : Marked

private def Window.use (w : Window) (b : Bool) := if b then w.rightUse else w.leftUse

private def Window.port (w : Window) (cut : Addr) (b : Bool) : Socket :=
  ⟨[cut ++ .arg :: .body :: w.inside], [cut ++ .fn :: .body :: w.use b]⟩

private abbrev Ports := Bool → Option Socket

private def Fits (src : Option Term) (pos neg : Ports) (cut : Addr) (w : Window) :=
  src = some w.src ∧
  subtermAt w.src cut = some (.app (.lam w.fnBody) (.lam w.argBody)) ∧
  step (initial w.src) cut = some w.successor ∧
  subtermAt w.argBody w.inside = some (.var (w.inside.count .body)) ∧
  w.leftUse ≠ w.rightUse ∧
  ∀ b, subtermAt w.fnBody (w.use b) = some (.var ((w.use b).count .body)) ∧
    pos b = some (w.port cut b) ∧ neg b = some (w.port cut b)

private instance (src : Option Term) (pos neg : Ports) (cut : Addr) (w : Window) :
    Decidable (Fits src pos neg cut w) := by unfold Fits; infer_instance

/-- Take candidate suffixes from one side, then verify both full addresses
    on every port. Dropping a prefix proposes coordinates but never certifies them. -/
private def candidate (cut : Addr) (src : Option Term) (pos : Ports) : Option Window := do
  let t ← src
  let .app (.lam fnBody) (.lam argBody) ← subtermAt t cut | none
  let a ← pos false
  let b ← pos true
  let focus ← a.focus.head?
  let l ← a.uses.head?
  let r ← b.uses.head?
  return ⟨t,fnBody,argBody,focus.drop (cut.length+2),l.drop (cut.length+2),r.drop (cut.length+2),
    ← step (initial t) cut⟩

private def inspect (cut : Addr) (src : Option Term) (pos neg : Ports) :=
  (candidate cut src pos).any (fun w => decide (Fits src pos neg cut w))

def valid (cut : Addr) (r : RefState) (p n : Nat) : Bool :=
  inspect cut r.source? (socket r p .dupPos) (socket r n .dupNeg)

theorem valid_congr (src : r.source? = u.source?)
    (ports : ∀ b, socket r p .dupPos b = socket u a .dupPos b ∧
      socket r n .dupNeg b = socket u z .dupNeg b) :
    valid cut r p n = valid cut u a z := by
  simp only [valid,src,funext (fun b => (ports b).1),funext (fun b => (ports b).2)]

private theorem witness (h : valid cut r p n = true) :
    ∃ w, Fits r.source? (socket r p .dupPos) (socket r n .dupNeg) cut w := by
  unfold valid inspect at h
  cases hc : candidate cut r.source? (socket r p .dupPos) with
  | none => simp [hc] at h
  | some w => exact ⟨w,by simpa [hc] using h⟩

/-- Expose the syntax and the four port origins of a successful singleton
    window so other source readers can reuse it. -/
theorem singleton_ports (h : valid cut r p n = true) :
    ∃ t f g s inside, ∃ use : Bool → Addr, r.source? = some t ∧
      subtermAt t cut = some (.app (.lam f) (.lam g)) ∧ step (initial t) cut = some s ∧
      subtermAt g inside = some (.var (inside.count .body)) ∧ use false ≠ use true ∧
      ∀ b, subtermAt f (use b) = some (.var ((use b).count .body)) ∧
        let port : Socket := ⟨[cut ++ .arg :: .body :: inside], [cut ++ .fn :: .body :: use b]⟩
        socket r p .dupPos b = some port ∧ socket r n .dupNeg b = some port := by
  obtain ⟨w,src,redex,fire,leaf,apart,ports⟩ := witness h
  exact ⟨_,_,_,_,_,w.use,src,redex,fire,leaf,apart,ports⟩

/-- The grouped reader preserves every successful singleton window. -/
theorem grouped (h : valid cut r p n = true) : GroupedOperandWindow.valid cut r p n = true := by
  obtain ⟨t,f,g,s,inside,use,src,redex,fire,leaf,apart,ports⟩ := singleton_ports h
  apply GroupedOperandWindow.of_ports src redex fire leaf (fun b => [use b]) (by simp)
  · simpa using apart
  · simpa using fun b => (ports b).1
  · exact fun b => (ports b).2

theorem answer (live : HistoryOracle.LiveFan r p n) (h : valid cut r p n = true) :
    PropagatedSocket.query cut r p n = some true :=
  GroupedOperandWindow.answer live (grouped h)

end S8S10.PortOrigin.OperandLexicalWindow
