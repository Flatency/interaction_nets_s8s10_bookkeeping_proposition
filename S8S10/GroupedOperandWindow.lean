import S8S10.GroupedSubtreeWires
import S8S10.CompiledForkBeta

namespace S8S10.PortOrigin.GroupedOperandWindow

open Source (Addr subtermAt)
open Development (Marked)
open PropagatedSocket (Socket socket table wires)
open FiniteSourceHistory (initial step)

def port (cut inside : Addr) (uses : List Addr) : Socket :=
  GroupedSubtreeWires.socket cut (.body :: inside) uses

private structure Window where
  src : Term
  fnBody : Term
  argBody : Term
  inside : Addr
  uses : Bool → List Addr
  successor : Marked

private abbrev Ports := Bool → Option Socket

private def Fits (src : Option Term) (pos neg : Ports) (cut : Addr) (w : Window) : Prop :=
  src = some w.src ∧
  subtermAt w.src cut = some (.app (.lam w.fnBody) (.lam w.argBody)) ∧
  step (initial w.src) cut = some w.successor ∧
  subtermAt w.argBody w.inside = some (.var (w.inside.count .body)) ∧
  (∀ b, w.uses b ≠ []) ∧ (∀ u ∈ w.uses false, u ∉ w.uses true) ∧
  (∀ b, ∀ u ∈ w.uses b, subtermAt w.fnBody u = some (.var (u.count .body))) ∧
  ∀ b, pos b = some (port cut w.inside (w.uses b)) ∧ neg b = some (port cut w.inside (w.uses b))

private instance (src : Option Term) (pos neg : Ports) (cut : Addr) (w : Window) :
    Decidable (Fits src pos neg cut w) := by unfold Fits; infer_instance

/-- Read whole groups from the positive ports as candidate parameter uses.
    Fits checks their full addresses on all four ports and their binders in
    both lambda bodies. -/
private def candidate (cut : Addr) (src : Option Term) (pos : Ports) : Option Window := do
  let t ← src
  let .app (.lam f) (.lam a) ← subtermAt t cut | none
  let l ← pos false
  let r ← pos true
  let focus ← l.focus.head?
  let relative := fun (p : Addr) => p.drop (cut.length + 2)
  return ⟨t,f,a,relative focus,fun b => ((if b then r else l).uses).map relative,← step (initial t) cut⟩

private def inspect (cut : Addr) (src : Option Term) (pos neg : Ports) : Bool :=
  (candidate cut src pos).any fun w => decide (Fits src pos neg cut w)

def valid (cut : Addr) (r : RefState) (p n : Nat) : Bool :=
  inspect cut r.source? (socket r p .dupPos) (socket r n .dupNeg)

theorem valid_congr (src : r.source? = u.source?)
    (ports : ∀ b, socket r p .dupPos b = socket u a .dupPos b ∧
      socket r n .dupNeg b = socket u z .dupNeg b) :
    valid cut r p n = valid cut u a z := by
  simp only [valid,src,funext (fun b => (ports b).1),funext (fun b => (ports b).2)]

private theorem relative (cut path : Addr) (a b : Branch) :
    (cut ++ a :: b :: path).drop (cut.length + 2) = path := by
  induction cut with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem of_ports (src : r.source? = some t) (redex : subtermAt t cut = some (.app (.lam f) (.lam g)))
    (fire : step (initial t) cut = some s) (leaf : subtermAt g inside = some (.var (inside.count .body)))
    (groups : Bool → List Addr) (populated : ∀ b, groups b ≠ [])
    (apart : ∀ x ∈ groups false, x ∉ groups true)
    (lex : ∀ b, ∀ x ∈ groups b, subtermAt f x = some (.var (x.count .body)))
    (ports : ∀ b, socket r p .dupPos b = some (port cut inside (groups b)) ∧
      socket r n .dupNeg b = some (port cut inside (groups b))) : valid cut r p n = true := by
  let w : Window := ⟨t,f,g,inside,groups,s⟩
  have found : candidate cut r.source? (socket r p .dupPos) = some w := by
    simp only [candidate,src,Option.bind_eq_bind,Option.bind_some,redex,(ports false).1,(ports true).1,
      port,GroupedSubtreeWires.socket,List.head?_cons,fire,relative,w]
    congr 2
    funext b
    cases b <;> simp [List.map_map,Function.comp_def]
  have h : Fits r.source? (socket r p .dupPos) (socket r n .dupNeg) cut w :=
    ⟨src,redex,fire,leaf,populated,apart,lex,ports⟩
  simp [valid,inspect,found,h]

private theorem answer_of_fits (w : Window) (h : Fits r.source? (socket r p .dupPos)
    (socket r n .dupNeg) cut w) (live : HistoryOracle.LiveFan r p n) :
    PropagatedSocket.query cut r p n = some true := by
  obtain ⟨src,redex,fire,leaf,populated,apart,lex,ports⟩ := h
  let body := CompiledForkBeta.stamp ((cut ++ [Branch.fn]) ++ [.body]) w.fnBody
  let arg := CompiledForkBeta.stamp (cut ++ [Branch.arg]) (.lam w.argBody)
  have marked := (CompiledForkBeta.initial_subtree w.src cut).trans (congrArg _ redex)
  change RepeatedLocalHistory.subtree (initial w.src) cut =
    some (.app ⟨cut,[]⟩ (.lam ⟨cut ++ [.fn],[]⟩ body) arg) at marked
  have own : CopiedSourceBinder.Owns arg.erase [] w.inside := by
    rw [show arg.erase = .lam w.argBody from CompiledForkBeta.stamp_erase ..]
    exact ⟨w.argBody,rfl,leaf⟩
  have raw : subtermAt (.lam w.argBody) (.body :: w.inside) = some (.var (w.inside.count .body)) := leaf
  have focus := CompiledForkBeta.mark_stamp (.lam w.argBody) (cut ++ [.arg]) (.body :: w.inside) raw
  have realize (b : Bool) (u : Addr) (hu : u ∈ w.uses b) : ∃ c : CopiedSubtreeWires.Copy body arg,
      c.use = u ∧ c.object = .body :: w.inside := by
    have bound := lex b u hu
    let c : CopiedSubtreeWires.Copy body arg := {
      use := u
      object := .body :: w.inside
      variableMark := ⟨_,[]⟩
      objectMark := ⟨_,[]⟩
      bound := by simpa only [body,CompiledForkBeta.stamp_erase] using bound
      atUse := CompiledForkBeta.mark_stamp _ _ _ bound
      focus := focus }
    exact ⟨c,rfl,rfl⟩
  have cells (i j : Bool) : table r (initial w.src) w.successor p n i j = some
      ((wires (initial w.src) w.successor (port cut w.inside (w.uses i))).filter
       (wires (initial w.src) w.successor (port cut w.inside (w.uses j))).contains) := by
    simp [table,(ports i).1,(ports j).2]
  have occ (i j : Bool) :
      (∃ z, z ∈ (wires (initial w.src) w.successor (port cut w.inside (w.uses i))).filter
        (wires (initial w.src) w.successor (port cut w.inside (w.uses j))).contains) ↔ i = j := by
    apply (GroupedSubtreeWires.occupied_iff (.refl _) fire marked (w.uses i) (w.uses j)
      (realize i) (realize j) own focus (List.prefix_refl _) (List.prefix_refl _)).trans
    constructor
    · rintro ⟨u,hi,hj⟩
      cases i <;> cases j <;> first | rfl | exact (apart u hi hj).elim | exact (apart u hj hi).elim
    · rintro rfl
      obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (populated i)
      exact ⟨u,hu,hu⟩
  have choice : BindingChoice.select (table r (initial w.src) w.successor p n) = some true := by
    apply BindingChoice.select_by_occupancy true (fun i j => by simp [cells]) ?_
    intro i j
    simp only [BindingChoice.binding,cells,Option.any_some,Bool.not_eq_true',
      List.isEmpty_eq_false_iff_exists_mem,occ,Patch.supports_ann,beq_iff_eq]
  simpa [PropagatedSocket.query,live,guard,src,fire] using choice

private theorem witness (h : valid cut r p n = true) :
    ∃ w, Fits r.source? (socket r p .dupPos) (socket r n .dupNeg) cut w := by
  unfold valid inspect at h
  cases hc : candidate cut r.source? (socket r p .dupPos) with
  | none => simp [hc] at h
  | some w => exact ⟨w,by simpa [hc] using h⟩

/-- Recover the source beta and the complete use groups checked by the
    reader, including the lexical owner of every occurrence in a group. -/
theorem evidence (h : valid cut r p n = true) :
    ∃ t f g s inside, ∃ uses : Bool → List Addr,
      r.source? = some t ∧ subtermAt t cut = some (.app (.lam f) (.lam g)) ∧
      step (initial t) cut = some s ∧ subtermAt g inside = some (.var (inside.count .body)) ∧
      (∀ b, uses b ≠ []) ∧ (∀ x ∈ uses false, x ∉ uses true) ∧
      (∀ b, ∀ x ∈ uses b, subtermAt f x = some (.var (x.count .body))) ∧
      ∀ b, socket r p .dupPos b = some (port cut inside (uses b)) ∧
        socket r n .dupNeg b = some (port cut inside (uses b)) := by
  obtain ⟨w,fit⟩ := witness h
  exact ⟨w.src,w.fnBody,w.argBody,w.successor,w.inside,w.uses,fit⟩

theorem answer (live : HistoryOracle.LiveFan r p n) (h : valid cut r p n = true) :
    PropagatedSocket.query cut r p n = some true := by
  obtain ⟨w,fit⟩ := witness h
  exact answer_of_fits w fit live

end S8S10.PortOrigin.GroupedOperandWindow

