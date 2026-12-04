import S8S10.CopyStepBound

namespace S8S10.FrozenBetaSimulation

open ContractWire Schedule

/-- Interface names may distinguish two arrows with the same domain and
codomain. Positive and negative fans have separate credits at each name.
Zero means that a fan of that polarity cannot inhabit that interface. -/
structure Interfaces (Q : Type) where
  dom : Q → Q
  cod : Q → Q
  pos : Q → Nat
  neg : Q → Nat

def Interfaces.credit (S : Interfaces Q) (positive : Bool) (k : Q) : Nat :=
  if positive then S.pos k else S.neg k

/-- A syntax copy spends one unit and puts a positive credit on both new
fans. This condition is vacuous at an interface closed to that polarity. -/
def Split (parent left right : Nat) : Prop :=
  0 < parent → 0 < left ∧ 0 < right ∧ left + right + 1 ≤ parent

def Interfaces.Lambda (S : Interfaces Q) (k : Q) : Prop :=
  Split (S.neg k) (S.pos (S.dom k)) (S.neg (S.cod k))

def Interfaces.Application (S : Interfaces Q) (k : Q) : Prop :=
  Split (S.neg (S.cod k)) (S.neg (S.dom k)) (S.neg k) ∧
  Split (S.pos k) (S.neg (S.dom k)) (S.pos (S.cod k))

inductive Cell (Q : Type)
  | lam (fn : Q)
  | app (frozen : Bool) (fn : Q)
  | wave (positive : Bool) (interface : Q)
  | erase (positive : Bool) (interface : Q)
  | fan (positive : Bool) (interface : Q)

def Cell.tag : Cell Q → Tag
  | .lam _ => .lam
  | .app true _ => .lapp | .app false _ => .app
  | .wave true _ => .nfrcPos | .wave false _ => .nfrcNeg
  | .erase true _ => .eraPos | .erase false _ => .eraNeg
  | .fan true _ => .dupPos | .fan false _ => .dupNeg

def Cell.slot (S : Interfaces Q) : Cell Q → Nat → Q
  | .lam k, 0 | .app true k, _+2 | .app false k, 0 => k
  | .lam k, 1 | .app _ k, 1 => S.dom k
  | .lam k, _+2 | .app true k, 0 | .app false k, _+2 => S.cod k
  | .wave _ k, _ | .erase _ k, _ | .fan _ k, _ => k

def Cell.Valid (S : Interfaces Q) : Cell Q → Prop
  | .lam k => S.Lambda k
  | .app _ k => S.Application k
  | .fan side k => 0 < S.credit side k
  | .wave .. | .erase .. => True

def Cell.budget (S : Interfaces Q) : Cell Q → Nat
  | .fan side k => S.credit side k
  | _ => 0

private def spread (S : Interfaces Q) (m : Nat) (object : Cell Q) (front : Bool → Q → Cell Q) (k : Nat) : Cell Q :=
  if k < m then object else
    let j := k-m
    front (object.tag.aux[j]?.getD .neg == .pos) (object.slot S (j+1))

private def birth (S : Interfaces Q) : Cell Q → Cell Q → Nat → Cell Q
  | .erase true _, b, k => spread S 0 b .erase k
  | a, .erase false _, k => spread S 0 a .erase k
  | .fan true _, b, k => spread S 2 b .fan k
  | a, .fan false _, k => spread S 2 a .fan k
  | .app true f, _, 0 => .app false f
  | .app true _, b, _ => b
  | a@(.lam _), .wave false _, k => spread S 1 a .wave k
  | .wave true _, b, k => spread S 1 b .wave k
  | a, _, _ => a

private def seam (S : Interfaces Q) (a b : Cell Q) (k : Nat) : Q :=
  if k < a.tag.aux.length then a.slot S (k+1) else b.slot S (k-a.tag.aux.length+1)

private def patchColor (S : Interfaces Q) (a b : Cell Q) : Endpoint → Q
  | .pin k => seam S a b k
  | .port n k => (birth S a b n).slot S k

private def patchValid (S : Interfaces Q) (a b : Cell Q) (patch : Net Tag) : Prop :=
  (∀ x ∈ patch.nodes, (birth S a b x.1).tag = x.2 ∧ (birth S a b x.1).Valid S) ∧
    ∀ edge ∈ patch.wires, patchColor S a b edge.1 = patchColor S a b edge.2

def budget (S : Interfaces Q) (cells : Nat → Cell Q) (nodes : List (Nat × Tag)) : Nat :=
  (nodes.map (fun x => (cells x.1).budget S)).sum

private theorem Cell.byTag {m : Cell Q → Prop} (c : Cell Q)
    (lam : ∀ k, m (.lam k)) (lapp : ∀ k, m (.app true k)) (app : ∀ k, m (.app false k))
    (waveP : ∀ k, m (.wave true k)) (waveN : ∀ k, m (.wave false k))
    (eraseP : ∀ k, m (.erase true k)) (eraseN : ∀ k, m (.erase false k))
    (fanP : ∀ k, m (.fan true k)) (fanN : ∀ k, m (.fan false k)) : m c := by
  cases c with
  | lam => apply lam
  | app side => cases side <;> first | apply app | apply lapp
  | wave side => cases side <;> first | apply waveN | apply waveP
  | erase side => cases side <;> first | apply eraseN | apply eraseP
  | fan side => cases side <;> first | apply fanN | apply fanP

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every actual native RHS preserves interface typing. An ordinary syntax
copy spends credit; a fan/fan COMM is the only exception to that bound. -/
private theorem table (S : Interfaces Q) (a b : Cell Q) (va : a.Valid S) (vb : b.Valid S)
    (same : a.slot S 0 = b.slot S 0) (rule : nativeRhs bit a.tag b.tag = some patch) :
    patchValid S a b patch ∧ ((actionOf a.tag b.tag bit).pairing ≠ some false →
      budget S (birth S a b) patch.nodes +
      (if AffinePotential.copiesSyntaxOrComm (actionOf a.tag b.tag bit) then 1 else 0) ≤ a.budget S + b.budget S) := by
  cases bit <;> induction a using Cell.byTag <;> induction b using Cell.byTag
  all_goals conv at rule => lhs; reduce
  all_goals cases rule
  all_goals simp only [Cell.slot] at same
  all_goals first | subst_vars | skip
  all_goals simp_all [patchValid,patchColor,Cell.slot,Cell.tag,seam,spread,birth,
    Cell.Valid,Cell.budget,Interfaces.credit,Interfaces.Lambda,Interfaces.Application,
    Split,budget,AffinePotential.copiesSyntaxOrComm,actionOf,Tag.aux,
    show (Polarity.neg == Polarity.pos) = false by decide]

def color (S : Interfaces Q) (pins : Nat → Q) (cells : Nat → Cell Q) : Endpoint → Q
  | .pin k => pins k
  | .port n k => (cells n).slot S k

structure Painted (S : Interfaces Q) (g : Net Tag) (pins : Nat → Q) (cells : Nat → Cell Q) : Prop where
  nodes : ∀ n t, (n,t) ∈ g.nodes → (cells n).tag = t ∧ (cells n).Valid S
  wires : ∀ u v, (u,v) ∈ g.wires → color S pins cells u = color S pins cells v

/-- The raw oracle is public here so the report requirement can be stated
on the concrete native run selected below. -/
def ann : Oracle := fun _ _ _ => true

variable {Q : Type} {S : Interfaces Q}


theorem fire (wf : r.net.WellFormed nativeSignature boundary) (c : Painted S r.net pins cells)
    (step : RefFire o r f u) :
    ∃ d, Painted S u.net pins d ∧ (f.action.pairing ≠ some false → budget S d u.net.nodes +
      (if AffinePotential.copiesSyntaxOrComm f.action then 1 else 0) ≤ budget S cells r.net.nodes) := by
  cases step with
  | @fire i j a b rhs live rule =>
    let g := r.net
    let l := cells i
    let h := cells j
    obtain ⟨hl,vl⟩ := c.nodes _ _ live.2.1
    obtain ⟨hr,vh⟩ := c.nodes _ _ live.2.2.1
    have same : l.slot S 0 = h.slot S 0 :=
      live.2.2.2.2.2.elim (fun w => c.wires _ _ w) (fun w => (c.wires _ _ w).symm)
    have actual : nativeRhs (o r i j) l.tag h.tag = some rhs := by simpa only [l,h,hl,hr] using rule
    obtain ⟨⟨node,wire⟩,pays⟩ := table S l h vl vh same actual
    change l.tag = a at hl
    change h.tag = b at hr
    let d n := if n < g.nextId then cells n else birth S l h (n-g.nextId)
    let paint : Joint → Q
      | .outer e => color S pins d e
      | .socket k => seam S l h k
    have prior (e : Endpoint) (mem : e ∈ FanNativeWires.ends g.wires) {x}
        (hx : oldEnd i j a.aux.length e = some x) : paint x = color S pins cells e := by
      cases e with
      | pin k => cases hx; rfl
      | port n k =>
        obtain ⟨t,nd,bound⟩ := ReachableSlots.of_wf wf mem
        have below := g.lt_nextId_of_mem nd
        by_cases ei : n = i
        · subst n
          have et : t = a := (FanNativeWires.Regular.of_wellFormed wf).tag_eq nd live.2.1
          subst t
          cases k with
          | zero => simp [oldEnd] at hx
          | succ k =>
            simp [oldEnd] at hx
            subst x
            change seam S l h k = l.slot S (k+1)
            simp [seam,hl,show k < a.aux.length by omega]
        · by_cases ej : n = j
          · subst n
            cases k with
            | zero => simp [oldEnd,ei] at hx
            | succ k =>
              simp [oldEnd,ei] at hx
              subst x
              change seam S l h (a.aux.length+k) = h.slot S (k+1)
              simp [seam,hl,show ¬ a.aux.length+k < a.aux.length by omega]
          · simp [oldEnd,ei,ej] at hx
            subst x
            simp [paint,color,d,below]
    have newer (e : Endpoint) : paint (newEnd g.nextId e) = patchColor S l h e := by
      cases e <;> simp [paint,newEnd,color,d,patchColor,show ∀ k, ¬ g.nextId+k < g.nextId by omega]
    refine ⟨d,⟨?_,?_⟩,?_⟩
    · intro n t mem
      rcases List.mem_append.mp mem with old | fresh
      · have nd := (List.mem_filter.mp old).1
        simpa [d,g.lt_nextId_of_mem nd] using c.nodes _ _ nd
      · obtain ⟨⟨k,t⟩,nd,eq⟩ := List.mem_map.mp fresh
        cases eq
        change (d (g.nextId+k)).tag = _ ∧ (d (g.nextId+k)).Valid S
        simpa [d,show ¬ g.nextId+k < g.nextId by omega] using node _ nd
    · apply color_contract paint
      · intro e z edge x y hx hy
        rw [prior _ (FanNativeWires.end_of_wire (Or.inl edge)) hx,
          prior _ (FanNativeWires.end_of_wire (Or.inr edge)) hy]
        exact c.wires _ _ edge
      · intro x y edge
        rw [newer,newer]
        exact wire _ edge
    · intro notComm
      let residents := ContractInventory.residents i j g
      have oldOrder := (ContractInventory.ordered (ReachableNodeIds.of_wellFormed wf) live).map
        (fun (x : Nat × Tag) => (cells x.1).budget S)
      have oldSum : budget S cells g.nodes = l.budget S + (h.budget S + budget S cells residents) := oldOrder.sum_nat
      have keeps : residents.map (fun x => (d x.1).budget S) = residents.map (fun x => (cells x.1).budget S) := by
        apply List.map_congr_left
        rintro ⟨n,t⟩ mem
        simp [d,g.lt_nextId_of_mem (List.mem_filter.mp mem).1]
      have born : (rhs.nodes.map (fun (n,t) => (g.nextId+n,t))).map (fun x => (d x.1).budget S) =
          rhs.nodes.map (fun x => (birth S l h x.1).budget S) := by
        rw [List.map_map]
        apply List.map_congr_left
        rintro ⟨n,t⟩ _
        change (d (g.nextId+n)).budget S = _
        simp [d,show ¬ g.nextId+n < g.nextId by omega]
      have nextSum : budget S d (contract nativeSignature g i j a b rhs).nodes =
          budget S cells residents + budget S (birth S l h) rhs.nodes := by
        change ((residents ++ (rhs.nodes.map (fun (x : Nat × Tag) => (g.nextId+x.1,x.2)))).map
          (fun x => (d x.1).budget S)).sum = _
        rw [List.map_append,List.sum_append_nat,keeps,born]
        rfl
      rw [hl,hr] at pays
      specialize pays notComm
      change budget S d (contract nativeSignature g i j a b rhs).nodes +
        (if AffinePotential.copiesSyntaxOrComm (actionOf a b (o r i j)) then 1 else 0) ≤ budget S cells g.nodes
      rw [oldSum,nextSum]
      omega

/-- All choices, including COMM, preserve the interface typing. On a suffix
without COMM the stock of fan credit bounds every charged syntax copy. -/
theorem trace (wf : r.net.WellFormed nativeSignature boundary) (c : Painted S r.net pins cells)
    (run : Trace (RefFire o) fs r u) :
    ∃ d, Painted S u.net pins d ∧ ((∀ f ∈ fs, f.action.pairing ≠ some false) →
      budget S d u.net.nodes + AffinePotential.copies (fs.map Frame.action) ≤ budget S cells r.net.nodes) := by
  induction run generalizing cells with
  | nil => exact ⟨cells,c,by simp [AffinePotential.copies]⟩
  | cons edge _ ih =>
    obtain ⟨d,after,one⟩ := fire wf c edge
    obtain ⟨z,last,rest⟩ := ih (edge.wellFormed wf) after
    refine ⟨z,last,fun clean => ?_⟩
    specialize one (clean _ List.mem_cons_self)
    specialize rest (fun f h => clean f (List.mem_cons_of_mem _ h))
    simp only [AffinePotential.copies,List.map_cons,List.countP_cons] at rest ⊢
    split at one <;> simp_all <;> omega

theorem ann_clean (e : RefFire ann r f u) : f.action.pairing ≠ some false := by
  cases e with
  | fire _ _ => simp [frameOf,actionOf,ann]

theorem ann_trace_clean (run : Trace (RefFire ann) fs r u) : ∀ f ∈ fs, f.action.pairing ≠ some false := by
  induction run with
  | nil => simp
  | cons edge _ ih => exact fun _ mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ ann_clean edge) (ih _)

private theorem posFan (c : Cell Q) (eq : c.tag = .dupPos) : ∃ k, c = .fan true k := by
  induction c using Cell.byTag <;> first | contradiction | exact ⟨_,rfl⟩

private theorem negFan (c : Cell Q) (eq : c.tag = .dupNeg) : ∃ k, c = .fan false k := by
  induction c using Cell.byTag <;> first | contradiction | exact ⟨_,rfl⟩

/-- If each name admits only one fan polarity then ANN is never consulted. -/
theorem Painted.no_meeting (c : Painted S g pins cells) (apart : ∀ k, S.pos k = 0 ∨ S.neg k = 0) :
    ¬ ActiveAt nativeSignature g i j .dupPos .dupNeg := by
  intro live
  obtain ⟨pt,pv⟩ := c.nodes _ _ live.2.1
  obtain ⟨nt,nv⟩ := c.nodes _ _ live.2.2.1
  obtain ⟨x,px⟩ := posFan _ pt
  obtain ⟨y,ny⟩ := negFan _ nt
  rw [px] at pv
  rw [ny] at nv
  have same : (cells i).slot S 0 = (cells j).slot S 0 :=
    live.2.2.2.2.2.elim (fun w => c.wires _ _ w) (fun w => (c.wires _ _ w).symm)
  rw [px,ny] at same
  change x = y at same
  subst y
  change 0 < S.pos x at pv
  change 0 < S.neg x at nv
  rcases apart x with zero | zero <;> omega

end S8S10.FrozenBetaSimulation
