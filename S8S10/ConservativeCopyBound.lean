import S8S10.CopyBoundCompleteness

namespace S8S10.ConservativeCopyBound

open ContractWire Schedule
open AffinePotential (copies copiesSyntaxOrComm)
open PortOrigin.FrontCopyFanRefinement (BoundedCopies)

/-- The oriented native rules compatible with a normal source. A frozen
    application can rotate against an outer application or a negative wave. -/
def normalActions : List Action :=
  [⟨.lam,.nfrcNeg,none⟩, ⟨.lapp,.app,none⟩, ⟨.lapp,.nfrcNeg,none⟩,
   ⟨.nfrcPos,.app,none⟩, ⟨.nfrcPos,.nfrcNeg,none⟩,
   ⟨.nfrcPos,.eraNeg,none⟩, ⟨.nfrcPos,.dupNeg,none⟩]

/-- The source constructor whose output is carried by the wire. -/
inductive Kind | variable | abstraction | application
  deriving DecidableEq, Inhabited

def kind : Term → Kind
  | .var _ => .variable
  | .lam _ => .abstraction
  | .app .. => .application

/-- The function of a normal application is a variable or an application. -/
private def headKind (nested : Bool) : Kind := if nested then .application else .variable

inductive Cell
  | lam (body : Kind)
  | app (frozen nested : Bool) (arg : Kind)
  | wave (positive : Bool) (value : Kind)
  | erase | fork
  deriving Inhabited

def Cell.tag : Cell → Tag
  | .lam _ => .lam
  | .app true .. => .lapp
  | .app false .. => .app
  | .wave true _ => .nfrcPos
  | .wave false _ => .nfrcNeg
  | .erase => .eraNeg
  | .fork => .dupNeg

def Cell.slot : Cell → Nat → Kind
  | .lam _, 0 => .abstraction
  | .lam _, 1 => .variable
  | .lam b, _ => b
  | .app true .., 0 | .app false .., _+2 => .application
  | .app false f _, 0 | .app true f _, _+2 => headKind f
  | .app _ _ a, 1 => a
  | .wave _ k, _ => k
  | .erase, _ | .fork, _ => .variable

/-- Native replacement nodes keep the annotations of moved syntax. Each
    newborn wave takes its value from the crossed auxiliary socket. -/
private def birth : Cell → Cell → Nat → Cell
  | .app true f x, _, 0 => .app false f x
  | .app true .., b, _ => b
  | .lam b, .wave false _, 0 => .lam b
  | .lam _, .wave false _, 1 => .wave true .variable
  | .lam b, .wave false _, _ => .wave false b
  | .wave true _, .app false f x, 0 => .app false f x
  | .wave true _, .app false _ x, 1 => .wave false x
  | .wave true _, .app false .., _ => .wave true .application
  | .wave true _, .fork, 0 | .wave true _, .fork, 1 => .wave true .variable
  | .wave true _, .fork, _ => .fork
  | _, _, _ => .erase

private def seam (a b : Cell) (k : Nat) : Kind :=
  if k < a.tag.aux.length then a.slot (k+1) else b.slot (k-a.tag.aux.length+1)

private def patchColor (a b : Cell) : Endpoint → Kind
  | .pin k => seam a b k
  | .port n k => (birth a b n).slot k

private def valid (a b : Cell) (p : Net Tag) : Bool :=
  p.nodes.all (fun (n,t) => (birth a b n).tag == t) &&
  p.wires.all (fun (x,y) => patchColor a b x == patchColor a b y)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2500000 in
private theorem table (a b : Cell) (bit : Bool) (same : a.slot 0 = b.slot 0) :
    (nativeRhs bit a.tag b.tag).all (fun p =>
      normalActions.contains (actionOf a.tag b.tag bit) && valid a b p) := by
  cases a <;> cases b <;> cases bit <;>
    repeat' first | rfl | contradiction | cases ‹Bool› | cases ‹Kind›
  all_goals first | contradiction | decide +kernel

def color (pins : Nat → Kind) (cells : Nat → Cell) : Endpoint → Kind
  | .pin k => pins k
  | .port n k => (cells n).slot k

structure Painted (g : Net Tag) (pins : Nat → Kind) (cells : Nat → Cell) : Prop where
  nodes : ∀ n t, (n,t) ∈ g.nodes → (cells n).tag = t
  wires : ∀ u v, (u,v) ∈ g.wires → color pins cells u = color pins cells v

private theorem fire (wf : r.net.WellFormed nativeSignature boundary)
    (c : Painted r.net pins cells) (step : RefFire o r f u) :
    f.action ∈ normalActions ∧ ∃ d, Painted u.net pins d := by
  cases step with
  | @fire i j a b rhs live rule =>
    let g := r.net
    let l := cells i
    let h := cells j
    have hl : l.tag = a := c.nodes _ _ live.2.1
    have hr : h.tag = b := c.nodes _ _ live.2.2.1
    have same : l.slot 0 = h.slot 0 :=
      live.2.2.2.2.2.elim (fun w => c.wires _ _ w) (fun w => (c.wires _ _ w).symm)
    have ok := table l h (o r i j) same
    simp only [hl,hr,rule,Option.all_some,Bool.and_eq_true,List.contains_iff_mem] at ok
    refine ⟨ok.1,?_⟩
    simp only [valid,Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨_,node,wire⟩ := ok
    let d n := if n < g.nextId then cells n else birth l h (n-g.nextId)
    let paint : Joint → Kind
      | .outer e => color pins d e
      | .socket k => seam l h k
    have prior (e : Endpoint) (mem : e ∈ FanNativeWires.ends g.wires) {x}
        (hx : oldEnd i j a.aux.length e = some x) : paint x = color pins cells e := by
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
            change seam l h k = l.slot (k+1)
            simp [seam,hl,show k < a.aux.length by omega]
        · by_cases ej : n = j
          · subst n
            cases k with
            | zero => simp [oldEnd,ei] at hx
            | succ k =>
              simp [oldEnd,ei] at hx
              subst x
              change seam l h (a.aux.length+k) = h.slot (k+1)
              simp [seam,hl,show ¬ a.aux.length+k < a.aux.length by omega]
          · simp [oldEnd,ei,ej] at hx
            subst x
            simp [paint,color,d,below]
    have newer (e : Endpoint) : paint (newEnd g.nextId e) = patchColor l h e := by
      cases e <;> simp [paint,newEnd,color,d,patchColor,show ∀ k, ¬ g.nextId+k < g.nextId by omega]
    refine ⟨d,⟨?_,?_⟩⟩
    · intro n t mem
      rcases List.mem_append.mp mem with old | fresh
      · have nd := (List.mem_filter.mp old).1
        simpa [d,g.lt_nextId_of_mem nd] using c.nodes _ _ nd
      · obtain ⟨⟨k,t⟩,nd,eq⟩ := List.mem_map.mp fresh
        cases eq
        change (d (g.nextId+k)).tag = _
        simpa [d,show ¬ g.nextId+k < g.nextId by omega] using beq_iff_eq.mp (node _ nd)
    · apply color_contract paint
      · intro e z edge x y hx hy
        rw [prior _ (FanNativeWires.end_of_wire (Or.inl edge)) hx,
          prior _ (FanNativeWires.end_of_wire (Or.inr edge)) hy]
        exact c.wires _ _ edge
      · intro x y edge
        rw [newer,newer]
        exact beq_iff_eq.mp (wire _ edge)

theorem painted_trace (wf : r.net.WellFormed nativeSignature boundary)
    (c : Painted r.net pins cells) (tr : Trace (RefFire o) fs r u) :
    (∀ f ∈ fs, f.action ∈ normalActions) ∧ ∃ d, Painted u.net pins d := by
  induction tr generalizing cells with
  | nil => exact ⟨by simp, _, c⟩
  | cons edge _ ih =>
    obtain ⟨allowed,d,ok⟩ := fire wf c edge
    obtain ⟨later,last⟩ := ih (edge.wellFormed wf) ok
    exact ⟨fun f h => (List.mem_cons.mp h).elim (fun eq => eq ▸ allowed) (later f),last⟩

open Compiler (Builder emit bindTree bindTreeAux binderSinks outerUses)

def Below (limit : Nat) : Endpoint → Prop
  | .pin _ => True
  | .port n _ => n < limit

structure Context (pins : Nat → Kind) (s : Builder) where
  cells : Nat → Cell
  nodes : ∀ n t, (n,t) ∈ s.nodes → n < s.next ∧ (cells n).tag = t
  wires : ∀ e f, (e,f) ∈ s.wires → Below s.next e ∧ Below s.next f ∧ color pins cells e = color pins cells f

def Context.At {s : Builder} (c : Context pins s) (e : Endpoint) (k : Kind) :=
  Below s.next e ∧ color pins c.cells e = k

def Extends (c : Context pins s) (d : Context pins t) :=
  ∀ e k, c.At e k → d.At e k

private theorem Extends.trans (cd : Extends c d) (de : Extends d e) : Extends c e :=
  fun p k h => de p k (cd p k h)

private def insertCell (prior : Nat → Cell) (n : Nat) (a : Cell) (m : Nat) :=
  if m = n then a else prior m

private theorem keepAt {s : Builder} {pins : Nat → Kind} {prior : Nat → Cell} {u : Endpoint}
    (hu : Below s.next u) (hk : color pins prior u = k) (a : Cell) :
    Below (s.next+1) u ∧ color pins (insertCell prior s.next a) u = k := by
  cases u with
  | pin => exact ⟨trivial,hk⟩
  | port n i =>
    change n < s.next at hu
    exact ⟨Nat.lt.step hu,by simpa [color,insertCell,Nat.ne_of_lt hu] using hk⟩

private def Context.alloc {s : Builder} (c : Context pins s) (a : Cell) :
    Context pins (s.cell a.tag) where
  cells := insertCell c.cells s.next a
  nodes := by
    intro n t mem
    rcases List.mem_cons.mp mem with eq | old
    · cases eq; exact ⟨Nat.lt_succ_self _,by simp [insertCell]⟩
    · obtain ⟨lt,tag⟩ := c.nodes _ _ old
      exact ⟨Nat.lt.step lt,by simpa [insertCell,Nat.ne_of_lt lt] using tag⟩
  wires := by
    intro u v mem
    obtain ⟨hu,hv,h⟩ := c.wires _ _ mem
    obtain ⟨bu,eu⟩ := keepAt hu (rfl : color pins c.cells u = _) a
    obtain ⟨bv,ev⟩ := keepAt hv (rfl : color pins c.cells v = _) a
    exact ⟨bu,bv,eu.trans (h.trans ev.symm)⟩

private theorem Context.keep (c : Context pins s) (a : Cell) : Extends c (c.alloc a) :=
  fun _ _ h => keepAt h.1 h.2 a

private theorem Context.fresh {s : Builder} (c : Context pins s) (a : Cell) (k : Nat) :
    (c.alloc a).At (.port s.next k) (a.slot k) :=
  ⟨Nat.lt_succ_self _,by simp [color,Context.alloc,insertCell]⟩

private def Context.link (c : Context pins s) (hu : c.At u k) (hv : c.At v k) :
    Context pins (s.link u v) where
  cells := c.cells
  nodes := c.nodes
  wires := by
    intro x y mem
    rcases List.mem_cons.mp mem with eq | old
    · cases eq; exact ⟨hu.1,hv.1,hu.2.trans hv.2.symm⟩
    · exact c.wires _ _ old

private def Context.attach (c : Context pins s) (a : Cell) (slot : Nat)
    (sink : Endpoint) (ready : c.At sink (a.slot slot)) :
    Context pins ((s.cell a.tag).link sink (.port s.next slot)) :=
  (c.alloc a).link (c.keep a _ _ ready) (c.fresh a slot)

private theorem Context.attach_keep (c : Context pins s) (a : Cell) (slot sink)
    (ready : c.At sink (a.slot slot)) : Extends c (c.attach a slot sink ready) :=
  c.keep a

private theorem Context.attach_fresh {s : Builder} (c : Context pins s) (a : Cell) (slot sink)
    (ready : c.At sink (a.slot slot)) (k) :
    (c.attach a slot sink ready).At (.port s.next k) (a.slot k) := c.fresh a k

private theorem bind (fuel : Nat) (s : Builder) (src : Endpoint) (uses : List Endpoint)
    (fits : uses.length ≤ fuel) (c : Context pins s) (hs : c.At src .variable)
    (hu : ∀ e ∈ uses, c.At e .variable) :
    ∃ d : Context pins (bindTreeAux fuel s src uses fits), Extends c d := by
  induction fuel,s,src,uses,fits using bindTreeAux.induct with
  | case1 fuel _ _ _ =>
    cases fuel <;>
    exact ⟨c.attach .erase 0 _ hs,c.attach_keep .erase 0 _ hs⟩
  | case2 fuel _ _ v _ =>
    cases fuel <;>
    exact ⟨c.link hs (hu v (by simp)),fun _ _ h => h⟩
  | case3 _ st src x y more _ xs mid n _ _ _ _ left right =>
    let fork := c.attach .fork 0 _ hs
    have keep := c.attach_keep .fork 0 _ hs
    obtain ⟨l,cl⟩ := left fork (c.attach_fresh .fork 0 _ hs 1)
      (fun e he => keep _ _ (hu e (List.mem_of_mem_take he)))
    obtain ⟨d,ld⟩ := right l (cl _ _ (c.attach_fresh .fork 0 _ hs 2))
      (fun e he => cl _ _ (keep _ _ (hu e (List.mem_of_mem_drop he))))
    exact ⟨d,keep.trans (cl.trans ld)⟩

private def nested : Term → Bool
  | .app .. => true
  | _ => false

private theorem head_eq (t : Term) (h : t.isLam = false) : headKind (nested t) = kind t := by
  cases t <;> first | rfl | contradiction

private theorem outer_colors {P : Endpoint → Prop} {xs : Compiler.Uses}
    (h : ∀ u ∈ xs, P u.2) : ∀ u ∈ outerUses xs, P u.2 := by
  intro u m
  unfold outerUses at m
  obtain ⟨⟨i,v⟩,member,eq⟩ := List.mem_filterMap.mp m
  cases i with
  | zero => cases eq
  | succ i => cases eq; exact h (i+1,v) member

theorem emit_normal (t : Term) (normal : t.normal = true) (A : Placement)
    (path : List Branch) (sink : Endpoint) (s : Builder) (c : Context pins s)
    (ready : c.At sink (kind t)) :
    let out := emit A path sink s t
    ∃ d : Context pins out.1, Extends c d ∧ ∀ u ∈ out.2, d.At u.2 .variable := by
  induction t generalizing path sink s with
  | var i =>
    exact ⟨c,fun _ _ h => h,fun u h => List.mem_singleton.mp h ▸ ready⟩
  | lam b ih =>
    let a := Cell.lam (kind b)
    let fresh := c.attach a 0 sink ready
    let start := (s.cell .lam).link sink (.port s.next 0)
    let body := emit A (path ++ [.body]) (.port s.next 2) start b
    obtain ⟨d,cd,vars⟩ := ih normal (path ++ [.body]) (.port s.next 2) start fresh
      (c.attach_fresh a 0 sink ready 2)
    have inner : ∀ e ∈ binderSinks body.2, d.At e .variable := by
      intro e m
      obtain ⟨⟨i,v⟩,m,eq⟩ := List.mem_filterMap.mp m
      cases i with
      | zero => cases eq; exact vars _ m
      | succ => cases eq
    obtain ⟨last,dl⟩ := bind _ _ (.port s.next 1) _ (Nat.le_refl _) d
      (cd _ _ (c.attach_fresh a 0 sink ready 1)) inner
    refine ⟨last,(c.attach_keep a 0 sink ready).trans (cd.trans dl),?_⟩
    exact outer_colors (P := fun e => last.At e .variable) (xs := body.2) (fun u m => dl _ _ (vars u m))
  | app f x hf hx =>
    simp only [Term.normal,Bool.and_eq_true,Bool.not_eq_true'] at normal
    let placed := A path
    let a := Cell.app (!placed) (nested f) (kind x)
    let outSlot := if placed then 2 else 0
    let fnSlot := if placed then 0 else 2
    have outKind : a.slot outSlot = .application := by cases h : placed <;> simp [a,outSlot,h,Cell.slot]
    have fnKind : a.slot fnSlot = kind f := by
      cases h : placed <;> simpa [a,fnSlot,h,Cell.slot] using head_eq f normal.1.1
    have argKind : a.slot 1 = kind x := by cases h : placed <;> simp [a,h,Cell.slot]
    have tag : a.tag = (if placed then .app else .lapp) := by cases h : placed <;> simp [a,h,Cell.tag]
    have rdy : c.At sink (a.slot outSlot) := outKind ▸ ready
    let start := (s.cell a.tag).link sink (.port s.next outSlot)
    let fresh := c.attach a outSlot sink rdy
    let fn := emit A (path ++ [.fn]) (.port s.next fnSlot) start f
    let arg := emit A (path ++ [.arg]) (.port s.next 1) fn.1 x
    obtain ⟨d,cd,fu⟩ := hf normal.1.2 (path ++ [.fn]) (.port s.next fnSlot) start fresh
      (fnKind ▸ c.attach_fresh a outSlot sink rdy fnSlot)
    obtain ⟨last,dl,xu⟩ := hx normal.2 (path ++ [.arg]) (.port s.next 1) fn.1 d
      (cd _ _ (argKind ▸ c.attach_fresh a outSlot sink rdy 1))
    have done_ : ∃ z : Context pins arg.1, Extends c z ∧ ∀ u ∈ fn.2 ++ arg.2, z.At u.2 .variable :=
      ⟨last,(c.attach_keep a outSlot sink rdy).trans (cd.trans dl),fun u mem =>
        (List.mem_append.mp mem).elim (fun h => dl _ _ (fu _ h)) (fun h => xu _ h)⟩
    simp only [emit]
    rw [show (if A path then Tag.app else .lapp) = a.tag from tag.symm]
    exact done_

private def seed : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩

private def initial (k : Kind) : Context (fun _ => k) seed where
  cells := fun _ => .wave false k
  nodes := by
    intro n t m
    cases List.mem_singleton.mp m
    exact ⟨by decide,rfl⟩
  wires := by
    intro e f m
    cases List.mem_singleton.mp m
    exact ⟨trivial,Nat.zero_lt_one,rfl⟩

private theorem compiled_painted (A : Placement) (normal : t.normal = true) :
    ∃ d, Painted (compileRoot A t) (fun _ => kind t) d := by
  let k := kind t
  obtain ⟨d,_,_⟩ := emit_normal t normal A [] (.port 0 0) seed (initial k) ⟨Nat.zero_lt_one,rfl⟩
  exact ⟨d.cells,fun n tag m => (d.nodes n tag (List.mem_reverse.mp m)).2,
    fun e f m => (d.wires e f (List.mem_reverse.mp m)).2.2⟩

/-- Every frame of every native prefix uses one of the seven listed rules. -/
theorem normal_actions (closed : t.Closed) (normal : t.normal = true)
    (run : Trace (RefFire o) fs (refInit A t) r) : ∀ f ∈ fs, f.action ∈ normalActions := by
  obtain ⟨_,start⟩ := compiled_painted A normal
  exact (painted_trace (compileRoot_wellFormed A t closed) start run).1

/-- No positive eraser, positive fan or FRC can occur anywhere in a reachable net. -/
theorem normal_node_tags (closed : t.Closed) (normal : t.normal = true)
    (run : Steps (RefStep o) n (refInit A t) r) (live : (i,a) ∈ r.net.nodes) :
    a ≠ .eraPos ∧ a ≠ .dupPos ∧ a ≠ .frc := by
  obtain ⟨fs,path,_⟩ := run.labels
  obtain ⟨_,start⟩ := compiled_painted A normal
  obtain ⟨d,paint⟩ := (painted_trace (compileRoot_wellFormed A t closed) start path).2
  rw [← paint.nodes _ _ live]
  cases d i <;> simp [Cell.tag] <;> split <;> decide

/-- No physical beta, fan/fan decision, or syntax/fork erasure occurs.
    Every eraser step consumes a positive wave. -/
theorem normal_action_restrictions (h : a ∈ normalActions) :
    ¬ (a.positive = .lam ∧ a.negative = .app) ∧ a.pairing = none ∧
    a.positive ≠ .dupPos ∧ a.positive ≠ .eraPos ∧ a.negative ≠ .frc ∧
    (a.negative = .eraNeg → a.positive = .nfrcPos) ∧
    (a.negative = .dupNeg → a.positive = .nfrcPos) ∧ copiesSyntaxOrComm a = false := by
  simp only [normalActions,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The same native addresses, frames and resulting states work with any
    other oracle, including one that inspects the whole preceding history. -/
theorem normal_switch_oracle (closed : t.Closed) (normal : t.normal = true)
    (run : Trace (RefFire o) fs (refInit A t) r) (other : Oracle) :
    Trace (RefFire other) fs (refInit A t) r :=
  FixedReference.switch_trace run
    (fun f mem => (normal_action_restrictions (normal_actions closed normal run f mem)).2.1) other

/-- A single closed normal term, λx.λz.((x x) x), exercises the complete
    list with all applications frozen. Thus none of the seven rules can be dropped. -/
theorem normal_actions_sharp (o : Oracle) :
    ∃ (t : Term) (fs : List Frame) (r : RefState), t.Closed ∧ t.normal = true ∧ Trace (RefFire o) fs (refInit allLAPP t) r ∧
      ∀ a ∈ normalActions, a ∈ fs.map Frame.action := by
  let t : Term := .lam (.lam (.app (.app (.var 1) (.var 1)) (.var 1)))
  let start := refInit allLAPP t
  let driver := ReferenceDriver.finish? (FixedReference.oracle false) 20 start
  have hit : driver.any (fun r => normalActions.all (fun a => (r.past.map Frame.action).contains a)) := by
    decide +kernel
  obtain ⟨r,done_,all⟩ : ∃ r, driver = some r ∧
      normalActions.all (fun a => (r.past.map Frame.action).contains a) := by
    cases found : driver with
    | none => simp [found] at hit
    | some r => exact ⟨r,rfl,by simpa [found] using hit⟩
  obtain ⟨⟨_,_,steps⟩,_⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,path,_⟩ := steps.labels
  have closed : t.Closed := by simp [t,Term.Closed,Term.Scoped]
  have normal : t.normal = true := by decide
  refine ⟨t,fs,r,closed,normal,normal_switch_oracle closed normal path o,?_⟩
  intro a mem
  obtain ⟨f,h,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp all a mem))
  exact List.mem_map.mpr ⟨f,by simpa [FixedReference.past_of_trace path,start,refInit] using h,eq⟩

/-- Terminal schedules agree on the entire native graph up to presentation
    and on every physical rule multiplicity, also across different oracles. -/
theorem normal_same_terminal (closed : t.Closed) (normal : t.normal = true)
    (left : Trace (RefFire o) fs (refInit A t) r) (right : Trace (RefFire q) gs (refInit A t) s)
    (hr : Terminal (RefStep o) r) (hs : Terminal (RefStep q) s) :
    graphOf r.net = graphOf s.net ∧ (fs.map Frame.action).Perm (gs.map Frame.action) :=
  FixedReference.same_terminal (bit := false) (compileRoot_wellFormed A t closed)
    (normal_switch_oracle closed normal left _) (normal_switch_oracle closed normal right _)
    ((ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp hr))
    ((ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp hs))

/-- Every prefix from a beta-normal input has zero syntax-copy and COMM
    firings, for arbitrary APP/LAPP placement and every fan oracle. -/
theorem normal_no_copies (closed : t.Closed) (normal : t.normal = true)
    (run : Trace (RefFire o) fs (refInit A t) r) : copies (fs.map Frame.action) = 0 := by
  apply List.countP_eq_zero.mpr
  intro a member
  obtain ⟨f,h,rfl⟩ := List.mem_map.mp member
  simp [(normal_action_restrictions (normal_actions closed normal run f h)).2.2.2.2.2.2.2]

/-- Node labels after forgetting the normal-form waves and the frozen bit on
    applications. Binder erasers and negative forks retain distinct labels. -/
def contentTag : Tag → Option Tag
  | .nfrcNeg | .nfrcPos => none
  | .lapp => some .app
  | t => some t

def content (g : Net Tag) : List Tag :=
  g.nodes.filterMap (fun node => contentTag node.2)

private theorem patch_content (a b : Tag) (bit : Bool) (h : actionOf a b bit ∈ normalActions) :
    (nativeRhs bit a b).all (fun rhs => decide ((content rhs).Perm ([a,b].filterMap contentTag))) := by
  cases a <;> cases b <;> cases bit <;> first | decide +kernel | contradiction

private theorem fire_content (wf : r.net.WellFormed nativeSignature boundary)
    (edge : RefFire o r f u) (h : f.action ∈ normalActions) : (content u.net).Perm (content r.net) := by
  cases edge with
  | @fire i j a b rhs live rule =>
    let kept := ContractInventory.residents i j r.net
    let project := fun (node : Nat × Tag) => contentTag node.2
    have localPerm := patch_content a b (o r i j) h
    rw [rule,Option.all_some] at localPerm
    have born := of_decide_eq_true localPerm
    have prior := (ContractInventory.ordered (ReachableNodeIds.of_wellFormed wf) live).filterMap project
    change ((kept ++ rhs.nodes.map (fun node : Nat × Tag => (r.net.nextId+node.1,node.2))).filterMap project).Perm _
    rw [List.filterMap_append,List.filterMap_map]
    apply ((born.append_left (kept.filterMap project)).trans List.perm_append_comm).trans
    have prior_symm : (([(i,a),(j,b)] ++ kept).filterMap project).Perm (content r.net) := prior.symm
    simpa only [List.filterMap_append] using prior_symm

/-- The entire graph preserves the multiplicities of all constructor, fork
    and binder eraser labels, including disconnected components. -/
theorem normal_content (closed : t.Closed) (normal : t.normal = true)
    (run : Steps (RefStep o) n (refInit A t) r) :
    (content r.net).Perm (content (compileRoot A t)) := by
  obtain ⟨fs,path,_⟩ := run.labels
  have all := normal_actions closed normal path
  have along {s u : RefState} {labels} (tr : Trace (RefFire o) labels s u)
      (wf : s.net.WellFormed nativeSignature [.neg])
      (allowed : ∀ f ∈ labels, f.action ∈ normalActions) : (content u.net).Perm (content s.net) := by
    induction tr with
    | nil => exact .refl _
    | cons edge _ ih =>
      exact (ih (edge.wellFormed wf) (fun f mem => allowed f (.tail _ mem))).trans
        (fire_content wf edge (allowed _ (.head _)))
  exact along path (compileRoot_wellFormed A t closed) all

theorem normal_copy_bound (closed : t.Closed) (normal : t.normal = true) (A : Placement) :
    BoundedCopies A t :=
  ⟨0,fun run => Nat.le_of_eq (normal_no_copies closed normal run)⟩

/-- Every scheduling prefix obeys the same linear native-step bound as an
    affine input, even when a normal input has arbitrary binder multiplicity. -/
theorem normal_steps (closed : t.Closed) (normal : t.normal = true)
    (run : Steps (RefStep o) n (refInit A t) r) : n ≤ 6 * (compileRoot A t).nodes.length := by
  obtain ⟨fs,path,len⟩ := run.labels
  simpa [normal_no_copies closed normal path,len] using AffinePotential.compiled_prefix closed path

theorem normal_finish (closed : t.Closed) (normal : t.normal = true) (A : Placement) (o : Oracle) :
    ∃ r, ReferenceDriver.finish? o (6 * (compileRoot A t).nodes.length) (refInit A t) = some r :=
  ReferenceDriver.finish_of_bound (fun _ _ run => normal_steps closed normal run)

/-- The unproved copy bound in the conservative completeness criterion
    can be restricted to non-affine inputs with an actual source redex. -/
theorem remaining_iff :
    (∀ {t : Term}, t.Closed → (∃ v, t.NormalFormOf v) → BoundedCopies allLAPP t) ↔
    (∀ {t : Term}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
       (∃ v, t.NormalFormOf v) → BoundedCopies allLAPP t) := by
  constructor
  · intro all t ht _ _ nf
    exact all ht nf
  · intro rest t ht nf
    by_cases aff : t.Affine
    · exact ⟨0,fun run => Nat.le_of_eq (AffinePotential.affine_no_copies (aff.fanFree _) run)⟩
    by_cases normal : t.normal = true
    · exact normal_copy_bound ht normal _
    have redex : ∃ u, t.Beta u := by
      cases eq : t.nextBeta with
      | none => exact False.elim (normal ((Term.nextBeta_none_iff _).mp eq))
      | some u => exact ⟨u,Term.nextBeta_sound eq⟩
    exact rest ht aff redex nf

end S8S10.ConservativeCopyBound
