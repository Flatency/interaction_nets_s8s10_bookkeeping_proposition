import S8S10.ConservativeHeadAcceptance
import S8S10.LampingFrozenCompleteness
import S8S10.CopyStepBound

namespace S8S10.FrozenExpansionTransfer

open Compiler (Builder emit bindTree bindTreeAux binderSinks outerUses lexicalSites)
open Schedule (Trace Steps Terminal)
open ContractWire

/-- Only variables can have the type `atom`. Its binder may have any number
of uses. Other binders have exactly one use, and applications have a
non-atomic result, so a compiler fork never faces a syntax principal. -/
inductive Ty
  | atom | base | arr (domain codomain : Ty)
  deriving DecidableEq, Inhabited

def extend (context : Nat → Ty) (v : Ty) : Nat → Ty
  | 0 => v
  | n+1 => context n

inductive Typed : (Nat → Ty) → Term → Ty → Prop
  | var : Typed ctx (.var i) (ctx i)
  | lam : Typed (extend ctx a) body b → (a = .atom ∨ (lexicalSites 0 body).length = 1) →
      Typed ctx (.lam body) (.arr a b)
  | app : Typed ctx f (.arr a b) → Typed ctx x a → b ≠ .atom →
      Typed ctx (.app f x) b

private inductive Cell
  | lam (a b : Ty)
  | app (frozen : Bool) (a b : Ty) (proper : b ≠ .atom)
  | wave (positive : Bool) (v : Ty)
  | erase | fork
  deriving Inhabited

private def Cell.tag : Cell → Tag
  | .lam .. => .lam
  | .app true .. => .lapp
  | .app false .. => .app
  | .wave true _ => .nfrcPos
  | .wave false _ => .nfrcNeg
  | .erase => .eraNeg
  | .fork => .dupNeg

private def Cell.slot : Cell → Nat → Ty
  | .lam a b, 0 => .arr a b
  | .lam a _, 1 => a
  | .lam _ b, _ => b
  | .app true _ b _, 0 | .app false _ b _, _+2 => b
  | .app _ a _ _, 1 => a
  | .app false a b _, 0 | .app true a b _, _+2 => .arr a b
  | .wave _ v, _ => v
  | .erase, _ | .fork, _ => .atom

private def birth : Cell → Cell → Nat → Cell
  | .app true a b p, _, 0 => .app false a b p
  | .app true .., c, _ => c
  | .lam a b, .wave false _, 0 => .lam a b
  | .lam a _, .wave false _, 1 => .wave true a
  | .lam _ b, .wave false _, _ => .wave false b
  | .wave true _, .app false a b p, 0 => .app false a b p
  | .wave true _, .app false a _ _, 1 => .wave false a
  | .wave true _, .app false _ b _, _ => .wave true b
  | .wave true _, .fork, 0 | .wave true _, .fork, 1 => .wave true .atom
  | .wave true _, .fork, _ => .fork
  | _, _, _ => .erase

private def seam (a b : Cell) (k : Nat) : Ty :=
  if k < a.tag.aux.length then a.slot (k+1) else b.slot (k-a.tag.aux.length+1)

private def patchColor (a b : Cell) : Endpoint → Ty
  | .pin k => seam a b k
  | .port n k => (birth a b n).slot k

private def valid (a b : Cell) (p : Net Tag) : Bool :=
  p.nodes.all (fun (n,t) => (birth a b n).tag == t) &&
  p.wires.all (fun (x,y) => patchColor a b x == patchColor a b y)

private def ordinary (a : Action) : Bool :=
  !AffinePotential.copiesSyntaxOrComm a && a.pairing.isNone

private theorem Cell.byTag {motive : Cell → Prop} (c : Cell)
    (lam : ∀ a b, motive (.lam a b))
    (lapp : ∀ a b p, motive (.app true a b p))
    (app : ∀ a b p, motive (.app false a b p))
    (pos : ∀ v, motive (.wave true v)) (neg : ∀ v, motive (.wave false v))
    (erase : motive .erase) (fork : motive .fork) : motive c := by
  cases c with
  | lam => apply lam
  | app f => cases f <;> first | apply lapp | apply app
  | wave f => cases f <;> first | apply pos | apply neg
  | erase => exact erase
  | fork => exact fork

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem table (a b : Cell) (bit : Bool) (same : a.slot 0 = b.slot 0) :
    (nativeRhs bit a.tag b.tag).all (fun p => ordinary (actionOf a.tag b.tag bit) && valid a b p) := by
  induction a using Cell.byTag <;> induction b using Cell.byTag
  all_goals try rfl
  all_goals simp only [Cell.slot,Ty.arr.injEq] at same
  all_goals try contradiction
  all_goals conv => pattern nativeRhs _ _ _; reduce
  all_goals simp_all [Cell.slot,Cell.tag,ordinary,AffinePotential.copiesSyntaxOrComm,
    actionOf,valid,patchColor,seam,birth,Tag.aux]

private def color (pins : Nat → Ty) (cells : Nat → Cell) : Endpoint → Ty
  | .pin k => pins k
  | .port n k => (cells n).slot k

private structure Painted (g : Net Tag) (pins : Nat → Ty) (cells : Nat → Cell) : Prop where
  nodes : ∀ n t, (n,t) ∈ g.nodes → (cells n).tag = t
  wires : ∀ u v, (u,v) ∈ g.wires → color pins cells u = color pins cells v

private theorem fire (wf : r.net.WellFormed nativeSignature boundary)
    (c : Painted r.net pins cells) (step : RefFire o r f u) :
    ordinary f.action = true ∧ ∃ d, Painted u.net pins d := by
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
    simp only [hl,hr,rule,Option.all_some,Bool.and_eq_true] at ok
    refine ⟨ok.1,?_⟩
    simp only [valid,Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨_,node,wire⟩ := ok
    let d n := if n < g.nextId then cells n else birth l h (n-g.nextId)
    let paint : Joint → Ty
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


private theorem painted_trace (wf : r.net.WellFormed nativeSignature boundary)
    (c : Painted r.net pins cells) (tr : Trace (RefFire o) fs r u) :
    ∀ f ∈ fs, ordinary f.action = true := by
  induction tr generalizing cells with
  | nil => simp
  | cons step _ ih =>
    obtain ⟨one,d,next⟩ := fire wf c step
    intro f atF
    exact (List.mem_cons.mp atF).elim (fun eq => eq ▸ one)
      (ih (step.wellFormed wf) next f)

private def Below (limit : Nat) : Endpoint → Prop
  | .pin _ => True
  | .port n _ => n < limit

private structure Context (pins : Nat → Ty) (s : Builder) where
  cells : Nat → Cell
  nodes : ∀ n t, (n,t) ∈ s.nodes → n < s.next ∧ (cells n).tag = t
  wires : ∀ e f, (e,f) ∈ s.wires → Below s.next e ∧ Below s.next f ∧ color pins cells e = color pins cells f

private def Context.At {s : Builder} (c : Context pins s) (e : Endpoint) (k : Ty) :=
  Below s.next e ∧ color pins c.cells e = k

private def Extends (c : Context pins s) (d : Context pins t) :=
  ∀ e k, c.At e k → d.At e k

private theorem Extends.trans (cd : Extends c d) (de : Extends d e) : Extends c e :=
  fun p k h => de p k (cd p k h)

private def insertCell (prior : Nat → Cell) (n : Nat) (a : Cell) (m : Nat) :=
  if m = n then a else prior m

private theorem keepAt {s : Builder} {pins : Nat → Ty} {prior : Nat → Cell} {u : Endpoint}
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

private theorem bindAtom (fuel : Nat) (s : Builder) (src : Endpoint) (uses : List Endpoint)
    (fits : uses.length ≤ fuel) (c : Context pins s) (hs : c.At src .atom)
    (hu : ∀ e ∈ uses, c.At e .atom) :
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


private theorem bindTyped (uses : List Endpoint) (c : Context pins s) (hs : c.At src a)
    (hu : ∀ e ∈ uses, c.At e a) (usage : a = .atom ∨ uses.length = 1) :
    ∃ d : Context pins (bindTree s src uses), Extends c d := by
  rcases usage with rfl | once
  · exact bindAtom _ s src uses (Nat.le_refl _) c hs hu
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp once
    exact ⟨c.link hs (hu x (by simp)),fun _ _ h => h⟩

private theorem binderCount (b : Term) (A : Placement) (path sink s) :
    (binderSinks (emit A path sink s b).2).length = (lexicalSites 0 b).length := by
  rw [← Compiler.binder_locations b A path sink s, ← Compiler.location_paths b A path sink s 0]
  simp

private theorem compile_typed (typed : Typed ctx t τ) (A : Placement)
    (path : List Branch) (sink : Endpoint) (s : Builder) (c : Context pins s)
    (ready : c.At sink τ) :
    let out := emit A path sink s t
    ∃ d : Context pins out.1, Extends c d ∧ ∀ u ∈ out.2, d.At u.2 (ctx u.1) := by
  induction typed generalizing path sink s with
  | var => exact ⟨c,fun _ _ h => h,fun _ h => List.mem_singleton.mp h ▸ ready⟩
  | @lam ctx a b v _ usage ih =>
    let cell := Cell.lam a v
    let st := (s.cell .lam).link sink (.port s.next 0)
    let body := emit A (path ++ [.body]) (.port s.next 2) st b
    let fresh := c.attach cell 0 sink ready
    obtain ⟨d,cd,vars⟩ := ih (path ++ [.body]) (.port s.next 2) st fresh (c.attach_fresh cell 0 sink ready 2)
    have inner : ∀ e ∈ binderSinks body.2, d.At e a := by
      intro e m
      obtain ⟨⟨i,v⟩,m,eq⟩ := List.mem_filterMap.mp m
      cases i with
      | zero => cases eq; exact vars _ m
      | succ => cases eq
    have ok : a = .atom ∨ (binderSinks body.2).length = 1 := usage.imp id (fun h => (binderCount ..).trans h)
    obtain ⟨last,dl⟩ := bindTyped _ d (cd _ _ (c.attach_fresh cell 0 sink ready 1)) inner ok
    refine ⟨last,(c.attach_keep cell 0 sink ready).trans (cd.trans dl),?_⟩
    intro u m
    obtain ⟨⟨i,v⟩,mem,eq⟩ := List.mem_filterMap.mp m
    cases i with
    | zero => cases eq
    | succ i => cases eq; exact dl _ _ (vars (i+1,v) mem)
  | @app ctx f a b x _ _ proper ihf ihx =>
    let placed := A path
    let cell := Cell.app (!placed) a b proper
    let outSlot := if placed then 2 else 0
    let fnSlot := if placed then 0 else 2
    have outKind : cell.slot outSlot = b := by cases h : placed <;> simp [cell,outSlot,h,Cell.slot]
    have fnKind : cell.slot fnSlot = .arr a b := by cases h : placed <;> simp [cell,fnSlot,h,Cell.slot]
    have argKind : cell.slot 1 = a := by cases h : placed <;> simp [cell,h,Cell.slot]
    have tag : cell.tag = (if placed then .app else .lapp) := by cases h : placed <;> simp [cell,h,Cell.tag]
    have rdy : c.At sink (cell.slot outSlot) := outKind ▸ ready
    let st := (s.cell cell.tag).link sink (.port s.next outSlot)
    let fresh := c.attach cell outSlot sink rdy
    let fn := emit A (path ++ [.fn]) (.port s.next fnSlot) st f
    let arg := emit A (path ++ [.arg]) (.port s.next 1) fn.1 x
    obtain ⟨d,cd,fu⟩ := ihf (path ++ [.fn]) (.port s.next fnSlot) st fresh
      (fnKind ▸ c.attach_fresh cell outSlot sink rdy fnSlot)
    obtain ⟨last,dl,xu⟩ := ihx (path ++ [.arg]) (.port s.next 1) fn.1 d
      (cd _ _ (argKind ▸ c.attach_fresh cell outSlot sink rdy 1))
    have done_ : ∃ z : Context pins arg.1, Extends c z ∧ ∀ u ∈ fn.2 ++ arg.2, z.At u.2 (ctx u.1) :=
      ⟨last,(c.attach_keep cell outSlot sink rdy).trans (cd.trans dl),fun u mem =>
        (List.mem_append.mp mem).elim (fun h => dl _ _ (fu _ h)) (fun h => xu _ h)⟩
    simp only [emit]
    rw [show (if A path then Tag.app else .lapp) = cell.tag from tag.symm]
    exact done_
private def seed : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩

private def initial (k : Ty) : Context (fun _ => k) seed where
  cells := fun _ => .wave false k
  nodes := by
    intro n t m
    cases List.mem_singleton.mp m
    exact ⟨by decide,rfl⟩
  wires := by
    intro e f m
    cases List.mem_singleton.mp m
    exact ⟨trivial,Nat.zero_lt_one,rfl⟩

private theorem compiled_painted (A : Placement) (typed : Typed ctx t τ) :
    ∃ d, Painted (compileRoot A t) (fun _ => τ) d := by
  let k := τ
  obtain ⟨d,_,_⟩ := compile_typed typed A [] (.port 0 0) seed (initial k) ⟨Nat.zero_lt_one,rfl⟩
  exact ⟨d.cells,fun n tag m => (d.nodes n tag (List.mem_reverse.mp m)).2,
    fun e f m => (d.wires e f (List.mem_reverse.mp m)).2.2⟩



/-- No charged copy and no fan/fan decision occurs on any finite prefix.
This includes every context position and every APP/LAPP placement. -/
theorem typed_prefix (closed : t.Closed) (typed : Typed ctx t τ)
    (run : Trace (RefFire o) fs (refInit A t) u) :
    AffinePotential.copies (fs.map Frame.action) = 0 ∧ ∀ f ∈ fs, f.action.pairing = none := by
  obtain ⟨cells,painted⟩ := compiled_painted A typed
  have acts := painted_trace (compileRoot_wellFormed A t closed) painted run
  simp only [ordinary,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at acts
  constructor
  · rw [AffinePotential.copies, List.countP_eq_zero]
    intro a mem
    obtain ⟨f,atF,rfl⟩ := List.mem_map.mp mem
    simp [(acts f atF).1]
  · exact fun f mem => (acts f mem).2

/-- A native trace without a fan/fan interaction is admitted by every source
    reader, including while copying a lambda or disposing of its argument. -/
theorem report_trace (run : Trace (RefFire o) fs s u) (plain : ∀ f ∈ fs, f.action.pairing = none) :
    Trace (PortOrigin.SourceTableSemantics.Fires R t) fs s u := by
  induction run with
  | nil => exact .nil
  | cons one _ ih =>
    exact .cons (PortOrigin.SourceTableSemantics.of_justified one (fun _ h => by
      rw [plain _ List.mem_cons_self] at h; contradiction)) (ih (fun f h => plain f (List.mem_cons_of_mem _ h)))

/-- Erasure and demand propagation are included in the bound on every
finite prefix, in every placement and under every history-sensitive oracle. -/
theorem steps_bound (closed : t.Closed) (typed : Typed ctx t τ) (h : Steps (RefStep o) k (refInit A t) r) :
    k ≤ 6 * (compileRoot A t).nodes.length := by
  obtain ⟨fs,tr,len⟩ := h.labels
  simpa [(typed_prefix closed typed tr).1,len] using AffinePotential.compiled_prefix closed tr

theorem no_infinite (closed : t.Closed) (typed : Typed ctx t τ) :
    ¬ Schedule.InfiniteRun (RefStep o) (refInit A t) := by
  intro inf
  obtain ⟨_,tooLong⟩ := inf.prefixOfLength (6 * (compileRoot A t).nodes.length + 1)
  exact Nat.not_succ_le_self _ (steps_bound closed typed tooLong)

/-- The deterministic driver supplies one whole-net halting witness. -/
theorem native_halt (closed : t.Closed) (typed : Typed ctx t τ) (A : Placement) (o : Oracle) :
    ∃ fs z, Trace (RefFire o) fs (refInit A t) z ∧ NoActivePair nativeSignature z.net ∧
      (∀ f ∈ fs, f.action.pairing = none) ∧ fs.length ≤ 6 * (compileRoot A t).nodes.length := by
  obtain ⟨z,done_⟩ := ReferenceDriver.finish_of_bound (o := o) (r := refInit A t) (fun _ _ => steps_bound closed typed)
  obtain ⟨⟨_,n,run⟩,last⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,len⟩ := run.labels
  exact ⟨fs,z,tr,(ref_terminal_iff o z).mp last,(typed_prefix closed typed tr).2,len.symm ▸ n⟩

theorem reported_halt (R : PortOrigin.SourceTableSemantics.Reader) (A : Placement)
    (closed : t.Closed) (typed : Typed ctx t τ) :
    ∃ fs z, Trace (PortOrigin.SourceTableSemantics.Fires R t) fs (refInit A t) z ∧
      NoActivePair nativeSignature z.net ∧ fs.length ≤ 6 * (compileRoot A t).nodes.length := by
  obtain ⟨fs,z,tr,stop,plain,bound⟩ := native_halt closed typed A (FixedReference.oracle false)
  exact ⟨fs,z,report_trace tr plain,stop,bound⟩

/-- Backwards closure at every selected redex of a typed closed source.
The construction of a whole-net halt above also works if the caller has
only the selected step and no schedule for the reduct. -/
theorem expansion (R : PortOrigin.SourceTableSemantics.Reader) (closed : t.Closed)
    (typed : Typed ctx t τ) (_step : t.nextBeta = some u) :
    PortOrigin.ReachableSourceReference.FrozenHalt R u → PortOrigin.ReachableSourceReference.FrozenHalt R t := by
  intro _
  obtain ⟨fs,z,run,stop,_⟩ := reported_halt R allLAPP closed typed
  exact ⟨fs,z,run,(ReferenceCertificate.stopped_iff (FixedReference.oracle false) z).mpr
    ((ref_terminal_iff _ _).mpr stop)⟩


/-- A whole-net halting witness whose frames require no fan/fan decision. -/
def OrdinaryHalt (o : Oracle) (t : Term) (bound : Nat) : Prop :=
  ∃ fs z, Trace (RefFire o) fs (refInit allLAPP t) z ∧ NoActivePair nativeSignature z.net ∧
    (∀ f ∈ fs, f.action.pairing = none) ∧ fs.length ≤ bound

/-- Clean a frozen argument on the actual net and replay the supplied body
witness from its new history. Each erasing interaction is charged. -/
theorem prepend_erased (ct : t.Closed) (ca : a.Closed) (has : OrdinaryHalt o t budget) :
    OrdinaryHalt o (PortOrigin.DiscardedSourceHistories.program t a)
      (PortOrigin.DiscardedArgumentReference.overhead a + budget) := by
  obtain ⟨fs,u,tr,stop,plain,bound⟩ := has
  obtain ⟨pre,r,front,eq,prePlain,cost⟩ := PortOrigin.DiscardedArgumentReference.cleanup ct ca o
  have cw := PortOrigin.DiscardedArgumentReference.closed ct ca
  have wf := FixedReference.wellFormed_trace (compileRoot_wellFormed allLAPP _ cw) front
  obtain ⟨gs,v,tail,events,same⟩ := FrozenResidualTransfer.fan_free_replay eq.symm wf tr plain o
  have tailPlain (g) (mem : g ∈ gs) : g.action.pairing = none := by
    obtain ⟨f,atF,obs⟩ := List.mem_map.mp (events ▸ List.mem_map_of_mem (f := FrozenResidualTransfer.observation) mem)
    exact (congrArg (fun e : FrozenResidualTransfer.SiteGraph × Action => e.2.pairing) obs) ▸ plain f atF
  have end_ := PortOrigin.DiscardedNativeSuffix.stopped
    (FixedReference.wellFormed_trace (compileRoot_wellFormed allLAPP _ ct) tr)
    (FixedReference.wellFormed_trace wf tail) same stop
  have len : gs.length = fs.length := by simpa using congrArg List.length events
  exact ⟨pre ++ gs,v,front.append tail,end_,fun f mem => (List.mem_append.mp mem).elim (prePlain f) (tailPlain f),
    by simpa [cost,len] using Nat.add_le_add_left bound (PortOrigin.DiscardedArgumentReference.overhead a)⟩

/-- A typed core may be surrounded by any number of unused closed operands.
Their own reductions are unrestricted. The index bounds all native work. -/
inductive Covered : Term → Nat → Prop
  | typed : t.Closed → Typed ctx t τ → Covered t (6 * (compileRoot allLAPP t).nodes.length)
  | discard : Covered t n → a.Closed → Covered (PortOrigin.DiscardedSourceHistories.program t a)
      (PortOrigin.DiscardedArgumentReference.overhead a + n)

theorem Covered.closed (h : Covered t n) : t.Closed := by
  induction h with
  | typed ct => exact ct
  | discard _ ca ih => exact PortOrigin.DiscardedArgumentReference.closed ih ca

theorem Covered.native (h : Covered t n) (o : Oracle) : OrdinaryHalt o t n := by
  induction h with
  | typed ct typ => exact native_halt ct typ allLAPP o
  | discard body ca ih => exact prepend_erased body.closed ca ih

theorem Covered.reported (h : Covered t n) (R : PortOrigin.SourceTableSemantics.Reader) :
    ∃ fs z, Trace (PortOrigin.SourceTableSemantics.Fires R t) fs (refInit allLAPP t) z ∧
      NoActivePair nativeSignature z.net ∧ fs.length ≤ n := by
  obtain ⟨fs,z,tr,stop,plain,cost⟩ := h.native (FixedReference.oracle false)
  exact ⟨fs,z,report_trace tr plain,stop,cost⟩

/-- Remove the proven source fragment from the remaining backwards-closure
obligation of any reader, including a partial one. -/
theorem expansion_iff (R : PortOrigin.SourceTableSemantics.Reader) :
    PortOrigin.ReachableSourceReference.ExpansionClosed R ↔
      ∀ {t u : Term}, t.Closed → (¬ ∃ n, Covered t n) → t.nextBeta = some u →
        PortOrigin.ReachableSourceReference.FrozenHalt R u → PortOrigin.ReachableSourceReference.FrozenHalt R t := by
  constructor
  · exact fun all_ _ _ ct _ step => all_ ct step
  · intro rest t u ct step next
    by_cases here : ∃ n, Covered t n
    · obtain ⟨n,h⟩ := here
      obtain ⟨fs,z,run,stop,_⟩ := h.reported R
      exact ⟨fs,z,run,(ReferenceCertificate.stopped_iff (FixedReference.oracle false) z).mpr
        ((ref_terminal_iff _ _).mpr stop)⟩
    · exact rest ct here step next

namespace VariableSpine

/-- `uses h n` applies variable `h` to `n` occurrences of the nearest binder. -/
def uses (h : Nat) : Nat → Term
  | 0 => .var h
  | n+1 => .app (uses h n) (.var 0)

def source (n : Nat) : Term := .lam (.lam (.app (.lam (uses 2 n)) (.var 0)))
def reduct (n : Nat) : Term := .lam (.lam (uses 1 n))

/-- Type of a head waiting for the specified number of atomic arguments. -/
def arrows : Nat → Ty → Ty
  | 0, b => b
  | n+1, b => arrows n (.arr .atom b)

private theorem count (h n i : Nat) : (lexicalSites i (uses h n)).length =
    (if h = i then 1 else 0) + (if i = 0 then n else 0) := by
  induction n with
  | zero => by_cases e : h = i <;> simp [uses,lexicalSites,e]
  | succ n ih =>
    by_cases e : i = 0 <;> by_cases v : h = i <;> simp_all [uses,lexicalSites]
    all_goals omega

private theorem typed_uses (proper : b ≠ .atom) (argType : ctx 0 = .atom)
    (head : ctx h = arrows n b) : Typed ctx (uses h n) b := by
  induction n generalizing b with
  | zero => exact (show ctx h = b from head) ▸ Typed.var
  | succ n ih =>
    exact Typed.app (ih (b := .arr .atom b) (by intro nope; cases nope) head)
      (argType ▸ Typed.var) proper

theorem typed (ctx : Nat → Ty) (n : Nat) :
    Typed ctx (source n) (.arr (arrows n .base) (.arr .atom .base)) := by
  apply Typed.lam
  · apply Typed.lam
    · apply Typed.app (a := .atom)
      · apply Typed.lam
        · exact typed_uses (by decide) rfl rfl
        · exact .inl rfl
      · exact Typed.var
      · decide
    · exact .inl rfl
  · right
    simp [lexicalSites,count]

private theorem scoped_uses (h n d : Nat) (lt : h < d) (pos : 0 < d) : (uses h n).Scoped d := by
  induction n with
  | zero => exact lt
  | succ _ ih => exact ⟨ih,pos⟩

theorem closed (n : Nat) : (source n).Closed :=
  ⟨scoped_uses 2 n 3 (by decide) (by decide),Nat.zero_lt_succ _⟩

private theorem substitute (n : Nat) : (uses 2 n).instantiate (.var 0) = uses 1 n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => Term.app t (.var 0)) ih

theorem step (n : Nat) : (source n).nextBeta = some (reduct n) := by
  change some (Term.lam (.lam ((uses 2 n).instantiate (.var 0)))) = _
  rw [substitute]
  rfl

private theorem normal (h n : Nat) : (uses h n).normal = true ∧ (uses h n).isLam = false := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨by simp only [uses,Term.normal,ih.1,ih.2]; rfl,rfl⟩

theorem normalizes (n : Nat) : (source n).NormalFormOf (reduct n) :=
  ⟨.step (Term.nextBeta_sound (step n)) (.refl _),(normal 1 n).1⟩

theorem nonaffine (many : 2 ≤ n) : ¬ (source n).Affine := by
  intro affine
  have atBinder : (lexicalSites 0 (uses 2 n)).length ≤ 1 := affine.1.1.1.2
  simp [count] at atBinder
  omega

theorem outside_head_fragment (n : Nat) : ¬ PortOrigin.ConservativeHeadAcceptance.Covered (source n) := by
  rintro ⟨t,k,_,nf,head⟩
  have underlying {b s work} (ctx : PortOrigin.ConservativeHeadAcceptance.Head b s work) (eq : s = source n) :
      b = source n := by
    cases ctx with
    | base => exact eq
    | identity => cases eq
    | discard => cases eq
  have empty := (Term.nextBeta_none_iff t).mpr nf
  rw [underlying head rfl,step] at empty
  contradiction

/-- The selected redex lies under two lambdas and substitutes one variable
for arbitrarily many uses of another. Every source reader admits the halt. -/
theorem halts (R : PortOrigin.SourceTableSemantics.Reader) (n : Nat) :
    (source n).nextBeta = some (reduct n) ∧ (source n).NormalFormOf (reduct n) ∧
      ∃ fs z, Trace (PortOrigin.SourceTableSemantics.Fires R (source n)) fs (refInit allLAPP (source n)) z ∧
        NoActivePair nativeSignature z.net ∧ fs.length ≤ 6 * (compileRoot allLAPP (source n)).nodes.length :=
  ⟨step n,normalizes n,reported_halt R allLAPP (closed n) (typed (fun _ => .atom) n)⟩

theorem with_erased_argument (R : PortOrigin.SourceTableSemantics.Reader) (n : Nat) (ca : a.Closed) :
    let t := PortOrigin.DiscardedSourceHistories.program (source n) a
    ∃ fs z, Trace (PortOrigin.SourceTableSemantics.Fires R t) fs (refInit allLAPP t) z ∧
      NoActivePair nativeSignature z.net ∧
      fs.length ≤ PortOrigin.DiscardedArgumentReference.overhead a + 6 * (compileRoot allLAPP (source n)).nodes.length :=
  (Covered.discard (Covered.typed (closed n) (typed (fun _ => .atom) n)) ca).reported R

end VariableSpine

end S8S10.FrozenExpansionTransfer
