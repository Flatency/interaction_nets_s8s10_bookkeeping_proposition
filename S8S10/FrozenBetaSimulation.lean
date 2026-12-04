import S8S10.FrozenBetaSimulationWires
import S8S10.FrozenExpansionTransfer
import S8S10.FrozenHeadWires

namespace S8S10.FrozenBetaSimulation

open Compiler (Builder emit bindTree bindTreeAux binderSinks outerUses lexicalSites)
open Schedule (Trace Steps)
open PortOrigin.ReachableSourceReference (FrozenHalt)
open PortOrigin.SourceTableSemantics (Reader Fires Justifies)

variable {Q : Type} {S : Interfaces Q}

def extend (ctx : Nat → Q) (a : Q) : Nat → Q
  | 0 => a
  | n+1 => ctx n

/-- Source-level premises only. The lambda and application constraints
check local interfaces; a variable used twice introduces a negative fan. -/
inductive Typed (S : Interfaces Q) : (Nat → Q) → Term → Q → Prop
  | var : Typed S ctx (.var i) (ctx i)
  | lam : Typed S (extend ctx (S.dom k)) body (S.cod k) →
      S.Lambda k → ((lexicalSites 0 body).length ≤ 1 ∨ 0 < S.neg (S.dom k)) →
      Typed S ctx (.lam body) k
  | app : Typed S ctx f k → Typed S ctx x (S.dom k) → S.Application k →
      Typed S ctx (.app f x) (S.cod k)

private abbrev Resident (S : Interfaces Q) := {c : Cell Q // c.Valid S}

private def tint (S : Interfaces Q) (pins : Nat → Q) (cells : Nat → Resident S) : Endpoint → Q :=
  color S pins (fun n => (cells n).val)

private def Below (limit : Nat) : Endpoint → Prop
  | .pin _ => True
  | .port n _ => n < limit

private structure Context (S : Interfaces Q) (pins : Nat → Q) (s : Builder) where
  cells : Nat → Resident S
  nodes : ∀ n t, (n,t) ∈ s.nodes → n < s.next ∧ (cells n).val.tag = t
  wires : ∀ e f, (e,f) ∈ s.wires → Below s.next e ∧ Below s.next f ∧ tint S pins cells e = tint S pins cells f

private def Context.At {s : Builder} (c : Context S pins s) (e : Endpoint) (k : Q) :=
  Below s.next e ∧ tint S pins c.cells e = k

private def Extends (c : Context S pins s) (d : Context S pins t) :=
  ∀ e k, c.At e k → d.At e k

private theorem Extends.trans (cd : Extends c d) (de : Extends d e) : Extends c e :=
  fun p k h => de p k (cd p k h)

private def insertCell (prior : Nat → Resident S) (n : Nat) (a : Resident S) (m : Nat) :=
  if m = n then a else prior m

private theorem keepAt {s : Builder} {pins : Nat → Q} {prior : Nat → Resident S} {u : Endpoint}
    (hu : Below s.next u) (hk : tint S pins prior u = k) (a : Resident S) :
    Below (s.next+1) u ∧ tint S pins (insertCell prior s.next a) u = k := by
  cases u with
  | pin => exact ⟨trivial,hk⟩
  | port n i =>
    change n < s.next at hu
    exact ⟨Nat.lt.step hu,by simpa [tint,color,insertCell,Nat.ne_of_lt hu] using hk⟩

private def Context.alloc {s : Builder} (c : Context S pins s) (a : Resident S) :
    Context S pins (s.cell a.val.tag) where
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
    obtain ⟨bu,eu⟩ := keepAt hu (rfl : tint S pins c.cells u = _) a
    obtain ⟨bv,ev⟩ := keepAt hv (rfl : tint S pins c.cells v = _) a
    exact ⟨bu,bv,eu.trans (h.trans ev.symm)⟩

private theorem Context.keep (c : Context S pins s) (a : Resident S) : Extends c (c.alloc a) :=
  fun _ _ h => keepAt h.1 h.2 a

private theorem Context.fresh {s : Builder} (c : Context S pins s) (a : Resident S) (k : Nat) :
    (c.alloc a).At (.port s.next k) (a.val.slot S k) :=
  ⟨Nat.lt_succ_self _,by simp [tint,color,Context.alloc,insertCell]⟩

private def Context.link (c : Context S pins s) (hu : c.At u k) (hv : c.At v k) :
    Context S pins (s.link u v) where
  cells := c.cells
  nodes := c.nodes
  wires := by
    intro x y mem
    rcases List.mem_cons.mp mem with eq | old
    · cases eq; exact ⟨hu.1,hv.1,hu.2.trans hv.2.symm⟩
    · exact c.wires _ _ old

private def Context.attach (c : Context S pins s) (a : Resident S) (slot : Nat)
    (sink : Endpoint) (ready : c.At sink (a.val.slot S slot)) :
    Context S pins ((s.cell a.val.tag).link sink (.port s.next slot)) :=
  (c.alloc a).link (c.keep a _ _ ready) (c.fresh a slot)

private theorem Context.attach_keep (c : Context S pins s) (a : Resident S) (slot sink)
    (ready : c.At sink (a.val.slot S slot)) : Extends c (c.attach a slot sink ready) :=
  c.keep a

private theorem Context.attach_fresh {s : Builder} (c : Context S pins s) (a : Resident S) (slot sink)
    (ready : c.At sink (a.val.slot S slot)) (k) :
    (c.attach a slot sink ready).At (.port s.next k) (a.val.slot S k) := c.fresh a k


private def eraser (S : Interfaces Q) (v : Q) : Resident S := ⟨.erase false v,trivial⟩
private def fork (S : Interfaces Q) (v : Q) (yes : 0 < S.neg v) : Resident S := ⟨.fan false v,yes⟩

private theorem bindAny (fuel : Nat) (s : Builder) (src : Endpoint) (uses : List Endpoint)
    (fits : uses.length ≤ fuel) (yes : 0 < S.neg v) (c : Context S pins s) (hs : c.At src v)
    (hu : ∀ e ∈ uses, c.At e v) :
    ∃ d : Context S pins (bindTreeAux fuel s src uses fits), Extends c d := by
  induction fuel,s,src,uses,fits using bindTreeAux.induct with
  | case1 fuel _ _ _ =>
    cases fuel <;> exact ⟨c.attach (eraser S v) 0 _ hs,c.attach_keep (eraser S v) 0 _ hs⟩
  | case2 fuel _ _ z _ =>
    cases fuel <;> exact ⟨c.link hs (hu z (by simp)),fun _ _ h => h⟩
  | case3 _ st src x y more _ xs mid n _ _ _ _ left right =>
    let f := fork S v yes
    let next := c.attach f 0 _ hs
    have keep := c.attach_keep f 0 _ hs
    obtain ⟨l,cl⟩ := left next (c.attach_fresh f 0 _ hs 1)
      (fun e he => keep _ _ (hu e (List.mem_of_mem_take he)))
    obtain ⟨d,ld⟩ := right l (cl _ _ (c.attach_fresh f 0 _ hs 2))
      (fun e he => cl _ _ (keep _ _ (hu e (List.mem_of_mem_drop he))))
    exact ⟨d,keep.trans (cl.trans ld)⟩

private theorem bindTyped (uses : List Endpoint) (c : Context S pins s) (hs : c.At src v)
    (hu : ∀ e ∈ uses, c.At e v) (usage : uses.length ≤ 1 ∨ 0 < S.neg v) :
    ∃ d : Context S pins (bindTree s src uses), Extends c d := by
  rcases usage with few | many
  · cases uses with
    | nil => exact ⟨c.attach (eraser S v) 0 _ hs,c.attach_keep (eraser S v) 0 _ hs⟩
    | cons x rest =>
      cases rest with
      | nil => exact ⟨c.link hs (hu x (by simp)),fun _ _ h => h⟩
      | cons => simp at few
  · exact bindAny _ s src uses (Nat.le_refl _) many c hs hu

private theorem binderCount (b : Term) (A : Placement) (path sink s) :
    (binderSinks (emit A path sink s b).2).length = (lexicalSites 0 b).length := by
  rw [← Compiler.binder_locations b A path sink s, ← Compiler.location_paths b A path sink s 0]
  simp

private theorem compile_typed (typed : Typed S ctx t τ) (A : Placement)
    (path : List Branch) (sink : Endpoint) (s : Builder) (c : Context S pins s)
    (ready : c.At sink τ) :
    let out := emit A path sink s t
    ∃ d : Context S pins out.1, Extends c d ∧ ∀ u ∈ out.2, d.At u.2 (ctx u.1) := by
  induction typed generalizing path sink s with
  | var => exact ⟨c,fun _ _ h => h,fun _ h => List.mem_singleton.mp h ▸ ready⟩
  | @lam ctx k b _ valid usage ih =>
    let cell : Resident S := ⟨.lam k,valid⟩
    let st := (s.cell .lam).link sink (.port s.next 0)
    let body := emit A (path ++ [.body]) (.port s.next 2) st b
    let fresh := c.attach cell 0 sink ready
    obtain ⟨d,cd,vars⟩ := ih (path ++ [.body]) (.port s.next 2) st fresh (c.attach_fresh cell 0 sink ready 2)
    have inner : ∀ e ∈ binderSinks body.2, d.At e (S.dom k) := by
      intro e m
      obtain ⟨⟨i,v⟩,m,eq⟩ := List.mem_filterMap.mp m
      cases i with
      | zero => cases eq; exact vars _ m
      | succ => cases eq
    have ok : (binderSinks body.2).length ≤ 1 ∨ 0 < S.neg (S.dom k) := usage.imp (fun h => (binderCount ..) ▸ h) id
    obtain ⟨last,dl⟩ := bindTyped _ d (cd _ _ (c.attach_fresh cell 0 sink ready 1)) inner ok
    refine ⟨last,(c.attach_keep cell 0 sink ready).trans (cd.trans dl),?_⟩
    intro u m
    obtain ⟨⟨i,v⟩,mem,eq⟩ := List.mem_filterMap.mp m
    cases i with
    | zero => cases eq
    | succ i => cases eq; exact dl _ _ (vars (i+1,v) mem)
  | @app ctx f k x _ _ valid ihf ihx =>
    let placed := A path
    let cell : Resident S := ⟨.app (!placed) k,valid⟩
    let outSlot := if placed then 2 else 0
    let fnSlot := if placed then 0 else 2
    have outKind : cell.val.slot S outSlot = S.cod k := by cases h : placed <;> simp [cell,outSlot,h,Cell.slot]
    have fnKind : cell.val.slot S fnSlot = k := by cases h : placed <;> simp [cell,fnSlot,h,Cell.slot]
    have argKind : cell.val.slot S 1 = S.dom k := by cases h : placed <;> simp [cell,h,Cell.slot]
    have tag : cell.val.tag = (if placed then .app else .lapp) := by cases h : placed <;> simp [cell,h,Cell.tag]
    have rdy : c.At sink (cell.val.slot S outSlot) := outKind ▸ ready
    let st := (s.cell cell.val.tag).link sink (.port s.next outSlot)
    let fresh := c.attach cell outSlot sink rdy
    let fn := emit A (path ++ [.fn]) (.port s.next fnSlot) st f
    let arg := emit A (path ++ [.arg]) (.port s.next 1) fn.1 x
    obtain ⟨d,cd,fu⟩ := ihf (path ++ [.fn]) (.port s.next fnSlot) st fresh
      (fnKind ▸ c.attach_fresh cell outSlot sink rdy fnSlot)
    obtain ⟨last,dl,xu⟩ := ihx (path ++ [.arg]) (.port s.next 1) fn.1 d
      (cd _ _ (argKind ▸ c.attach_fresh cell outSlot sink rdy 1))
    have done_ : ∃ z : Context S pins arg.1, Extends c z ∧ ∀ u ∈ fn.2 ++ arg.2, z.At u.2 (ctx u.1) :=
      ⟨last,(c.attach_keep cell outSlot sink rdy).trans (cd.trans dl),fun u mem =>
        (List.mem_append.mp mem).elim (fun h => dl _ _ (fu _ h)) (fun h => xu _ h)⟩
    simp only [emit]
    rw [show (if A path then Tag.app else .lapp) = cell.val.tag from tag.symm]
    exact done_

private def seed : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩

private def initial (S : Interfaces Q) (k : Q) : Context S (fun _ => k) seed where
  cells := fun _ => ⟨.wave false k,trivial⟩
  nodes := by
    intro n a mem
    cases List.mem_singleton.mp mem
    exact ⟨by decide,rfl⟩
  wires := by
    intro e f mem
    cases List.mem_singleton.mp mem
    exact ⟨trivial,Nat.zero_lt_one,rfl⟩

theorem compiled (A : Placement) (typed : Typed S ctx t τ) :
    ∃ d, Painted S (compileRoot A t) (fun _ => τ) d := by
  obtain ⟨d,_,_⟩ := compile_typed typed A [] (.port 0 0) seed (initial S τ) ⟨Nat.zero_lt_one,rfl⟩
  exact ⟨fun i => (d.cells i).val,fun n g mem => ⟨(d.nodes n g (List.mem_reverse.mp mem)).2,(d.cells n).property⟩,
    fun e f mem => (d.wires e f (List.mem_reverse.mp mem)).2.2⟩


/-- A local source obligation at a fixed starting state. The reader must
justify ANN at each live fan/fan pair exposed by an ANN continuation.
The preceding history may already contain any number of COMM decisions. -/
def SupportsAnn (R : Reader) (t : Term) (r : RefState) : Prop :=
  ∀ {k u i j}, Steps (RefStep ann) k r u → PortOrigin.HistoryOracle.LiveFan u i j →
    Justifies R t u i j true

private theorem reported_trace (supports : SupportsAnn R t r) (pre : Steps (RefStep ann) k r s)
    (run : Trace (RefFire ann) fs s u) : Trace (Fires R t) fs s u := by
  induction run generalizing k with
  | nil => exact .nil
  | cons edge _ ih =>
    refine .cons (PortOrigin.SourceTableSemantics.of_justified edge ?_) (ih (pre.snoc ⟨_,edge⟩))
    intro d hit
    cases d with
    | false => exact (ann_clean edge hit).elim
    | true => exact supports pre (PortOrigin.SourcePrefixReplay.fan_active edge hit)

/-- A suffix with no COMM can contain many real lambda, APP and LAPP copies.
Their combined count is bounded by the credit on its initial fan nodes. -/
theorem length_of_no_comm (wf : r.net.WellFormed nativeSignature boundary) (phase : DemandPhase.Coloring r.net)
    (paint : Painted S r.net pins cells) (run : Trace (RefFire o) fs r u)
    (quiet : ∀ f ∈ fs, f.action.pairing ≠ some false) :
    fs.length ≤ 6 * r.net.nodes.length + 11 * budget S cells r.net.nodes := by
  obtain ⟨d,_,bound⟩ := trace wf paint run
  have copyBound := bound quiet
  obtain ⟨_,cost⟩ := AffinePotential.along run phase (ReachableNodeIds.of_wellFormed wf) (ReachableSlots.of_wf wf)
  have initial := AffinePotential.potential_le phase
  omega

/-- Construct a finite ANN continuation first. Only the source reports at
the contacts of this chosen, computable continuation are required to replay
it. The incoming source trace may contain COMM. -/
theorem finite_reports (ct : t.Closed) (typ : Typed S ctx t τ)
    (pre : Trace (Fires R t) fs (refInit A t) r) :
    ∃ b z gs, ReferenceDriver.finish? ann b r = some z ∧ Trace (RefFire ann) gs r z ∧
      NoActivePair nativeSignature z.net ∧ gs.length ≤ b ∧
      (PortOrigin.SourceTableSemantics.Explained R t r gs →
        Trace (Fires R t) (fs ++ gs) (refInit A t) z) := by
  obtain ⟨o,raw⟩ := PortOrigin.FiniteNativeReplay.fixed pre
  obtain ⟨cells,first⟩ := compiled A typ
  have wf := compileRoot_wellFormed A t ct
  obtain ⟨d,paint,_⟩ := trace wf first raw
  obtain ⟨phase⟩ := DemandPhase.colored_steps raw.steps (DemandPhase.compiled A ct)
    (ReachableNodeIds.of_wellFormed wf) (ReachableSlots.of_wf wf)
  have here := FixedReference.wellFormed_trace wf raw
  let b := 6 * r.net.nodes.length + 11 * budget S d r.net.nodes
  have bound {k u} (run : Steps (RefStep ann) k r u) : k ≤ b := by
    obtain ⟨gs,path,len⟩ := run.labels
    exact len ▸ length_of_no_comm here phase paint path (ann_trace_clean path)
  obtain ⟨z,found⟩ := ReferenceDriver.finish_of_bound (o := ann) (r := r) (fun _ _ => bound)
  obtain ⟨⟨n,small,steps⟩,stop⟩ := ReferenceDriver.sound found
  obtain ⟨gs,path,len⟩ := steps.labels
  exact ⟨b,z,gs,found,path,(ref_terminal_iff ann z).mp stop,len.symm ▸ small,
    fun hits => pre.append (PortOrigin.SourceTableSemantics.realize path hits)⟩

/-- Associate a finite budget with each native checkpoint. The supplied
prefix can have arbitrary fan choices. If the source admits the subsequent
ANN meetings, the constructed suffix clears the entire actual graph. -/
theorem after_prefix (ct : t.Closed) (typ : Typed S ctx t τ)
    (pre : Trace (Fires R t) fs (refInit A t) r) :
    ∃ b, SupportsAnn R t r → ∃ gs z, Trace (Fires R t) gs r z ∧ NoActivePair nativeSignature z.net ∧
      gs.length ≤ b ∧ Trace (Fires R t) (fs ++ gs) (refInit A t) z := by
  obtain ⟨b,z,gs,_,path,stop,le,_⟩ := finite_reports ct typ pre
  refine ⟨b,fun supports => ?_⟩
  have tail := reported_trace supports .nil path
  exact ⟨gs,z,tail,stop,le,pre.append tail⟩

theorem halts (ct : t.Closed) (typ : Typed S ctx t τ) (supports : SupportsAnn R t (refInit A t)) :
    ∃ fs z, Trace (Fires R t) fs (refInit A t) z ∧ NoActivePair nativeSignature z.net := by
  obtain ⟨_,resume⟩ := after_prefix (R := R) ct typ (.nil (s := refInit A t))
  obtain ⟨fs,z,path,stop,_,_⟩ := resume supports
  exact ⟨fs,z,path,stop⟩

/-- With disjoint positive and negative fan interfaces all source readers
admit the completion. The exclusion holds at every reached checkpoint. -/
theorem separated (ct : t.Closed) (typ : Typed S ctx t τ) (apart : ∀ k, S.pos k = 0 ∨ S.neg k = 0)
    (pre : Trace (Fires R t) fs (refInit A t) r) : SupportsAnn R t r := by
  obtain ⟨_,raw⟩ := PortOrigin.FiniteNativeReplay.fixed pre
  obtain ⟨cells,first⟩ := compiled A typ
  have wf := compileRoot_wellFormed A t ct
  obtain ⟨d,here,_⟩ := trace wf first raw
  intro _ _ i j later live
  obtain ⟨_,tr,_⟩ := later.labels
  obtain ⟨_,last,_⟩ := trace (FixedReference.wellFormed_trace wf raw) here tr
  exact (last.no_meeting apart live).elim

theorem expansion (ct : t.Closed) (typ : Typed S ctx t τ) (_edge : t.nextBeta = some u)
    (supports : SupportsAnn R t (refInit allLAPP t)) : FrozenHalt R u → FrozenHalt R t := by
  intro _
  obtain ⟨fs,z,tr,halt⟩ := halts ct typ supports
  exact ⟨fs,z,tr,(ReferenceCertificate.stopped_iff ann z).mpr ((ref_terminal_iff ann z).mpr halt)⟩

private theorem quiet (wf : r.net.WellFormed nativeSignature boundary) (paint : Painted S r.net pins cells)
    (apart : ∀ k, S.pos k = 0 ∨ S.neg k = 0) (run : Trace (RefFire o) fs r z) :
    ∀ f ∈ fs, f.action.pairing = none := by
  induction run generalizing cells with
  | nil => simp
  | cons edge _ ih =>
    obtain ⟨d,next,_⟩ := fire wf paint edge
    intro frame inside
    rcases List.mem_cons.mp inside with rfl | later
    · cases bit : frame.action.pairing with
      | none => rfl
      | some _ => exact (paint.no_meeting apart (PortOrigin.SourcePrefixReplay.fan_active edge bit)).elim
    · exact ih (edge.wellFormed wf) next frame later

/-- Under disjoint fan polarities, *every* raw schedule has the same finite
upper bound. The stopped witness is independent of fan choices. -/
theorem ordinary_separated (ct : t.Closed) (typ : Typed S ctx t τ) (apart : ∀ k, S.pos k = 0 ∨ S.neg k = 0) :
    ∃ b, (∀ o {fs z}, Trace (RefFire o) fs (refInit allLAPP t) z → fs.length ≤ b) ∧
      ∀ o, FrozenExpansionTransfer.OrdinaryHalt o t b := by
  obtain ⟨cells,paint⟩ := compiled allLAPP typ
  have wf := compileRoot_wellFormed allLAPP t ct
  obtain ⟨phase⟩ := DemandPhase.compiled allLAPP ct
  let b := 6 * (refInit allLAPP t).net.nodes.length + 11 * budget S cells (refInit allLAPP t).net.nodes
  have bounded (o : Oracle) {fs z} (run : Trace (RefFire o) fs (refInit allLAPP t) z) : fs.length ≤ b :=
    length_of_no_comm wf phase paint run (fun f mem => by rw [quiet wf paint apart run f mem]; decide)
  refine ⟨b,bounded,fun o => ?_⟩
  have bound {k z} (p : Steps (RefStep o) k (refInit allLAPP t) z) : k ≤ b := by
    obtain ⟨fs,run,len⟩ := p.labels
    exact len ▸ bounded o run
  obtain ⟨z,found⟩ := ReferenceDriver.finish_of_bound (o := o) (r := refInit allLAPP t) (fun _ _ => bound)
  obtain ⟨⟨k,_,steps⟩,stop⟩ := ReferenceDriver.sound found
  obtain ⟨fs,tr,_⟩ := steps.labels
  exact ⟨fs,z,tr,(ref_terminal_iff o z).mp stop,quiet wf paint apart tr,bounded o tr⟩

namespace HeadCopy

open Compiler.BinderUsePartition (layout Tree)
open FrozenHeadBeta (source initial afterBeta base rotationEvent betaEvent)

private theorem binder_principal (s : Builder) (p : Endpoint) (xs : List Endpoint) (many : 2 ≤ xs.length) :
    ∃ j, (j,.dupNeg) ∈ (bindTree s p xs).nodes ∧ (p,.port j 0) ∈ (bindTree s p xs).wires := by
  have build := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) s p xs
  simp only [List.map_id] at build
  obtain ⟨_,ns,ws⟩ := build
  have leaves := (Compiler.BinderUsePartition.layout_spec s.next xs).1
  cases shape : layout s.next xs with
  | erase j =>
    rw [shape] at leaves
    change [] = xs at leaves
    simp [← leaves] at many
  | leaf x =>
    rw [shape] at leaves
    change [x] = xs at leaves
    simp [← leaves] at many
  | fork j l r =>
    refine ⟨j,?_,?_⟩
    · rw [ns,shape]
      simp [Tree.nodes]
    · rw [ws,shape]
      simp [Tree.wires]

private structure Junction (g : Net Tag) (i j : Nat) : Prop where
  operand : (i,.lam) ∈ g.nodes
  fork : (j,.dupNeg) ∈ g.nodes
  argument : g.HasWire (.port 1 1) (.port i 0)
  binder : g.HasWire (.port 2 1) (.port j 0)
  owner : (2,.lam) ∈ g.nodes
  fn : g.HasWire (.port 1 2) (.port 2 0)

private theorem junction (b v : Term) (many : 2 ≤ (lexicalSites 0 b).length) :
    ∃ i j, Junction (FrozenHeadBeta.initial b (.lam v)).net i j := by
  let start : Builder := ⟨3,[(2,.lam),(1,.lapp),(0,.nfrcNeg)],
    [(.port 1 2,.port 2 0),(.port 0 0,.port 1 0),(.pin 0,.port 0 1)]⟩
  let body := emit allLAPP [.fn,.body] (.port 2 2) start b
  let bound := bindTree body.1 (.port 2 1) (binderSinks body.2)
  let operand := (bound.cell .lam).link (.port 1 1) (.port bound.next 0)
  let inner := emit allLAPP [.arg,.body] (.port bound.next 2) operand v
  let output := bindTree inner.1 (.port bound.next 1) (binderSinks inner.2)
  have count : (binderSinks body.2).length = (lexicalSites 0 b).length := binderCount ..
  obtain ⟨j,tag,wire⟩ := binder_principal body.1 (.port 2 1) (binderSinks body.2) (count ▸ many)
  have bodyExt := Compiler.CompiledForks.emit_extends allLAPP [.fn,.body] (.port 2 2) start b
  have bindExt := Compiler.CompiledForks.bind_extends body.1 (.port 2 1) (binderSinks body.2)
  have innerExt := Compiler.CompiledForks.emit_extends allLAPP [.arg,.body] (.port bound.next 2) operand v
  have endExt := Compiler.CompiledForks.bind_extends inner.1 (.port bound.next 1) (binderSinks inner.2)
  have node {n} (h : n ∈ operand.nodes) : n ∈ output.nodes := endExt.nodes (innerExt.nodes h)
  have link {w} (h : w ∈ operand.wires) : w ∈ output.wires := endExt.wires (innerExt.wires h)
  change ∃ i j, Junction ⟨output.nodes.reverse,output.wires.reverse⟩ i j
  refine ⟨bound.next,j,List.mem_reverse.mpr (node List.mem_cons_self),
    List.mem_reverse.mpr (node (List.mem_cons_of_mem _ tag)),
    Or.inl (List.mem_reverse.mpr (link List.mem_cons_self)),
    Or.inl (List.mem_reverse.mpr (link (List.mem_cons_of_mem _ wire))),
    List.mem_reverse.mpr (node (List.mem_cons_of_mem _ (bindExt.nodes (bodyExt.nodes ?_)))),
    Or.inl (List.mem_reverse.mpr (link (List.mem_cons_of_mem _ (bindExt.wires (bodyExt.wires ?_)))))⟩
  all_goals decide

private theorem retained (old : (i,a) ∈ (FrozenHeadBeta.initial b x).net.nodes) (low : 3 ≤ i) :
    (i,a) ∈ (afterBeta b x).net.nodes := by
  have hi : i < base b x := (FrozenHeadBeta.initial b x).net.lt_nextId_of_mem old
  exact contract_retains_node (contract_retains_node old (by omega) (by omega))
    (by omega) (by omega)

/-- In the physical beta residual the principal of the arbitrary lambda
operand faces the principal of the original binder's root duplicator. -/
theorem active (ct : (source b (.lam v)).Closed) (many : 2 ≤ (lexicalSites 0 b).length) :
    ∃ i j, ActiveAt nativeSignature (afterBeta b (.lam v)).net i j .lam .dupNeg := by
  obtain ⟨i,j,seen⟩ := junction b v many
  have wf := compileRoot_wellFormed allLAPP _ ct
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have first := FrozenHeadBeta.rotation_active b (.lam v)
  have il : i ≠ 0 := by rintro rfl; cases reg.tag_eq seen.operand first.2.2.1
  have ia : i ≠ 1 := by rintro rfl; cases reg.tag_eq seen.operand first.2.1
  have ib : i ≠ 2 := by
    rintro rfl
    cases unique_mate reg.unique seen.argument.symm seen.fn.symm
  have jl : j ≠ 0 := by rintro rfl; cases reg.tag_eq seen.fork first.2.2.1
  have ja : j ≠ 1 := by rintro rfl; cases reg.tag_eq seen.fork first.2.1
  have jb : j ≠ 2 := by rintro rfl; cases reg.tag_eq seen.fork seen.owner
  have distinct : i ≠ j := by rintro rfl; cases reg.tag_eq seen.operand seen.fork
  refine ⟨i,j,distinct,retained seen.operand (by omega),retained seen.fork (by omega),rfl,rfl,?_⟩
  apply (FrozenHeadWires.wire_iff ct ..).mpr
  refine ⟨fun eq => distinct (Endpoint.port.inj eq).1,?_⟩
  intro c arg mono
  have aw := WireObservation.Monochrome.across mono seen.argument
  have bw := WireObservation.Monochrome.across mono seen.binder
  simp [FrozenHeadWires.pull,il,ia,ib,jl,ja,jb] at aw bw
  exact aw.symm.trans bw

/-- Three actual source-reported firings for an arbitrary duplicated lambda
operand. None needs a fan/fan answer. This prefix also applies to diverging
operands and bodies. -/
theorem reported (R : Reader) (ct : (source b (.lam v)).Closed) (many : 2 ≤ (lexicalSites 0 b).length) :
    ∃ f z, f.action = actionOf .lam .dupNeg false ∧
      Trace (Fires R (source b (.lam v))) [rotationEvent b (.lam v),betaEvent b (.lam v),f]
        (FrozenHeadBeta.initial b (.lam v)) z := by
  obtain ⟨i,j,live⟩ := active ct many
  obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .lam .dupNeg rfl rfl true)
  have copy := @RefFire.fire ann _ i j .lam .dupNeg rhs live rule
  obtain ⟨one,two⟩ := FrozenHeadBeta.two_firings ann ct
  refine ⟨_,_,rfl,.cons (PortOrigin.SourceTableSemantics.of_justified one ?_)
    (.cons (PortOrigin.SourceTableSemantics.of_justified two ?_)
      (.cons (PortOrigin.SourceTableSemantics.of_justified copy ?_) .nil))⟩
  all_goals intro bit impossible; cases impossible

end HeadCopy

namespace LambdaSpine

/-- Left-associated application of the same argument to an arbitrary head. -/
def many : Nat → Term → Term → Term
  | 0, f, _ => f
  | n+1, f, x => many n (.app f x) x

private theorem count_many (n i : Nat) (f x : Term) :
    (lexicalSites i (many n f x)).length =
      (lexicalSites i f).length + n * (lexicalSites i x).length := by
  induction n generalizing f with
  | zero => simp [many]
  | succ n ih =>
    simp only [many,ih,lexicalSites,List.length_append,List.length_map,Nat.succ_mul]
    omega

private theorem scoped_many (n : Nat) (hf : f.Scoped d) (hx : x.Scoped d) :
    (many n f x).Scoped d := by
  induction n generalizing f with
  | zero => exact hf
  | succ _ ih => exact ih ⟨hf,hx⟩

private theorem subst_many (n : Nat) (f x : Term) (σ : Nat → Term) :
    (many n f x).substitute σ = many n (f.substitute σ) (x.substitute σ) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (.app f x)

private theorem normal_many (n : Nat) (f x : Term) (fnorm : f.normal = true)
    (neutral : f.isLam = false) (xnorm : x.normal = true) : (many n f x).normal = true := by
  induction n generalizing f with
  | zero => exact fnorm
  | succ n ih =>
    exact ih (.app f x) (by simp only [Term.normal,neutral,fnorm,xnorm]; rfl) rfl

/-- The selected beta substitutes the operand for every occurrence of v
in λg. g v … v. -/
def wrapper (n : Nat) (operand : Term) : Term :=
  .app (.lam (.lam (many n (.var 0) (.var 1)))) operand

def result (n : Nat) (operand : Term) : Term :=
  .lam (many n (.var 0) (operand.rename Nat.succ))

theorem step (n : Nat) (v : Term) : (wrapper n v).nextBeta = some (result n v) := by
  change some (Term.lam ((many n (.var 0) (.var 1)).substitute _)) = _
  rw [subst_many]
  rfl

private theorem wrapper_scoped (n : Nat) (_ : v.Scoped d) : (wrapper n v).Scoped d :=
  ⟨scoped_many n (Nat.zero_lt_succ _) (by change 1 < d+1+1; omega),‹_›⟩

inductive Mode | captured | closedData
inductive Name
  | obj | inner | f₀ | f₁ | x | y
  | root (arity : Nat) | box (arity : Nat) | resident (arity : Nat) | spine (arity : Nat)

private def dom (m : Mode) : Name → Name
  | .obj => match m with | .captured => .x | .closedData => .f₀
  | .inner | .f₀ | .f₁ => .x
  | .root _ => .y
  | .box _ | .spine (_+1) => .obj
  | .resident n => .spine n
  | _ => .x

private def cod (m : Mode) : Name → Name
  | .obj => match m with | .captured => .y | .closedData => .inner
  | .inner | .f₁ => .y
  | .f₀ => .f₁
  | .root n | .box n => .resident n
  | .resident _ => .spine 0
  | .spine (n+1) => .spine n
  | _ => .y

private def positive : Mode → Name → Nat
  | .captured, .x => 1
  | .closedData, .x | .closedData, .y => 1
  | .closedData, .f₀ => 5
  | .closedData, .f₁ => 3
  | _, _ => 0

private def negative : Mode → Name → Nat
  | .captured, .obj => 3
  | .captured, .y => 1
  | .closedData, .x | .closedData, .f₀ => 1
  | .closedData, .f₁ => 3
  | .closedData, .y => 5
  | .closedData, .inner => 7
  | .closedData, .obj => 13
  | _, _ => 0

def scheme (m : Mode) : Interfaces Name := ⟨dom m,cod m,positive m,negative m⟩

private theorem spine_app (m : Mode) (n : Nat) : (scheme m).Application (.spine (n+1)) := by
  cases m <;> simp [scheme,Interfaces.Application,Split,positive,negative,dom,cod]

private theorem typed_many (m : Mode) (n : Nat) (hf : Typed (scheme m) ctx f (.spine n))
    (hx : Typed (scheme m) ctx x .obj) : Typed (scheme m) ctx (many n f x) (.spine 0) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih (Typed.app hf hx (spine_app m n))

private theorem wrapper_typed (m : Mode) (n : Nat) (hv : Typed (scheme m) ctx v .obj) :
    Typed (scheme m) ctx (wrapper n v) (.resident n) := by
  refine Typed.app (S := scheme m) (k := Name.box n) ?_ hv ?_
  · apply Typed.lam
    · apply Typed.lam
      · exact typed_many m n Typed.var Typed.var
      · cases m <;> simp [scheme,Interfaces.Lambda,Split,positive,negative,dom,cod]
      · left
        simp [lexicalSites,count_many]
    · cases m <;> simp [scheme,Interfaces.Lambda,Split,negative]
    · right
      cases m <;> simp [scheme,negative,dom]
  · cases m <;> simp [scheme,Interfaces.Application,Split,positive,negative,dom,cod]

/-- A closed program copies λz.y below a surrounding λy. Both the use count
and the number of copies in its beta contractum are unbounded. -/
def captured (n : Nat) : Term := .lam (wrapper n (.lam (.var 1)))

def capturedResult (n : Nat) : Term := .lam (result n (.lam (.var 1)))

theorem captured_step (n : Nat) : (captured n).nextBeta = some (capturedResult n) := by
  unfold captured capturedResult
  change (wrapper n (.lam (.var 1))).nextBeta.map Term.lam = _
  rw [step]
  rfl

theorem captured_normalizes (n : Nat) : (captured n).NormalFormOf (capturedResult n) :=
  ⟨.step (Term.nextBeta_sound (captured_step n)) (.refl _),
    normal_many n (.var 0) (.lam (.var 2)) rfl rfl rfl⟩

theorem captured_closed (n : Nat) : (captured n).Closed :=
  wrapper_scoped n (v := .lam (.var 1)) (by decide : 1 < 2)

theorem captured_typed (n : Nat) (ctx : Nat → Name) :
    Typed (scheme .captured) ctx (captured n) (.root n) := by
  apply Typed.lam
  · apply wrapper_typed
    apply Typed.lam
    · exact Typed.var
    · simp [scheme,Interfaces.Lambda,Split,positive,negative,dom,cod]
    · exact .inl (by decide)
  · simp [scheme,Interfaces.Lambda,Split,negative]
  · exact .inr (by simp [scheme,negative,dom])

theorem captured_apart (k : Name) :
    (scheme .captured).pos k = 0 ∨ (scheme .captured).neg k = 0 := by
  cases k <;> simp [scheme,positive,negative]

/-- For every source reader and at every reachable checkpoint the remaining
native work finishes. No fan-pair report is needed anywhere in this family. -/
theorem captured_resume (n : Nat) (pre : Trace (Fires R (captured n)) fs (refInit A (captured n)) r) :
    ∃ gs z, Trace (Fires R (captured n)) gs r z ∧ NoActivePair nativeSignature z.net ∧
      Trace (Fires R (captured n)) (fs ++ gs) (refInit A (captured n)) z := by
  have ty := captured_typed n (fun _ => .x)
  have ct := captured_closed n
  obtain ⟨_,resume⟩ := after_prefix ct ty pre
  obtain ⟨gs,z,tr,stop,_,joined⟩ := resume (separated ct ty captured_apart pre)
  exact ⟨gs,z,tr,stop,joined⟩

theorem captured_halts (R : Reader) (n : Nat) : FrozenHalt R (captured n) := by
  have ty := captured_typed n (fun _ => .x)
  have ct := captured_closed n
  obtain ⟨fs,z,tr,stop⟩ := halts (R := R) (A := allLAPP) ct ty (separated ct ty captured_apart .nil)
  exact ⟨fs,z,tr,(ReferenceCertificate.stopped_iff ann z).mpr ((ref_terminal_iff ann z).mpr stop)⟩

/-- A nonaffine closed lambda, λf.λx.f x x. -/
def closedValue : Term := .lam (.lam (.app (.app (.var 1) (.var 0)) (.var 0)))

def closedData (n : Nat) : Term := wrapper n closedValue

theorem closedValue_nonaffine : ¬ closedValue.Affine := by simp [closedValue,Term.Affine,lexicalSites]

private theorem value_typed (ctx : Nat → Name) : Typed (scheme .closedData) ctx closedValue .obj := by
  apply Typed.lam
  · apply Typed.lam
    · refine Typed.app (S := scheme .closedData) (k := Name.f₁) ?_ Typed.var ?_
      · exact Typed.app (S := scheme .closedData) (k := Name.f₀) Typed.var Typed.var
          (by simp [scheme,Interfaces.Application,Split,positive,negative,dom,cod])
      · simp [scheme,Interfaces.Application,Split,positive,negative,dom,cod]
    · simp [scheme,Interfaces.Lambda,Split,positive,negative,dom,cod]
    · exact .inr (by simp [scheme,negative,dom,cod])
  · simp [scheme,Interfaces.Lambda,Split,positive,negative,dom,cod]
  · exact .inr (by simp [scheme,negative,dom])

theorem closedData_step (n : Nat) : (closedData n).nextBeta = some (result n closedValue) := step n _

theorem closedData_normalizes (n : Nat) : (closedData n).NormalFormOf (result n closedValue) :=
  ⟨.step (Term.nextBeta_sound (closedData_step n)) (.refl _),
    normal_many n (.var 0) closedValue rfl rfl rfl⟩

/-- The unbounded closed-operand family permits both fan polarities. Its
completion is source-reported when the actual later ANN meetings are justified. -/
theorem closedData_halts (R : Reader) (n : Nat)
    (support : SupportsAnn R (closedData n) (refInit allLAPP (closedData n))) : FrozenHalt R (closedData n) := by
  have ct : (closedData n).Closed := wrapper_scoped n (by simp [closedValue,Term.Closed,Term.Scoped] : closedValue.Closed)
  have ty := wrapper_typed .closedData n (value_typed (fun _ => .x))
  obtain ⟨fs,z,tr,stop⟩ := halts ct ty support
  exact ⟨fs,z,tr,(ReferenceCertificate.stopped_iff ann z).mpr ((ref_terminal_iff ann z).mpr stop)⟩


/-- In the earlier fragment a lambda operand cannot supply the unrestricted
atomic binder. This inversion applies to any lambda operand at this wrapper. -/
theorem outside_old_type (n : Nat) (several : 2 ≤ n) (body : Term)
    (ctx : Nat → FrozenExpansionTransfer.Ty) (k : FrozenExpansionTransfer.Ty) :
    ¬ FrozenExpansionTransfer.Typed ctx (wrapper n (.lam body)) k := by
  intro t
  cases t with
  | app funTy argTy _ =>
    cases funTy with
    | lam _ usage =>
      rcases usage with atom | once
      · cases argTy
        cases atom
      · simp [lexicalSites,count_many] at once
        omega

theorem captured_outside_previous (n : Nat) (several : 2 ≤ n) (bound : Nat) :
    ¬ FrozenExpansionTransfer.Covered (captured n) bound := by
  intro cover
  cases cover with
  | typed _ typ =>
    cases typ with
    | lam inside _ => exact outside_old_type n several _ _ _ inside


def outerFrames (n : Nat) (copy : Frame) :=
  let body := Term.lam (many n (.var 0) (.var 1))
  [FrozenHeadBeta.rotationEvent body closedValue,FrozenHeadBeta.betaEvent body closedValue,copy]

/-- Real source-reported prefix for the closed nonaffine operand, followed
by a finite computed raw suffix. Validation of the finite contact list
suffices to realize that particular completion with the given reader. -/
theorem closedData_copy_and_finish (R : Reader) (n : Nat) (several : 2 ≤ n) :
    ∃ f r fuel z gs, f.action = actionOf .lam .dupNeg false ∧
      Trace (Fires R (closedData n))
        (outerFrames n f) (refInit allLAPP (closedData n)) r ∧
      ReferenceDriver.finish? ann fuel r = some z ∧ Trace (RefFire ann) gs r z ∧ NoActivePair nativeSignature z.net ∧
      (PortOrigin.SourceTableSemantics.Explained R (closedData n) r gs →
        Trace (Fires R (closedData n))
          ((outerFrames n f) ++ gs) (refInit allLAPP (closedData n)) z) := by
  have ct : (closedData n).Closed := wrapper_scoped n (by simp [closedValue,Term.Closed,Term.Scoped] : closedValue.Closed)
  have count : 2 ≤ (lexicalSites 0 (.lam (many n (.var 0) (.var 1)))).length := by
    simpa [lexicalSites,count_many] using several
  obtain ⟨f,r,kind,three⟩ := HeadCopy.reported R ct count
  have ty := wrapper_typed .closedData n (value_typed (fun _ => .x))
  obtain ⟨b,z,gs,ran,path,clear,_,replay⟩ := finite_reports ct ty three
  exact ⟨f,r,b,z,gs,kind,three,ran,path,clear,replay⟩

/-- Arbitrary closed garbage, including divergent terms, can surround the
copied-lambda example. The eraser's physical overhead is charged. -/
theorem captured_discard (R : Reader) (n : Nat) (garbage : a.Closed) :
    ∃ b, FrozenHalt R (PortOrigin.DiscardedSourceHistories.program (captured n) a) ∧
      ∀ o, FrozenExpansionTransfer.OrdinaryHalt o (PortOrigin.DiscardedSourceHistories.program (captured n) a)
        (PortOrigin.DiscardedArgumentReference.overhead a + b) := by
  obtain ⟨b,_,run⟩ := ordinary_separated (captured_closed n) (captured_typed n (fun _ => .x)) captured_apart
  have complete (o : Oracle) := FrozenExpansionTransfer.prepend_erased (captured_closed n) garbage (run o)
  obtain ⟨fs,z,tr,stop,plain,_⟩ := complete ann
  have rep : Trace (Fires R (PortOrigin.DiscardedSourceHistories.program (captured n) a)) fs
      (refInit allLAPP (PortOrigin.DiscardedSourceHistories.program (captured n) a)) z :=
    FrozenExpansionTransfer.report_trace tr plain
  exact ⟨b,⟨fs,z,rep,(ReferenceCertificate.stopped_iff ann z).mpr ((ref_terminal_iff ann z).mpr stop)⟩,complete⟩

/-- Steps, lambda copies, ANN, COMM, and the physical root readback. -/
def audit (s : RefState) :=
  (s.past.length,s.past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg),
    s.past.countP (fun f => f.action.pairing == some true),s.past.countP (fun f => f.action.pairing == some false),
    Readback.graphRoot? (graphOf s.net))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Kernel-checked audit of native schedules. For two copies of the
closed value the all-ANN graph has no root readback. Comparison takes one
COMM and reads the beta normal form. -/
theorem physical_audit :
    (ReferenceDriver.finish? ann 40 (refInit allLAPP (captured 2))).map audit =
      some (18,1,0,0,some (capturedResult 2)) ∧
    (ReferenceDriver.finish? ann 40 (refInit allLAPP (closedData 2))).map audit =
      some (34,2,2,0,none) ∧
    (ReferenceDriver.finish? PortOrigin.FrontCopyFanHistory.compareRequests 40 (refInit allLAPP (closedData 2))).map audit =
      some (36,2,3,1,some (result 2 closedValue)) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩


open PortOrigin in
def lexicalSearch : SourceTableSearch.Search SourceBindingAgreement.Read :=
  ⟨SingleIdentityScheduleAudit.lookup,SourceReadMachine.bounded_iff⟩

/-- The self-application lambda is a genuine closed, nonaffine operand. -/
abbrev duplicatedSelf := wrapper 2 ReferenceExamples.dupTerm

private def selfRun := ReferenceDriver.finish? PortOrigin.FrontCopyFanHistory.compareRequests 25
  (refInit allLAPP duplicatedSelf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selfContacts :
    selfRun.any (fun s => PortOrigin.SingleIdentityScheduleAudit.check 1 s.past.reverse) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selfAudit :
    selfRun.map audit = some (25,1,2,1,some (result 2 ReferenceExamples.dupTerm)) := by decide +kernel

/-- For this closed nonaffine operand the three meetings use actual lexical
tables. Every live pair reachable under comparison is covered with at most
one marked source contraction per table. -/
theorem self_reported :
    ¬ ReferenceExamples.dupTerm.Affine ∧
    duplicatedSelf.NormalFormOf (result 2 ReferenceExamples.dupTerm) ∧
    PortOrigin.NativeCoverageTree.Covered (lexicalSearch.lookup 1) PortOrigin.FrontCopyFanHistory.compareRequests
      (refInit allLAPP duplicatedSelf) ∧
    ∃ fs z, Trace (Fires PortOrigin.SourceBindingAgreement.Read duplicatedSelf) fs (refInit allLAPP duplicatedSelf) z ∧
      NoActivePair nativeSignature z.net ∧ fs.length = 25 ∧ ReadsRoot z.net (result 2 ReferenceExamples.dupTerm) := by
  obtain ⟨z,done_,obs⟩ := Option.map_eq_some_iff.mp selfAudit
  have ct : duplicatedSelf.Closed := wrapper_scoped 2
    (by simp [ReferenceExamples.dupTerm,Term.Closed,Term.Scoped] : ReferenceExamples.dupTerm.Closed)
  obtain ⟨⟨_,_,steps⟩,stop⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,_⟩ := steps.labels
  have hist : z.past = fs.reverse ++ [] := FixedReference.past_of_trace tr
  have backwards : z.past.reverse = fs := by simp [hist]
  have seen := selfContacts
  rw [done_] at seen
  have ok : lexicalSearch.check 1 fs = true := backwards ▸ seen
  obtain ⟨len,_,_,_,root⟩ := (show z.past.length = 25 ∧
      z.past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) = 1 ∧
      z.past.countP (fun f => f.action.pairing == some true) = 2 ∧
      z.past.countP (fun f => f.action.pairing == some false) = 1 ∧
      Readback.graphRoot? (graphOf z.net) = some (result 2 ReferenceExamples.dupTerm) from
    by simpa only [audit,Prod.mk.injEq] using obs)
  exact ⟨by simp [ReferenceExamples.dupTerm,Term.Affine,lexicalSites],
    ⟨.step (Term.nextBeta_sound (step 2 _)) (.refl _),rfl⟩,
    (PortOrigin.BoundedTableCoverage.check_iff lexicalSearch PortOrigin.SourceReadJoin.compatible ct tr stop).mp ok,
    fs,z,(lexicalSearch.trace_iff PortOrigin.SourceReadJoin.compatible ct tr).mpr ⟨1,ok⟩,
    (ref_terminal_iff _ z).mp stop,by simpa [hist] using len,(Readback.graphRoot_spec _ _).mpr root⟩

end LambdaSpine

end S8S10.FrozenBetaSimulation
