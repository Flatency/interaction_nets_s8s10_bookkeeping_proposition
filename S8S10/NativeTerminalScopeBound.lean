import S8S10.NativeTerminalScopeSearch

namespace S8S10.PortOrigin.NativeTerminalScopeBound

open Lamping Lamping.AG Lamping.AG.Readback
open NativeTerminalSemanticCorrespondence (withScopes)
open NativeTerminalScopeSearch

variable {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
  [Lamping.Graph.FiniteNames W] {g : Lamping.Graph.Net AG.signature N B W}

/-- One past the highest producer-key fan index. A graph with no fan has
    width zero. The native node carrier supplies the entire finite search. -/
def fanWidth (g : Lamping.Graph.Net AG.signature N B W) : Nat :=
  ((Lamping.Graph.FiniteNames.all : List N).map fun n =>
    if (g.label n).sort = .op .fan then (g.label n).index + 1 else 0).foldr max 0

private theorem fan_below (n : N) (tag : (g.label n).sort = .op .fan) : (g.label n).index < fanWidth g := by
  have bound (xs : List Nat) (i : Nat) (inside : i ∈ xs) : i ≤ xs.foldr max 0 := by
    induction xs with
    | nil => cases inside
    | cons x xs ih =>
      rcases List.mem_cons.mp inside with rfl | tail
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)
  apply bound
  exact List.mem_map.mpr ⟨n,Lamping.Graph.FiniteNames.complete _,by simp [tag]⟩

private theorem equal_above_fan (a b : Context) (index slot : Nat) (above : index < slot) (x y : Level) :
    (a.replace index (b.cons x)).get slot = (a.replace index (b.cons y)).get slot := by
  have diff : slot-index = (slot-index-1)+1 := by omega
  rw [Context.replace_high _ _ (Nat.le_of_lt above),Context.replace_high _ _ (Nat.le_of_lt above),diff]
  rfl

private theorem passage_above {a b : Context} {p q : Port kind} (pass : Passage i kind p q a b)
    (cro : kind ≠ .op .cro) (bra : kind ≠ .op .bra) (fan : kind = .op .fan → i < j) :
    a.get j = b.get j := by
  cases pass with
  | fanO | fanStar => exact equal_above_fan _ _ _ _ (fan rfl) _ _
  | cro | bra => contradiction
  | appFun | appArg | lamBody => rfl

private theorem turn_above (native : NativeFanRelabelling.FanControls g)
    (turn : LabelledTurn (withScopes g u) x y a b) (high : fanWidth g ≤ i) : a.get i = b.get i := by
  cases turn with
  | transparent => rfl
  | node n p q rule =>
    have fan (h : (g.label n).sort = .op .fan) : ((withScopes g u).label n).index < i := by
      rw [NativeTerminalSemanticCorrespondence.scopes_fan u n h]
      exact Nat.lt_of_lt_of_le (fan_below n h) high
    cases rule with
    | direct p => exact passage_above p (native n).1 (native n).2 fan
    | inverse p => exact (passage_above p (native n).1 (native n).2 fan).symm

/-- Every physically labelled walk preserves each coordinate beyond the
    largest native fan. This holds at arbitrary input contexts. -/
theorem unchanged_above (native : NativeFanRelabelling.FanControls g)
    (path : Labelling (withScopes g u) es a b) (high : fanWidth g ≤ i) : a.get i = b.get i := by
  induction path with
  | single => rfl
  | cons turn _ ih => exact (turn_above native turn high).trans ih

private theorem suffix (native : NativeFanRelabelling.FanControls g)
    (equal : ∀ n, min (u n) (fanWidth g) = min (v n) (fanWidth g))
    (old : BindingSuffix (withScopes g u) es k) : BindingSuffix (withScopes g v) es k := by
  obtain ⟨pre,loop,initial,seam,out,binding,ctx,parts,role,last,labels,count⟩ := old
  have lam : (g.label binding.binder).sort = .op .lam := binding.isLam
  let moved : BindingLoop (withScopes g v) loop seam out := {
    binder := binding.binder, isLam := binding.isLam, body := binding.body, bind := binding.bind,
    body_role := binding.body_role, bind_role := binding.bind_role, start := binding.start, finish := binding.finish,
    proper := labelling_scope (g := g) (u := u) (v := v) binding.proper,
    forward := forward_scope (g := g) (u := u) (v := v) binding.forward,
    shell := by
      intro i below
      by_cases high : fanWidth g ≤ i
      · exact unchanged_above native binding.proper high
      · have low : i < v binding.binder := by simpa only [withScopes,lam,if_true] using below
        have clipped : i < min (v binding.binder) (fanWidth g) := Nat.lt_min.mpr ⟨low,Nat.lt_of_not_ge high⟩
        rw [← equal] at clipped
        apply binding.shell
        simpa only [withScopes,lam,if_true] using Nat.lt_of_lt_of_le clipped (Nat.min_le_left ..) }
  exact ⟨pre,loop,initial,seam,out,moved,ctx,parts,role,last,labelling_scope (g := g) (u := u) (v := v) labels,
    count.trans (congrArg Lambda.binderDepth (word_scope (g := g) u v loop))⟩

private theorem observes (native : NativeFanRelabelling.FanControls g)
    (equal : ∀ n, min (u n) (fanWidth g) = min (v n) (fanWidth g))
    (old : Observes (withScopes g u) es s) : Observes (withScopes g v) es s := by
  refine ⟨(kind_scope (g := g) v u es).trans old.1,?_⟩
  cases s with
  | app | lam => exact trivial
  | var k => exact ⟨suffix (u := u) (v := v) native equal old.2.1,
      fun j hit => old.2.2 j (suffix (u := v) (v := u) native (fun n => (equal n).symm) hit)⟩

/-- Clipping every lambda width at the physical fan bound preserves its full
    AG domain and all variable indices. -/
theorem clipped (native : NativeFanRelabelling.FanControls g) {u : N → Nat}
    (inputs : RootInputs (withScopes g u) root) (matching : Matches (withScopes g u) root t) :
    let out := withScopes g (fun n => min (u n) (fanWidth g))
    RootInputs out root ∧ Transparency out root ∧ Matches out root t := by
  let v := fun n => min (u n) (fanWidth g)
  have equal (n : N) : min (u n) (fanWidth g) = min (v n) (fanWidth g) := by simp [v,Nat.min_assoc]
  apply NativeTerminalSemanticCorrespondence.of_root_observations (g := withScopes g v) native
  intro pos
  obtain ⟨a,word,node,found,obs⟩ := Matches.observation _ matching pos
  obtain ⟨out,empty⟩ := inputs.access a Context.empty
  exact ⟨access_scope (g := g) u v a,out,labelling_scope (g := g) (u := u) (v := v) empty,
    (word_scope (g := g) v u a.val).trans word,node,found,observes (u := u) (v := v) native equal obs⟩

variable [DecidableEq N] [DecidableEq B] [DecidableEq W]

theorem search_iff (native : NativeFanRelabelling.FanControls g) :
    (∃ fuel, search g root (fanWidth g) fuel = some t) ↔ ∃ w : N → Nat,
      RootInputs (withScopes g w) root ∧ Transparency (withScopes g w) root ∧ Matches (withScopes g w) root t := by
  constructor
  · rintro ⟨k,done⟩
    exact (search_result_iff native).mp ⟨_,k,done⟩
  · rintro ⟨w,inputs,_,matching⟩
    obtain ⟨ins,clear,match'⟩ := clipped native inputs matching
    obtain ⟨k,ran⟩ := readbackFuel_terminates match' ins clear
    have someRead := search_complete (fun n => min (w n) (fanWidth g)) (fun _ _ => Nat.min_le_right ..) ran
    obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp someRead
    obtain ⟨_,_,_,same,_⟩ := search_sound native found
    exact ⟨k,unique_scopes same matching ▸ found⟩

open LampingPublicCriterion (TerminalGraph)

/-- One graph-derived scope bound is enough for all assignments and budgets. -/
def width (graph : TerminalGraph) : Nat :=
  ((LampingReadbackConstruction.translate graph).map fun net => fanWidth net.graph.net).getD 0

/-- Single-budget readback of a public native terminal. The graph determines
    the complete finite search space for its lexical widths. -/
def read (graph : TerminalGraph) (fuel : Nat) : Option Lambda.Term :=
  (LampingReadbackConstruction.translate graph).bind fun net =>
    letI := net.nodeEquality
    letI := net.wireEquality
    search net.graph.net () (fanWidth net.graph.net) fuel

theorem read_eq_retained (graph : TerminalGraph) (fuel : Nat) :
    read graph fuel = retained graph (width graph) fuel := by
  cases input : LampingReadbackConstruction.translate graph <;> simp [read,width,retained,input]

theorem read_iff (graph : TerminalGraph) :
    (∃ fuel, read graph fuel = some t) ↔ ∃ bound fuel, retained graph bound fuel = some t := by
  constructor
  · rintro ⟨k,found⟩
    exact ⟨_,k,(read_eq_retained graph k).symm.trans found⟩
  · intro found
    obtain ⟨net,input,semantics⟩ := (retained_result_iff graph).mp found
    letI := net.nodeEquality
    letI := net.wireEquality
    obtain ⟨k,hit⟩ := (search_iff (NativeTerminalSemanticCorrespondence.translated_controls input)).mpr semantics
    exact ⟨k,by simpa [read,input] using hit⟩

theorem read_closed (hit : read graph fuel = some t) : Lambda.Closed t := by
  obtain ⟨net,_,_,_,_,matching⟩ := (retained_result_iff graph).mp ((read_iff graph).mp ⟨fuel,hit⟩)
  exact NativeTerminalSemanticCorrespondence.matched_closed matching

end S8S10.PortOrigin.NativeTerminalScopeBound
