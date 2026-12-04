import S8S10.NativeTerminalSemanticCorrespondence
import S8S10.ReferenceBinderScope

namespace S8S10.PortOrigin.NativeTerminalScopeSearch

open Lamping Lamping.AG Lamping.AG.Readback
open NativeTerminalSemanticCorrespondence (withScopes)

variable {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
  [Lamping.Graph.FiniteNames W] [DecidableEq N] [DecidableEq B] [DecidableEq W]
  {g : Lamping.Graph.Net AG.signature N B W}

/-- Enumerate widths in native node order. A width is assigned only to a
    lambda, and the first vector is the original all-zero assignment. -/
private def assignments {α : Type} [DecidableEq α] (bound : Nat) : List α → List (α → Nat)
  | [] => [fun _ => 0]
  | n :: nodes => (List.range (bound+1)).flatMap fun i =>
      (assignments bound nodes).map fun w v => if v = n then i else w v

private def tryWidths {α β : Type} [DecidableEq α] (bound : Nat) :
    List α → ((α → Nat) → Option β) → Option β
  | [],test => test (fun _ => 0)
  | n :: nodes,test => (List.range (bound+1)).findSome? fun i =>
      tryWidths bound nodes fun w => test (fun x => if x = n then i else w x)

private theorem find_batches (l : List α) (batch : α → List β) (test : β → Option γ) :
    (l.flatMap batch).findSome? test = l.findSome? (fun x => (batch x).findSome? test) := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.findSome?_append,ih,List.findSome?_cons]
    cases (batch a).findSome? test <;> rfl

private theorem tryWidths_eq {α β : Type} [DecidableEq α] (bound : Nat) (nodes : List α)
    (test : (α → Nat) → Option β) : tryWidths bound nodes test = (assignments bound nodes).findSome? test := by
  induction nodes generalizing test with
  | nil => simp [tryWidths,assignments]
  | cons n ns ih => simp only [tryWidths,assignments,find_batches,List.findSome?_map,ih,Function.comp_def]

private theorem contains_assignment {α : Type} [DecidableEq α] (nodes : List α) (w : α → Nat)
    (bounded : ∀ n ∈ nodes, w n ≤ bound) : ∃ v ∈ assignments bound nodes, ∀ n ∈ nodes, v n = w n := by
  induction nodes with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons n ns ih =>
    obtain ⟨tail,available,same⟩ := ih (fun x hin => bounded x (.tail _ hin))
    refine ⟨fun x => if x = n then w n else tail x,List.mem_flatMap.mpr ⟨w n,
      List.mem_range.mpr (by have := bounded n (.head _); omega),List.mem_map.mpr ⟨tail,available,rfl⟩⟩,?_⟩
    intro x member
    by_cases eq : x = n
    · simp [eq]
    · exact (if_neg eq).trans (same x ((List.mem_cons.mp member).resolve_left eq))

private def binders (g : Lamping.Graph.Net AG.signature N B W) :=
  (Lamping.Graph.FiniteNames.all : List N).filter fun n => (g.label n).sort == .op .lam

omit [DecidableEq N] [DecidableEq B] [DecidableEq W] in
private theorem scopes_equal {one two : N → Nat} (same : ∀ n ∈ binders g, one n = two n) :
    withScopes g one = withScopes g two := by
  have equal : (fun n => if (g.label n).sort = .op .lam then one n else (g.label n).index) =
      (fun n => if (g.label n).sort = .op .lam then two n else (g.label n).index) := by
    funext n
    by_cases h : (g.label n).sort = .op .lam
    · simp only [h,if_true]
      exact same n (List.mem_filter.mpr ⟨Lamping.Graph.FiniteNames.complete _,beq_iff_eq.mpr h⟩)
    · simp [h]
  let rebuild (level : N → Nat) : Lamping.Graph.Net AG.signature N B W :=
    { label := fun n => ⟨(g.label n).sort,level n⟩, wire := g.wire }
  exact congrArg rebuild equal

private def result (g : Lamping.Graph.Net AG.signature N B W) (root : B) (fuel : Nat) : Option Lambda.Term :=
  match readbackFuel g root fuel with
  | .done t => some t
  | _ => none

private theorem result_iff : result g root k = some t ↔ readbackFuel g root k = .done t := by
  unfold result
  cases readbackFuel g root k <;> simp

section Geometry
omit [DecidableEq N] [DecidableEq B] [DecidableEq W]

variable {es : List (AG.Endpoint g)} {x y : AG.Endpoint g}

theorem word_scope (u v : N → Nat) (es : List (AG.Endpoint g)) :
    accessWord (withScopes g u) es = accessWord (withScopes g v) es := by
  have per (e : AG.Endpoint g) : arrivalWord (withScopes g u) e = arrivalWord (withScopes g v) e := by
    cases e with
    | inl p => cases p; rfl
    | inr => rfl
  cases es with
  | nil => rfl
  | cons _ tail => exact congrArg (fun (f : AG.Endpoint g → Lambda.Path) => tail.flatMap f) (funext per)

theorem kind_scope (u v : N → Nat) (es : List (AG.Endpoint g)) :
    accessKind (withScopes g u) es = accessKind (withScopes g v) es := by
  unfold accessKind
  cases last : es.getLast? with
  | none => rfl
  | some e =>
    simp only [Option.bind_some,withScopes]
    generalize h : g.wire e = target
    cases target with
    | inl p => cases p; rfl
    | inr p => rfl

private theorem pass_level (p : Passage i kind s t a b) (same : kind ≠ .op .lam → i = j) :
    Passage j kind s t a b := by
  by_cases lam : kind = .op .lam
  · subst kind; cases p; exact .lamBody _
  · exact same lam ▸ p

private theorem turn_scope (u v : N → Nat) {x y : AG.Endpoint (withScopes g u)} (turn : LabelledTurn (withScopes g u) x y a b) :
    LabelledTurn (withScopes g v) x y a b := by
  cases turn with
  | transparent => exact .transparent ..
  | node n p q tr =>
    have same (other : (g.label n).sort ≠ .op .lam) :
        ((withScopes g u).label n).index = ((withScopes g v).label n).index := by simp [withScopes,other]
    apply LabelledTurn.node
    cases tr with
    | direct h => exact .direct (pass_level h same)
    | inverse h => exact .inverse (pass_level h same)

theorem labelling_scope {u v : N → Nat} {es : List (AG.Endpoint (withScopes g u))} (walk : Labelling (withScopes g u) es a b) :
    Labelling (withScopes g v) es a b := by
  induction walk with
  | single => exact .single ..
  | cons turn _ ih => exact .cons (turn_scope u v turn) ih

theorem forward_scope {u v : N → Nat} {es : List (AG.Endpoint (withScopes g u))} (walk : Forward (withScopes g u) es) :
    Forward (withScopes g v) es := by
  induction walk with
  | single => exact .single _
  | node n p q h l d _ ih => exact .node n p q h l d ih
  | transparent w d h l _ ih => exact .transparent w d h l ih

def access_scope (u v : N → Nat) (a : AG.RootAccess (withScopes g u) root) :
    AG.RootAccess (withScopes g v) root := ⟨a.val,by
  obtain ⟨⟨⟨first,last,labels⟩,forward⟩,starts,kind⟩ := a.property
  exact ⟨⟨⟨first,last,labelling_scope (g := g) labels⟩,forward_scope (g := g) forward⟩,starts,
    kind_scope (g := g) u v a.val ▸ kind⟩⟩

private theorem lower_suffix {u v : N → Nat} (bound : BindingSuffix (withScopes g u) es k)
    {n : N} {port : Port (g.label n).sort} (finish : es.getLast? = some (g.wire (.inl ⟨n,port⟩)))
    (lower : v n ≤ u n) : BindingSuffix (withScopes g v) es k := by
  obtain ⟨pre,loop,old,seam,out,binding,ctx,parts,role,last,labels,count⟩ := bound
  have found := NativeFanRelabelling.same_binder binding (pre := pre) (parts ▸ finish)
  have lam : (g.label binding.binder).sort = .op .lam := binding.isLam
  have small : ((withScopes g v).label binding.binder).index ≤ ((withScopes g u).label binding.binder).index := by
    rw [← found] at lower
    simpa only [withScopes,lam,if_true] using lower
  let weaker : BindingLoop (withScopes g v) loop seam out := {
    binder := binding.binder, isLam := binding.isLam, body := binding.body, bind := binding.bind,
    body_role := binding.body_role, bind_role := binding.bind_role, start := binding.start, finish := binding.finish,
    proper := labelling_scope (g := g) binding.proper, forward := forward_scope (g := g) binding.forward,
    shell := fun i lt => binding.shell i (Nat.lt_of_lt_of_le lt small) }
  exact ⟨pre,loop,old,seam,out,weaker,ctx,parts,role,last,labelling_scope (g := g) labels,
    count.trans (congrArg Lambda.binderDepth (word_scope (g := g) u v loop))⟩

private theorem variable_end {u : N → Nat} (bound : BindingSuffix (withScopes g u) es k) :
    ∃ (n : N) (p : Port (g.label n).sort), es.getLast? = some (g.wire (.inl ⟨n,p⟩)) := by
  obtain ⟨pre,loop,_,_,_,binding,_,parts,_⟩ := bound
  refine ⟨binding.binder,binding.bind,?_⟩
  rw [parts,List.getLast?_append,binding.finish,Option.some_or]
  rfl

private theorem same_observation {u v : N → Nat} (left : Observes (withScopes g u) es a)
    (right : Observes (withScopes g v) es b) : a = b := by
  have k : a.kind = b.kind := Option.some.inj (left.1.symm.trans ((kind_scope u v es).trans right.1))
  cases a <;> cases b <;> simp only [AccessShape.kind] at k <;> try contradiction
  case app.app => rfl
  case lam.lam => rfl
  case var.var i j =>
    obtain ⟨n,p,finish⟩ := variable_end left.2.1
    rcases Nat.le_total (u n) (v n) with first | second
    · exact congrArg AccessShape.var (left.2.2 j (lower_suffix right.2.1 finish first)).symm
    · exact congrArg AccessShape.var (right.2.2 i (lower_suffix left.2.1 finish second))

/-- Two lexical width assignments which match syntax must give the same
    de Bruijn term. At each variable the shell tests for its one physical
    binder are nested, even if the two vectors are globally incomparable. -/
theorem unique_scopes {u v : N → Nat} (first : Matches (withScopes g u) root t)
    (second : Matches (withScopes g v) root s) : t = s := by
  apply syntaxShape_ext
  intro p val atP
  let pos : Lambda.Position t := ⟨p,by simp [atP]⟩
  obtain ⟨access,word,sub,atSub,obs⟩ := Matches.observation _ first pos
  cases Option.some.inj (atSub.symm.trans atP)
  obtain ⟨_,corr,_⟩ := second
  obtain ⟨otherWord,sub,found,other⟩ := corr (access_scope u v access)
  have atOther := otherWord.symm.trans ((word_scope (g := g) v u access.val).trans word)
  rw [atOther] at found
  exact ⟨sub,found,same_observation (g := g) obs other⟩

end Geometry

/-- Run bounded scope inference on the given net. Both bounds are public
    parameters. The program consults only the original wiring and fan levels. -/
def selectWidths (g : Lamping.Graph.Net AG.signature N B W) (root : B) (bound fuel : Nat) :
    Option ((N → Nat) × Lambda.Term) :=
  tryWidths bound (binders g) fun w => (result (withScopes g w) root fuel).map (w,·)

def search (g : Lamping.Graph.Net AG.signature N B W) (root : B) (bound fuel : Nat) : Option Lambda.Term :=
  (selectWidths g root bound fuel).map Prod.snd

private theorem search_eq : search g root bound fuel =
    (assignments bound (binders g)).findSome? (fun w => result (withScopes g w) root fuel) := by
  simp only [search,selectWidths,tryWidths_eq,List.map_findSome?,Function.comp_def,Option.map_map]
  congr 1
  funext w
  cases result (withScopes g w) root fuel <;> rfl

theorem selected_runs (hit : selectWidths g root bound fuel = some (w,t)) :
    readbackFuel (withScopes g w) root fuel = .done t := by
  rw [selectWidths,tryWidths_eq] at hit
  obtain ⟨v,_,ran⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨s,done,eq⟩ := Option.map_eq_some_iff.mp ran
  cases eq
  exact result_iff.mp done

theorem search_sound (native : NativeFanRelabelling.FanControls g) (hit : search g root bound fuel = some t) :
    ∃ w : N → Nat, RootInputs (withScopes g w) root ∧ Transparency (withScopes g w) root ∧
      Matches (withScopes g w) root t ∧ readbackFuel (withScopes g w) root fuel = .done t := by
  rw [search_eq] at hit
  obtain ⟨w,_,ran⟩ := List.exists_of_findSome?_eq_some hit
  have done := result_iff.mp ran
  have ⟨inputs,clear,matching⟩ := NativeTerminalSemanticCorrespondence.run_semantics (g := withScopes g w) native done
  exact ⟨w,inputs,clear,matching,done⟩

theorem search_complete (w : N → Nat) (bounded : ∀ n, (g.label n).sort = .op .lam → w n ≤ bound)
    (ran : readbackFuel (withScopes g w) root fuel = .done t) : (search g root bound fuel).isSome := by
  obtain ⟨v,available,same⟩ := contains_assignment (binders g) w (fun n mem =>
    bounded n (beq_iff_eq.mp (List.mem_filter.mp mem).2))
  rw [search_eq]
  apply List.findSome?_isSome_iff.mpr
  exact ⟨v,available,by rw [scopes_equal same,(result_iff.mpr ran)]; rfl⟩

private theorem bound_on {α : Type} (names : List α) (w : α → Nat) : ∃ b, ∀ i ∈ names, w i ≤ b := by
  induction names with
  | nil => exact ⟨0,by simp⟩
  | cons n ns ih =>
    obtain ⟨b,rest⟩ := ih
    refine ⟨max (w n) b,fun i h => ?_⟩
    rcases List.mem_cons.mp h with rfl | inside
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (rest i inside) (Nat.le_max_right ..)

/-- Some finite pair of budgets suffices exactly when *some* choice of
    lexical widths gives this fixed graph an AG readback domain. -/
theorem search_domain_iff (native : NativeFanRelabelling.FanControls g) :
    (∃ b k, (search g root b k).isSome) ↔ ∃ w : N → Nat, ReadbackDomain (withScopes g w) root := by
  constructor
  · rintro ⟨b,k,found⟩
    obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨w,inputs,clear,matching,_⟩ := search_sound native hit
    exact ⟨w,inputs,clear,t,matching⟩
  · rintro ⟨w,inputs,clear,t,matching⟩
    obtain ⟨k,run⟩ := readbackFuel_terminates matching inputs clear
    obtain ⟨b,bounded⟩ := bound_on (Lamping.Graph.FiniteNames.all : List N) w
    exact ⟨b,k,search_complete w (fun n _ => bounded n (Lamping.Graph.FiniteNames.complete _)) run⟩

/-- The bounded search at arbitrary budgets is a single-valued partial
    reading. Exhaustive search cannot choose conflicting successful bindings. -/
theorem search_unique (native : NativeFanRelabelling.FanControls g)
    (first : search g root b k = some t) (second : search g root c l = some s) : t = s := by
  obtain ⟨_,_,_,left,_⟩ := search_sound native first
  obtain ⟨_,_,_,right,_⟩ := search_sound native second
  exact unique_scopes left right

theorem search_result_iff (native : NativeFanRelabelling.FanControls g) :
    (∃ b k, search g root b k = some t) ↔ ∃ w : N → Nat,
      RootInputs (withScopes g w) root ∧ Transparency (withScopes g w) root ∧ Matches (withScopes g w) root t := by
  constructor
  · rintro ⟨_,_,hit⟩
    obtain ⟨w,inputs,clear,matching,_⟩ := search_sound native hit
    exact ⟨w,inputs,clear,matching⟩
  · rintro ⟨w,inputs,clear,matching⟩
    obtain ⟨b,k,found⟩ := (search_domain_iff native).mpr ⟨w,inputs,clear,t,matching⟩
    obtain ⟨s,hit⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨_,_,_,read,_⟩ := search_sound native hit
    exact ⟨b,k,unique_scopes read matching ▸ hit⟩

/-- The public entry point receives the retained graph and two budgets.
    Lambda scopes are inferred from repeated upstream scans of its native wires. -/
def retained (graph : LampingPublicCriterion.TerminalGraph) (bound fuel : Nat) : Option Lambda.Term :=
  match LampingReadbackConstruction.translate graph with
  | none => none
  | some net =>
    letI := net.nodeEquality
    letI := net.wireEquality
    search net.graph.net () bound fuel

/-- Exact semantics for the search directly on a retained native graph. The
    graph's original producer-key fan levels are used in every attempted run. -/
theorem retained_result_iff (graph : LampingPublicCriterion.TerminalGraph) :
    (∃ bound fuel, retained graph bound fuel = some t) ↔
      ∃ (net : ExecutableNet Unit), LampingReadbackConstruction.translate graph = some net ∧
        ∃ w : net.graph.Node → Nat, let g := withScopes net.graph.net w
          RootInputs g () ∧ Transparency g () ∧ Matches g () t := by
  cases tr : LampingReadbackConstruction.translate graph with
  | none => simp [retained,tr]
  | some net =>
    letI := net.nodeEquality
    letI := net.wireEquality
    simp only [retained,tr,Option.some.injEq,exists_eq_left']
    exact search_result_iff (NativeTerminalSemanticCorrespondence.translated_controls tr)

theorem retained_unique (first : retained graph b k = some t) (second : retained graph c l = some s) : t = s := by
  obtain ⟨net,got,w,_,_,left⟩ := (retained_result_iff graph).mp ⟨b,k,first⟩
  obtain ⟨net',got',v,_,_,right⟩ := (retained_result_iff graph).mp ⟨c,l,second⟩
  cases Option.some.inj (got.symm.trans got')
  exact unique_scopes left right

/-- Return the graph itself with its inferred widths. The result is in the
    boundary format of the classical public reference specification. -/
def translate (graph : LampingPublicCriterion.TerminalGraph) (bound fuel : Nat) : Option (ExecutableNet Unit × Unit) :=
  match LampingReadbackConstruction.translate graph with
  | none => none
  | some net =>
    letI := net.nodeEquality
    letI := net.wireEquality
    match selectWidths net.graph.net () bound fuel with
    | none => none
    | some (w,_) => some (ExecutableNet.ofNet (withScopes net.graph.net w),())

theorem translated_read (hit : translate graph bound fuel = some (target,root)) :
    ∃ t, retained graph bound fuel = some t ∧
      RootInputs target.graph.net root ∧ Transparency target.graph.net root ∧ Matches target.graph.net root t ∧
      target.runFuel root fuel = .done t := by
  cases input : LampingReadbackConstruction.translate graph with
  | none => simp [translate,input] at hit
  | some net =>
    letI := net.nodeEquality
    letI := net.wireEquality
    cases picked : selectWidths net.graph.net () bound fuel with
    | none => simp [translate,input,picked] at hit
    | some pair =>
      rcases pair with ⟨w,t⟩
      simp only [translate,input,picked,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨rfl,_⟩ := hit
      cases root
      have ran := selected_runs picked
      have semantic := NativeTerminalSemanticCorrespondence.run_semantics (g := withScopes net.graph.net w)
        (NativeTerminalSemanticCorrespondence.translated_controls input) ran
      exact ⟨t,by simp [retained,input,search,picked],semantic.1,semantic.2.1,semantic.2.2,ran⟩

omit [DecidableEq N] [DecidableEq B] [DecidableEq W] in
private theorem original_widths (g : Lamping.Graph.Net AG.signature N B W) :
    withScopes g (fun n => (g.label n).index) = g := by
  cases g
  simp [withScopes]

/-- Every term accepted by the original reader survives automatic scope inference. -/
theorem of_original (hit : LampingReadbackConstruction.retainedRead graph k = some t) :
    ∃ b j, retained graph b j = some t := by
  obtain ⟨net,input,domain,matching,_⟩ := NativeTerminalSemanticCorrespondence.retained_semantics graph hit
  apply (retained_result_iff graph).mpr
  exact ⟨net,input,fun n => (net.graph.net.label n).index,by rw [original_widths]; exact ⟨domain.1,domain.2.1,matching⟩⟩

omit [DecidableEq B] [DecidableEq W] in
private theorem widened_widths (n : N) :
    withScopes g (fun i => ((ReferenceBinderScope.widen g n).label i).index) = ReferenceBinderScope.widen g n := by
  let level := fun i => if i = n ∧ (g.label i).sort = .op .lam then
    (Lamping.Graph.FiniteNames.all : List N).foldl (fun w j => if (g.label j).sort = .op .fan then max w ((g.label j).index+1) else w) 0
    else (g.label i).index
  let rebuild (width : N → Nat) : Lamping.Graph.Net AG.signature N B W :=
    { label := fun i => ⟨(g.label i).sort,width i⟩,wire := g.wire }
  change rebuild (fun i => if (g.label i).sort = .op .lam then level i else (g.label i).index) = rebuild level
  apply congrArg rebuild
  funext i
  by_cases isLam : (g.label i).sort = .op .lam <;> simp [level,isLam]

/-- Every successful one-binder repair is covered too. The search does not
    need the failing variable, the implicated node or a source normal form. -/
theorem of_retry (hit : ReferenceBinderScope.retry graph k = some t) : ∃ b j, retained graph b j = some t := by
  obtain ⟨net,input,again⟩ := Option.bind_eq_some_iff.mp hit
  letI := net.nodeEquality
  letI := net.wireEquality
  obtain ⟨n,_,finished⟩ := Option.bind_eq_some_iff.mp again
  have run : readbackFuel (ReferenceBinderScope.widen net.graph.net n) () k = .done t := by
    split at finished <;> try contradiction
    cases Option.some.inj finished
    assumption
  let w := fun i => ((ReferenceBinderScope.widen net.graph.net n).label i).index
  have same : withScopes net.graph.net w = ReferenceBinderScope.widen net.graph.net n := widened_widths n
  have native : NativeFanRelabelling.FanControls (ReferenceBinderScope.widen net.graph.net n) :=
    NativeTerminalSemanticCorrespondence.translated_controls input
  apply (retained_result_iff graph).mpr
  exact ⟨net,input,w,by rw [same]; exact NativeTerminalSemanticCorrespondence.run_semantics native run⟩

end S8S10.PortOrigin.NativeTerminalScopeSearch
