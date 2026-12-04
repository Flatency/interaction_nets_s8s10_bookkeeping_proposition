import S8S10.LampingFanAncestorChoice
import S8S10.LampingNormalEndpointExamples
import S8S10.LampingReferenceSearch

namespace S8S10.PortOrigin.LampingPortConstruction

open Lamping Graph AG Readback
open LampingRootFanSite (Site Fan)
open LampingNormalEndpointExamples (follow follow_head follow_turns)

private theorem uncast_principal {k : Kind} (eq : k = .op .fan) (port : Port k)
    (yes : (eq ▸ port : Port (.op .fan)) = .inl ()) :
    port = eq.symm ▸ (Sum.inl () : Port (.op .fan)) := by
  subst k
  exact yes

private theorem principal_roundtrip {k : Kind} (eq : k = .op .fan) (p : Port (.op .fan)) :
    (eq ▸ (eq.symm ▸ p : Port k) : Port (.op .fan)) = p := by
  cases eq
  rfl

/-- Follow the chosen node's principal through real wire subdivisions. The
    resulting pair includes the traversed edges and keeps their orientation. -/
def scanNode {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
    (g : Graph.Net signature N B W) (fuel : Nat) (node : N) : Option (Site g) := by
  letI : DecidableEq signature.Kind := inferInstanceAs (DecidableEq Kind)
  letI : DecidableEq (Port (.op .fan)) := inferInstanceAs (DecidableEq (Unit ⊕ Bool))
  if firstKind : (g.label node).sort = .op .fan then
    let first : Fan g := ⟨node,firstKind⟩
    let port : NodePort signature N g.label := ⟨node,firstKind.symm ▸ (Sum.inl () : Port (.op .fan))⟩
    let edges := follow g fuel (.inl port)
    match stop : edges.getLast? with
    | none => exact none
    | some e =>
      match hit : g.wire e with
      | .inr _ => exact none
      | .inl last =>
        if lastKind : (g.label last.1).sort = .op .fan then
          let second : Fan g := ⟨last.1,lastKind⟩
          if principal : (lastKind ▸ last.2 : Port (.op .fan)) = .inl () then
            let route : TransparentCorridor g :=
              ⟨port,last,edges,follow_head ..,
                stop.trans (congrArg some ((g.wire.involutive e).symm.trans (congrArg g.wire.mate hit))),
                follow_turns g fuel (.inl port)⟩
            exact some ⟨first,second,route,rfl,congrArg Sum.inl
              (Sigma.ext rfl (heq_of_eq (uncast_principal lastKind last.2 principal)))⟩
          else exact none
        else exact none
  else exact none

/-- Enumerate the physical sites in both possible orientations. -/
def pairs {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
    (g : Graph.Net signature N B W) (fuel : Nat) := (FiniteNames.all : List N).filterMap (scanNode g fuel)

private theorem walked {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
    {g : Graph.Net signature N B W} (last : NodePort signature N g.label)
    (e : AG.Endpoint g) (tail : List (AG.Endpoint g)) (fuel : Nat)
    (budget : tail.length ≤ fuel) (finish : (e :: tail).getLast? = some (g.wire (.inl last)))
    (turns : ∀ a b, (a,b) ∈ (e :: tail).zip tail →
      ∃ w d, g.wire a = .inr (.inr (w,d)) ∧ b = .inr (.inr (w,!d))) :
    follow g fuel e = e :: tail := by
  induction tail generalizing e fuel with
  | nil =>
    have arrival : g.wire e = .inl last :=
      (congrArg g.wire.mate (Option.some.inj finish)).trans (g.wire.involutive _)
    cases fuel <;> simp [follow,arrival]
  | cons a tail ih =>
    obtain ⟨w,d,arrival,rfl⟩ := turns e a (.head _)
    cases fuel with
    | zero => simp at budget
    | succ fuel =>
      rw [follow,arrival]
      apply congrArg (List.cons e)
      exact ih _ fuel (by simpa using budget) finish
        (fun x y mem => turns x y (.tail _ mem))

/-- A sufficiently long walk from the left vertex recovers the very same
    directed corridor, including all edge subdivisions. -/
theorem scan_recovers {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
    {g : Graph.Net signature N B W} (s : Site g) {fuel : Nat}
    (budget : s.corridor.edges.length ≤ fuel) : scanNode g fuel s.left.val = some s := by
  obtain ⟨⟨m,l⟩,⟨n,r⟩,⟨first,last,es,start,finish,turns⟩,entry,exit⟩ := s
  change Sum.inl first = (Sum.inl ⟨m,l.symm ▸ (Sum.inl () : Port (.op .fan))⟩ : AG.Endpoint g) at entry
  change Sum.inl last = (Sum.inl ⟨n,r.symm ▸ (Sum.inl () : Port (.op .fan))⟩ : AG.Endpoint g) at exit
  cases Sum.inl.inj entry
  cases Sum.inl.inj exit
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp start
  have path := walked _ _ tail fuel (by
    change tail.length + 1 ≤ fuel at budget; omega) finish turns
  simp only [scanNode,dif_pos l]
  split
  next stop => rw [path,finish] at stop; contradiction
  next e stop =>
    rw [path,finish] at stop
    cases Option.some.inj stop
    split
    next _ hit => rw [g.wire.involutive] at hit; contradiction
    next port hit =>
      rw [g.wire.involutive] at hit
      cases Sum.inl.inj hit
      simp [r,path]
      exact principal_roundtrip r (.inl ())

/-- With unbounded finite fuel, the enumeration misses no physical site. -/
theorem mem_pairs {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
    {g : Graph.Net signature N B W} (s : Site g) (budget : s.corridor.edges.length ≤ fuel) :
    s ∈ pairs g fuel :=
  List.mem_filterMap.mpr ⟨s.left.val,FiniteNames.complete _,scan_recovers s budget⟩

open Source (Addr)
open FiniteSourceHistory (addresses)
open Development (Marked)
open CompletePortLamping (Ports PortMap)
open LampingRootFanBindings (Witness)
open OccurrenceData (Tree)

/-- Enumerate the addressed source wires admitted by both separately read
    auxiliary ports. A missing port remains distinguishable from an empty list. -/
def nativeCell (m : Marked) (arms : Ports) (i j : Bool) : Option (List (Addr × Addr)) := do
  let left ← arms.positive i
  let right ← arms.negative j
  return (addresses m).filterMap fun v => do
    let a ← Source.binderAt m.erase v
    guard (left v a && right v a)
    return (v,a)

theorem native_cell_iff :
    (∃ ws, nativeCell m arms i j = some ws ∧ (v,a) ∈ ws) ↔
      ∃ l r, arms.positive i = some l ∧ arms.negative j = some r ∧
        Source.binderAt m.erase v = some a ∧ l v a = true ∧ r v a = true := by
  cases pl : arms.positive i <;> cases nr : arms.negative j <;> simp [nativeCell,pl,nr,List.mem_filterMap]
  rename_i l r
  constructor
  · rintro ⟨u,_,h⟩
    obtain ⟨owner,found,ok⟩ := Option.bind_eq_some_iff.mp h
    cases hl : l u owner <;> cases hr : r u owner <;> simp_all [guard,failure]
  · rintro ⟨binds,yes,also⟩
    obtain ⟨_,mark⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total m binds).1
    exact ⟨v,SourceMarkWords.address_mem mark,by simp [binds,yes,also,guard]⟩

section Detector
variable {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
variable {g : Graph.Net signature N B W} {root : B}
variable [DecidableEq N] [DecidableEq B] [DecidableEq W]

def readTree? (g : Graph.Net signature N B W) (root : B) (fuel : Nat) : Option (Tree g) :=
  match OccurrenceData.fuel g fuel (OccurrenceData.initial g root) with
  | .done tree => some tree
  | _ => none

theorem readTree_eq (domain : ReadbackDomain g root) (read : readTree? g root fuel = some t) :
    t = OccurrenceData.readbackTree domain := by
  unfold readTree? at read
  split at read
  next tree run =>
    cases read
    exact Option.some.inj ((OccurrenceData.run_of_fuel _ run).symm.trans (OccurrenceData.readbackTree_run domain))
  all_goals contradiction

/-- Test the ordered marked cut against the actual four lists, using neither
    fan levels nor the support or decision of either native patch. -/
def agrees (m : Marked) (arms : Ports) (tree : Tree g) (pair : Site g) : Bool :=
  [false,true].all fun i => [false,true].all fun j =>
    nativeCell m arms i j == some (LampingRootFanBindings.cell tree pair i j)

theorem agrees_iff {tree : Tree g} {pair : Site g} :
    agrees m arms tree pair = true ↔
      ∀ i j, nativeCell m arms i j = some (LampingRootFanBindings.cell tree pair i j) := by
  simp [agrees,Bool.forall_bool,and_assoc]

/-- The source cut, wire budget and readback budget are supplied to the
    finite test. The fan names, direction and complete incidence come from
    the two graphs. -/
def find (g : Graph.Net signature N B W) (root : B) (m : Marked) (arms : Ports)
    (wireFuel readFuel : Nat) : Option (Site g) := do
  let tree ← readTree? g root readFuel
  guard (tree.erase == LampingProjection.encode m.erase)
  (pairs g wireFuel).find? (agrees m arms tree)

theorem find_sound (domain : ReadbackDomain g root) (found : find g root m arms wireFuel readFuel = some pair) :
    Matches g root (LampingProjection.encode m.erase) ∧
    (∀ i j, nativeCell m arms i j = some (LampingRootFanBindings.cell (OccurrenceData.readbackTree domain) pair i j)) ∧
    ∀ i j v a, Witness pair root i j v a ↔
      ∃ l r, arms.positive i = some l ∧ arms.negative j = some r ∧
        Source.binderAt m.erase v = some a ∧ l v a = true ∧ r v a = true := by
  obtain ⟨tree,done_,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain rfl := readTree_eq domain done_
  by_cases termEq : (OccurrenceData.readbackTree domain).erase = LampingProjection.encode m.erase
  · obtain ⟨t,mt⟩ := domain.2.2
    have matchTerm : Matches g root (LampingProjection.encode m.erase) := by
      rw [← termEq,OccurrenceData.readbackTree_erase,AG.Readback.readback_eq_of_matches _ mt]
      exact mt
    have chosen : (pairs g wireFuel).find? (agrees m arms (OccurrenceData.readbackTree domain)) = some pair := by
      simpa [termEq,guard] using rest
    have same := agrees_iff.mp (List.find?_some chosen)
    refine ⟨matchTerm,same,?_⟩
    intro i j v a
    rw [← native_cell_iff, same i j, ← LampingRootFanBindings.mem_cell domain matchTerm]
    simp
  · simp [termEq,guard,bind,failure] at rest

/-- The test succeeds at some finite budgets exactly when some oriented
    physical corridor on this graph gives all the same addressed lists. -/
theorem find_complete (domain : ReadbackDomain g root) (matching : Matches g root (LampingProjection.encode m.erase)) :
    (∃ wireFuel readFuel, (find g root m arms wireFuel readFuel).isSome = true) ↔
      ∃ pair : Site g, ∀ i j, nativeCell m arms i j =
        some (LampingRootFanBindings.cell (OccurrenceData.readbackTree domain) pair i j) := by
  constructor
  · rintro ⟨w,f,found⟩
    obtain ⟨pair,yes⟩ := Option.isSome_iff_exists.mp found
    exact ⟨pair,(find_sound domain yes).2.1⟩
  · rintro ⟨pair,same⟩
    obtain ⟨n,enough⟩ := OccurrenceData.Unbounded.run_success_has_fuel _ (OccurrenceData.readbackTree_run domain)
    have tree : readTree? g root n = some (OccurrenceData.readbackTree domain) := by simp [readTree?,enough]
    have erase := (OccurrenceData.readbackTree_erase domain).trans (AG.Readback.readback_eq_of_matches domain matching)
    refine ⟨pair.corridor.edges.length,n,?_⟩
    simpa [find,tree,erase,guard] using (show ∃ p ∈ pairs g pair.corridor.edges.length,
        agrees m arms (OccurrenceData.readbackTree domain) p = true from
      ⟨pair,mem_pairs pair (Nat.le_refl _),agrees_iff.mpr same⟩)
end Detector

/-- The graph program begins at the encoding of this same source term. Its
    intermediate graphs need not use the identifiers in the native prefix. -/
abbrev Program (s : SourceDecisionView.Site R A) :=
  ExecutableProgram (ExecutableNet.initial (LampingReferenceFactor.input s.term))

structure Result {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
    (g : Graph.Net signature N B W) where
  cut : Marked
  arms : Ports
  pair : Site g

/-- Only these two budgets and the two actual scripts guide the search.
    The native init and positive/negative node names come from the waiting
    site. All COMM birth alternatives available on the source script are tried. -/
def search (s : SourceDecisionView.Site (LampingCommCriterion.reader P) ReachableSourceReference.closedInputs)
    (prog : Program s) (xs : List Addr) (wireFuel readFuel : Nat) :
    Option (Result prog.result.graph.net) := by
  letI := prog.result.nodeEquality
  letI := prog.result.wireEquality
  exact do
    let k ← CompleteMeetingKeys.key s.term s.state s.positive s.negative
    (CommHistorySearch.readings P s.term s.state.initialNet k xs).findSome? fun (m,arms) =>
      (find prog.result.graph.net (.inl ()) m arms wireFuel readFuel).map (fun pair => ⟨m,arms,pair⟩)

def domain (s : SourceDecisionView.Site R ReachableSourceReference.closedInputs) (prog : Program s) :
    ReadbackDomain prog.result.graph.net (.inl ()) :=
  LampingBindingCursor.trace_domain (by
    rw [LampingReferenceFactor.input,Lambda.Labelled.erase_initLabels]
    exact (LampingProjection.index_scoped _ 0).mpr s.allowed) prog.actual_trace

/-- A path presented in the auxiliary-to-auxiliary direction may be the
    reverse of the rooted loop from the source variable's binder. -/
def corridor (s : SourceDecisionView.Site R A) (prog : Program s) (p : Site prog.result.graph.net) :
    LampingReportAgreement.Corridor s :=
  ⟨prog.result.graph,prog.schemas,prog.actual_trace,p,fun i j pre post _ _ =>
    let edges := pre ++ p.segments i j ++ post
    ∃ v a, LampingBindingCursor.LexicalLoop prog.result.graph.net (.inl ()) v a edges ∨
      LampingBindingCursor.LexicalLoop prog.result.graph.net (.inl ()) v a (reverseEdges edges)⟩

section
variable {s : SourceDecisionView.Site (LampingCommCriterion.reader P) ReachableSourceReference.closedInputs}
    {prog : Program s} {xs : List Addr} {result : Result prog.result.graph.net}

/-- A successful search constructs the very native key and a legal marked
    read at it. Every rooted loop through the resulting physical corridor,
    including wrong-owner proposals, is tested against the individual arms. -/
theorem search_sound (found : search s prog xs wireFuel readFuel = some result) :
    ∃ key, CompleteMeetingKeys.key s.term s.state s.positive s.negative = some key ∧
      CommRowSourceHistory.Reads P s.term s.state.initialNet key xs result.cut result.arms ∧
      Matches prog.result.graph.net (.inl ()) (LampingProjection.encode result.cut.erase) ∧
      ∀ i j v a, Witness result.pair (.inl ()) i j v a ↔
        ∃ l r, result.arms.positive i = some l ∧ result.arms.negative j = some r ∧
          Source.binderAt result.cut.erase v = some a ∧ l v a = true ∧ r v a = true := by
  letI := prog.result.nodeEquality
  letI := prog.result.wireEquality
  obtain ⟨key,named,has⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨m,arms⟩,mem,kept⟩ := List.exists_of_findSome?_eq_some has
  obtain ⟨pair,yes,rfl⟩ := Option.map_eq_some_iff.mp kept
  have valid := find_sound (domain s prog) yes
  exact ⟨key,named,CommHistorySearch.mem_readings.mp mem,valid.1,valid.2.2⟩

/-- For this native prefix, source script and actual graph program, varying
    only the two observation budgets finds a result exactly when some legal
    interpretation of the recovered producer key has the ordered incidence
    lists of a physical corridor on the same graph. -/
theorem search_complete (s : SourceDecisionView.Site (LampingCommCriterion.reader P) ReachableSourceReference.closedInputs)
    (prog : Program s) (xs : List Addr) :
    letI := prog.result.nodeEquality
    letI := prog.result.wireEquality
    (∃ w f, (search s prog xs w f).isSome = true) ↔
      ∃ key, CompleteMeetingKeys.key s.term s.state s.positive s.negative = some key ∧
        ∃ m arms, CommRowSourceHistory.Reads P s.term s.state.initialNet key xs m arms ∧
          Matches prog.result.graph.net (.inl ()) (LampingProjection.encode m.erase) ∧
          ∃ pair : Site prog.result.graph.net, ∀ i j, nativeCell m arms i j =
            some (LampingRootFanBindings.cell (OccurrenceData.readbackTree (domain s prog)) pair i j) := by
  letI := prog.result.nodeEquality
  letI := prog.result.wireEquality
  constructor
  · rintro ⟨w,f,hit⟩
    obtain ⟨r,found⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨key,id,remaining⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨m,arms⟩,member,kept⟩ := List.exists_of_findSome?_eq_some remaining
    obtain ⟨pair,yes,rfl⟩ := Option.map_eq_some_iff.mp kept
    obtain ⟨aligned,cells,_⟩ := find_sound (domain s prog) yes
    exact ⟨key,id,m,arms,CommHistorySearch.mem_readings.mp member,aligned,pair,cells⟩
  · rintro ⟨key,id,m,arms,read,aligned,pair,cells⟩
    obtain ⟨w,f,hit⟩ := (find_complete (domain s prog) aligned).mpr ⟨pair,cells⟩
    refine ⟨w,f,?_⟩
    unfold search
    rw [id]
    apply List.findSome?_isSome_iff.mpr
    exact ⟨(m,arms),CommHistorySearch.mem_readings.mpr read,by simpa using hit⟩

/-- If every cell found by the scan contains a wire, the confirmed native
    reader must perform COMM and the inspected physical corridor performs
    the corresponding graph rewrite with the upstream path ancestors. -/
theorem crossing (found : search s prog xs wireFuel readFuel = some result)
    (four : CommRowSourceHistory.full result.cut result.arms = true) :
    s.allows false ∧ LampingFanAncestorChoice.Realizes s (corridor s prog result.pair) := by
  obtain ⟨key,named,read,matching,admitted⟩ := search_sound found
  obtain ⟨l,r,v,a,pl,nr,bound,hl,hr⟩ := (CommRowSourceHistory.full_iff ..).mp four false true
  have ready := (LampingReportAgreement.ready_iff _).mpr
    (Option.isSome_iff_exists.mpr ⟨false,(CommRowSourceHistory.full_select ..).mp four⟩)
  exact LampingFanAncestorChoice.crossing_rule s (corridor s prog result.pair) named read ready matching
    ((admitted false true v a).mpr ⟨l,r,pl,nr,bound,hl,hr⟩) (by decide) pl nr hl hr
end

/-- Compute the possible rule at these two observed labels in physical
    orientation. The recipe checks their principal connection and distinctness. -/
private def labelledRule (l r : Graph.Label signature) : Option Schema :=
  match l.sort,r.sort with
  | .op .app,.op .lam => if l.index = r.index then some (.beta l.index) else none
  | .op a,.op b => (ExposureScheduling.computeControlPairSchema a b l.index r.index).bind
      (fun (rule,reverse) => if reverse then none else some rule)
  | _,_ => none

private def nextSchema {B : Type} [FiniteNames B] (graph : ExecutableNet B) (fuel : Nat)
    (n : graph.graph.Node) : Option Schema := do
  let g := graph.graph.net
  let principal ← signature.principal (g.label n).sort
  let e ← (follow g fuel (.inl ⟨n,principal⟩)).getLast?
  let .inl other := g.wire e | none
  labelledRule (g.label n) (g.label other.1)

private def nextAt {B : Type} [FiniteNames B] (graph : ExecutableNet B) (fuel : Nat)
    (n : graph.graph.Node) : Option (Σ schema, ExplicitRewriteRecipe graph schema) :=
  match nextSchema graph fuel n with
  | none => none
  | some rule => (LampingNormalEndpointExamples.recipeAt? graph rule fuel n).map (Sigma.mk rule)

/-- All prefixes produced by inspecting each live node as a possible active
    principal, including the empty prefix. Distinct sites with the same
    schema remain available. -/
def programs {B : Type} [FiniteNames B] (wireFuel : Nat) (start : ExecutableNet B) :
    Nat → List (ExecutableProgram start)
  | 0 => [.stop start]
  | depth+1 => .stop start :: (FiniteNames.all : List start.graph.Node).flatMap fun node =>
      match nextAt start wireFuel node with
      | none => []
      | some ⟨_,rule⟩ => (programs wireFuel rule.target depth).map (ExecutableProgram.rewrite rule)

theorem programs_bound {B : Type} [FiniteNames B] {start : ExecutableNet B} {p : ExecutableProgram start}
    (mem : p ∈ programs wireFuel start depth) : p.schemas.length ≤ depth := by
  induction depth generalizing start with
  | zero => obtain rfl := List.mem_singleton.mp mem; exact Nat.zero_le _
  | succ depth ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.zero_le _
    · obtain ⟨n,_,atNode⟩ := List.mem_flatMap.mp rest
      cases here : nextAt start wireFuel n with
      | none => simp [here] at atNode
      | some entry =>
        obtain ⟨schema,rule⟩ := entry
        simp only [here,List.mem_map] at atNode
        obtain ⟨tail,used,rfl⟩ := atNode
        exact Nat.succ_le_succ (ih used)

structure Discovery (s : SourceDecisionView.Site (LampingCommCriterion.reader P) ReachableSourceReference.closedInputs)
    (wireFuel readFuel : Nat) where
  program : Program s
  script : List Addr
  result : Result program.result.graph.net
  found : search s program script wireFuel readFuel = some result

private def tryScript (s : SourceDecisionView.Site (LampingCommCriterion.reader P) ReachableSourceReference.closedInputs)
    (prog : Program s) (wireFuel readFuel : Nat) (xs : List Addr) : Option (Discovery s wireFuel readFuel) :=
  match h : search s prog xs wireFuel readFuel with
  | none => none
  | some r => some ⟨prog,xs,r,h⟩

/-- Starting at both encodings, enumerate the legal source scripts and actual
    physical graph rewrites up to the indicated depths. No source address,
    AG rule script, physical fan names, or current pairing bit is an input. -/
def discover (s : SourceDecisionView.Site (LampingCommCriterion.reader P) ReachableSourceReference.closedInputs)
    (graphDepth sourceDepth wireFuel readFuel : Nat) : Option (Discovery s wireFuel readFuel) :=
  (programs wireFuel (ExecutableNet.initial (LampingReferenceFactor.input s.term)) graphDepth).findSome? fun prog =>
    (LampingReferenceSearch.scripts sourceDepth (FiniteSourceHistory.initial s.term)).findSome?
      (tryScript s prog wireFuel readFuel)

/-- Every source branch in budget and every physical program enumerated at
    this depth is tried until one succeeds. The returned finite evidence
    includes the executable graph program and the actual named native read. -/
theorem discover_iff
    (s : SourceDecisionView.Site (LampingCommCriterion.reader P) ReachableSourceReference.closedInputs) :
    (discover s graphDepth sourceDepth wireFuel readFuel).isSome = true ↔
      ∃ prog ∈ programs wireFuel (ExecutableNet.initial (LampingReferenceFactor.input s.term)) graphDepth,
        ∃ xs, xs.length ≤ sourceDepth ∧ (search s prog xs wireFuel readFuel).isSome = true := by
  have ready (prog : Program s) (xs : List Addr) :
      (tryScript s prog wireFuel readFuel xs).isSome = (search s prog xs wireFuel readFuel).isSome := by
    unfold tryScript
    split <;> simp_all
  simp only [discover,List.findSome?_isSome_iff,ready,LampingReferenceSearch.mem_scripts]
  constructor
  · rintro ⟨p,mem,xs,⟨length,_⟩,found⟩
    exact ⟨p,mem,xs,length,found⟩
  · rintro ⟨p,mem,xs,length,found⟩
    obtain ⟨r,yes⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨_,_,read,_⟩ := search_sound yes
    exact ⟨p,mem,xs,⟨length,_,read.legal⟩,found⟩

private def distinguished {K : Type} : K ⊕ (Unit ⊕ Unit) → Option Bool
  | .inl _ => none
  | .inr (.inl _) => some false
  | .inr (.inr _) => some true

private theorem distinguished_sides {K : Type} (n : K ⊕ (Unit ⊕ Unit)) :
    (distinguished n = some false ↔ n = .inr (.inl ())) ∧
    (distinguished n = some true ↔ n = .inr (.inr ())) := by
  rcases n with _ | (⟨⟩ | ⟨⟩) <;> simp [distinguished]

/-- Recompute the syntax fiber of an actual beta recipe from the two cursor
    arrivals of every redex. The physical recipe renames these nodes into
    its own left-hand side, whose app and lambda are distinguished. -/
def betaSources {B : Type} [FiniteNames B] {g : ExecutableNet B}
    (r : ExplicitRewriteRecipe g (.beta i)) (tree : Tree g.graph.net) : List Lambda.Path :=
  (Lambda.redexPositions tree.erase).filter fun p =>
    (tree.redexCursors p).any fun (app,lam) =>
      distinguished (r.sourceIso.nodes app.arrival.1) == some false &&
      distinguished (r.sourceIso.nodes lam.arrival.1) == some true

theorem betaSources_iff {B : Type} [FiniteNames B] [DecidableEq B] {g : ExecutableNet B} {root : B}
    (r : ExplicitRewriteRecipe g (.beta i)) (domain : ReadbackDomain g.graph.net root) :
    letI := g.nodeEquality
    letI := g.wireEquality
    let tree := OccurrenceData.readbackTree domain
    ∀ p, p ∈ betaSources r tree ↔ p ∈ r.site.betaSyntaxFiber root tree.erase := by
  letI := g.nodeEquality
  letI := g.wireEquality
  let tree := OccurrenceData.readbackTree domain
  obtain ⟨t,mt⟩ := domain.2.2
  have matching : Matches g.graph.net root tree.erase := by
    rw [show tree.erase = t from (OccurrenceData.readbackTree_erase domain).trans (AG.Readback.readback_eq_of_matches domain mt)]
    exact mt
  change ∀ p : Lambda.Path, p ∈ betaSources r tree ↔ p ∈ r.site.betaSyntaxFiber root tree.erase
  intro p
  by_cases valid : p ∈ Lambda.redexPositions tree.erase
  · let redex : Lambda.RedexOcc tree.erase := ⟨p,(Lambda.mem_redexPositions ..).mp valid⟩
    obtain ⟨app,lam,query⟩ := tree.redexCursors_complete p redex.property
    let access := OccurrenceData.ActualRedexCursor.actualAccess _ (OccurrenceData.readbackTree_run domain)
      matching redex query
    have selected := (r.sourceIso.actualRedexAccess access).physical_selection_iff
      r.site.net root tree.erase (.inr (.inl ())) (.inr (.inr ())) (r.sourceIso.matches matching)
    change (p ∈ r.site.betaSyntaxFiber root tree.erase ↔
      r.sourceIso.nodes app.arrival.1 = .inr (.inl ()) ∧ r.sourceIso.nodes lam.arrival.1 = .inr (.inr ())) at selected
    change p ∈ betaSources r tree ↔ _
    simpa [betaSources,List.mem_filter,valid,query,
      (distinguished_sides _).1,(distinguished_sides _).2] using selected.symm
  · have outside : p ∉ r.site.betaSyntaxFiber root tree.erase := by
      intro member
      obtain ⟨redex,_,eq,_,_⟩ := (mem_physicalBetaFiberPaths ..).mp member
      exact valid ((Lambda.mem_redexPositions ..).mpr (eq ▸ redex.property))
    change p ∈ betaSources r tree ↔ _
    simp [betaSources,valid,outside]

private def auxiliary : Schema → Bool
  | .beta _ => false
  | _ => true

/-- This independent check requires the first step to be a beta and the
    tail to be auxiliary. It returns the actual first beta's entire fiber. -/
def firstFiber {B : Type} [FiniteNames B] [DecidableEq B] {g : ExecutableNet B}
    (root : B) (fuel : Nat) : ExecutableProgram g → Option (List Lambda.Path)
  | .rewrite (schema := .beta _) r tail =>
    if tail.schemas.all auxiliary then
      letI := g.nodeEquality
      letI := g.wireEquality
      (readTree? g.graph.net root fuel).map (betaSources r)
    else none
  | _ => none

private theorem address_round (p : Addr) : LampingProjection.address (p.map LampingProjection.direction) = p := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> exact congrArg (_ :: ·) ih

/-- A singleton fiber at the initial beta followed by arbitrary auxiliary
    rewrites gives an actual labelled projection with precisely the native
    script, even when different generations have identical unmarked syntax. -/
theorem first_beta_projection {t : Term} (closed : t.Closed)
    (prog : ExecutableProgram (ExecutableNet.initial (LampingReferenceFactor.input t)))
    (fiber : firstFiber (.inl ()) fuel prog = some [p.map LampingProjection.direction])
    (source : FiniteSourceHistory.step (FiniteSourceHistory.initial t) p = some m) :
    ∃ b hist, LampingPortContinuation.Point t prog.result.graph prog.schemas b hist m ∧
      LampingPortContinuation.script hist = [p] := by
  cases prog with
  | stop | rename => contradiction
  | @rewrite _ s r tail =>
    cases s <;> try contradiction
    rename_i idx
    let original := LampingPortContinuation.start t
    let g := ExecutableNet.initial (LampingReferenceFactor.input t)
    letI := g.nodeEquality
    letI := g.wireEquality
    have ct : Lambda.Closed original.erase := by
      simpa only [original,LampingPortContinuation.start,Lambda.Labelled.erase_initLabels] using
        (LampingProjection.index_scoped t 0).mpr closed
    let domain := LampingBindingCursor.trace_domain (target := g.graph) ct (GraphTrace.refl _)
    have sameTerm : (OccurrenceData.readbackTree domain).erase = original.erase :=
      (OccurrenceData.readbackTree_erase domain).trans (AG.Readback.readback_eq_of_matches domain (encode_closed_matches _ ct 0))
    change (if tail.schemas.all auxiliary then (readTree? g.graph.net (.inl ()) fuel).map (betaSources r) else none) = _ at fiber
    split at fiber
    next aux =>
      obtain ⟨tree,got,shape⟩ := Option.map_eq_some_iff.mp fiber
      obtain rfl := readTree_eq domain got
      have setEq (q : Lambda.Path) : q ∈ [p.map LampingProjection.direction] ↔ q ∈ r.site.betaSyntaxFiber (.inl ()) original.erase := by
        rw [← shape,betaSources_iff r domain,sameTerm]
      have actual : Lambda.BetaAt original.erase (p.map LampingProjection.direction) (LampingProjection.encode m.erase) := by
        simpa only [original,LampingPortContinuation.start,Lambda.Labelled.erase_initLabels,FiniteSourceHistory.initial_erase]
          using LampingProjection.beta_at source
      let step := (Lambda.singleContraction actual).reindex _ setEq
      obtain ⟨b,labels,eq⟩ := Lambda.Labelled.lift_history step.derivation.valid original rfl
      let turn : Lambda.ParallelStep (r.site.betaSyntaxFiber (.inl ()) original.erase) original.erase b.erase :=
        ⟨step.paths,step.markedTarget,step.complete,step.target_eq.trans eq.symm⟩
      let hist := Lambda.ParallelHistory.single turn
      have event : LabelledGraphEvent (.beta idx) g.graph r.target.graph (.inl ()) original b hist :=
        .beta r.kept r.site r.sourceIso (.refl _) turn.complete labels turn.target_eq
      have only (schema : Schema) (member : schema ∈ tail.schemas) (i : Nat) : schema ≠ .beta i := by
        have yes := List.all_eq_true.mp aux schema member
        rintro rfl
        contradiction
      have traced := (LampingPortContinuation.origin t).projected.snoc_event event
      have paths : LampingPortContinuation.script hist = [p] := by
        change [LampingProjection.address (p.map LampingProjection.direction)] = [p]
        rw [address_round]
      refine ⟨b,hist,⟨?_,?_,eq.symm⟩,paths⟩
      · exact traced.append_auxiliary tail.actual_trace only
      · rw [paths]; simpa [FiniteSourceHistory.run] using source
    next => contradiction

namespace Omega

open ReferenceExamples (omega)
open LampingProjection (encode)
open OmegaLampingProducerPorts (leaf)
open OmegaDynamicSource (arm)
open OmegaCommHistories (base)
open OmegaPrefixReplay (conservative)

def native : SourceDecisionView.Site (LampingCommCriterion.reader base) ReachableSourceReference.closedInputs :=
  ⟨allLAPP,omega,by simp [ReachableSourceReference.closedInputs,omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped],
    _,conservative 7,14,7,ProducerShellFrontier.plain_prefix _,ProducerShellFrontier.first_live⟩

/-- No redex addresses or AG action names are supplied for this contact. -/
def inspected := discover native 2 1 24 112

set_option maxRecDepth 60000 in
theorem inspected_some : inspected.isSome = true := by decide +kernel

def certificate := inspected.get inspected_some
abbrev execution := certificate.program
abbrev result := certificate.result

private theorem found : search native execution certificate.script 24 112 = some result := certificate.found

set_option maxRecDepth 60000 in
theorem program_schemas :
    execution.schemas = [.beta 0,.fanAction .lam 0 1 (by decide)] ∧ certificate.script = [[]] := by
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 60000 in
private theorem rows (i j : Bool) :
    nativeCell result.cut result.arms i j = some [(leaf i j,arm i)] := by
  cases i <;> cases j <;> decide +kernel

/-- The independently reconstructed addresses at the seven-step native
    contact are exactly those of rooted loops through the physical corridor. -/
theorem loop_iff (i j : Bool) (v a : Addr) :
    Witness result.pair (.inl ()) i j v a ↔ v = leaf i j ∧ a = arm i := by
  have belong := (search_sound found).choose_spec.2.2.2 i j v a
  rw [← native_cell_iff,rows] at belong
  simpa using belong

set_option maxRecDepth 60000 in
/-- On each of the four possible lexical wires, a single native auxiliary
    accepts precisely the half of the physical corridor traversed by that
    wire's actual rooted loop. The opposite auxiliary is existential here. -/
theorem auxiliary_iff (i side use : Bool) :
    ((∃ j, Witness result.pair (.inl ()) i j (leaf side use) (arm side)) ↔
      OmegaGridGenerations.binding (result.arms.positive i) side use = some true) ∧
    ((∃ j, Witness result.pair (.inl ()) j i (leaf side use) (arm side)) ↔
      OmegaGridGenerations.binding (result.arms.negative i) side use = some true) := by
  simp only [loop_iff,Bool.exists_bool]
  cases i <;> cases side <;> cases use <;> decide +kernel

set_option maxRecDepth 60000 in
theorem first_fiber : firstFiber (.inl ()) 112 execution = some [[]] := by decide +kernel

/-- The actual beta's physical fiber consists of the root singleton. The
    labelled graph projection reaches the same complete marked cut used by
    the native ports, retaining the generation of every variable and binder. -/
theorem projection :
    ∃ b hist, LampingPortContinuation.Point omega execution.result.graph execution.schemas b hist result.cut ∧
      LampingPortContinuation.script hist = certificate.script := by
  obtain ⟨_,_,history,_⟩ := search_sound found
  have ran := history.legal
  rw [program_schemas.2] at ran ⊢
  have source : FiniteSourceHistory.step (FiniteSourceHistory.initial omega) [] = some result.cut := by
    simpa [FiniteSourceHistory.run] using ran
  exact first_beta_projection native.allowed execution (p := []) first_fiber source

theorem realized : native.allows false ∧
    LampingFanAncestorChoice.Realizes native (corridor native execution result.pair) := by
  apply crossing found
  apply (CommRowSourceHistory.full_iff ..).mpr
  intro i j
  have edge := native_cell_iff.mp (show ∃ ws,
    nativeCell result.cut result.arms i j = some ws ∧ (leaf i j,arm i) ∈ ws from ⟨_,rows i j,by simp⟩)
  obtain ⟨l,r,pl,nr,bound,hl,hr⟩ := edge
  exact ⟨l,r,_,_,pl,nr,bound,hl,hr⟩
end Omega
end S8S10.PortOrigin.LampingPortConstruction

