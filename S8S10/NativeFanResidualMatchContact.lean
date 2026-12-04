import S8S10.NativeFanResidualMatchHistory
import S8S10.LampingFanAncestorChoice
import S8S10.FixedReference

namespace S8S10.PortOrigin.NativeFanResidualMatch

open Lamping AG Graph

variable {B : Type} [FiniteNames B]

abbrev NodeEnd (g : ActualNet B) := NodePort AG.signature g.Node g.net.label

/-- Follow actual wires from a specified port, moving to the opposite
side of each transparent vertex. Reaching a boundary or running out of
transparent steps produces no node. -/
def follow (g : ActualNet B) : Nat → AG.Endpoint g.net → Option (NodeEnd g × List (AG.Endpoint g.net))
  | 0,e => match g.net.wire e with
    | .inl p => some (p,[e])
    | .inr _ => none
  | fuel+1,e => match g.net.wire e with
    | .inl p => some (p,[e])
    | .inr (.inl _) => none
    | .inr (.inr (w,d)) => (follow g fuel (.inr (.inr (w,!d)))).map fun (p,es) => (p,e :: es)

private inductive Walk (g : ActualNet B) : AG.Endpoint g.net → NodeEnd g → List (AG.Endpoint g.net) → Prop where
  | arrives {e p} (wire : g.net.wire e = .inl p) : Walk g e p [e]
  | through {e w d p es} (wire : g.net.wire e = .inr (.inr (w,d)))
      (rest : Walk g (.inr (.inr (w,!d))) p es) : Walk g e p (e :: es)

private theorem follow_sound {g : ActualNet B} {fuel : Nat} {e p es}
    (answer : follow g fuel e = some (p,es)) : Walk g e p es := by
  induction fuel generalizing e p es with
  | zero =>
    cases hit : g.net.wire e with
    | inl q =>
      obtain ⟨rfl,rfl⟩ := by simpa [follow,hit] using answer
      exact .arrives hit
    | inr q => simp [follow,hit] at answer
  | succ fuel ih =>
    cases hit : g.net.wire e with
    | inl q =>
      obtain ⟨rfl,rfl⟩ := by simpa [follow,hit] using answer
      exact .arrives hit
    | inr q =>
      rcases q with b | ⟨w,d⟩
      · simp [follow,hit] at answer
      · cases later : follow g fuel (.inr (.inr (w,!d))) with
        | none => simp [follow,hit,later] at answer
        | some v =>
          obtain ⟨last,edges⟩ := v
          obtain ⟨rfl,rfl⟩ := by simpa [follow,hit,later] using answer
          exact .through hit (ih later)

private theorem Walk.geometry {g : ActualNet B} {e p es} (path : Walk g e p es) :
    es.head? = some e ∧ es.getLast? = some (g.net.wire (.inl p)) ∧
    ∀ x y, (x,y) ∈ es.zip es.tail → ∃ w d, g.net.wire x = .inr (.inr (w,d)) ∧ y = .inr (.inr (w,!d)) := by
  induction path with
  | arrives wire => exact ⟨rfl,congrArg some (wire ▸ (g.net.wire.involutive _).symm),by simp⟩
  | @through e w d p es wire _ ih =>
    obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp ih.1
    refine ⟨rfl,ih.2.1,?_⟩
    intro x y mem
    rcases List.mem_cons.mp mem with h | h
    · cases h
      exact ⟨w,d,wire,rfl⟩
    · exact ih.2.2 x y h

private theorem Walk.read {g : ActualNet B} {e p es} (path : Walk g e p es) (fuel : Nat)
    (enough : es.length ≤ fuel+1) : follow g fuel e = some (p,es) := by
  induction path generalizing fuel with
  | arrives hit => cases fuel <;> simp [follow,hit]
  | through hit rest ih =>
    cases fuel with
    | zero =>
      obtain ⟨tail,edges⟩ := List.head?_eq_some_iff.mp rest.geometry.1
      simp [edges] at enough
    | succ fuel =>
      simp only [List.length_cons,Nat.add_le_add_iff_right] at enough
      simp [follow,hit,ih fuel enough]

private theorem corridor_walk {g : ActualNet B} (c : TransparentCorridor g.net) : Walk g (.inl c.first) c.last c.edges := by
  obtain ⟨tail,es⟩ := List.head?_eq_some_iff.mp c.start
  have go (e : AG.Endpoint g.net) (rest : List (AG.Endpoint g.net))
      (last : (e :: rest).getLast? = some (g.net.wire (.inl c.last)))
      (steps : ∀ x y, (x,y) ∈ (e :: rest).zip rest → ∃ w d, g.net.wire x = .inr (.inr (w,d)) ∧ y = .inr (.inr (w,!d))) :
      Walk g e c.last (e :: rest) := by
    induction rest generalizing e with
    | nil =>
      apply Walk.arrives
      have eq : e = g.net.wire (.inl c.last) := Option.some.inj last
      rw [eq]
      exact g.net.wire.involutive _
    | cons z zs ih =>
      obtain ⟨w,d,wire,rfl⟩ := steps e z (.head _)
      exact .through wire (ih _ last fun x y mem => steps x y (.tail _ mem))
  rw [es]
  exact go _ _ (es ▸ c.finish) (fun x y mem => c.transparent x y (by simpa [es] using mem))

theorem follow_corridor {g : ActualNet B} (c : TransparentCorridor g.net) (fuel : Nat)
    (enough : c.edges.length ≤ fuel+1) : follow g fuel (.inl c.first) = some (c.last,c.edges) :=
  (corridor_walk c).read fuel enough

def principalPort {g : ActualNet B} (fan : LampingRootFanSite.Fan g.net) : NodeEnd g :=
  ⟨fan.val,fan.property.symm ▸ (.inl () : Port (.op .fan))⟩

private theorem port_back {k : Kind} (h : k = .op .fan) (p : Port k)
    (eq : (h ▸ p : Port (.op .fan)) = .inl ()) : p = h.symm ▸ (.inl () : Port (.op .fan)) := by
  cases h
  exact eq

private instance : DecidableEq (Port (.op .fan)) := inferInstanceAs (DecidableEq (Unit ⊕ Bool))

def readPrincipal (g : ActualNet B) (p : NodeEnd g) :
    Option {f : LampingRootFanSite.Fan g.net // p = principalPort f} :=
  if kind : (g.net.label p.1).sort = .op .fan then
    if atPrincipal : (kind ▸ p.2 : Port (.op .fan)) = .inl () then
      some ⟨⟨p.1,kind⟩,Sigma.ext rfl (heq_of_eq (port_back kind p.2 atPrincipal))⟩
    else none
  else none

private theorem cast_twice {k : Kind} (eq : k = .op .fan) :
    (eq ▸ (eq.symm ▸ (.inl () : Port (.op .fan)) : Port k) : Port (.op .fan)) = .inl () := by cases eq; rfl

theorem read_of_fan {g : ActualNet B} (f : LampingRootFanSite.Fan g.net) :
    readPrincipal g (principalPort f) = some ⟨f,rfl⟩ := by
  simp only [readPrincipal,principalPort,dif_pos f.property,dif_pos (cast_twice f.property)]

/-- The opposite node is an output. The route records exactly the edges
returned by the wire walk. -/
def sighting (g : ActualNet B) (fuel : Nat) (left : LampingRootFanSite.Fan g.net) :
    Option {pair : LampingRootFanSite.Site g.net // pair.left = left} :=
  match run : follow g fuel (.inl (principalPort left)) with
  | none => none
  | some (p,es) =>
    (readPrincipal g p).map fun right =>
      let geom := (follow_sound run).geometry
      let corridor : TransparentCorridor g.net := ⟨principalPort left,p,es,geom.1,geom.2.1,geom.2.2⟩
      ⟨⟨left,right.val,corridor,rfl,congrArg Sum.inl right.property⟩,rfl⟩

theorem sighting_complete {g : ActualNet B} (pair : LampingRootFanSite.Site g.net) (fuel : Nat)
    (enough : pair.corridor.edges.length ≤ fuel+1) :
    ∃ found, sighting g fuel pair.left = some found ∧ found.val = pair := by
  obtain ⟨left,right,⟨first,last,es,start,finish,through⟩,entry,exitPort⟩ := pair
  have a : first = principalPort left := Sum.inl.inj entry
  have b : last = principalPort right := Sum.inl.inj exitPort
  subst first
  subst last
  let c : TransparentCorridor g.net := ⟨principalPort left,principalPort right,es,start,finish,through⟩
  have walk : follow g fuel (.inl (principalPort left)) = some (principalPort right,es) := follow_corridor c fuel enough
  dsimp only
  unfold sighting
  split
  next absent => rw [walk] at absent; contradiction
  next p es' hit =>
    obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans walk))
    subst p
    subst es'
    rw [read_of_fan]
    exact ⟨_,rfl,rfl⟩

variable {g h : ActualNet B}

/-- These two residual identities are checked after the graph walk has
returned the second name. The search takes no candidate second node. -/
structure Matched (d : History o r t fs g h ss) (table : Nat → g.Node → Bool) (p n : Nat) where
  site : LampingRootFanSite.Site h.net
  left : d.matchNode table p site.left.val = true
  right : d.matchNode table n site.right.val = true

def findAt (d : History o r t fs g h ss) (table : Nat → g.Node → Bool) (p n fuel : Nat) (v : h.Node) :
    Option (Matched d table p n) :=
  if lhs : d.matchNode table p v = true then
    if kind : (h.net.label v).sort = .op .fan then
      (sighting h fuel ⟨v,kind⟩).bind fun seen =>
        if rhs : d.matchNode table n seen.val.right.val = true then
          some ⟨seen.val,by rw [seen.property]; exact lhs,rhs⟩
        else none
    else none
  else none

def contacts (d : History o r t fs g h ss) (table : Nat → g.Node → Bool) (p n fuel : Nat) :=
  (FiniteNames.all (α := h.Node)).filterMap (findAt d table p n fuel)

theorem contacts_complete (d : History o r t fs g h ss) (table : Nat → g.Node → Bool) (p n fuel : Nat)
    (site : LampingRootFanSite.Site h.net) (lhs : d.matchNode table p site.left.val = true)
    (rhs : d.matchNode table n site.right.val = true) (enough : site.corridor.edges.length ≤ fuel+1) :
    ∃ found ∈ contacts d table p n fuel, found.site = site := by
  obtain ⟨seen,read,same⟩ := sighting_complete site fuel enough
  have exactRead : sighting h fuel site.left = some ⟨site,rfl⟩ :=
    read.trans (congrArg some (Subtype.ext same))
  refine ⟨⟨site,lhs,rhs⟩,List.mem_filterMap.mpr ⟨site.left.val,FiniteNames.complete _,?_⟩,rfl⟩
  simp only [findAt,dif_pos lhs,dif_pos site.left.property,exactRead,Option.bind_some,dif_pos rhs]

private theorem Walk.at_mem {g : ActualNet B} {e p es} (path : Walk g e p es) (v : AG.Endpoint g.net)
    (mem : v ∈ es) : ∃ tail, Walk g v p tail ∧ tail.length ≤ es.length := by
  induction path with
  | arrives wire =>
    cases List.mem_singleton.mp mem
    exact ⟨_,.arrives wire,Nat.le_refl _⟩
  | through wire rest ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,.through wire rest,Nat.le_refl _⟩
    · obtain ⟨tail,part,size⟩ := ih later
      exact ⟨tail,part,Nat.le_succ_of_le size⟩

private theorem Walk.nodup {g : ActualNet B} {e p es} (path : Walk g e p es) : es.Nodup := by
  induction path with
  | arrives => simp
  | @through e w d p es wire rest ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro repeated
    obtain ⟨vs,short,len⟩ := rest.at_mem e repeated
    let whole := Walk.through wire rest
    have a := whole.read (es.length+vs.length+1) (by simp; omega)
    have b := short.read (es.length+vs.length+1) (by omega)
    have eq : e :: es = vs := (Prod.mk.inj (Option.some.inj (a.symm.trans b))).2
    simp [← eq] at len
    omega

private theorem distinct_count {A : Type} {xs ys : List A} (nd : xs.Nodup)
    (subset : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,nd'⟩ := List.nodup_cons.mp nd
    have hx := subset x (.head _)
    have smaller := ih (ys := ys.erase x) nd' fun z mem =>
      (List.mem_erase_of_ne (fun (eq : z = x) => absent (eq ▸ mem))).mpr (subset z (.tail _ mem))
    rw [List.length_erase_of_mem hx] at smaller
    have nonzero : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

variable {d : History o r t fs g h ss} {table : Nat → g.Node → Bool} {p n : Nat}

def History.carried (d : History o r t fs g h ss) (v : h.Node) : Nat :=
  let (root,births) := d.graphRoute.back v
  NativeFanDynamicResiduals.levels births (g.net.label root).index

def Matched.choice (m : Matched d table p n) := decide (d.carried m.site.left.val = d.carried m.site.right.val)

private theorem Matched.index_choice (m : Matched d table p n) :
    m.choice = decide ((h.net.label m.site.left.val).index = (h.net.label m.site.right.val).index) := by
  simp only [Matched.choice,History.carried,d.graphRoute.index_back]

/-- Compare all four pairs against actual labels of the discovered
corridor. The contexts at its two exterior seams are existential here. -/
theorem Matched.four_ports (m : Matched d table p n) (x y : Bool) :
    Patch.supports m.choice x y = true ↔ ∃ a b, Labelling h.net (m.site.segments x y) a b := by
  rw [m.index_choice,LampingFanRoutes.native_support]
  constructor
  · rintro ⟨a,b,route⟩
    have outside : LampingAmbientFan.outside m.site [] [] a b x y a b := ⟨.single _ _,.single _ _⟩
    exact ⟨a,b,by simpa only [List.nil_append,List.append_nil] using LampingAmbientFan.plug m.site outside route⟩
  · rintro ⟨a,b,path⟩
    obtain ⟨u,v,first,route,last⟩ := m.site.split x y [] [] (by simpa using path)
    cases first
    cases last
    exact ⟨a,b,route⟩

theorem Matched.forced (m : Matched d table p n) (bit : Bool) :
    (∀ x y, Patch.supports bit x y = true ↔ ∃ a b, Labelling h.net (m.site.segments x y) a b) ↔ bit = m.choice := by
  refine ⟨fun fit => ?_,fun eq => eq ▸ m.four_ports⟩
  have test := (fit false true).trans (m.four_ports false true).symm
  cases bit <;> cases pick : m.choice <;> simp_all [Patch.supports_ann,Patch.supports_comm]

/-- A source binding report may impose additional conditions on its
exterior paths. The totality, alignment and coverage for that report are
explicit; the target fan and both indices come from the physical scan. -/
theorem Matched.report (m : Matched d table p n) (test : LampingReportAgreement.Paths h.net) {w : FanJointWitness.Cells}
    (total : ∀ x y, (w x y).isSome = true)
    (alignment : ∀ x y, BindingChoice.binding w x y ↔ LampingReportAgreement.passes m.site test x y)
    (coverage : ∀ x y, LampingContextCoverage.Covers (LampingReportAgreement.outside m.site test)
      (h.net.label m.site.left.val).index (h.net.label m.site.right.val).index x y) :
    BindingChoice.select w = some m.choice :=
  (LampingReportAgreement.one_table m.site test total alignment coverage).trans
    ((LampingFanDispatch.computed ..).trans (congrArg some m.index_choice.symm))

open Readback ExposureScheduling

/-- The oriented recipe fires at the same returned corridor of a traced
graph. Its inverse path witnesses belong to this concrete replacement. -/
theorem Matched.classical_extension {source : Lambda.Term} {g h : ActualNet (AG.Boundary source)}
    {d : History o r t fs g h ss} {table : Nat → g.Node → Bool} (m : Matched d table p n)
    (prior : GraphTrace (ActualNet.initial source) g earlier) [DecidableEq h.Node] [DecidableEq h.Wire] :
    ∃ sc, computeControlPairSchema .fan .fan (h.net.label m.site.left.val).index (h.net.label m.site.right.val).index = some sc ∧
      LampingFanDispatch.decision sc = some m.choice ∧
      ∃ recipe : ExplicitRewriteRecipe (ExecutableNet.ofNet h.net) sc.1,
        GraphStep sc.1 h recipe.target.graph ∧ GraphTrace (ActualNet.initial source) recipe.target.graph (earlier ++ ss ++ [sc.1]) ∧
        LampingFanAncestorChoice.Ancestors recipe m.choice := by
  have diag : Patch.supports m.choice false false = true := by cases m.choice <;> rfl
  obtain ⟨a,b,pass⟩ := (m.four_ports false false).mp diag
  let test : LampingReportAgreement.Paths h.net := fun _ _ _ _ _ _ => True
  have seen : LampingReportAgreement.passes m.site test false false := ⟨[],[],a,b,trivial,by simpa using pass⟩
  obtain ⟨sc,selected,fit⟩ := LampingReportAgreement.schema_of_pass m.site seen
  have computed := LampingFanDispatch.computed (h.net.label m.site.left.val).index (h.net.label m.site.right.val).index
  rw [selected,Option.bind_some,← m.index_choice] at computed
  let trace := prior.trans d.graphRoute.graphTrace
  let recipe := LampingFanAncestorChoice.recipe m.site (initial_trace_flowBalance _ _ _ trace) fit
  exact ⟨sc,selected,computed,recipe,recipe.actual_step,trace.trans (.single recipe.actual_step),
    LampingFanAncestorChoice.ancestors recipe computed⟩

/-- Commit at the named current raw contact. Earlier frames keep the
oracle that produced their exact stored labels and states. -/
def voteAt (base : Oracle) (time p n : Nat) (bit : Bool) : Oracle := fun state v w =>
  if state.past.length = time ∧ v = p ∧ w = n then bit else base state v w

private theorem prefix_vote {time p n : Nat} {bit : Bool} (tr : Schedule.Trace (RefFire o) fs r t)
    (before : t.past.length ≤ time) : Schedule.Trace (RefFire (voteAt o time p n bit)) fs r t := by
  induction tr with
  | nil => exact .nil
  | @cons start frame middle frames finish fire tail ih =>
    have grows : start.past.length < middle.past.length := by cases fire; simp
    have size := congrArg List.length (FixedReference.past_of_trace tail)
    simp only [List.length_append,List.length_reverse] at size
    have early : start.past.length ≠ time := by omega
    refine .cons ?_ (ih before)
    cases fire with
    | @fire v w a b rhs enabled patch =>
      have answer : voteAt o time p n bit start v w = o start v w := by simp [voteAt,early]
      have next := @RefFire.fire (voteAt o time p n bit) start v w a b rhs enabled (answer.symm ▸ patch)
      simpa only [frameOf,answer] using next

theorem Matched.native_extension (m : Matched d table p n) (live : HistoryOracle.LiveFan t p n) :
    let selected := voteAt o t.past.length p n m.choice
    let frame := frameOf selected t p n .dupPos .dupNeg
    ∃ u, RefFire selected t frame u ∧ Schedule.Trace (RefFire selected) (fs ++ [frame]) r u ∧
      frame.action.pairing = some m.choice := by
  let selected := voteAt o t.past.length p n m.choice
  have vote : selected t p n = m.choice := by simp [selected,voteAt]
  obtain ⟨rhs,patch⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl (selected t p n))
  have step := @RefFire.fire selected t p n .dupPos .dupNeg rhs live patch
  exact ⟨_,step,(prefix_vote d.nativeTrace (Nat.le_refl _)).append (.cons step .nil),congrArg some vote⟩

/-- One finite bound computed from the actual graph works for every
starting fan. A terminating deterministic wire walk cannot revisit a
departure: from it both the full path and a shorter suffix would finish. -/
def wireFuel (g : ActualNet B) := (FiniteNames.all (α := AG.Endpoint g.net)).length

theorem scan_exact (d : History o r t fs g h ss) (table : Nat → g.Node → Bool) (p n : Nat)
    (site : LampingRootFanSite.Site h.net) :
    (∃ m ∈ contacts d table p n (wireFuel h), m.site = site) ↔
      d.matchNode table p site.left.val = true ∧ d.matchNode table n site.right.val = true := by
  constructor
  · rintro ⟨m,_,rfl⟩
    exact ⟨m.left,m.right⟩
  · rintro ⟨lhs,rhs⟩
    apply contacts_complete d table p n _ site lhs rhs
    have bound : site.corridor.edges.length ≤ wireFuel h :=
      distinct_count (corridor_walk site.corridor).nodup fun e _ => FiniteNames.complete e
    omega

open LampingReferenceFactor (input initial)
open NativeFanDynamicResiduals (seeds seedAt)

/-- For a complete source input the start table itself can be computed
from the native compiler fork and the two saved use addresses. -/
def compilerTable (A : Placement) (src : Term) (n : Nat) (v : (initial src).Node) : Bool :=
  letI : DecidableEq (initial src).Node := (encodedCarrierEquality 0 (input src)).1
  (SourceForkRequests.lookup A src n).any fun q => (seeds src (.fork q)).contains v

theorem compilerTable_iff {A : Placement} {src : Term} {n : Nat} {v : (initial src).Node} :
    compilerTable A src n v = true ↔ ∃ q, SourceForkRequests.lookup A src n = some q ∧
      ∃ l ∈ q.left, ∃ r ∈ q.right, seedAt src q l r = some v := by
  letI : DecidableEq (initial src).Node := (encodedCarrierEquality 0 (input src)).1
  cases eq : SourceForkRequests.lookup A src n with
  | none => simp [compilerTable,eq]
  | some q => simp [compilerTable,eq,NativeFanDynamicResiduals.mem_seeds,BilateralPortAncestry.Origin.leaves]

/-- The physical suffix is unrestricted in length. The native pair is
tested in its actual current net before scanning its registered AG
descendants. -/
def liveContacts {A : Placement} {src : Term} {h : LampingReferenceFactor.GraphFor src}
    (d : History o (refInit A src) t fs (initial src) h ss) (p n : Nat) :
    List (Matched d (compilerTable A src) p n) := by
  letI : Decidable (HistoryOracle.LiveFan t p n) := by unfold HistoryOracle.LiveFan ActiveAt Net.HasWire; infer_instance
  exact if HistoryOracle.LiveFan t p n then contacts d (compilerTable A src) p n (wireFuel h) else []

theorem liveContacts_exact {A : Placement} {src : Term} {h : LampingReferenceFactor.GraphFor src}
    (d : History o (refInit A src) t fs (initial src) h ss) (p n : Nat) (site : LampingRootFanSite.Site h.net) :
    (∃ m ∈ liveContacts d p n, m.site = site) ↔ HistoryOracle.LiveFan t p n ∧
      d.matchNode (compilerTable A src) p site.left.val = true ∧ d.matchNode (compilerTable A src) n site.right.val = true := by
  by_cases live : HistoryOracle.LiveFan t p n
  · simpa [liveContacts,live] using scan_exact d (compilerTable A src) p n site
  · simp [liveContacts,live]

end S8S10.PortOrigin.NativeFanResidualMatch
