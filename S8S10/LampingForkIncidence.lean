import S8S10.LampingSourceRealization
import S8S10.SpreadCopyPairingSpec

namespace S8S10.PortOrigin.LampingForkIncidence

open Lamping
open Source (Addr subtermAt)
open Development (Marked)
open FiniteSourceHistory (initial step)
open CompilerForkPath (arm)
open GroupedRequestMachine (absoluteUses)
open LampingProjection (AccessBinds encode)

/-- A moving lambda port also tells us which end of the lexical wire it
    carries. A compiler fork supplies just the group of original uses. -/
inductive Focus where
  | binder (address : Addr)
  | variable (address : Addr)
  | any
  deriving DecidableEq

structure Pin where
  group : List Addr
  focus : Focus
  deriving DecidableEq

def Pin.fromOrigin (forkAt : Nat → Option Compiler.CompiledForks.Origin)
    (record : Option SpreadCopyOrigins.OriginAt) (i : Bool) : Option Pin := do
  let past ← record
  let original ← past.request
  let fork ← forkAt original
  let focus ← match past with
    | .front obj .binder _ => some (.binder obj.location)
    | .front obj .body _ => some (.variable (obj.location ++ [.body]))
    | .fork _ => some .any
    | _ => none
  return ⟨absoluteUses fork i,focus⟩

/-- Recover each auxiliary separately from its native producer and compiler
    fork. Neither its opposite fan nor a patch is an input. -/
def pin (r : RefState) (id : Nat) (tag : Tag) :=
  Pin.fromOrigin (SourcePlacementRecovery.fork? r) (SpreadCopyOrigins.atNode r id tag)

def Pin.sees (p : Pin) (use leaf owner : Addr) : Prop :=
  (use ∈ p.group ∨ leaf ∈ p.group) ∧
    match p.focus with
    | .binder atLam => owner = atLam
    | .variable atVar => leaf = atVar
    | .any => True

variable {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
  (g : Graph.Net AG.signature N B W) (root : B)

/-- Inspect the two immediate parents of each endpoint of a copied lexical
    wire. Its variable and binder must be connected by an actual root access. -/
def Wire (s u : Marked) (left right : Pin) (v b : Addr) : Prop :=
  ∃ varUse leaf lamUse owner,
    SourceEventOrigins.read s u v = some [varUse,leaf] ∧
    SourceEventOrigins.read s u b = some [lamUse,owner] ∧
    left.sees lamUse leaf owner ∧ right.sees varUse leaf owner ∧ AccessBinds g root v b

def Cell (s u : Marked) (r : RefState) (p n : Nat) (i j : Bool) (v b : Addr) : Prop :=
  ∃ left right, pin r p .dupPos i = some left ∧ pin r n .dupNeg j = some right ∧
    Wire g root s u left right v b

private theorem marked (part : subtermAt s.erase p = some t) :
    ∃ m, RepeatedSource.markAt s p = some m := by
  induction p generalizing s with
  | nil => cases s <;> exact ⟨_,rfl⟩
  | cons d p ih => cases s <;> cases d <;> first | exact ih part | cases part

/-- For an arbitrary reachable marked source beta, compare even a *wrong*
    candidate binder. The two pin tests read the same pair of source parents.
    The matching graph determines which dynamic copy owns the variable. -/
theorem wire_iff (matching : AG.Matches g root (encode u.erase))
    (past : FiniteSourceHistory.Reach (initial t) s) (fire : step s cut = some u)
    (redex : RepeatedLocalHistory.subtree s cut = some (.app appMark (.lam lamMark body) arg))
    (owned : CopiedSourceBinder.Owns arg.erase owner inside)
    (useV : subtermAt body.erase v = some (.var (v.count .body)))
    (useW : subtermAt body.erase w = some (.var (w.count .body))) :
    let leaf := cut ++ .arg :: (owner ++ .body :: inside)
    let lam := cut ++ .arg :: owner
    let site := cut ++ .fn :: .body :: v
    Wire g root s u left right (cut ++ (v ++ (owner ++ .body :: inside))) (cut ++ (w ++ owner)) ↔
      v = w ∧ left.sees site leaf lam ∧ right.sees site leaf lam := by
  obtain ⟨inner,atLam,atVar⟩ := owned
  have leaf := (LampingProjection.descend atLam (.body :: inside)).trans atVar
  obtain ⟨_,varMark⟩ := marked leaf
  obtain ⟨_,binderMark⟩ := marked atLam
  obtain ⟨_,mv⟩ := marked useV
  obtain ⟨_,mw⟩ := marked useW
  obtain ⟨bind,parentsV,parentsB⟩ := SourceEventOrigins.binding_iff past fire redex
    ⟨inner,atLam,atVar⟩ useV useW mv mw varMark binderMark
  simp only [parentsV,parentsB,Option.bind_some,List.head?_cons,Option.some.injEq,
    List.append_cancel_left_eq,List.cons.injEq,true_and] at bind
  dsimp only
  simp [Wire,parentsV,parentsB,LampingProjection.accessBinds_iff g root matching,bind]
  grind

/-- The range of a copied lexical wire is specified by source occurrences
    in the redex. This window excludes wires outside the selected argument. -/
def Occupied (s u : Marked) (r : RefState) (p n : Nat) (cut owner : Addr)
    (body arg : Term) (i j : Bool) : Prop :=
  ∃ v inside binder, subtermAt body v = some (.var (v.count .body)) ∧
    CopiedSourceBinder.Owns arg owner inside ∧
    Cell g root s u r p n i j (cut ++ (v ++ (owner ++ .body :: inside))) binder

private theorem first_wire (matching : AG.Matches g root (encode u.erase))
    (fire : step (initial t) cut = some u)
    (redex : subtermAt t cut = some (.app (.lam body) arg))
    (owned : CopiedSourceBinder.Owns arg owner inside)
    (useV : subtermAt body v = some (.var (v.count .body))) (left right : Pin) :
    Wire g root (initial t) u left right (cut ++ (v ++ (owner ++ .body :: inside))) binder ↔
      binder = cut ++ (v ++ owner) ∧
      left.sees (cut ++ .fn :: .body :: v) (cut ++ .arg :: (owner ++ .body :: inside)) (cut ++ .arg :: owner) ∧
      right.sees (cut ++ .fn :: .body :: v) (cut ++ .arg :: (owner ++ .body :: inside)) (cut ++ .arg :: owner) := by
  have sub := (CompiledForkBeta.initial_subtree t cut).trans (congrArg _ redex)
  let b := CompiledForkBeta.stamp ((cut ++ [.fn]) ++ [.body]) body
  let a := CompiledForkBeta.stamp (cut ++ [.arg]) arg
  change RepeatedLocalHistory.subtree (initial t) cut = some (.app _ (.lam _ b) a) at sub
  have hv : subtermAt b.erase v = some (.var (v.count .body)) := by
    simpa only [b,CompiledForkBeta.stamp_erase] using useV
  have ho : CopiedSourceBinder.Owns a.erase owner inside := by
    simpa only [a,CompiledForkBeta.stamp_erase] using owned
  have same := wire_iff g root (left := left) (right := right) matching (.refl _) fire sub ho hv hv
  have binds := (SourceEventCells.lexical fire sub ho hv hv).mpr rfl
  simp only [List.append_assoc] at binds
  constructor
  · intro obs
    have access : AccessBinds g root (cut ++ (v ++ (owner ++ .body :: inside))) binder := by
      obtain ⟨_,_,_,_,_,_,_,_,access⟩ := obs
      exact access
    have read := (LampingProjection.accessBinds_iff g root matching).mp access
    have eq := Option.some.inj (read.symm.trans binds)
    subst binder
    exact ⟨rfl,(same.mp obs).2⟩
  · rintro ⟨rfl,seen⟩
    exact same.mpr ⟨rfl,seen⟩

private theorem outside_group {d : Compiler.CompiledForks.Origin}
    (owner : d.owner = cut ++ [.fn]) (v q : Addr) (i : Bool) :
    ((cut ++ .fn :: .body :: v) ∈ absoluteUses d i ∨
      (cut ++ .arg :: q) ∈ absoluteUses d i) ↔ v ∈ arm d i := by
  simp [ForkChainLabels.absolute_arm,owner,List.append_assoc]

private theorem inside_group {d : Compiler.CompiledForks.Origin}
    (atArg : d.owner = (cut ++ [.arg]) ++ owner) (v q : Addr) (i : Bool) :
    ((cut ++ .fn :: .body :: v) ∈ absoluteUses d i ∨
      (cut ++ .arg :: (owner ++ .body :: q)) ∈ absoluteUses d i) ↔ q ∈ arm d i := by
  simp [ForkChainLabels.absolute_arm,atArg,List.append_assoc]

theorem first_cell (matching : AG.Matches g root (encode u.erase))
    (fire : step (initial t) cut = some u)
    (redex : subtermAt t cut = some (.app (.lam body) arg))
    (owned : CopiedSourceBinder.Owns arg owner inside)
    (useV : subtermAt body v = some (.var (v.count .body)))
    (hp : pin r p .dupPos i = some left) (hn : pin r n .dupNeg j = some right) :
    Cell g root (initial t) u r p n i j (cut ++ (v ++ (owner ++ .body :: inside))) binder ↔
      binder = cut ++ (v ++ owner) ∧
      left.sees (cut ++ .fn :: .body :: v) (cut ++ .arg :: (owner ++ .body :: inside)) (cut ++ .arg :: owner) ∧
      right.sees (cut ++ .fn :: .body :: v) (cut ++ .arg :: (owner ++ .body :: inside)) (cut ++ .arg :: owner) := by
  rw [← first_wire g root matching fire redex owned useV left right]
  constructor
  · rintro ⟨x,y,hx,hy,w⟩
    cases Option.some.inj (hp.symm.trans hx)
    cases Option.some.inj (hn.symm.trans hy)
    exact w
  · exact fun w => ⟨left,right,hp,hn,w⟩

/-- Two fronts follow the same compiler descent. At each socket the actual
    wire identifies one copied use and the leaf reached by the body front. -/
theorem meeting_wire (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : SpreadCopyMeeting.locate r p n = some m)
    (fire : step (initial t) m.cut = some u) (matching : AG.Matches g root (encode u.erase))
    (owned : CopiedSourceBinder.Owns m.argument m.owner inside)
    (useV : subtermAt m.fork.body v = some (.var (v.count .body))) :
    Cell g root (initial t) u r p n i j (m.cut ++ (v ++ (m.owner ++ .body :: inside))) binder ↔
      binder = m.cut ++ (v ++ m.owner) ∧ v ∈ arm m.fork i ∧ v ∈ arm m.fork j ∧ inside = m.inside := by
  obtain ⟨pos,neg,fork,_,h⟩ := SpreadCopyMeeting.located ct pre hit
  have negFork : Compiler.CompiledForks.rootLookup A t m.neg.leaf = some m.fork :=
    SpreadCopyMeeting.leaf_eq ct h ▸ fork
  have hp : pin r p .dupPos i = some ⟨absoluteUses m.fork i,.binder m.pos.obj.location⟩ := by
    simp [pin,Pin.fromOrigin,pos,SpreadCopyOrigins.OriginAt.request,SourcePlacementRecovery.fork_of_steps ct pre,fork]
  have hn : pin r n .dupNeg j = some ⟨absoluteUses m.fork j,.variable (m.neg.obj.location ++ [.body])⟩ := by
    simp [pin,Pin.fromOrigin,neg,SpreadCopyOrigins.OriginAt.request,SourcePlacementRecovery.fork_of_steps ct pre,negFork]
  rw [first_cell g root matching fire h.redex owned useV hp hn]
  simp [Pin.sees,outside_group h.fn,h.negative,h.positive,List.append_assoc]

/-- A front facing the binder tree inside the argument reads independent
    coordinates of the very same source wire. -/
theorem crossing_wire (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : SpreadCopyCrossing.locate r p n = some m)
    (fire : step (initial t) m.cut = some u) (matching : AG.Matches g root (encode u.erase))
    (owned : CopiedSourceBinder.Owns m.arg m.owner inside)
    (useV : subtermAt m.outer.body v = some (.var (v.count .body))) :
    Cell g root (initial t) u r p n i j (m.cut ++ (v ++ (m.owner ++ .body :: inside))) binder ↔
      binder = m.cut ++ (v ++ m.owner) ∧ v ∈ arm m.outer i ∧ inside ∈ arm m.inner j := by
  obtain ⟨pos,neg,outer,inner,_,h⟩ := SpreadCopyCrossing.located ct pre hit
  have hp : pin r p .dupPos i = some ⟨absoluteUses m.outer i,.binder m.pos.obj.location⟩ := by
    simp [pin,Pin.fromOrigin,pos,SpreadCopyOrigins.OriginAt.request,SourcePlacementRecovery.fork_of_steps ct pre,outer]
  have hn : pin r n .dupNeg j = some ⟨absoluteUses m.inner j,.any⟩ := by
    simp [pin,Pin.fromOrigin,neg,SpreadCopyOrigins.OriginAt.request,SourcePlacementRecovery.fork_of_steps ct pre,inner]
  rw [first_cell g root matching fire h.redex owned useV hp hn]
  simp [Pin.sees,outside_group h.fn,inside_group h.arg,h.object,h.arg,List.append_assoc]

private theorem choices {P : Bool → Bool → Prop}
    (cells : ∀ i j, P i j ↔ Patch.supports d i j = true) :
    ∀ choice, PreservesBinding P choice ↔ choice = d := by
  intro choice
  constructor
  · intro h
    have off := (h false true).trans (cells false true)
    cases choice <;> cases d <;> simp_all [Patch.supports_ann,Patch.supports_comm]
  · rintro rfl i j
    exact (cells i j).symm

/-- The observation includes the finite source event and a reachable
    Flatency graph. All four sockets are tested on that single graph. -/
def Realized (t : Term) (r : RefState) (p n : Nat) (cut owner : Addr)
    (body arg : Term) (d : Bool) : Prop :=
  ∃ (u : Marked) (target : AG.ActualNet (AG.Boundary (encode t))) (schemas : List AG.Schema),
    step (initial t) cut = some u ∧
    AG.GraphTrace (AG.ActualNet.initial (encode t)) target schemas ∧
    AG.Matches target.net (.inl ()) (encode u.erase) ∧
    ∀ choice, PreservesBinding
      (Occupied target.net (.inl ()) (initial t) u r p n cut owner body arg) choice ↔ choice = d

private theorem at_first (redex : subtermAt t cut = some (.app (.lam body) arg)) :
    ∃ u, step (initial t) cut = some u := by
  have atCut := (CompiledForkBeta.initial_subtree t cut).trans (congrArg _ redex)
  exact CompiledForkBeta.step_here atCut

theorem meeting_reference (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : SpreadCopyMeeting.locate r p n = some m) :
    Realized t r p n m.cut m.owner m.fork.body m.argument true := by
  obtain ⟨_,_,fork,_,h⟩ := SpreadCopyMeeting.located ct pre hit
  obtain ⟨u,fire⟩ := at_first h.redex
  obtain ⟨target,schemas,_,trace,matching⟩ := LampingProjection.realize_first ct fire
  refine ⟨u,target,schemas,fire,trace,matching,choices ?_⟩
  intro i j
  rw [Patch.supports_ann,beq_iff_eq]
  have valid := CompiledForkCells.valid_lookup fork
  constructor
  · rintro ⟨v,inside,binder,useV,owned,w⟩
    obtain ⟨_,hi,hj,_⟩ := (meeting_wire _ _ ct pre hit fire matching owned useV).mp w
    cases i <;> cases j <;> first | rfl | exact (valid.separate v hi hj).elim | exact (valid.separate v hj hi).elim
  · rintro rfl
    obtain ⟨v,mem⟩ := CompiledForkCells.populated valid i
    have useV := CompiledForkCells.valid_arm valid i v mem
    have owned : CopiedSourceBinder.Owns m.argument m.owner m.inside := ⟨m.body,h.binder,h.use⟩
    exact ⟨v,m.inside,_,useV,owned,(meeting_wire _ _ ct pre hit fire matching owned useV).mpr ⟨rfl,mem,mem,rfl⟩⟩

theorem crossing_reference (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : SpreadCopyCrossing.locate r p n = some m) :
    Realized t r p n m.cut m.owner m.outer.body m.arg false := by
  obtain ⟨_,_,outer,inner,_,h⟩ := SpreadCopyCrossing.located ct pre hit
  obtain ⟨u,fire⟩ := at_first h.redex
  obtain ⟨target,schemas,_,trace,matching⟩ := LampingProjection.realize_first ct fire
  refine ⟨u,target,schemas,fire,trace,matching,choices ?_⟩
  intro i j
  have outerValid := CompiledForkCells.valid_lookup outer
  have innerValid := CompiledForkCells.valid_lookup inner
  obtain ⟨v,hv⟩ := CompiledForkCells.populated outerValid i
  obtain ⟨inside,hi⟩ := CompiledForkCells.populated innerValid j
  have useV := CompiledForkCells.valid_arm outerValid i v hv
  have owned : CopiedSourceBinder.Owns m.arg m.owner inside :=
    ⟨m.inner.body,SourceEventCells.inside_actual h.redex (h.arg ▸ innerValid.lambda),
      CompiledForkCells.valid_arm innerValid j inside hi⟩
  exact ⟨fun _ => Patch.supports_comm ..,fun _ => ⟨v,inside,_,useV,owned,
    (crossing_wire _ _ ct pre hit fire matching owned useV).mpr ⟨rfl,hv,hi⟩⟩⟩

/-- A different reachable Lamping witness for the same source event cannot
    change the answer, even if it has different nodes and root paths. -/
theorem realized_unique (a : Realized t r p n cut owner body arg x)
    (b : Realized t r p n cut owner body arg y) : x = y := by
  obtain ⟨u,g,_,fire,_,mg,hg⟩ := a
  obtain ⟨u',h,_,fire',_,mh,hh⟩ := b
  cases Option.some.inj (fire.symm.trans fire')
  apply (hh x).mp
  intro i j
  refine ((hg x).mpr rfl i j).trans ?_
  simp only [Occupied,Cell,Wire,LampingProjection.accessBinds_iff _ _ mg,
    LampingProjection.accessBinds_iff _ _ mh]

/-- Both recognizers delimit source occurrences. Neither contributes the
    answer to the observation made within its window. -/
def Explains (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  (∃ m, SpreadCopyMeeting.locate r p n = some m ∧
    Realized t r p n m.cut m.owner m.fork.body m.argument d) ∨
  (∃ m, SpreadCopyCrossing.locate r p n = some m ∧
    Realized t r p n m.cut m.owner m.outer.body m.arg d)

/-- For every successful answer of the existing partial reference, a
    certificate exists. Conversely each certificate validates that answer. -/
theorem reference_query_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    SpreadCopyPairingSpec.query left right r p n = some d ↔ Explains t r p n d := by
  rw [SpreadCopyPairingSpec.query_iff ct pre]
  constructor
  · rintro (⟨rfl,hit⟩ | ⟨rfl,hit⟩)
    · obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp hit
      exact Or.inl ⟨m,hm,meeting_reference ct pre hm⟩
    · obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp hit
      exact Or.inr ⟨m,hm,crossing_reference ct pre hm⟩
  · rintro (⟨_,hm,obs⟩ | ⟨_,hm,obs⟩)
    · exact Or.inl ⟨realized_unique obs (meeting_reference ct pre hm),by simp [hm]⟩
    · exact Or.inr ⟨realized_unique obs (crossing_reference ct pre hm),by simp [hm]⟩

/-- Interpret the recognized prefix by its source and path evidence.
    The caller supplies a meaning for encounters with no evidence yet. -/
def extendMeaning (rest : Paired) : Paired := fun r p n =>
  ∃ t, r.source? = some t ∧
    (Explains t r p n true ∨ ((¬ ∃ d, Explains t r p n d) ∧ rest r p n))

/-- Use the evidence directly in the public Answers obligation. The
    remaining predicate is consulted only when the partial query is silent. -/
theorem answers_iff (rest : Paired) (o : Oracle) :
    Answers (extendMeaning rest) o ↔
      ∀ {r p n A t k}, t.Closed → Schedule.Steps (RefStep o) k (refInit A t) r →
        ActiveAt nativeSignature r.net p n .dupPos .dupNeg →
        match SpreadCopyPairingSpec.query left right r p n with
        | some choice => o r p n = choice
        | none => (o r p n = true ↔ rest r p n) := by
  have site {r p n A t k} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
      (o r p n = true ↔ extendMeaning rest r p n) ↔
        (match SpreadCopyPairingSpec.query left right r p n with
        | some choice => o r p n = choice
        | none => (o r p n = true ↔ rest r p n)) := by
    simp only [extendMeaning,RefState.source_of_steps ct pre,Option.some.injEq,exists_eq_left']
    simp only [← reference_query_iff (left := left) (right := right) ct pre]
    cases ans : SpreadCopyPairingSpec.query left right r p n with
    | none => simp
    | some d => cases d <;> cases o r p n <;> simp
  constructor <;> intro a r p n A t k ct pre live
  · exact (site ct pre).mp (a ct pre live)
  · exact (site ct pre).mpr (a ct pre live)

end S8S10.PortOrigin.LampingForkIncidence
