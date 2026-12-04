import S8S10.LampingProducerPorts
import S8S10.LampingResidualOrigins

namespace S8S10.PortOrigin.LampingJoinedPorts

open Lamping
open Source (Addr binderAt)
open Development (Marked)
open FiniteSourceHistory (run initial step addresses)
open LampingProjection (encode address)
open LampingProducerPorts (Port positive negative event binderEvent)
open LampingResidualOrigins (wire)

/-- A moving negative fan names its own substitution. An original variable
    fork observes copies in the substitution named by the positive fan. -/
def events (g : Net Tag) (s : Marked) (key : ProducerBindingTransport.Key) :
    Option ((Addr × Marked) × (Addr × Marked)) := do
  let left ← event g s key.1
  match ← DynamicBinderPorts.decode g key.2 with
  | .moving req => return (left, ← binderEvent s req.owner)
  | .fork _ => return (left,left)
  | _ => none

theorem events_legal (found : events g s key = some ((p,u),(q,z))) :
    step s p = some u ∧ step s q = some z := by
  obtain ⟨left,first,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨label,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases label with
  | moving req =>
    obtain ⟨right,second,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨(LampingProducerPorts.event_source first).choose_spec.2.2,(LampingProducerPorts.binderEvent_source second).2⟩
  | fork _ =>
    cases rest
    exact ⟨(LampingProducerPorts.event_source first).choose_spec.2.2,(LampingProducerPorts.event_source first).choose_spec.2.2⟩
  | _ => contradiction

def accepts (s u : Marked) (port : Port) (xs : List Addr) (v b : Addr) : Bool :=
  (wire u xs v b).any fun pair => port.admits s u pair.1.1 pair.2.1

def boundRows (term : Term) (ok : Addr → Addr → Bool) : List (Addr × Addr) :=
  (addresses (initial term)).filterMap fun v => do
    let b ← binderAt term v
    guard (ok v b)
    return (v,b)

theorem mem_boundRows : (v,b) ∈ boundRows term ok ↔ binderAt term v = some b ∧ ok v b = true := by
  constructor
  · intro mem
    obtain ⟨_,_,found⟩ := List.mem_filterMap.mp mem
    obtain ⟨_,bound,ok'⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp ok'
    cases eq
    exact ⟨bound,by cases h : ok v b <;> simp_all [guard]⟩
  · rintro ⟨bound,pass⟩
    have bound' : binderAt (initial term).erase v = some b := by simpa [FiniteSourceHistory.initial_erase] using bound
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total _ bound').1
    exact List.mem_filterMap.mpr ⟨v,SourceMarkWords.address_mem hit,by simp [bound,pass,guard]⟩

/-- Read both auxiliaries in their own post-substitution terms. At the
    common endpoint pull a lexical wire back separately along each history.
    The two marked snapshots can have entirely different copy words. -/
def table (g : Net Tag) (s : Marked) (key : ProducerBindingTransport.Key)
    (xs ys : List Addr) (i j : Bool) : Option (List (Addr × Addr)) := do
  let ((_,u),(_,z)) ← events g s key
  let left ← positive g u key.1 i
  let right ← negative g s z key.2 j
  let a ← run (initial u.erase) xs
  let b ← run (initial z.erase) ys
  guard (a.erase == b.erase)
  return boundRows a.erase fun v lam => accepts s u left xs v lam && accepts s z right ys v lam

def atNative (r : RefState) (p n : Nat) (s : Marked) (xs ys : List Addr) (i j : Bool) :=
  (ProducerBindingTransport.key r p n).bind fun key => table r.initialNet s key xs ys i j

theorem at_named (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (name : ProducerBindingTransport.key r p n = some key) :
    atNative r p n s xs ys = table (compileRoot A t) s key xs ys := by
  funext i j
  simp [atNative,name,RefState.initialNet_of_steps pre]

private theorem replay {u : Marked} {h : Lambda.ParallelHistory (encode u.erase) dst} :
    ∃ a, run (initial u.erase) (h.derivation.paths.map address) = some a ∧ encode a.erase = dst :=
  LampingProjection.replay_history h.derivation.valid (congrArg encode (FiniteSourceHistory.initial_erase _))

/-- Independent changes of development on either side preserve the entire
    four-port table, including failed port lookups and empty cells. -/
theorem permutation (found : events g s key = some ((p,u),(q,z)))
    {l l' : Lambda.ParallelHistory (encode u.erase) dst} {h h' : Lambda.ParallelHistory (encode z.erase) dst}
    (lp : Lambda.PermEq l l') (hp : Lambda.PermEq h h') :
    table g s key (l.derivation.paths.map address) (h.derivation.paths.map address) =
      table g s key (l'.derivation.paths.map address) (h'.derivation.paths.map address) := by
  obtain ⟨a,ra,ea⟩ := replay (h := l)
  obtain ⟨b,rb,eb⟩ := replay (h := h)
  obtain ⟨c,rc,ec⟩ := replay (h := l')
  obtain ⟨d,rd,ed⟩ := replay (h := h')
  funext i j
  simp only [table,found,Option.bind_eq_bind,Option.bind_some,ra,rb,rc,rd,
    LampingProjection.encode_injective (eb.trans ea.symm),LampingProjection.encode_injective (ec.trans ea.symm),
    LampingProjection.encode_injective (ed.trans ea.symm),accepts,
    LampingResidualOrigins.wire_permutation lp,LampingResidualOrigins.wire_permutation hp]

/-- At two histories' common reduct, keep the lexical wires admitted at
    both independently recovered native ports. -/
theorem table_mem_of_runs (found : events g s key = some ((p,u),(q,z)))
    (ra : run (initial u.erase) xs = some a) (rc : run (initial z.erase) ys = some c)
    (same : c.erase = a.erase) :
    (∃ ws, table g s key xs ys i j = some ws ∧ (v,b) ∈ ws) ↔
      binderAt a.erase v = some b ∧
      ∃ left right first second, positive g u key.1 i = some left ∧ negative g s z key.2 j = some right ∧
        wire u xs v b = some first ∧ wire z ys v b = some second ∧
        left.admits s u first.1.1 first.2.1 = true ∧ right.admits s z second.1.1 second.2.1 = true := by
  cases left : positive g u key.1 i <;> cases right : negative g s z key.2 j <;>
    simp [table,found,left,right,ra,rc,same,guard,mem_boundRows,accepts]
  cases w : wire u xs v b <;> cases w' : wire z ys v b <;> simp <;> grind

theorem graph_cell {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    {net : Graph.Net AG.signature N B W} {root : B}
    (found : events g s key = some ((p,u),(q,z)))
    (l : Lambda.ParallelHistory (encode u.erase) dst) (h : Lambda.ParallelHistory (encode z.erase) dst)
    (matching : AG.Matches net root dst) :
    (∃ ws, table g s key (l.derivation.paths.map address) (h.derivation.paths.map address) i j = some ws ∧ (v,b) ∈ ws) ↔
      LampingProjection.AccessBinds net root v b ∧
      ∃ left right a c, positive g u key.1 i = some left ∧ negative g s z key.2 j = some right ∧
        wire u (l.derivation.paths.map address) v b = some a ∧ wire z (h.derivation.paths.map address) v b = some c ∧
        left.admits s u a.1.1 a.2.1 = true ∧ right.admits s z c.1.1 c.2.1 = true := by
  obtain ⟨a,ra,ea⟩ := replay (h := l)
  obtain ⟨c,rc,ec⟩ := replay (h := h)
  have same := LampingProjection.encode_injective (ec.trans ea.symm)
  rw [LampingProjection.accessBinds_iff _ _ (ea.symm ▸ matching : AG.Matches net root (encode a.erase))]
  exact table_mem_of_runs found ra rc same

/-- Start with the member named by each fan, exhaust its own family, then
    exhaust the other family's residuals. The last graph is reachable from
    the original closed translation, including when a residual set is empty. -/
structure Window (src : Lambda.Term) {mid : Lambda.Term} (hp : Lambda.BetaAt mid p u)
    (hq : Lambda.BetaAt mid q z) (F G : List Lambda.Path) (dst : Lambda.Term) where
  leftRest : Lambda.ParallelStep ((Lambda.singleContraction hp).residualSet F) u (Lambda.Marked.mark F mid).dev.erase
  rightRest : Lambda.ParallelStep ((Lambda.singleContraction hq).residualSet G) z (Lambda.Marked.mark G mid).dev.erase
  afterLeft : Lambda.ParallelStep ((LampingProjection.developSelection F mid).residualSet G) (Lambda.Marked.mark F mid).dev.erase dst
  afterRight : Lambda.ParallelStep ((LampingProjection.developSelection G mid).residualSet F) (Lambda.Marked.mark G mid).dev.erase dst
  graph : AG.ActualNet (AG.Boundary src)
  reachable : AG.GraphReachable (AG.ActualNet.initial src) graph
  matching : AG.Matches graph.net (.inl ()) dst

noncomputable def Window.left {hp : Lambda.BetaAt mid p u} (w : Window src hp hq F G dst) : Lambda.ParallelHistory u dst :=
  (Lambda.ParallelHistory.single w.leftRest).append (.single w.afterLeft)
noncomputable def Window.right {hq : Lambda.BetaAt mid q z} (w : Window src hp hq F G dst) : Lambda.ParallelHistory z dst :=
  (Lambda.ParallelHistory.single w.rightRest).append (.single w.afterRight)

private theorem reorder (prior : LampingProducerPorts.Replay a graph) (perm : Lambda.PermEq a b) :
    LampingProducerPorts.Replay b graph := by
  cases prior with
  | projected seed trace eq => exact .projected seed trace (eq.trans perm)

private theorem replay_order (closed : Lambda.Closed src) {past : Lambda.ParallelHistory src mid}
    (complete : Lambda.CompleteDerivation past) {f : Lambda.ParallelStep F mid u} {g : Lambda.ParallelStep G mid z}
    (first : Lambda.CompleteFamilyStep past f) (other : Lambda.CompleteFamilyStep past g)
    (last : Lambda.ParallelStep (f.residualSet G) u dst) :
    ∃ graph, LampingProducerPorts.Replay (past.append (.cons f (.single last))) graph ∧
      AG.Matches graph.net (.inl ()) dst := by
  have before := Lambda.CompleteDerivation.step complete first
  by_cases empty : f.residualSet G = []
  · have silent : Lambda.ParallelStep [] u dst := empty ▸ last
    cases silent.endpoint (.empty u)
    obtain ⟨graph,proj,matching⟩ := LampingProducerPorts.replay closed before
    have skip := Lambda.PermEq.empty_of_selection last empty
    exact ⟨graph,reorder proj ((skip.symm.prepend (.single f)).prepend past),matching⟩
  · have both := Lambda.CompleteDerivation.step before (LampingProjection.residual_current_family complete f other last empty)
    rw [Lambda.ParallelHistory.append_assoc] at both
    exact LampingProducerPorts.replay closed both

theorem current_window (closed : Lambda.Closed src) {past : Lambda.ParallelHistory src mid}
    (complete : Lambda.CompleteDerivation past) (hp : Lambda.BetaAt mid p u) (hq : Lambda.BetaAt mid q z) :
    ∃ F G dst, LampingProjection.familyAt src past.derivation.paths p = some F ∧
      LampingProjection.familyAt src past.derivation.paths q = some G ∧
      ∃ w : Window src hp hq F G dst, LampingProducerPorts.Replay
        (past.append (.cons (Lambda.singleContraction hp) w.left)) w.graph ∧ Lambda.PermEq
          (.cons (Lambda.singleContraction hp) w.left) (.cons (Lambda.singleContraction hq) w.right) := by
  let x : Lambda.RedexOcc mid := ⟨p,hp.redex⟩
  let y : Lambda.RedexOcc mid := ⟨q,hq.redex⟩
  obtain ⟨F,foundF,_,memF⟩ := LampingProjection.familyAt_spec past x
  obtain ⟨G,foundG,_,memG⟩ := LampingProjection.familyAt_spec past y
  let f := LampingProjection.developSelection F mid
  let g := LampingProjection.developSelection G mid
  obtain ⟨dst,l,r,square⟩ := Lambda.parallel_moves f g
  obtain ⟨graph,proj,matching⟩ := replay_order closed complete
    (LampingProjection.whole_of_familyAt past x foundF f) (LampingProjection.whole_of_familyAt past y foundG g) l
  have reachable : AG.GraphReachable (AG.ActualNet.initial src) graph := by
    cases proj with
    | projected _ trace _ => exact ⟨_,trace.graph_trace⟩
  obtain ⟨_,first,restL,permL⟩ := f.selected_factor x ((memF x).mpr (.refl _))
  obtain ⟨_,second,restR,permR⟩ := g.selected_factor y ((memG y).mpr (.refl _))
  cases hp.unique first
  cases hq.unique second
  let w : Window src hp hq F G dst := ⟨restL,restR,l,r,graph,reachable,matching⟩
  have left := permL.append (.single l)
  exact ⟨F,G,dst,foundF,foundG,w,reorder proj (left.prepend past),
    (left.symm.trans square).trans (permR.append (.single r))⟩

/-- The two member addresses and the computed families fix the four
    cells. Both residual developments and the graph witness may vary. -/
theorem window_unique (found : events g s key = some ((p,u),(q,z)))
    {hp : Lambda.BetaAt mid cut (encode u.erase)} {hq : Lambda.BetaAt mid other (encode z.erase)}
    (a : Window src hp hq F G dst) (b : Window src hp hq F G dst') :
    table g s key (a.left.derivation.paths.map address) (a.right.derivation.paths.map address) =
      table g s key (b.left.derivation.paths.map address) (b.right.derivation.paths.map address) := by
  cases a.afterLeft.endpoint b.afterLeft
  exact permutation found
    (.comp (.development a.leftRest b.leftRest) (.development a.afterLeft b.afterLeft))
    (.comp (.development a.rightRest b.rightRest) (.development a.afterRight b.afterRight))

/-- A reference observation at a specified finite source prefix. The
    witness includes a projected Lamping graph for both named histories. -/
def ReadsAt {t : Term} (past : Lambda.ParallelHistory (encode t) mid) (g : Net Tag) (s : Marked) (key : ProducerBindingTransport.Key)
    (cells : Bool → Bool → Option (List (Addr × Addr))) : Prop :=
  run (initial t) (past.derivation.paths.map address) = some s ∧
  ∃ p u q z, events g s key = some ((p,u),(q,z)) ∧
    ∃ (hp : Lambda.BetaAt mid (p.map LampingProjection.direction) (encode u.erase))
      (hq : Lambda.BetaAt mid (q.map LampingProjection.direction) (encode z.erase)), ∃ F G dst,
      LampingProjection.familyAt (encode t) past.derivation.paths (p.map LampingProjection.direction) = some F ∧
      LampingProjection.familyAt (encode t) past.derivation.paths (q.map LampingProjection.direction) = some G ∧
      ∃ w : Window (encode t) hp hq F G dst,
        LampingProducerPorts.Replay (past.append (.cons (Lambda.singleContraction hp) w.left)) w.graph ∧
        LampingProducerPorts.Replay (past.append (.cons (Lambda.singleContraction hq) w.right)) w.graph ∧
        table g s key (w.left.derivation.paths.map address) (w.right.derivation.paths.map address) = cells

theorem ReadsAt.unique (one : ReadsAt past g s key a) (two : ReadsAt past g s' key b) : a = b := by
  cases Option.some.inj (one.1.symm.trans two.1)
  obtain ⟨_,p,u,q,z,found,hp,hq,F,G,dst,cf,cg,w,_,_,rfl⟩ := one
  obtain ⟨_,_,_,_,_,found',_,_,_,_,_,cf',cg',w',_,_,rfl⟩ := two
  cases Option.some.inj (found.symm.trans found')
  cases Option.some.inj (cf.symm.trans cf')
  cases Option.some.inj (cg.symm.trans cg')
  exact window_unique found w w'

/-- Both physical prefixes name the meeting from its births. The source
    snapshot and the two observation graphs are free to be supplied
    independently. The named source prefix fixes the resulting cells. -/
theorem native_unique {past : Lambda.ParallelHistory (encode t) mid}
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (other : Schedule.Steps (RefStep o') k' (refInit A t) r')
    (same : ProducerBindingTransport.Same r p n r' p' n')
    (left : ∃ key s, ProducerBindingTransport.key r p n = some key ∧ ReadsAt past r.initialNet s key a)
    (right : ∃ key s, ProducerBindingTransport.key r' p' n' = some key ∧ ReadsAt past r'.initialNet s key b) :
    a = b := by
  obtain ⟨key,h,j⟩ := same
  obtain ⟨_,_,h',read⟩ := left
  obtain ⟨_,_,j',read'⟩ := right
  cases Option.some.inj (h.symm.trans h')
  cases Option.some.inj (j.symm.trans j')
  rw [RefState.initialNet_of_steps pre] at read
  rw [RefState.initialNet_of_steps other] at read'
  exact read.unique read'

private theorem singleton_order (hp : Lambda.BetaAt mid p u) (f : Lambda.ParallelStep [p] mid v)
    (rest : Lambda.ParallelStep ((Lambda.singleContraction hp).residualSet [p]) u v)
    (last : Lambda.ParallelStep (f.residualSet [q]) v dst)
    (chosen : Lambda.ParallelStep ((Lambda.singleContraction hp).residualSet [q]) u dst') :
    ∃ e : dst' = dst, Lambda.PermEq ((Lambda.ParallelHistory.single rest).append (.single last))
      (e ▸ Lambda.ParallelHistory.single chosen) := by
  cases f.endpoint (Lambda.singleContraction hp)
  have same := f.residualSet_independent (Lambda.singleContraction hp) [q]
  have members (a : Lambda.Path) : a ∈ f.residualSet [q] ↔ a ∈ (Lambda.singleContraction hp).residualSet [q] := by rw [same]
  cases last.endpoint_selection chosen members
  exact ⟨rfl,.comp (Lambda.PermEq.empty_of_selection rest (Lambda.singleContraction hp).complete.2)
    (Lambda.PermEq.selection last chosen members)⟩

/-- For two singleton families the general specification specializes to
    the ordinary parallel-moves square, with either concrete development. -/
theorem ReadsAt.singletons {past : Lambda.ParallelHistory (encode t) mid} (reads : ReadsAt past g s key cells)
    (found : events g s key = some ((p,u),(q,z)))
    (hp : Lambda.BetaAt mid (p.map LampingProjection.direction) (encode u.erase))
    (hq : Lambda.BetaAt mid (q.map LampingProjection.direction) (encode z.erase))
    (cf : LampingProjection.familyAt (encode t) past.derivation.paths (p.map LampingProjection.direction) = some [p.map LampingProjection.direction])
    (cg : LampingProjection.familyAt (encode t) past.derivation.paths (q.map LampingProjection.direction) = some [q.map LampingProjection.direction])
    (l : Lambda.ParallelStep ((Lambda.singleContraction hp).residualSet [q.map LampingProjection.direction]) (encode u.erase) x)
    (h : Lambda.ParallelStep ((Lambda.singleContraction hq).residualSet [p.map LampingProjection.direction]) (encode z.erase) y) :
    cells = table g s key (l.paths.map address) (h.paths.map address) := by
  obtain ⟨_,_,_,_,_,found',_,_,_,_,_,cf',cg',w,_,_,rfl⟩ := reads
  cases Option.some.inj (found.symm.trans found')
  cases Option.some.inj (cf.symm.trans cf')
  cases Option.some.inj (cg.symm.trans cg')
  obtain ⟨e,lp⟩ := singleton_order hp _ w.leftRest w.afterLeft l
  obtain ⟨d,rp⟩ := singleton_order hq _ w.rightRest w.afterRight h
  cases e
  cases d
  simpa only [Window.left,Window.right,Lambda.ParallelHistory.single_derivation] using permutation found lp rp

/-- Any closed input and finite complete prefix determine a unique table
    whenever the two producers locate their events. A cell may still be
    unresolved, or have no surviving lexical witness. -/
theorem reference_table (ct : t.Closed) {past : Lambda.ParallelHistory (encode t) mid}
    (complete : Lambda.CompleteDerivation past) :
    ∃ s, run (initial t) (past.derivation.paths.map address) = some s ∧
      ∀ {g key}, (events g s key).isSome = true →
        ∃ cells, ReadsAt past g s key cells ∧ ∀ other, ReadsAt past g s key other → other = cells := by
  obtain ⟨s,ran,eq⟩ := LampingProjection.replay_history (s := initial t) past.derivation.valid
    (congrArg encode (FiniteSourceHistory.initial_erase t))
  subst mid
  refine ⟨s,ran,?_⟩
  intro g key hit
  obtain ⟨⟨⟨p,u⟩,⟨q,z⟩⟩,found⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨fire,other⟩ := events_legal found
  obtain ⟨F,G,dst,cf,cg,w,proj,perm⟩ := current_window ((LampingProjection.index_scoped t 0).mpr ct) complete
    (LampingProjection.beta_at fire) (LampingProjection.beta_at other)
  have read : ReadsAt past g s key _ :=
    ⟨ran,p,u,q,z,found,_,_,F,G,dst,cf,cg,w,proj,reorder proj (perm.prepend past),rfl⟩
  exact ⟨_,read,fun _ h => h.unique read⟩

theorem initial_singletons (ct : t.Closed) (found : events g (initial t) key = some ((p,u),(q,z)))
    (hp : Lambda.BetaAt (encode t) (p.map LampingProjection.direction) (encode u.erase))
    (hq : Lambda.BetaAt (encode t) (q.map LampingProjection.direction) (encode z.erase))
    (cf : LampingProjection.familyAt (encode t) [] (p.map LampingProjection.direction) = some [p.map LampingProjection.direction])
    (cg : LampingProjection.familyAt (encode t) [] (q.map LampingProjection.direction) = some [q.map LampingProjection.direction])
    (l : Lambda.ParallelStep ((Lambda.singleContraction hp).residualSet [q.map LampingProjection.direction]) (encode u.erase) x)
    (h : Lambda.ParallelStep ((Lambda.singleContraction hq).residualSet [p.map LampingProjection.direction]) (encode z.erase) y) :
    ReadsAt (.nil (encode t)) g (initial t) key (table g (initial t) key (l.paths.map address) (h.paths.map address)) := by
  obtain ⟨s,ran,existsTable⟩ := reference_table ct (.nil (encode t))
  cases Option.some.inj (show some (initial t) = some s from ran)
  obtain ⟨cells,reads,_⟩ := existsTable (Option.isSome_iff_exists.mpr ⟨_,found⟩)
  exact reads.singletons found hp hq cf cg l h ▸ reads

end S8S10.PortOrigin.LampingJoinedPorts
