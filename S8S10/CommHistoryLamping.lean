import S8S10.CommRowSourceHistory
import S8S10.HistoricalPortReports

namespace S8S10.PortOrigin.CommHistoryLamping

open Lamping
open Lambda (ParallelHistory familySupport)
open Lambda.Labelled (LTerm)
open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (run initial)
open CompleteMeetingKeys (Key)
open CompletePortLamping (Ports PortMap ports table lexical)
open CommRowSourceHistory (Producer Reads rowIndex columnIndex full event afterRow atColumn)
open CommPortBindings (row column)
open LampingReferenceFactor (GraphFor)
open LampingPortContinuation (script)
open LampingPortContinuation renaming start → sourceLabel
open CofinalPortResiduals (Cut Replay)
open HistoricalPortReports (read binding residual fromInput)
open LampingProjection (encode)

/-- Inspect all four pairs of native arms at a COMM birth. The marks at
    the two addresses must be connected by a historical graph binding. -/
def Four (c : Cut t) (suffix_ : List Addr) (z : GraphFor t) (q : Ports) : Prop :=
  ∀ i j, ∃ l r v a, q.positive i = some l ∧ q.negative j = some r ∧
    AddressWireTransport.atAddress c.term (binding c suffix_ z) v a ∧ l v a = true ∧ r v a = true

/-- Every marked pair in a cell either has surviving physical descendants on
    this graph or uses the initial graph's binding loop and its copy history.
    Loss is tested against every possible owner, independently of this query. -/
theorem cell_iff (c : Cut t) (suffix_ : List Addr) (z : GraphFor t) (q : Ports) (i j : Bool) (x y : Mark) :
    (∃ ws, read c suffix_ z q i j = some ws ∧ (x,y) ∈ ws) ↔
    ∃ l r v a, q.positive i = some l ∧ q.negative j = some r ∧
      RepeatedSource.markAt c.term v = some x ∧ RepeatedSource.markAt c.term a = some y ∧
      l v a = true ∧ r v a = true ∧
      (residual c suffix_ z x y ∨ (¬ ∃ other, residual c suffix_ z x other) ∧ fromInput c x y) := by
  cases pl : q.positive i with
  | none => simp [HistoricalPortReports.read,table,pl]
  | some l =>
    cases pr : q.negative j with
    | none => simp [HistoricalPortReports.read,table,pl,pr]
    | some r =>
      have cell : read c suffix_ z q i j =
          some (CompletePortLamping.entries c.term (AddressWireTransport.atAddress c.term (binding c suffix_ z)) l r) := by
        simp [HistoricalPortReports.read,table,pl,pr]
      rw [cell]
      constructor
      · rintro ⟨ws,equal,mem⟩
        obtain rfl := Option.some.inj equal
        obtain ⟨v,a,vx,ay,left,right,x',y',vx',ay',wire⟩ := CompletePortLamping.mem_entries.mp mem
        cases Option.some.inj (vx.symm.trans vx')
        cases Option.some.inj (ay.symm.trans ay')
        exact ⟨l,r,v,a,rfl,rfl,vx,ay,left,right,wire⟩
      · rintro ⟨l',r',v,a,hl,hr,vx,ay,left,right,wire⟩
        cases hl; cases hr
        exact ⟨_,rfl,CompletePortLamping.mem_entries.mpr ⟨v,a,vx,ay,left,right,x,y,vx,ay,wire⟩⟩

private theorem matching_of_replay {b : LTerm} {whole : ParallelHistory (sourceLabel t).erase b.erase}
    (ct : t.Closed) (proj : AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ())
      ss (sourceLabel t) b whole) {c : Cut t} (r : Replay c whole) :
    ∃ u, run c.term (script r.tail) = some u ∧ AG.Matches z.net (.inl ()) (encode u.erase) := by
  obtain ⟨u,ran,eq⟩ := LampingProjection.replay_history (s := c.term) r.tail.derivation.valid rfl
  have closed : Lambda.Closed (sourceLabel t).erase := by
    simpa only [sourceLabel,Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  exact ⟨u,ran,eq.symm ▸ (LampingRelativePortReplay.domain closed proj).matching⟩

/-- Require an actual factorization and verify the ancestor's four wires
    under every factorization. -/
def Birth (z : GraphFor t) (whole : ParallelHistory (sourceLabel t).erase dst) (c : Cut t) (q : Ports) : Prop :=
  Nonempty (Replay c whole) ∧ ∀ r : Replay c whole, Four c (script r.tail) z q

def Observes (z : GraphFor t) (whole : ParallelHistory (sourceLabel t).erase dst) (c : Cut t)
    (q : Ports) (w : FanJointWitness.Cells) : Prop :=
  Nonempty (Replay c whole) ∧ ∀ r : Replay c whole, read c (script r.tail) z q = w

private theorem birth_exact {b : LTerm} {whole : ParallelHistory (sourceLabel t).erase b.erase} (ct : t.Closed)
    (proj : AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ()) ss (sourceLabel t) b whole)
    (c : Cut t) (q : Ports) : Birth z whole c q ↔ Nonempty (Replay c whole) ∧ full c.term q = true := by
  have each (r : Replay c whole) : Four c (script r.tail) z q ↔ full c.term q = true := by
    obtain ⟨u,ran,matched⟩ := matching_of_replay ct proj r
    rw [Four,HistoricalPortReports.at_cut ct c ran matched,CommRowSourceHistory.full_iff]
  exact ⟨fun ⟨⟨r⟩,all⟩ => ⟨⟨r⟩,(each r).mp (all r)⟩,
    fun ⟨exists_,occupied⟩ => ⟨exists_,fun r => (each r).mpr occupied⟩⟩

theorem observes_iff {b : LTerm} {whole : ParallelHistory (sourceLabel t).erase b.erase} (ct : t.Closed)
    (proj : AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ()) ss (sourceLabel t) b whole)
    (c : Cut t) (q : Ports) : Observes z whole c q w ↔
      Nonempty (Replay c whole) ∧ table c.term (lexical c.term) q = w := by
  have each (r : Replay c whole) : read c (script r.tail) z q = table c.term (lexical c.term) q := by
    obtain ⟨u,ran,matched⟩ := matching_of_replay ct proj r
    exact HistoricalPortReports.read_eq ct c ran matched q
  exact ⟨fun ⟨⟨r⟩,all⟩ => ⟨⟨r⟩,(each r).symm.trans (all r)⟩,
    fun ⟨exists_,eq⟩ => ⟨exists_,fun r => (each r).trans eq⟩⟩

/-- Reconstruct the native producer tree, checking each inherited row or
    column on the same projected graph. The constructor records which exact
    cut supplies the two arms inherited by the daughter. -/
inductive Checked (z : GraphFor t) (whole : ParallelHistory (sourceLabel t).erase dst)
    (P : PortMap) (input : Net Tag) : Key → List Addr → Marked → Ports → Prop where
  | base {p n} (c : Cut t) (leaf : rowIndex n = none) (head : columnIndex p = none) :
      Checked z whole P input (p,n) c.steps c.term (ports P t input (p,n) c.steps c.term)
  | inheritRow {p n ds before cut after q} (c : Cut t) (pos : Producer) (i : Bool)
      (prior : Checked z whole P input (p,n) c.steps c.term q) (wires : Birth z whole c q)
      (later : run c.term ds = some before) (found : event t input pos before = some (cut,after)) :
      Checked z whole P input (pos,row p n i) (c.steps ++ ds ++ [cut]) after
        (afterRow t input pos i q c.term before after (ds ++ [cut]))
  | inheritColumn {p n q} (c : Cut t) (neg : Producer) (j : Bool) (other : rowIndex neg = none)
      (prior : Checked z whole P input (p,n) c.steps c.term q) (wires : Birth z whole c q) :
      Checked z whole P input (column p n j,neg) c.steps c.term (atColumn P t input neg j q c.steps c.term)

/-- Every legal cut on the given script factors this one projected history. -/
def Covers (whole : ParallelHistory (sourceLabel t).erase dst) (xs : List Addr) : Prop :=
  ∀ c : Cut t, c.steps <+: xs → Nonempty (Replay c whole)

theorem reads_iff {b : LTerm} {whole : ParallelHistory (sourceLabel t).erase b.erase} (ct : t.Closed)
    (proj : AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ()) ss (sourceLabel t) b whole)
    (covers : Covers whole xs) : Reads P t input k xs s q ↔ Checked z whole P input k xs s q := by
  constructor
  · intro h
    induction h with
    | base leaf head ran => exact .base ⟨_,_,ran⟩ leaf head
    | @inheritRow p n ps birth prev ds before cut after pos i prior occupied later found ih =>
      let c : Cut t := ⟨ps,birth,prior.legal⟩
      have first : ps <+: ps ++ ds ++ [cut] := (List.prefix_append ps ds).trans (List.prefix_append ..)
      exact .inheritRow c pos i (ih (fun v hp => covers v (hp.trans first)))
        ((birth_exact ct proj c prev).mpr ⟨covers c first,occupied⟩) later found
    | @inheritColumn p n ps state prev neg j other prior occupied ih =>
      let c : Cut t := ⟨ps,state,prior.legal⟩
      exact .inheritColumn c neg j other (ih covers)
        ((birth_exact ct proj c prev).mpr ⟨covers c (List.prefix_refl _),occupied⟩)
  · intro h
    clear covers
    induction h with
    | base c leaf head => exact .base leaf head c.ran
    | inheritRow c pos i _ wires later found ih =>
      exact .inheritRow pos i ih ((birth_exact ct proj c _).mp wires).2 later found
    | inheritColumn c neg j other _ wires ih =>
      exact .inheritColumn neg j other ih ((birth_exact ct proj c _).mp wires).2

/-- The only table observation is the historical read at the last cut.
    All internal COMM checks belong to the same graph and projected history. -/
def Report (z : GraphFor t) (whole : ParallelHistory (sourceLabel t).erase dst) (P : PortMap)
    (input : Net Tag) (k : Key) (xs : List Addr) (w : FanJointWitness.Cells) : Prop :=
  ∃ s q, ∃ ran : run (initial t) xs = some s, Checked z whole P input k xs s q ∧
    Observes z whole ⟨xs,s,ran⟩ q w

theorem reports_iff {b : LTerm} {whole : ParallelHistory (sourceLabel t).erase b.erase} (ct : t.Closed)
    (proj : AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ()) ss (sourceLabel t) b whole)
    (covers : Covers whole xs) : CommRowSourceHistory.reports P t input k xs w ↔ Report z whole P input k xs w := by
  rw [CommRowSourceHistory.lexical_iff ct]
  constructor
  · rintro ⟨s,q,h,eq⟩
    let c : Cut t := ⟨xs,s,h.legal⟩
    exact ⟨s,q,h.legal,(reads_iff ct proj covers).mp h,(observes_iff ct proj c q).mpr ⟨covers c (List.prefix_refl _),eq⟩⟩
  · rintro ⟨s,q,ran,h,obs⟩
    exact ⟨s,q,(reads_iff ct proj covers).mpr h,((observes_iff ct proj ⟨xs,s,ran⟩ q).mp obs).2⟩

private def cutAt (t : Term) (xs : List Addr) : Option (Cut t) :=
  match eq : run (initial t) xs with
  | none => none
  | some s => some ⟨xs,s,eq⟩

private theorem cutAt_self (c : Cut t) : cutAt t c.steps = some c := by
  rcases c with ⟨xs,s,ran⟩
  change cutAt t xs = some ⟨xs,s,ran⟩
  unfold cutAt
  split <;> rename_i eq
  · rw [ran] at eq; contradiction
  · cases Option.some.inj (ran.symm.trans eq); rfl

/-- Include every legal prefix, even on a supplied script that fails later.
    This list depends only on the source and the requested scripts. -/
def cuts (t : Term) (scripts : List (List Addr)) : List (Cut t) :=
  scripts.flatMap fun xs => ((List.range (xs.length+1)).map fun n => xs.take n).filterMap (cutAt t)

private theorem mem_cuts (mem : xs ∈ scripts) (c : Cut t) (hp : c.steps <+: xs) : c ∈ cuts t scripts := by
  obtain ⟨rest,rfl⟩ := hp
  refine List.mem_flatMap.mpr ⟨_,mem,List.mem_filterMap.mpr ⟨c.steps,?_,cutAt_self c⟩⟩
  exact List.mem_map.mpr ⟨c.steps.length,List.mem_range.mpr (by simp; omega),by simp⟩

/-- One projection covers all legal prefixes of the supplied scripts.
    The port map, input net, complete producer key and reported cells can
    all be chosen after this projection has been fixed. -/
structure Audit (scripts : List (List Addr)) (z : GraphFor t) (ss : List AG.Schema)
    (b : LTerm) (whole : ParallelHistory (sourceLabel t).erase b.erase) : Prop where
  projected : AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ()) ss (sourceLabel t) b whole
  covers : ∀ xs ∈ scripts, Covers whole xs

theorem Audit.reports_iff (audit : Audit (t := t) scripts z ss b whole) (ct : t.Closed) (mem : ys ∈ scripts)
    (hp : xs <+: ys) : CommRowSourceHistory.reports P t input k xs w ↔ Report z whole P input k xs w :=
  CommHistoryLamping.reports_iff ct audit.projected (fun c sub => audit.covers ys mem c (sub.trans hp))

/-- Append an actual graph continuation to the chosen projection. Every
    earlier factorization extends by this very appended source history. -/
theorem Audit.advance (audit : Audit (t := t) scripts g ss b whole) (ct : t.Closed) (later : AG.GraphTrace g z ts) :
    ∃ (label : LTerm) (after : ParallelHistory b.erase label.erase),
      AG.LabelledGraphProjection g z (.inl ()) ts b label after ∧
      Audit scripts z (ss ++ ts) label (whole.append after) := by
  have startEq : encode (initial t).erase = (sourceLabel t).erase := by
    simp [sourceLabel,FiniteSourceHistory.initial_erase,Lambda.Labelled.erase_initLabels]
  obtain ⟨m,ran,encoded⟩ := LampingProjection.replay_history whole.derivation.valid startEq
  let point : LampingPortContinuation.Point t g ss b whole m := ⟨audit.projected,ran,encoded⟩
  obtain ⟨label,after,_,extension,_,next⟩ := point.advance ct later
  refine ⟨label,after,extension,next.projected,?_⟩
  intro xs mem c hp
  obtain ⟨r⟩ := audit.covers xs mem c hp
  exact ⟨⟨r.tail.append after,by simpa only [ParallelHistory.append_assoc] using r.agreement.append after⟩⟩

/-- After an arbitrary existing AG prefix, a single finite extension
    suffices for all reports on this finite list of scripts, including all
    of their ancestor COMM births. Every later graph keeps that same initial
    projection and appends one continuation shared by all the reports. -/
theorem common (ct : t.Closed) (pre : AG.GraphTrace (LampingReferenceFactor.initial t) g ss)
    (scripts : List (List Addr)) :
    ∃ (h : GraphFor t) (ds : List AG.Schema) (b : LTerm) (whole : ParallelHistory (sourceLabel t).erase b.erase),
      AG.GraphTrace g h ds ∧ ds.countP LampingRelativePortReplay.betaEvent ≤
        ((cuts t scripts).flatMap (fun c => familySupport c.history)).length ∧
      Audit scripts h (ss ++ ds) b whole ∧ ∀ {z ts}, AG.GraphTrace h z ts →
        ∃ (label : LTerm) (after : ParallelHistory b.erase label.erase),
          AG.LabelledGraphProjection h z (.inl ()) ts b label after ∧
          Audit scripts z ((ss ++ ds) ++ ts) label (whole.append after) := by
  obtain ⟨h,ds,go,bound,every⟩ := CofinalPortResiduals.common ct pre (cuts t scripts)
  obtain ⟨b,whole,proj,replays⟩ := every (show AG.GraphTrace h h [] from .iso (.refl _))
  have here : Audit scripts h (ss ++ ds) b whole :=
    ⟨by simpa only [List.append_nil] using proj,fun _ mem c hp => replays c (mem_cuts mem c hp)⟩
  exact ⟨h,ds,b,whole,go,bound,here,fun later => here.advance ct later⟩

private theorem residual_edges {b : LTerm} {whole : ParallelHistory (sourceLabel t).erase b.erase}
    (ct : t.Closed) (proj : AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ())
      ss (sourceLabel t) b whole) {c : Cut t} (r : Replay c whole) :
    residual c (script r.tail) z x y ↔ ∃ v a, CheckpointPortDescendants.edge c.term (script r.tail) x y v a := by
  obtain ⟨u,ran,matched⟩ := matching_of_replay ct proj r
  simp only [HistoricalPortReports.residual,CofinalPortResiduals.graphWire,
    CheckpointPortDescendants.edge_iff ran,LampingBindingCursor.binding_iff matched]

/-- Once all graph descendants of a variable are lost, every later graph
    continues to answer every owner from the initial graph's physical loop
    and copy history. The two graphs may use different factorizations of the cut. -/
theorem erased_persists {b label : LTerm} {whole : ParallelHistory (sourceLabel t).erase b.erase}
    {after : ParallelHistory b.erase label.erase} (ct : t.Closed)
    (proj : AG.LabelledGraphProjection (LampingReferenceFactor.initial t) g (.inl ()) ss (sourceLabel t) b whole)
    (extension : AG.LabelledGraphProjection g z (.inl ()) ts b label after)
    {c : Cut t} (early : Replay c whole) (late : Replay c (whole.append after))
    (lost : ¬ ∃ y, residual c (script early.tail) g x y) :
    (¬ ∃ y, residual c (script late.tail) z x y) ∧
      ∀ y, binding c (script late.tail) z x y ↔ fromInput c x y := by
  have gone : ¬ ∃ y, residual c (script late.tail) z x y := by
    rintro ⟨y,survives⟩
    apply CofinalPortResiduals.loss_persists (x := x) (y := y) early late after (.refl _)
      (fun wire => lost ⟨y,(residual_edges ct proj early).mpr wire⟩)
    exact (residual_edges ct (LampingPortContinuation.append proj extension) late).mp survives
  refine ⟨gone,fun y => ⟨?_,fun input => .inr ⟨gone,input⟩⟩⟩
  rintro (wire | ⟨_,input⟩)
  · exact (gone ⟨y,wire⟩).elim
  · exact input

end S8S10.PortOrigin.CommHistoryLamping
