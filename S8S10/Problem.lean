import S8S10.Machine
import S8S10.Readback
import S8S10.CompilerWellFormed

namespace S8S10
open Schedule

def refInit (A : Placement) (t : Term) : RefState := ⟨compileRoot A t, []⟩

/-- The mathematical binding/copy specification is fixed independently of the implementation.
    Deciding this proof-side predicate is free only in the reference cost model. -/
abbrev Paired := RefState → Nat → Nat → Prop

def Answers (meaning : Paired) (o : Oracle) : Prop :=
  ∀ {r i j A t n}, t.Closed → Steps (RefStep o) n (refInit A t) r →
    ActiveAt nativeSignature r.net i j .dupPos .dupNeg → (o r i j = true ↔ meaning r i j)

/-- Root meaning on the reference side may use the finite reference history to
    interpret residual sharing. A candidate implementation is not an input to
    this relation. It may be partial off its intended domain. -/
structure ReferenceObservation where
  denotes : RefState → Term → Prop
  unique : ∀ {r v w}, denotes r v → denotes r w → v = w

/-- The original syntax observer is the specialization which forgets the history. -/
def bareReferenceObservation : ReferenceObservation :=
  ⟨fun r => ReadsRoot r.net, fun a b => ReadsRoot.unique a b⟩

/-- Source adequacy is an explicit obligation on the reference, not a Lean axiom. -/
structure ReferenceAdequate (meaning : Paired) (o : Oracle)
    (obs : ReferenceObservation := bareReferenceObservation) : Prop where
  answers : Answers meaning o
  initialWF : ∀ A t, t.Closed → (compileRoot A t).WellFormed nativeSignature [.neg] :=
    compileRoot_wellFormed
  sound : ∀ {A t u r}, t.Closed → Steps (RefStep o) u (refInit A t) r →
    Terminal (RefStep o) r → ∃ v, obs.denotes r v ∧ t.NormalFormOf v
  frozenComplete : ∀ {t v}, t.Closed → t.NormalFormOf v →
    ∃ u r, Steps (RefStep o) u (refInit allLAPP t) r ∧ Terminal (RefStep o) r ∧ obs.denotes r v

structure Implementation (R M : Type) extends Machine R M where
  initial : Placement → Term → Net (Cell R M)
  decoration : ∀ A t, t.Closed → EdgeDecoration (compileRoot A t) (initial A t)
  initialWF : ∀ A t, t.Closed → (initial A t).WellFormed (cellSignature R M) [.neg]

/-- Quantify diamonds only on compiled, reachable configurations. Malformed raw port lists
    can contain overlapping pairs and are never promised a diamond. -/
def Live (B : Implementation R M) := {g : Graph (Cell R M) //
  ∃ A t n, t.Closed ∧ Steps (PhysStep B.toMachine) n (graphOf (B.initial A t)) g}

def start (B : Implementation R M) (A : Placement) (t : Term) (closed : t.Closed) : Live B :=
  ⟨_, A, t, 0, closed, .nil⟩

def LiveFire (B : Implementation R M) (s : Live B) (c : Charge) (u : Live B) : Prop :=
  Fire B.toMachine s.val c u.val

abbrev RunStep (B : Implementation R M) := Unlabelled (LiveFire B)

/-- Semantic zero-manager subclass, including machines whose manager type is inhabited
    but unused on legal runs. Both initial insertion and later allocation are forbidden. -/
def NoExtraManagers (B : Implementation R M) : Prop :=
  (∀ A t, t.Closed → managerCount (B.initial A t) = 0) ∧
  (∀ {g h : Live B} {c}, LiveFire B g c h → c.managers = 0)

theorem emptyManager_class (B : Implementation R Empty) : NoExtraManagers B := by
  refine ⟨fun _ _ _ => noManagers _, ?_⟩
  intro g h c step
  obtain ⟨g,hg⟩ := g
  obtain ⟨h,hh⟩ := h
  change Fire B.toMachine g c h at step
  cases step with
  | fire => exact noManagers _

theorem NoExtraManagers.work_eq_length {B : Implementation R M} (zero : NoExtraManagers B)
    {g h : Live B} (path : Trace (LiveFire B) cs g h) : Cost.work 0 cs = cs.length := by
  induction path with
  | nil => rfl
  | cons edge _ ih => simp [Cost.charge_transient, zero.2 edge, ih, Nat.add_comm]

/-- Any physical rewrite from a live configuration is admitted by the schedule relation. -/
theorem live_admits {B : Implementation R M} {s : Live B} (step : Fire B.toMachine s.val c g) :
    ∃ u : Live B, u.val = g ∧ LiveFire B s c u := by
  obtain ⟨A,t,n,closed,path⟩ := s.property
  exact ⟨⟨g,A,t,n+1,closed,path.snoc ⟨c,step⟩⟩, rfl, step⟩

/-- Physical tables may be partial outside their domain, but cannot hide a principal pair
    on a reachable net by omitting its rule. The entire graph, including garbage, is covered. -/
def EnabledTotal (B : Implementation R M) : Prop :=
  ∀ (g : Live B) raw, graphOf raw = g.val → ∀ i j a b,
    ActiveAt (cellSignature R M) raw i j a b → ∃ patch, B.rule a b = some patch

theorem terminal_iff_clear {B : Implementation R M} (total : EnabledTotal B) (g : Live B) :
    Terminal (RunStep B) g ↔ ∀ raw, graphOf raw = g.val → NoActivePair (cellSignature R M) raw := by
  constructor
  · intro halt raw eq i j a b pair
    obtain ⟨patch,choice⟩ := total g raw eq i j a b pair
    have fired := Fire.fire (B := B.toMachine) pair choice
    rw [eq] at fired
    obtain ⟨_,_,step⟩ := live_admits fired
    exact halt _ ⟨_,step⟩
  · rintro clear _ ⟨_,step⟩
    obtain ⟨raw,eq,_,_,_,_,pair⟩ := Fire.input_active step
    exact clear raw eq _ _ _ _ pair

/-- The observation protocol is fixed separately from the correspondence proof. The basic
    protocol below reads a terminal native syntax graph through transparent manager edges. -/
abbrev Observer (R M : Type) := Graph (Cell R M) → Term → Prop

def readsDecorated : Observer R M := fun g v => ∃ raw base,
  graphOf raw = g ∧ EdgeDecoration base raw ∧ ReadsRoot base v

/-- `corresponds` identifies particular source interaction occurrences, including their raw addresses
    in the selected reference history. It can carry a ghost port correspondence. A commit
    cannot be silently reclassified as a bookkeeping step by the projection proof. -/
structure Refinement (o : Oracle) (B : Implementation R M) (read : Observer R M)
    (obs : ReferenceObservation := bareReferenceObservation) where
  enabled : EnabledTotal B
  wiring : ∀ (g : Live B), ∃ raw, graphOf raw = g.val ∧ raw.WellFormed (cellSignature R M) [.neg]
  related : RefState → Live B → Prop
  corresponds : RefState → Live B → Charge → Live B → Frame → Prop
  initial : ∀ A t ht, related (refInit A t) (start B A t ht)
  forward : ∀ {r g c h}, related r g → LiveFire B g c h →
    (c.commit = none ∧ related r h) ∨
    ∃ (e : Frame) (s : RefState), c.commit = some e.action ∧ corresponds r g c h e ∧ RefFire o r e s ∧ related s h
  replay : ∀ {r e s g}, related r g → RefFire o r e s →
    ∃ cs m c h, Trace (LiveFire B) cs g m ∧ cs.filterMap Charge.commit = [] ∧ related r m ∧
      LiveFire B m c h ∧ c.commit = some e.action ∧ corresponds r m c h e ∧ related s h
  finish : ∀ {r g}, related r g → Terminal (RefStep o) r →
    ∃ cs h, Trace (LiveFire B) cs g h ∧ cs.filterMap Charge.commit = [] ∧ related r h ∧
      Terminal (RunStep B) h
  observe : ∀ {r g}, related r g → Terminal (RunStep B) g →
    (∀ v, read g.val v ↔ obs.denotes r v)
  diamond : Diamond (RunStep B)

theorem Schedule.Trace.append {E : S → L → S → Prop} (p : Trace E xs a b) (q : Trace E ys b c) :
    Trace E (xs ++ ys) a c := by
  induction p with
  | nil => exact q
  | cons step _ ih => exact .cons step (ih q)

namespace Refinement

variable {B : Implementation R M} {o : Oracle} {read : Observer R M}

/-- At a fan commit on any coupled prefix, the charged machine's announcement is the
    answer to the external binding predicate at the matching *reference occurrence*. -/
theorem fan_answer (sim : Refinement o B read obs) (answers : Answers meaning o)
    {A t} (ht : t.Closed) (prefixPath : Steps (RefStep o) n (refInit A t) r)
    (coupled : sim.related r g) (step : LiveFire B g c h)
    (fan : c.commit = some (actionOf .dupPos .dupNeg decision)) :
    ∃ e, sim.corresponds r g c h e ∧
      ActiveAt nativeSignature r.net e.positiveId e.negativeId .dupPos .dupNeg ∧
      (decision = true ↔ meaning r e.positiveId e.negativeId) := by
  rcases sim.forward coupled step with ⟨silent,_⟩ | ⟨e,s,visible,site,edge,_⟩
  · simp [fan] at silent
  · refine ⟨e,site,?_⟩
    have eq := Option.some.inj (visible.symm.trans fan)
    cases edge with
    | fire enabled patch =>
      have pos := congrArg Action.positive eq
      have neg := congrArg Action.negative eq
      simp only [frameOf, actionOf] at pos neg
      subst_vars
      have answer := congrArg Action.pairing eq
      simp [frameOf,actionOf] at answer
      exact ⟨enabled, answer ▸ answers ht prefixPath enabled⟩

/-- Every finite schedule prefix has a reference history with exactly the visible events. -/
theorem project (sim : Refinement o B read obs) (rel : sim.related r g)
    (p : Trace (LiveFire B) cs g h) : ∃ events s, Trace (RefFire o) events r s ∧
      cs.filterMap Charge.commit = events.map Frame.action ∧ sim.related s h := by
  induction p generalizing r with
  | nil => exact ⟨[], r, .nil, rfl, rel⟩
  | cons step _ ih =>
    rcases sim.forward rel step with ⟨silent, rel'⟩ | ⟨e,s,commit,_,edge,rel'⟩
    · obtain ⟨events,z,q,eq,last⟩ := ih rel'
      exact ⟨events,z,q,by simpa [List.filterMap_cons, silent] using eq,last⟩
    · obtain ⟨events,z,q,eq,last⟩ := ih rel'
      exact ⟨e::events,z,.cons edge q,by simp [commit, eq],last⟩

/-- Replay any specified reference order, up to inserted management interactions. -/
theorem replayTrace (sim : Refinement o B read obs) (p : Trace (RefFire o) es r s)
    (rel : sim.related r g) : ∃ cs h, Trace (LiveFire B) cs g h ∧
      cs.filterMap Charge.commit = es.map Frame.action ∧ sim.related s h := by
  induction p generalizing g with
  | nil => exact ⟨[],g,.nil,rfl,rel⟩
  | cons edge _ ih =>
    obtain ⟨ks,_,c,m,pre,silent,_,step,commit,_,rel'⟩ := sim.replay rel edge
    obtain ⟨ls,h,post,rest,last⟩ := ih rel'
    exact ⟨ks++c::ls,h,pre.append (.cons step post),by simp [silent,commit,rest],last⟩

theorem terminal_reflects (sim : Refinement o B read obs) (rel : sim.related r g)
    (stop : Terminal (RunStep B) g) : Terminal (RefStep o) r := by
  intro s ⟨e,edge⟩
  obtain ⟨_,_,_,_,p,_,_,commit,_,_,_⟩ := sim.replay rel edge
  cases p with
  | nil => exact stop _ ⟨_,commit⟩
  | cons step _ => exact stop _ ⟨_,step⟩

end Refinement

theorem Schedule.Steps.labels {E : S → L → S → Prop} (p : Steps (Unlabelled E) n s t) :
    ∃ es, Trace E es s t ∧ es.length = n := by
  induction p with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons edge _ ih =>
    obtain ⟨label, h⟩ := edge
    obtain ⟨es, tail, len⟩ := ih
    exact ⟨label :: es,.cons h tail, by simp [len]⟩

/-- Quantify *all* completed physical schedules, with `u` counted in the independent reference.
    `n` counts the native cells of the compiled reference, including root demand and use trees. -/
def CostBound (o : Oracle) (B : Implementation R M) (F : Cost.Bound) : Prop :=
  ∀ A t (ht : t.Closed) u r cs h,
    Steps (RefStep o) u (refInit A t) r → Terminal (RefStep o) r →
    Trace (LiveFire B) cs (start B A t ht) h → Terminal (RunStep B) h →
    Cost.work (managerCount (B.initial A t)) cs ≤ F (compileRoot A t).nodes.length u

def LinearAmortized (o : Oracle) (B : Implementation R M) := ∃ c, CostBound o B (Cost.linear c)

theorem CostBound.weaken {B : Implementation R M} (h : CostBound o B F)
    (le : ∀ n u, F n u ≤ F' n u) : CostBound o B F' := by
  intro A t ht u r cs g refSteps refStop physical physicalStop
  exact Nat.le_trans (h A t ht u r cs g refSteps refStop physical physicalStop) (le _ _)

/-- A completed physical run on any marking must have a result, and every delivered
    term is a source β-normal form. In particular a disabled table entry cannot certify success. -/
theorem completed_sound {B : Implementation R M} {read : Observer R M}
    (base : ReferenceAdequate meaning o obs) (sim : Refinement o B read obs) {A t} {h : Live B} (ht : t.Closed)
    (run : Trace (LiveFire B) cs (start B A t ht) h) (stop : Terminal (RunStep B) h) :
    (∃ v, read h.val v) ∧ ∀ v, read h.val v → t.NormalFormOf v := by
  obtain ⟨es,r,path,_,rel⟩ := sim.project (sim.initial A t ht) run
  obtain ⟨v,root,nf⟩ := base.sound ht path.steps (sim.terminal_reflects rel stop)
  exact ⟨⟨v,(sim.observe rel stop v).2 root⟩, fun w hw =>
    (obs.unique root ((sim.observe rel stop w).1 hw)) ▸ nf⟩

/-- Main conditional theorem, first for *any* marking that admits a complete reference run. -/
theorem schedules_of_reference {B : Implementation R M} {read : Observer R M}
    (sim : Refinement o B read obs) {A t} (ht : t.Closed)
    (p : Steps (RefStep o) u (refInit A t) r) (stop : Terminal (RefStep o) r)
    (answer : obs.denotes r v) : ∃ k h, Steps (RunStep B) k (start B A t ht) h ∧
      Terminal (RunStep B) h ∧ read h.val v ∧
      ∀ outcome, MaximalRun (RunStep B) (start B A t ht) outcome → outcome = some (k,h) := by
  obtain ⟨es,refPath,_⟩ := p.labels
  obtain ⟨_,_,pre,_,rel⟩ := sim.replayTrace refPath (sim.initial A t ht)
  obtain ⟨_,h,post,_,rel',normal⟩ := sim.finish rel stop
  have path := (pre.append post).steps
  exact ⟨_,h,path,normal,(sim.observe rel' normal v).2 answer,
    fun _ => maximalOutcome sim.diamond path normal⟩

theorem frozen_all_schedules {B : Implementation R M} {read : Observer R M}
    (base : ReferenceAdequate meaning o obs) (sim : Refinement o B read obs) {t v}
    (ht : t.Closed) (nf : t.NormalFormOf v) : ∃ k h,
      Steps (RunStep B) k (start B allLAPP t ht) h ∧ Terminal (RunStep B) h ∧ read h.val v ∧
      ∀ outcome, MaximalRun (RunStep B) (start B allLAPP t ht) outcome → outcome = some (k,h) := by
  obtain ⟨_,r,p,stop,ans⟩ := base.frozenComplete ht nf
  exact schedules_of_reference sim ht p stop ans

/-- An interpretation fixed in the instance of the problem. It constrains both the
    decoded native wiring at intermediate checkpoints and the identity of a committed site.
    A protocol with temporarily suspended pairs supplies its corresponding interpretation. -/
structure Interpretation (R M : Type) where
  represents : Graph (Cell R M) → Graph Tag → Prop
  site : RefState → Graph (Cell R M) → Charge → Graph (Cell R M) → Frame → Prop

/-- The problem to be solved for a given independent reference, interpretation, observer
    and resource bound. The candidate's simulation invariant may strengthen this meaning. -/
def MeetsSpec (meaning : Paired) (o : Oracle) (B : Implementation R M)
    (I : Interpretation R M) (read : Observer R M) (F : Cost.Bound)
    (obs : ReferenceObservation := bareReferenceObservation) : Prop :=
  ReferenceAdequate meaning o obs ∧ CostBound o B F ∧ ∃ sim : Refinement o B read obs,
    (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
    (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e)

end S8S10
