import S8S10.FanResidualExchange

namespace S8S10.PortOrigin.FanResidualReplay

open Lineage (Input Supported history)
open Lineage.Orders (Site)
open FanExchangeGraph (swap)
open FanPathSquare (Observed Sample sample)
open FanPathSuffix (mapCell)
open FanChainTrace (Path Event Selector Kept)

/-- Evaluate the site list at its own physical addresses. Legality is
    certified separately by `Run`. -/
def endpoint (I : Input) (a : RefState) (sites : List Site) : RefState :=
  sites.foldl (fun r s => s.after I r) a

theorem Run.end_eq (run : Run I a sites b) : b = endpoint I a sites := by
  induction run with
  | nil => rfl
  | snoc _ _ ih => simp [endpoint,List.foldl_append] at ih ⊢; rw [ih]

private theorem Run.append (left : Run I a xs b) (right : Run I b ys c) :
    Run I a (xs ++ ys) c := by
  induction right with
  | nil => simpa using left
  | snoc _ on ih => simpa [List.append_assoc] using ih.snoc on

private theorem Run.unsnoc (run : Run I a sites b) (atLast : sites = xs ++ [s]) :
    ∃ r, Run I a xs r ∧ Enabled I r s ∧ b = s.after I r := by
  cases run with
  | nil => simp at atLast
  | snoc prev on =>
    obtain ⟨rfl,last⟩ := List.append_inj atLast (by simpa using congrArg List.length atLast)
    cases last
    exact ⟨_,prev,on,rfl⟩

private theorem Run.split (run : Run I a (xs ++ ys) b) :
    Run I a xs (endpoint I a xs) ∧ Run I (endpoint I a xs) ys b := by
  suffices splitRev : ∀ (rev : List Site) {b}, Run I a (xs ++ rev.reverse) b →
      Run I a xs (endpoint I a xs) ∧ Run I (endpoint I a xs) rev.reverse b by
    simpa using splitRev ys.reverse (by simpa using run)
  intro rev
  induction rev with
  | nil =>
    intro b pre
    simp only [List.reverse_nil,List.append_nil] at pre ⊢
    cases pre.end_eq
    exact ⟨pre,.nil⟩
  | cons s rev ih =>
    intro b run'
    rw [List.reverse_cons,← List.append_assoc] at run'
    obtain ⟨c,prev,on,rfl⟩ := run'.unsnoc rfl
    obtain ⟨pref,tail⟩ := ih prev
    exact ⟨pref,by simpa using tail.snoc on⟩

theorem Run.support (run : Run I a sites b) (sup : Supported I a) : Supported I b := by
  induction run with
  | nil => exact sup
  | snoc _ on ih => exact Lineage.supported_step ih (Site.fire on.ready)

/-- An edit on a site list. Later sites are interpreted at the residual
    addresses appropriate to their order of allocation. -/
structure Window where
  before : List Site
  first : Site
  second : Site
  later : List Site

def Window.cut (w : Window) (I : Input) (a : RefState) := endpoint I a w.before
def Window.left (w : Window) := (w.before ++ [w.first,w.second]) ++ w.later
def Window.right (w : Window) (I : Input) (a : RefState) :=
  (w.before ++ [w.second,w.first]) ++ w.later.map (nameSite (swap (w.cut I a).net.nextId))

/-- On a legal execution this tests whether the second pair consumes only
    nodes predating the first interaction. It does not inspect source reads. -/
def Window.Independent (w : Window) (I : Input) (a : RefState) : Prop :=
  w.second.p < (w.cut I a).net.nextId ∧ w.second.n < (w.cut I a).net.nextId

/-- Consecutive edits must act on the actual output script of the preceding
    edit. Their positions can move in either direction. -/
inductive Exchanges (I : Input) (a : RefState) : List Site → List Window → List Site → Prop where
  | nil : Exchanges I a sites [] sites
  | cons (indep : w.Independent I a) (rest : Exchanges I a (w.right I a) ws final) :
      Exchanges I a w.left (w :: ws) final

theorem Exchanges.append (xs : Exchanges I a left ws middle) (ys : Exchanges I a middle vs right) :
    Exchanges I a left (ws ++ vs) right := by
  induction xs with
  | nil => exact ys
  | cons indep _ ih => exact .cons indep (ih ys)

private theorem Window.split (w : Window) (run : Run I a w.left l) :
    Run I a w.before (w.cut I a) ∧ Enabled I (w.cut I a) w.first ∧
    Enabled I (w.first.after I (w.cut I a)) w.second ∧
    Run I (w.second.after I (w.first.after I (w.cut I a))) w.later l := by
  obtain ⟨pairRun,suffixRun⟩ := run.split
  obtain ⟨mid,one,second,eqAfter⟩ := pairRun.unsnoc (xs := w.before ++ [w.first]) (s := w.second) (by simp)
  obtain ⟨r,pref,first,rfl⟩ := one.unsnoc rfl
  have cutEq : r = w.cut I a := pref.end_eq
  subst r
  exact ⟨pref,first,second,eqAfter ▸ suffixRun⟩

private theorem Window.replay (w : Window) (indep : w.Independent I a)
    (sup : Supported I a) (reg : FanNativeWires.Regular a.net) (run : Run I a w.left l) :
    Run I a (w.right I a) (endpoint I a (w.right I a)) ∧
      Matched I (w.cut I a).net.nextId l (endpoint I a (w.right I a)) ∧
      ∀ {older : List Frame} {start finish es}, older.length ≤ (w.cut I a).past.length →
        Path older l.past start finish es → ∃ fs, ChainAgreement I (w.cut I a) w.first w.second
          older start finish l (endpoint I a (w.right I a)) es fs := by
  obtain ⟨pref,first,second,suffixRun⟩ := w.split run
  have rg := pref.regular reg
  obtain ⟨early,apart⟩ := enabled_before rg first second indep.1 indep.2
  obtain ⟨ordered,t,tail,matched,compare⟩ :=
    adjacent_exchange_matched (pref.support sup) rg first early apart suffixRun
  have complete := ((pref.snoc early).snoc (first.afterIndependent ordered)).append tail
  have full : Run I a (w.right I a) t := by
    simpa only [Window.right,List.append_assoc,List.cons_append,List.nil_append] using complete
  exact ⟨full.end_eq ▸ full,full.end_eq ▸ matched,full.end_eq ▸ compare⟩

def Window.inverse (w : Window) (I : Input) (a : RefState) : Window :=
  ⟨w.before,w.second,w.first,w.later.map (nameSite (swap (w.cut I a).net.nextId))⟩

private theorem Window.inverse_right (w : Window) (I : Input) (a : RefState) :
    (w.inverse I a).right I a = w.left := by
  have twice (s : Site) : nameSite (swap (w.cut I a).net.nextId)
      (nameSite (swap (w.cut I a).net.nextId) s) = s := by cases s; simp [nameSite]
  change (w.before ++ [w.first,w.second]) ++
    (w.later.map _).map (nameSite (swap (w.cut I a).net.nextId)) = w.left
  simp [Window.left,List.map_map,Function.comp_def,twice]

/-- A connecting sequence on a legal schedule can be traversed in either
    direction, reversing each allocation renaming along with the two sites. -/
theorem Exchanges.reverse (edits : Exchanges I a left ws right) (sup : Supported I a)
    (reg : FanNativeWires.Regular a.net) (run : Run I a left l) :
    Exchanges I a right (ws.reverse.map (fun w => w.inverse I a)) left := by
  induction edits generalizing l with
  | nil => exact .nil
  | @cons ws right w indep rest ih =>
    have on := (w.split run).2.1.active
    have back : (w.inverse I a).Independent I a :=
      ⟨(w.cut I a).net.lt_nextId_of_mem on.2.1,(w.cut I a).net.lt_nextId_of_mem on.2.2.1⟩
    have undo : Exchanges I a (w.right I a) [w.inverse I a] w.left := by
      rw [← w.inverse_right I a]
      exact .cons back .nil
    simpa using (ih (w.replay indep sup reg run).1).append undo

private theorem no_samples {es : List Event} (obs : Observed I a b x y es rows)
    (empty : es = []) : rows = [] := by
  induction obs with
  | nil => rfl
  | wait _ _ ih => exact ih empty
  | fire => simp at empty

private theorem peel_observation {older past : List Frame} {f : Frame}
    (bound : older.length ≤ past.length) (obs : Observed I older (f :: past) start finish es rows) :
    (Observed I older past start finish es rows ∧ Kept f finish) ∨
    ∃ xs rs, ∃ u : Selector, Observed I older past start (Event.input ⟨f,u⟩) xs rs ∧
      finish = Event.output ⟨f,u⟩ ∧ es = xs ++ [⟨f,u⟩] ∧ rows = rs ++ [sample I past ⟨f,u⟩] := by
  cases obs with
  | nil => simp at bound; omega
  | wait prev kept => exact .inl ⟨prev,kept⟩
  | fire prev _ => exact .inr ⟨_,_,_,prev,rfl,rfl,rfl⟩

private theorem not_kept_output (e : Event) : ¬ Kept e.frame e.output := by
  intro kept
  have low := e.frame.before.lt_nextId_of_mem kept.1
  change e.frame.before.nextId + e.route.localId < e.frame.before.nextId at low
  omega

/-- On an intermediate schedule, two certificates for the same physical
    path read the same samples. At its last frame a newborn cannot also have
    been waiting, even if a similar frame occurs elsewhere in the history. -/
theorem observations_unique (obs : Observed I a b x y es rows)
    (other : Observed I a b x y es rows') : rows = rows' := by
  induction obs generalizing rows' with
  | nil => exact (no_samples other rfl).symm
  | wait prev kept ih =>
    obtain ⟨fs,eq⟩ := prev.path.extension
    rcases peel_observation (by simp [eq]) other with ⟨prev',_⟩ | ⟨_,_,_,_,out,_,_⟩
    · exact ih prev'
    · exact False.elim (not_kept_output _ (out ▸ kept))
  | fire prev routed ih =>
    obtain ⟨fs,eq⟩ := prev.path.extension
    rcases peel_observation (by simp [eq]) other with ⟨_,kept⟩ | ⟨ys,ss,u,prev',_,events,rfl⟩
    · exact False.elim (not_kept_output _ kept)
    · obtain ⟨rfl,last⟩ := List.append_inj events (by simpa using congrArg List.length events)
      have same := List.cons.inj last |>.1
      rw [same] at ih ⊢
      rw [ih prev']

def residualId (I : Input) (a : RefState) (ws : List Window) (n : Nat) :=
  ws.foldl (fun id w => swap (w.cut I a).net.nextId id) n

/-- Follow the physical address of one producer output through the edits
    in chronological order. Its polarity is preserved at each exchange. -/
def residualCell (I : Input) (a : RefState) (ws : List Window) (c : FanChainTrace.Cell) : FanChainTrace.Cell :=
  mapCell (residualId I a ws) c

/-- Structural witnesses for the entire sequence. Each middle path is the
    actual path used in the next witness, including its terminal cell and
    full list of producer occurrences and output selectors. -/
inductive ResidualSeries (I : Input) (a : RefState) (older : List Frame) (start : FanChainTrace.Cell) :
    List Window → RefState → FanChainTrace.Cell → List Event → RefState → List Event → Prop where
  | nil : ResidualSeries I a older start [] l finish es l es
  | cons {w : Window}
      (here : SameResidual I (w.cut I a) w.first w.second older start finish l
        (endpoint I a (w.right I a)) es mid)
      (later : ResidualSeries I a older start ws (endpoint I a (w.right I a))
        (mapCell (swap (w.cut I a).net.nextId) finish) mid t fs) :
      ResidualSeries I a older start (w :: ws) l finish es t fs

structure FiniteAgreement (I : Input) (a : RefState) (ws : List Window) (older : List Frame)
    (start finish : FanChainTrace.Cell) (l t : RefState) (es fs : List Event) : Prop where
  residual : ResidualSeries I a older start ws l finish es t fs
  reads : ∃ rows : List Sample, Observed I older l.past start finish es rows ∧
    Observed I older t.past start (residualCell I a ws finish) fs rows
  label : (history I l.past).lookup finish.id = (history I t.past).lookup (residualCell I a ws finish).id
  port : ∀ j, Lineage.atPort I ⟨l⟩ finish.id j = Lineage.atPort I ⟨t⟩ (residualCell I a ws finish).id j

/-- Construct the entire right-hand execution once, then transport every
    path starting at or before all edited cuts. No right-hand run, path,
    common word of operations, or normal form is an input to this theorem. -/
theorem finite_exchange (pre : Schedule.Steps (RefStep o) k ⟨I.net,[]⟩ a)
    (reg : FanNativeWires.Regular a.net) (edits : Exchanges I a left ws right)
    (run : Run I a left l) :
    Run I a right (endpoint I a right) ∧ ∀ {older : List Frame} {start finish es},
      (∀ w ∈ ws, older.length ≤ (w.cut I a).past.length) →
      Path older l.past start finish es →
      ∃ fs, FiniteAgreement I a ws older start finish l (endpoint I a right) es fs := by
  induction edits generalizing l with
  | nil =>
    have endEq := run.end_eq
    subst l
    refine ⟨run,?_⟩
    intro older start finish es _ path
    obtain ⟨rows,seen⟩ := Observed.ofPath I path
    exact ⟨es,.nil,⟨rows,seen,seen⟩,rfl,fun _ => rfl⟩
  | @cons ws right w indep rest ih =>
    obtain ⟨middle,_,one⟩ := w.replay indep (Lineage.supported_reachable pre) reg run
    obtain ⟨finalRun,more⟩ := ih middle
    refine ⟨finalRun,?_⟩
    intro older start finish es bounds path
    obtain ⟨ms,first⟩ := one (bounds w (by simp)) path
    obtain ⟨rows,seen,atMiddle⟩ := first.reads
    obtain ⟨fs,last⟩ := more (fun v hv => bounds v (List.mem_cons_of_mem _ hv)) atMiddle.path
    obtain ⟨_,fromMiddle,atEnd⟩ := last.reads
    exact ⟨fs,.cons first.residual last.residual,
      ⟨rows,seen,observations_unique fromMiddle atMiddle ▸ atEnd⟩,
      first.label.trans last.label,fun j => (first.port j).trans (last.port j)⟩

structure PairTransport (I : Input) (l t : RefState) (p n p' n' : Nat) : Prop where
  active : ActiveAt nativeSignature t.net p' n' .dupPos .dupNeg
  positive : (history I l.past).lookup p = (history I t.past).lookup p'
  negative : (history I l.past).lookup n = (history I t.past).lookup n'
  ports : ∀ i, Lineage.atPort I ⟨l⟩ p i = Lineage.atPort I ⟨t⟩ p' i ∧
    Lineage.atPort I ⟨l⟩ n i = Lineage.atPort I ⟨t⟩ n' i

/-- Transport an actual meeting, including fans already resident at the
    initial cut. No separate path from an earlier producer is required. -/
theorem finite_exchange_pair (pre : Schedule.Steps (RefStep o) k ⟨I.net,[]⟩ a)
    (reg : FanNativeWires.Regular a.net) (edits : Exchanges I a left ws right)
    (run : Run I a left l) (pair : ActiveAt nativeSignature l.net p n .dupPos .dupNeg) :
    PairTransport I l (endpoint I a right) p n (residualId I a ws p) (residualId I a ws n) := by
  induction edits generalizing l p n with
  | nil =>
    have eq := run.end_eq
    subst l
    exact ⟨pair,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  | @cons ws right w indep rest ih =>
    obtain ⟨mid,m,_⟩ := w.replay indep (Lineage.supported_reachable pre) reg run
    have last := ih mid (m.graph.active pair)
    have readAt {id tag} (live : (id,tag) ∈ l.net.nodes) := actual_ports m.graph
      (regular_unique m.leftReg) (regular_unique m.rightReg) m.labels live
    exact ⟨last.active,(m.labels pair.2.1).trans last.positive,(m.labels pair.2.2.1).trans last.negative,
      fun i => ⟨(readAt pair.2.1 i).trans (last.ports i).1,(readAt pair.2.2.1 i).trans (last.ports i).2⟩⟩

private theorem endpoint_length (I : Input) (a : RefState) (sites : List Site) :
    (endpoint I a sites).past.length = a.past.length + sites.length := by
  induction sites generalizing a with
  | nil => simp [endpoint]
  | cons s rest ih =>
    change (endpoint I (s.after I a) rest).past.length = _
    rw [ih]
    change (_ :: a.past).length + rest.length = a.past.length + (s :: rest).length
    simp only [List.length_cons]
    omega

theorem Window.start_le_cut (w : Window) (I : Input) (a : RefState) :
    a.past.length ≤ (w.cut I a).past.length := by simp [Window.cut,endpoint_length]

/-- Compare two supplied legal schedules at their specified endpoints.
    A chain tracked from their common start crosses every exchanged window. -/
theorem finite_exchange_from_start (pre : Schedule.Steps (RefStep o) k ⟨I.net,[]⟩ a)
    (reg : FanNativeWires.Regular a.net) (edits : Exchanges I a xs ws ys)
    (left : Run I a xs l) (right : Run I a ys t) (path : Path a.past l.past start finish es) :
    ∃ fs, FiniteAgreement I a ws a.past start finish l t es fs := by
  rw [right.end_eq]
  apply (finite_exchange pre reg edits left).2 _ path
  exact fun w _ => w.start_le_cut I a

end S8S10.PortOrigin.FanResidualReplay
