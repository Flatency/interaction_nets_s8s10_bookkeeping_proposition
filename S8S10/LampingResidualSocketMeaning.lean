import S8S10.LampingResidualSockets
import S8S10.LampingContactAudit

namespace S8S10.PortOrigin.LampingResidualSocketMeaning

open Lamping
open LampingProjection (encode address direction)
open LampingPrefixMeaning (Fits)
open LampingResidualSockets (window relocate)
open ProducerBindingTransport (Key key)
open LampingPrefixObservation (Cells)
open Source (Addr)

def atNative (t : Term) (r : RefState) (p n : Nat) (ps : List Lambda.Path) := do
  let pair ← key r p n
  let pins ← LampingCommonCut.ports r.initialNet pair
  LampingResidualSockets.observe t pins ps

/-- Recover the two sets of sockets separately. The meeting is named by
    producer trees, and the two source scripts may order reductions differently. -/
theorem at_same (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (other : Schedule.Steps (RefStep o') k' (refInit A t) r')
    (same : ProducerBindingTransport.Same r p n r' p' n')
    {l h : Lambda.ParallelHistory (encode t) dst} (perm : Lambda.PermEq l h) :
    atNative t r p n l.derivation.paths = atNative t r' p' n' h.derivation.paths := by
  obtain ⟨pair,left,right⟩ := same
  simp only [atNative,left,right,Option.bind_eq_bind,Option.bind_some,
    RefState.initialNet_of_steps pre,RefState.initialNet_of_steps other]
  cases LampingCommonCut.ports (compileRoot A t) pair with
  | none => rfl
  | some pins => exact LampingResidualSockets.permutation perm pins

def Observed (t : Term) (net : Net Tag) (pair : Key) (xs : Cells (Addr × Addr)) : Prop :=
  ∃ pins, LampingCommonCut.ports net pair = some pins ∧ ∃ ps,
    LampingContactAudit.Legal t ps ∧ LampingResidualSockets.observe t pins ps = some xs

/-- A returned table has four native sockets, a common redex in a legal
    source prefix, and rooted binding witnesses on one actual successor. -/
theorem graph (ct : t.Closed) (named : key r p n = some pair) (seen : Observed t r.initialNet pair xs) :
    ∃ (pins : LampingCommonCut.Ports) (s : Development.Marked) (w : LampingResidualSockets.Window)
      (g : AG.ActualNet (AG.Boundary (encode t))),
      (∀ i, PropagatedSocket.socket r p .dupPos i = some (pins.pos.get i) ∧
        PropagatedSocket.socket r n .dupNeg i = some (pins.neg.get i)) ∧
      FiniteSourceHistory.Reach (FiniteSourceHistory.initial t) s ∧ relocate s pins = some w.pins ∧
      w.pins.commonCut s.erase = some w.cut ∧ FiniteSourceHistory.step (FiniteSourceHistory.initial s.erase) w.cut = some w.next ∧
      AG.GraphReachable (AG.ActualNet.initial (encode t)) g ∧
      ∀ i j v b, (∃ ws, xs i j = some ws ∧ (v,b) ∈ ws) ↔
        w.cut <+: v ∧ LampingSocketAccess.Selects (w.pins.pos.get i) (FiniteSourceHistory.initial s.erase) w.next v ∧
        LampingSocketAccess.Selects (w.pins.neg.get j) (FiniteSourceHistory.initial s.erase) w.next v ∧
        ∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) v b edges := by
  obtain ⟨pins,atPins,_,⟨_,past,whole,rfl⟩,obs⟩ := seen
  obtain ⟨s,ran,rest⟩ := Option.bind_eq_some_iff.mp obs
  obtain ⟨w,found,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨family,fam,rest⟩ := Option.bind_eq_some_iff.mp rest
  by_cases apart : LampingFamilyWindow.Isolated family w.cut w.cut
  · obtain rfl : w.rows s.erase = xs := by simpa [apart,guard] using rest
    obtain ⟨_,after_,stage,rows⟩ := LampingResidualSockets.graph_rows ct past whole ran found fam apart
    obtain ⟨current,moved,more⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨cut,common,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨next,fire,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact ⟨pins,s,_,after_,LampingCommonCut.native_ports named atPins,FiniteSourceHistory.reach_of_run ran,
      moved,common,fire,stage.reachable,rows⟩
  · simp [apart,guard,bind,failure] at rest

/-- The positive evidence and the consistency check quantify independently
    over finite complete-family prefixes. Failure to locate pins contributes
    no observation. -/
def Certified (t : Term) (g : Net Tag) (pair : Key) (d : Bool) : Prop :=
  (∃ xs, Observed t g pair xs ∧ BindingChoice.select xs = some d) ∧
    ∀ xs, Observed t g pair xs → Fits xs d

theorem Certified.unique (one : Certified t g pair d) (two : Certified t g pair e) : d = e := by
  obtain ⟨⟨xs,seen,picked⟩,_⟩ := two
  exact LampingPrefixMeaning.unique_of_select picked (one.2 xs seen)

/-- A sufficient finite audit. It also checks prefixes whose family fails the
    isolation test, so callers need no completeness oracle for source terms. -/
def audit (pins : LampingCommonCut.Ports) (d : Bool) (fuel : Nat) (t : Term) :=
  LampingPrefixSearch.audit [] (fun _ s => (window s pins).all fun w => decide (Fits (w.rows s.erase) d))
    fuel [] (FiniteSourceHistory.initial t)

theorem audit_sound (atPins : LampingCommonCut.ports g pair = some pins) (pass : audit pins d fuel t = true) :
    ∀ xs, Observed t g pair xs → Fits xs d := by
  rintro ys ⟨other,found,moves,_,obs⟩
  cases Option.some.inj (found.symm.trans atPins)
  obtain ⟨s,ran,rest⟩ := Option.bind_eq_some_iff.mp obs
  obtain ⟨w,win,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  simpa [win] using LampingPrefixSearch.all_runs pass ran

theorem certify (atPins : LampingCommonCut.ports g pair = some pins)
    (legal : LampingContactAudit.Legal t ps) (hit : (LampingResidualSockets.observe t pins ps).bind BindingChoice.select = some d)
    (pass : audit pins d fuel t = true) : Certified t g pair d := by
  obtain ⟨xs,seen,picked⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨⟨xs,⟨pins,atPins,ps,legal,seen⟩,picked⟩,audit_sound atPins pass⟩

/-- Even an incomplete earlier producer table constrains every cell it
    resolved. A new interpretation must respect all those observations. -/
def CompatibleChoice (t : Term) (r : RefState) (p n : Nat) (pair : Key) (d : Bool) : Prop :=
  Certified t r.initialNet pair d ∧ ∀ xs, LampingPrefixMeaning.ReferenceTable t r p n xs → Fits xs d

def supplement (remaining : Paired) : Paired := fun r p n =>
  match r.source?, key r p n with
  | some t, some pair => CompatibleChoice t r p n pair true ∨
      ((¬ ∃ d, CompatibleChoice t r p n pair d) ∧ remaining r p n)
  | _,_ => remaining r p n

def meaning (remaining : Paired) : Paired :=
  LampingPrefixMeaning.meaning (LampingContactAudit.supplement (supplement remaining))

theorem no_sockets (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (named : key r p n = some pair) (noPins : LampingCommonCut.ports r.initialNet pair = none)
    (noTable : ¬ ∃ xs, LampingPrefixMeaning.ReferenceTable t r p n xs) :
    meaning remaining r p n ↔ remaining r p n := by
  have old : LampingCommonCut.query t r.initialNet pair = none := by simp [LampingCommonCut.query,noPins]
  have noCert (d : Bool) : ¬ Certified t r.initialNet pair d := by
    rintro ⟨⟨_,⟨_,found,_⟩,_⟩,_⟩
    rw [noPins] at found
    contradiction
  rw [meaning,LampingContactAudit.without_table ct pre named noTable old]
  simp [supplement,CompatibleChoice,RefState.source_of_steps ct pre,named,noCert]

/-- The new certificate fixes the public bit exactly at a gap of the two
    earlier decoders. The remaining interpretation is arbitrary there. -/
theorem at_gap (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (named : key r p n = some pair) (missing : LampingPrefixSearch.requests r.initialNet pair = none)
    (noCut : LampingCommonCut.query t r.initialNet pair = none) (cert : Certified t r.initialNet pair d) :
    meaning remaining r p n ↔ d = true := by
  rw [meaning,LampingContactAudit.uncovered ct pre named missing noCut]
  simp only [supplement,RefState.source_of_steps ct pre,named]
  have choice : CompatibleChoice t r p n pair d :=
    ⟨cert,fun xs ref => (LampingContactAudit.no_table_of_missing named missing ⟨xs,ref⟩).elim⟩
  exact ⟨fun h => h.elim (fun yes => cert.unique yes.1) (fun h => (h.1 ⟨_,choice⟩).elim),
    fun eq => .inl (eq ▸ choice)⟩

theorem physical {B : Implementation R M} {read : Observer R M} {g h : Live B}
    (sim : Refinement o B read obs) (answers : Answers (meaning remaining) o)
    (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) (coupled : sim.related r g)
    (fire : LiveFire B g charge h) (fan : charge.commit = some (actionOf .dupPos .dupNeg bit)) :
    ∃ e, sim.corresponds r g charge h e ∧ HistoryOracle.LiveFan r e.positiveId e.negativeId ∧
      ∀ pair d, key r e.positiveId e.negativeId = some pair → LampingPrefixSearch.requests r.initialNet pair = none →
        LampingCommonCut.query t r.initialNet pair = none → Certified t r.initialNet pair d → bit = d := by
  obtain ⟨e,site,live,law⟩ := sim.fan_answer answers ct pre coupled fire fan
  refine ⟨e,site,live,?_⟩
  intro pair d named gap noCut cert
  have eq := law.trans (at_gap ct pre named gap noCut cert)
  cases bit <;> cases d <;> simp_all

end S8S10.PortOrigin.LampingResidualSocketMeaning
