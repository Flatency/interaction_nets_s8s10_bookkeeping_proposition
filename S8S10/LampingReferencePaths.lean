import S8S10.LampingForkEndpoint

namespace S8S10.PortOrigin.LampingReferencePaths

open Lamping
open LampingContactReadings (Table)
open LampingContactAgreement (AtEndpoint readState)
open LampingForkEndpoint (FromHistory)
open LampingForkSourceSquare (forkCells forkStage)
open LampingProjection (encode)
open LampingBindingExperiment (State)

variable {t : Term}

/-- Either port reconstruction supplies a complete source window and its
    exact joined term. No priority or default pairing is attached to the views. -/
def SourceView (t : Term) (r : RefState) (p n : Nat) (xs : Table) (u : Term) : Prop :=
  AtEndpoint t r p n xs u ∨ ∃ key pre post st, ProducerBindingTransport.key r p n = some key ∧
    LampingContactAudit.Legal t (pre ++ post) ∧ FromHistory t pre post r.initialNet key st ∧
    forkCells r.initialNet key st = xs ∧ st.endpoint = some u

def Observed (ct : t.Closed) (r : RefState) (p n : Nat) (xs : Table) (i j : Nat) : Prop :=
  ∃ u, SourceView t r p n xs u ∧ ∃ s : State (encode t), readState ct s u xs = some (i,j)

def Permits (ct : t.Closed) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  ∀ xs i j, Observed ct r p n xs i j → decide (i = j) = d

theorem reachable (ct : t.Closed) (view : SourceView t r p n xs u) :
    ∃ g : AG.ActualNet (AG.Boundary (encode t)), AG.GraphReachable (AG.ActualNet.initial (encode t)) g ∧
      AG.Matches g.net (.inl ()) (encode u) := by
  rcases view with pr | ⟨_,_,_,_,_,legal,origin,_,endAt⟩
  · exact LampingContactAgreement.reachable ct pr
  · obtain ⟨_,v,h⟩ := LampingForkEndpoint.reachable ct legal origin
    exact Option.some.inj (v.symm.trans endAt) ▸ h

theorem same_contact (ct : t.Closed) (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep q) h (refInit A t) s) (same : ProducerBindingTransport.Same r p n s a b) :
    Observed ct r p n = Observed ct s a b := by
  obtain ⟨key,first,second⟩ := same
  funext xs i j
  simp only [Observed,SourceView,AtEndpoint,first,second,RefState.initialNet_of_steps left,RefState.initialNet_of_steps right]

theorem permits_same (ct : t.Closed) (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep q) h (refInit A t) s) (same : ProducerBindingTransport.Same r p n s a b) :
    Permits ct r p n = Permits ct s a b := by
  funext d
  simp only [Permits,same_contact ct left right same]

/-- Ambiguous source views yield a real conflict only when both have
    successful readings on graphs at their respective joined terms. -/
theorem conflict_iff :
    (¬ ∃ d, Permits ct r p n d) ↔
    (∃ xs i, Observed ct r p n xs i i) ∧ (∃ ys a b, Observed ct r p n ys a b ∧ a ≠ b) := by
  classical
  constructor
  · intro none
    constructor
    · apply Classical.byContradiction
      intro absent
      apply none
      refine ⟨false,fun xs i j seen => decide_eq_false ?_⟩
      rintro rfl
      exact absent ⟨xs,i,seen⟩
    · apply Classical.byContradiction
      intro absent
      apply none
      exact ⟨true,fun xs i j seen => decide_eq_true (Classical.byContradiction fun ne => absent ⟨xs,i,j,seen,ne⟩)⟩
  · rintro ⟨⟨xs,i,ann⟩,⟨ys,a,b,comm,ne⟩⟩ ⟨d,permit⟩
    have left := permit xs i i ann
    have right := permit ys a b comm
    simp_all

def forkable (net : Net Tag) (key : ProducerBindingTransport.Key) : Bool :=
  match DynamicBinderPorts.decode net key.2 with
  | some (.fork _) => true
  | _ => false

theorem producer_view (named : ProducerBindingTransport.key r p n = some key)
    (no : forkable r.initialNet key = false) (view : SourceView t r p n xs u) :
    AtEndpoint t r p n xs u := by
  rcases view with h | ⟨other,_,_,_,id,_,origin,_,_⟩
  · exact h
  · cases Option.some.inj (named.symm.trans id)
    obtain ⟨fork,h⟩ := LampingForkEndpoint.fork_origin origin
    simp [forkable,h] at no

private theorem producer_only (named : ProducerBindingTransport.key r p n = some key)
    (no : forkable r.initialNet key = false) (seen : Observed ct r p n xs i j) :
    LampingContactAgreement.Observed ct r p n xs i j := by
  obtain ⟨u,view,s,read⟩ := seen
  exact ⟨u,producer_view named no view,s,read⟩

theorem repeated (path : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (named : ProducerBindingTransport.key r p n = some (LampingContactPrefixes.Repeated.key call)) :
    Permits RepeatedCoverageFrontier.closed r p n true := by
  have base : r.initialNet = LampingContactPrefixes.Repeated.graph := RefState.initialNet_of_steps path
  have no : forkable r.initialNet (LampingContactPrefixes.Repeated.key call) = false := by rw [base]; cases call <;> decide +kernel
  exact fun _ _ _ h => decide_eq_true (LampingContactAgreement.repeated path named (producer_only named no h))

theorem open_comm (path : Schedule.Steps (RefStep o) k Trace.openStart r) (early : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : Permits OpenPlacementResult.closed r p n false := by
  have named := OpenLampingPinHistories.named_at_first path early live
  have base : r.initialNet = Trace.openStart.initialNet := RefState.initialNet_of_steps path
  have no : forkable r.initialNet OpenLampingPinHistories.name = false := by rw [base]; decide +kernel
  exact fun _ _ _ h => decide_eq_false (LampingContactAgreement.open_crossing path early live (producer_only named no h))

/-- For these two inputs terminal correctness independently forces COMM. Only
    the producer view can resolve the first contact, only the fork view the second. -/
theorem missing_comm (adequate : ReferenceAdequate meaning o obs) :
    Permits LampingReadingObstructions.MissingCrossing.closed LampingReadingObstructions.MissingCrossing.contact
      14 11 (o LampingReadingObstructions.MissingCrossing.contact 14 11) := by
  intro xs i j seen
  obtain ⟨u,view,s,read⟩ := seen
  rcases view with pr | ⟨key,pre,post,st,named,_,origin,_,_⟩
  · exact LampingContactAgreement.missing_reference adequate ⟨u,pr,s,read⟩
  · cases Option.some.inj (LampingReadingObstructions.MissingCrossing.named.symm.trans named)
    obtain ⟨old,ran,atFork⟩ := LampingForkEndpoint.audited_prefix origin
    let net := LampingReadingObstructions.MissingCrossing.contact.initialNet
    let k := LampingReadingObstructions.MissingCrossing.pair
    let src := LampingReadingObstructions.MissingCrossing.source
    let test (ps : List Lambda.Path) (s : LampingPrefixObservation.Stage) := (forkStage src ps net s.before k).isNone
    have audited : LampingRebasedHistory.auditHistory src net k 3 test = true := by decide +kernel
    have no := LampingRebasedHistory.all_histories audited ran
    simp [test,src,net,k,atFork] at no

theorem own_fork_comm (adequate : ReferenceAdequate meaning o obs) :
    Permits LampingReadingObstructions.EmptyDiagonal.closed LampingReadingObstructions.EmptyDiagonal.contact
      12 9 (o LampingReadingObstructions.EmptyDiagonal.contact 12 9) := by
  intro xs i j seen
  obtain ⟨u,view,s,read⟩ := seen
  rcases view with pr | ⟨key,_,_,st,named,_,origin,rfl,endAt⟩
  · exact (LampingForkEndpoint.Counterexample.producer_invisible rfl LampingReadingObstructions.EmptyDiagonal.named ⟨u,pr,s,read⟩).elim
  · cases Option.some.inj (LampingReadingObstructions.EmptyDiagonal.named.symm.trans named)
    obtain ⟨actual,_⟩ := LampingForkEndpoint.Counterexample.own_histories origin
    cases Option.some.inj (actual.symm.trans endAt)
    exact LampingForkEndpoint.Counterexample.agrees_with_adequacy adequate origin s read

/-- Read the committed decision through the public refinement. The
    candidate's physical ports need not use reference identifiers. -/
theorem physical_at_sole_pair {B : Implementation R M} {read : Observer R M} {g h : Live B} (sim : Refinement o B read obs)
    (adequate : ReferenceAdequate meaning o obs) (ct : t.Closed)
    (path : Schedule.Steps (RefStep o) k (refInit A t) r)
    (sole : First.moves r.net = [⟨p,n,.dupPos,.dupNeg⟩])
    (coupled : sim.related r g) (fire : LiveFire B g charge h)
    (fan : charge.commit = some (actionOf .dupPos .dupNeg decision)) :
    ∃ e, sim.corresponds r g charge h e ∧ e.positiveId = p ∧ e.negativeId = n ∧ decision = o r p n := by
  obtain ⟨e,site,live,bit⟩ := sim.fan_answer adequate.answers ct path coupled fire fan
  have mem := (First.mem_moves r.net ⟨e.positiveId,e.negativeId,.dupPos,.dupNeg⟩).mpr live
  rw [sole,List.mem_singleton] at mem
  obtain ⟨pos,neg,_,_⟩ := Trace.Move.mk.inj mem
  refine ⟨e,site,pos,neg,?_⟩
  rw [← pos,← neg]
  exact Bool.eq_iff_iff.mpr (bit.trans (adequate.answers ct path live).symm)

theorem own_fork_physical {B : Implementation R M} {read : Observer R M} {g h : Live B} (sim : Refinement o B read obs)
    (adequate : ReferenceAdequate meaning o obs) (coupled : sim.related LampingReadingObstructions.EmptyDiagonal.contact g)
    (fire : LiveFire B g charge h) (fan : charge.commit = some (actionOf .dupPos .dupNeg d)) :
    d = false ∧ Permits LampingReadingObstructions.EmptyDiagonal.closed LampingReadingObstructions.EmptyDiagonal.contact 12 9 d := by
  obtain ⟨_,_,_,_,bit⟩ := physical_at_sole_pair sim adequate LampingReadingObstructions.EmptyDiagonal.closed
    (LampingReadingObstructions.EmptyDiagonal.reached o) (p := 12) (n := 9) (by decide +kernel) coupled fire fan
  exact ⟨bit.trans (LampingReadingObstructions.EmptyDiagonal.adequate_requires_comm adequate),bit ▸ own_fork_comm adequate⟩

end S8S10.PortOrigin.LampingReferencePaths
