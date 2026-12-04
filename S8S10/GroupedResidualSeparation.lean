import S8S10.GroupedResidualReports
import S8S10.CopiedReturnChurch
import S8S10.InitialPositiveEnvelope
import S8S10.CopiedReturnOmega

namespace S8S10.PortOrigin.GroupedResidualSeparation

open SocketCausality (Tree)
open ProducerBindingTransport (Key)
open GroupedResidualPins (commPort)
open GroupedResidualReports (reports raw interpretation)
open SourceReportSchedules (Reports Selects)
open FrozenSocketOrigins (locate)

private def frontAux (aux : Nat) : Tree → Bool
  | .input _ => false
  | .output a slot _ _ => (PropagatedSocket.frontLayout a slot).any fun e => e.2.1 == aux

private theorem front_needs_aux (hit : locate g tree = some (.front obj aux q)) :
    frontAux aux tree = true := by
  cases tree with
  | input name =>
    obtain ⟨⟨_,tag⟩,_,h⟩ := Option.bind_eq_some_iff.mp hit
    cases name <;> obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    · cases h
    · cases h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h; cases h
  | output a slot p n =>
    obtain ⟨_,_,_,_,_,_,layout,_⟩ := GroupedResidualPins.front_parent hit
    simp [frontAux,layout]

/-- The COMM output and the three auxiliaries can be checked on the producer
    tree before inspecting its source graph. -/
def possible (k : Key) : Bool :=
  match k.1 with
  | .input _ => false
  | .output a slot p n =>
    (commPort a slot).isSome && frontAux 0 p && frontAux 1 n && frontAux 1 k.2

theorem necessary (hit : GroupedResidualPins.decode g k = some pins) : possible k = true := by
  obtain ⟨d,geom,_⟩ := GroupedResidualPins.decode_iff.mp hit
  obtain ⟨p,n,top,pos,neg,now⟩ := GroupedResidualPins.geometry_iff.mp geom
  simp [possible,top,GroupedResidualPins.port_iff.mpr ⟨rfl,rfl⟩,
    front_needs_aux pos,front_needs_aux neg,front_needs_aux now]

theorem silent (off : possible k = false) (g : Net Tag) : GroupedResidualPins.decode g k = none := by
  cases eq : GroupedResidualPins.decode g k with
  | none => rfl
  | some pins => exact Bool.noConfusion (off.symm.trans (necessary eq))

theorem rows (off : GroupedResidualPins.decode g k = none) : raw t g k ps w ↔ LocalCutHistory.combined t g k ps w := by
  refine ⟨?_,Or.inl⟩
  rintro (old | ⟨_,_,hit,_⟩)
  · exact old
  · simp [off] at hit

theorem confirmed_rows (off : GroupedResidualPins.decode g k = none) :
    interpretation t g k ps w ↔ PositiveReportSupport.confirmed LocalCutHistory.combined t g k ps w := by
  simp only [GroupedResidualReports.interpretation,PositiveReportSupport.confirmed,rows off]

theorem choices (off : GroupedResidualPins.decode g k = none) : Selects interpretation t g k b ↔
    Selects (PositiveReportSupport.confirmed LocalCutHistory.combined) t g k b := by
  simp only [Selects,confirmed_rows off]

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem open_key (g : Net Tag) : GroupedResidualPins.decode g BinaryCopyExamples.openKey = none :=
  silent (by decide +kernel) g

theorem rep_key (g : Net Tag) (b : Bool) : GroupedResidualPins.decode g (BinaryCopyExamples.repKey b) = none :=
  silent (by cases b <;> decide +kernel) g

theorem mandatory (g : Net Tag) : GroupedResidualPins.decode g MandatoryCopyGap.producer = none :=
  silent (by decide +kernel) g

theorem first_ann (g : Net Tag) : GroupedResidualPins.decode g InitialPositiveEnvelope.first = none :=
  silent (by decide +kernel) g

theorem grouped (g : Net Tag) : GroupedResidualPins.decode g GroupedSelfLive.pair = none :=
  silent (by decide +kernel) g

theorem hidden_cut (g : Net Tag) : GroupedResidualPins.decode g HiddenCutGap.producer = none :=
  silent (by decide +kernel) g

theorem frozen_church (g : Net Tag) (i : Fin 18) : GroupedResidualPins.decode g (FrozenBinderWitness.id i) = none :=
  silent ((by decide +kernel : ∀ j : Fin 18, possible (FrozenBinderWitness.id j) = false) i) g

theorem eager_church (g : Net Tag) (i : Fin 6) :
    GroupedResidualPins.decode g (InputGraphMeetingExamples.EagerChurch.k i) = none :=
  silent ((by decide +kernel : ∀ j : Fin 6, possible (InputGraphMeetingExamples.EagerChurch.k j) = false) i) g

theorem omega (g : Net Tag) (i : Nat) (b : Bool) : GroupedResidualPins.decode g (OmegaEagerCopy.pair i b) = none := by
  apply silent
  cases b
  · rfl
  · unfold OmegaEagerCopy.pair
    change (_ && false) = false
    simp

/-- The two earlier parents are travelling fronts. Neither one can be
    interpreted as the passive input object of the initial-cut reader. -/
theorem no_window (hit : GroupedResidualPins.decode g k = some pins) : LampingBinderCut.window g k = none := by
  obtain ⟨d,geom,_⟩ := GroupedResidualPins.decode_iff.mp hit
  obtain ⟨p,n,top,pos,neg,_⟩ := GroupedResidualPins.geometry_iff.mp geom
  have pl := front_needs_aux pos
  have nl := front_needs_aux neg
  obtain ⟨l,r⟩ := k
  dsimp only at top
  subst l
  cases p <;> try contradiction
  cases n <;> try contradiction
  cases d.side <;> rfl

theorem at_window (win : LampingBinderCut.window g k = some w) : GroupedResidualPins.decode g k = none := by
  cases eq : GroupedResidualPins.decode g k with
  | none => rfl
  | some pins => simp [no_window eq] at win

theorem initial (hit : InitialCutDecision.query t g k = some b) : GroupedResidualPins.decode g k = none :=
  at_window (Option.bind_eq_some_iff.mp hit).choose_spec.1

theorem residual (hit : ResidualInitialCut.read g k s = some e) : GroupedResidualPins.decode g k = none :=
  at_window (ResidualInitialCut.read_spec hit).1.choose_spec.1

theorem no_frozen (hit : GroupedResidualPins.decode g k = some pins) : locate g k.1 = none := by
  obtain ⟨d,geom,_⟩ := GroupedResidualPins.decode_iff.mp hit
  obtain ⟨p,n,top,pos,neg,_⟩ := GroupedResidualPins.geometry_iff.mp geom
  rw [top,FrozenSocketOrigins.locate,pos,neg]
  rfl

theorem no_old_binder (hit : GroupedResidualPins.decode g k = some pins) (t : Term) :
    ReturnCoverageAudit.missing t g k = true := by
  simp [ReturnCoverageAudit.missing,MultiOwnerBodyReturn.fromKey,NativeBinderSocketRead.decode,
    GroupedLambdaSockets.fromKey,GroupedLambdaSockets.front,InputGraphSocketBindings.exposure,no_frozen hit,no_window hit]

private theorem front_not_fork
    (route : PropagatedSocket.frontLayout a slot = some (left,aux,bs))
    (dyn : DynamicBinderPorts.decode g (.output a slot p n) = some (.fork f)) : False := by
  simp only [DynamicBinderPorts.decode] at dyn
  split at dyn
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp dyn
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨way,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases way <;> cases h
  · obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp dyn
    obtain ⟨y,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mov,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rhs,native,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨way,routed,h⟩ := Option.bind_eq_some_iff.mp h
    unfold PropagatedSocket.frontLayout at route
    dsimp only at route
    obtain ⟨_,_,route⟩ := Option.bind_eq_some_iff.mp route
    simp only [native,bind,Option.bind,routed] at route
    cases way with
    | copy => contradiction
    | front j order =>
      dsimp only at h
      generalize (if a.positive == .dupPos then y else x) = passive at h
      cases passive <;> try contradiction
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
      · split at h <;> cases h

/-- At the earlier COMM the negative auxiliary is a travelling front.
    The copied-subtree reader requires that same producer to yield an
    actual copied splitter. The two labels cannot arise at the same port. -/
theorem no_copied_pin (hit : GroupedResidualPins.decode g k = some pins) (i : Bool) :
    DynamicCopySockets.pin g k.1 i = none := by
  obtain ⟨d,geom,_⟩ := GroupedResidualPins.decode_iff.mp hit
  obtain ⟨p,n,top,_,neg,_⟩ := GroupedResidualPins.geometry_iff.mp geom
  have shape := front_needs_aux neg
  cases n with
  | input => contradiction
  | output action slot l r =>
    obtain ⟨_,_,_,_,_,_,layout,_⟩ := GroupedResidualPins.front_parent neg
    have never (f) := front_not_fork (g := g) (p := l) (n := r) (f := f) layout
    have gate : DynamicCopySockets.focus g (.output action slot l r) .dupNeg d.side.toNat = none := by
      cases lab : DynamicBinderPorts.decode g (.output action slot l r) with
      | none => cases d.side <;> simp [DynamicCopySockets.focus,lab]
      | some lbl =>
        cases lbl with
        | fork f => exact (never f lab).elim
        | object | moving | front => cases d.side <;> simp [DynamicCopySockets.focus,lab]
    have readPort : commPort (actionOf .dupPos .dupNeg false) (2+d.side.toNat) = some d.side :=
      GroupedResidualPins.port_iff.mpr ⟨rfl,rfl⟩
    obtain ⟨_,_,_,_,_,port⟩ := GroupedResidualPins.wiring readPort
    simp only [DynamicCopySockets.pin,top,port,bind,Option.bind,↓reduceIte]
    cases DynamicCopySockets.request g p <;> simp [gate,actionOf]

theorem no_old (ct : t.Closed) (hit : GroupedResidualPins.decode g k = some pins) :
    ¬ LocalCutHistory.combined t g k ps w := by
  rintro ((binder | copied) | localCut)
  · exact ReturnCoverageAudit.missing_no_report ct (no_old_binder hit _) binder
  · exact CopiedReturnCalls.silent (j := false) (Or.inl (no_copied_pin hit false)) copied
  · obtain ⟨_,_,_,_,win,_⟩ := localCut
    simp [no_window hit] at win

/-- Every previously reportable key, including a key with four undecided
    cells, keeps its complete set of reports and its confirmation verdict. -/
theorem at_old (ct : t.Closed) (read : LocalCutHistory.combined t g k ys z) :
    GroupedResidualPins.decode g k = none := by
  cases h : GroupedResidualPins.decode g k with
  | none => rfl
  | some pins => exact (no_old ct h read).elim

theorem at_new (ct : t.Closed) (hit : GroupedResidualPins.decode g k = some pins) :
    raw t g k ps w ↔ reports t g k ps w := or_iff_right (no_old ct hit)

/-- Confirmation distributes across the two readers because all reports
    at a key, across all scripts, come from the same one. -/
theorem partition (ct : t.Closed) :
    interpretation t g k ps w ↔ PositiveReportSupport.confirmed LocalCutHistory.combined t g k ps w ∨
      PositiveReportSupport.confirmed reports t g k ps w := by
  cases eq : GroupedResidualPins.decode g k with
  | none =>
    rw [confirmed_rows eq]
    apply (or_iff_left _).symm
    rintro ⟨⟨_,_,hit,_⟩,_⟩
    simp [eq] at hit
  | some pins =>
    have new_ : interpretation t g k ps w ↔ PositiveReportSupport.confirmed reports t g k ps w := by
      simp only [GroupedResidualReports.interpretation,PositiveReportSupport.confirmed,at_new ct eq]
    exact new_.trans (or_iff_right (fun old => no_old ct eq old.1)).symm

theorem all_choices (ct : t.Closed) : Selects interpretation t g k b ↔
    Selects (PositiveReportSupport.confirmed LocalCutHistory.combined) t g k b ∨
    Selects (PositiveReportSupport.confirmed reports) t g k b := by
  constructor
  · rintro ⟨ps,w,rd,sel⟩
    rcases (partition ct).mp rd with old | new_
    · exact .inl ⟨ps,w,old,sel⟩
    · exact .inr ⟨ps,w,new_,sel⟩
  · rintro (⟨ps,w,rd,sel⟩ | ⟨ps,w,rd,sel⟩)
    · exact ⟨ps,w,(partition ct).mpr (.inl rd),sel⟩
    · exact ⟨ps,w,(partition ct).mpr (.inr rd),sel⟩

end S8S10.PortOrigin.GroupedResidualSeparation
