import S8S10.LampingSurvivingVariables
import Lamping.Lamping.LabelledProjectionSemantics
import Lamping.Lamping.ComputedAuxExposureTransition

namespace S8S10.PortOrigin.LampingBindingLoss

open Lamping Graph AG Lambda.Labelled
open AG.ExposureScheduling (AuxExposureDomain)
open Source (Addr)
open LampingProjection (encode direction)
open LampingResidualOrigins (labelled atom)
open FiniteSourceHistory (initial)

abbrev Cell := List (Addr × Addr)

/-- Stamp the term at the contact, after its dynamic copies have been distinguished. -/
abbrev checkpoint (t : S8S10.Term) := labelled (initial t)

theorem checkpoint_erase (t : S8S10.Term) : (checkpoint t).erase = encode t := by
  rw [checkpoint,LampingResidualOrigins.labelled_erase,FiniteSourceHistory.initial_erase]

def tag (a : LTerm) (p : Addr) : Option Nat :=
  (a.subterm (p.map direction)).bind fun node => node.label.lastAtom

/-- Both original coordinates must occur on a single lexical wire. -/
def Tagged (a : LTerm) (ws : Cell) : Prop :=
  ∃ w ∈ ws, ∃ v b, LampingWirePreimages.Binds a (v.map direction) (b.map direction) ∧
    tag a v = some (atom w.1) ∧ tag a b = some (atom w.2)

theorem tagged_checkpoint (valid : ∀ v b, (v,b) ∈ ws → Source.binderAt t v = some b) :
    Tagged (checkpoint t) ws ↔ ws ≠ [] := by
  constructor
  · rintro ⟨_,mem,_⟩ rfl
    exact List.not_mem_nil mem
  · intro occupied
    obtain ⟨⟨v,b⟩,mem⟩ := List.exists_mem_of_ne_nil _ occupied
    have bound := valid _ _ mem
    obtain ⟨body,q,path,lam,leaf⟩ := LexicalSubterm.binder_iff.mp bound
    have atV : Source.subtermAt t v = some (.var (q.count .body)) := by
      rw [path,LampingProjection.descend lam]; exact leaf
    have stamp {p node} (lookup : Source.subtermAt t p = some node) :
        tag (checkpoint t) p = some (atom p) := by
      simpa only [tag,LampingResidualOrigins.initial_origin lookup,Option.map_some] using
        LampingResidualOrigins.history_atoms (History.nil (checkpoint t)) rfl p
    exact ⟨(v,b),mem,v,b,(LampingWirePreimages.binds_iff (checkpoint_erase t)).mpr bound,stamp atV,stamp lam⟩

private theorem forth (p : Lambda.Path) : (LampingProjection.address p).map direction = p := by
  induction p with
  | nil => rfl
  | cons d p ih => cases d <;> exact congrArg (_ :: ·) ih

/-- A copied binding may acquire many descendants. An erased incidence cannot
    acquire a new one, even if later substitutions duplicate the same syntax. -/
theorem pullback (h : History ps a z) (live : Tagged z ws) : Tagged a ws := by
  obtain ⟨w,mem,v,b,bound,varTag,lamTag⟩ := live
  obtain ⟨_,_,_,_,atV,atB,_⟩ := (show LampingWirePreimages.Binds _ _ _ from bound)
  obtain ⟨ov,_,_,varPre⟩ := h.node_preimage_from_lookup atV
  obtain ⟨ob,_,_,lamPre⟩ := h.node_preimage_from_lookup atB
  obtain ⟨_,vOld,vAtom,_⟩ := varPre.lastAtom_constructor atV
  obtain ⟨_,bOld,bAtom,_⟩ := lamPre.lastAtom_constructor atB
  refine ⟨w,mem,LampingProjection.address ov,LampingProjection.address ob,?_,?_,?_⟩
  · simpa only [forth] using LampingWirePreimages.history_binds varPre lamPre bound
  · simpa only [tag,forth,vOld,atV,Option.bind_some,← vAtom] using varTag
  · simpa only [tag,forth,bOld,atB,Option.bind_some,← bAtom] using lamTag

variable {B : Type} [FiniteNames B]

def OnGraph (g : ActualNet B) (root : B) (a : LTerm) (ws : Cell) : Prop :=
  ∃ w ∈ ws, ∃ v b, (∃ edges, LampingBindingCursor.LexicalLoop g.net root v b edges) ∧
    tag a v = some (atom w.1) ∧ tag a b = some (atom w.2)

private theorem encoded (t : Lambda.Term) : ∃ u, LampingProjection.encode u = t := by
  induction t with
  | var k => exact ⟨.var k,rfl⟩
  | lam _ ih => obtain ⟨u,rfl⟩ := ih; exact ⟨.lam u,rfl⟩
  | app _ _ f a => obtain ⟨u,rfl⟩ := f; obtain ⟨v,rfl⟩ := a; exact ⟨.app u v,rfl⟩

theorem onGraph_iff {g : ActualNet B} (matching : Matches g.net root a.erase) :
    OnGraph g root a ws ↔ Tagged a ws := by
  obtain ⟨t,same⟩ := encoded a.erase
  have matchTerm : Matches g.net root (LampingProjection.encode t) := same.symm ▸ matching
  unfold OnGraph Tagged
  simp only [← LampingBindingCursor.binding_iff matchTerm,LampingWirePreimages.binds_iff same.symm]

-- Record the actual target at each step. A list of rule names alone would
-- allow the witness to switch to another run with the same rule names.
abbrev Frame (B : Type) [FiniteNames B] := AG.Schema × ActualNet B × LTerm
abbrev Move (B : Type) [FiniteNames B] := AG.Schema × ActualNet B

def Legal (g : ActualNet B) : List (Move B) → Prop
  | [] => True
  | (s,h) :: rest => GraphStep s g h ∧ Legal h rest

def Aligned (g : ActualNet B) (root : B) (a : LTerm) : List (Frame B) → Prop
  | [] => True
  | (s,h,b) :: rest => (∃ raw, LabelledGraphEvent s g h root a b raw) ∧ Aligned h root b rest

def moves (frames : List (Frame B)) : List (Move B) := frames.map fun (s,h,_) => (s,h)

private theorem domain_after {g h : ActualNet B} (dom : AuxExposureDomain g root a.erase dirs)
    (closed : Lambda.Closed a.erase) (ev : LabelledGraphEvent s g h root a b raw) :
    AuxExposureDomain h root b.erase dirs := by
  obtain ⟨flow⟩ := dom.flow
  obtain ⟨levels,zero,⟨balance⟩⟩ := dom.balanced
  have step := ev.graph_step
  exact ⟨step.rootInputs flow dom.positive balance zero dom.inputs dom.transparent dom.matching,
    ev.target_matches flow dom.positive balance zero dom.inputs dom.transparent dom.matching closed,
    step.transparency_indexed flow dom.positive balance zero dom.transparent,step.flowBalance flow,
    dom.positive,levels,zero,step.indexed_balance balance⟩

/-- Flatency constructs the source history one physical step at a time.
    The supplied run fixes all intermediate graphs before its labels are chosen. -/
theorem annotate {g : ActualNet B} (legal : Legal g path)
    (dom : AuxExposureDomain g root a.erase dirs) (closed : Lambda.Closed a.erase) :
    ∃ frames, moves frames = path ∧ Aligned g root a frames := by
  induction path generalizing g a with
  | nil => exact ⟨[],rfl,True.intro⟩
  | cons m rest ih =>
    obtain ⟨s,h⟩ := m
    obtain ⟨step,tail⟩ := legal
    obtain ⟨flow⟩ := dom.flow
    obtain ⟨_,zero,⟨balance⟩⟩ := dom.balanced
    obtain ⟨b,raw,ev,hist,_⟩ := step.labelled_event flow dom.positive balance zero dom.inputs
      dom.transparent dom.matching closed
    obtain ⟨frames,eq,aligned⟩ := ih tail (domain_after dom closed ev) (hist.closed closed)
    exact ⟨(s,h,b)::frames,congrArg ((s,h) :: ·) eq,⟨raw,ev⟩,aligned⟩

def endAt (g : ActualNet B) (a : LTerm) : List (Frame B) → ActualNet B × LTerm
  | [] => (g,a)
  | (_,h,b) :: rest => endAt h b rest

/-- Every visited graph before the recorded beta still exhibited the binding.
    After that beta no legal labelled continuation can recover that incidence. -/
def FirstLoss (root : B) (ws : Cell) (g : ActualNet B) (a : LTerm) : List (Frame B) → Prop
  | [] => False
  | (s,h,b) :: rest => OnGraph g root a ws ∧
      (((∃ k, s = .beta k) ∧ ¬ OnGraph h root b ws ∧
        ∀ {qs z}, History qs b z → ¬ Tagged z ws) ∨ FirstLoss root ws h b rest)

private theorem beta_of_change {g h : ActualNet B} (ev : LabelledGraphEvent s g h root a b raw)
    (present : Tagged a ws) (gone : ¬ Tagged b ws) : ∃ i, s = .beta i := by
  cases ev with
  | auxiliary => exact False.elim (gone present)
  | beta => exact ⟨_,rfl⟩

theorem endpoint_pullback {g : ActualNet B} (aligned : Aligned g root a frames)
    (dom : AuxExposureDomain g root a.erase dirs) (closed : Lambda.Closed a.erase)
    (live : OnGraph (endAt g a frames).1 root (endAt g a frames).2 ws) : Tagged a ws := by
  induction frames generalizing g a with
  | nil => exact (onGraph_iff dom.matching).mp live
  | cons frame rest ih =>
    obtain ⟨s,h,b⟩ := frame
    obtain ⟨⟨_,ev⟩,tail⟩ := aligned
    exact pullback ev.label_history (ih tail (domain_after dom closed ev) (ev.label_history.closed closed) live)

theorem loss_iff {g : ActualNet B} (aligned : Aligned g root a frames)
    (dom : AuxExposureDomain g root a.erase dirs) (closed : Lambda.Closed a.erase) :
    FirstLoss root ws g a frames ↔ Tagged a ws ∧
      ¬ OnGraph (endAt g a frames).1 root (endAt g a frames).2 ws := by
  induction frames generalizing g a with
  | nil => simp [FirstLoss,endAt,onGraph_iff dom.matching]
  | cons frame rest ih =>
    obtain ⟨s,h,b⟩ := frame
    obtain ⟨⟨_,ev⟩,tail⟩ := aligned
    have next := domain_after dom closed ev
    have nextClosed := ev.label_history.closed closed
    have last := ih tail next nextClosed
    have persist (dead : ¬ Tagged b ws) : ¬ OnGraph (endAt h b rest).1 root (endAt h b rest).2 ws := by
      exact fun live => dead (endpoint_pullback tail next nextClosed live)
    change (OnGraph g root a ws ∧ _) ↔ Tagged a ws ∧ ¬ OnGraph (endAt h b rest).1 root (endAt h b rest).2 ws
    rw [onGraph_iff dom.matching]
    constructor
    · rintro ⟨live,here | later⟩
      · exact ⟨live,persist (fun found => here.2.1 ((onGraph_iff next.matching).mpr found))⟩
      · exact ⟨live,(last.mp later).2⟩
    · rintro ⟨live,dead⟩
      refine ⟨live,?_⟩
      by_cases middle : Tagged b ws
      · exact .inr (last.mpr ⟨middle,dead⟩)
      · exact .inl ⟨beta_of_change ev live middle,fun found => middle ((onGraph_iff next.matching).mp found),
          fun hist found => middle (pullback hist found)⟩

/-- A witness may be read now or immediately before its disappearance. -/
def Recorded (root : B) (ws : Cell) (g : ActualNet B) (a : LTerm) (frames : List (Frame B)) : Prop :=
  OnGraph (endAt g a frames).1 root (endAt g a frames).2 ws ∨ FirstLoss root ws g a frames

theorem recorded_iff {g : ActualNet B} (aligned : Aligned g root (checkpoint t) frames)
    (dom : AuxExposureDomain g root (checkpoint t).erase dirs) (closed : t.Closed)
    (valid : ∀ v b, (v,b) ∈ ws → Source.binderAt t v = some b) :
    Recorded root ws g (checkpoint t) frames ↔ ws ≠ [] := by
  have ct : Lambda.Closed (checkpoint t).erase := checkpoint_erase t ▸ (LampingProjection.index_scoped t 0).mpr closed
  rw [Recorded,loss_iff aligned dom ct,← tagged_checkpoint valid]
  exact ⟨fun h => h.elim (endpoint_pullback aligned dom ct) And.left,fun live => by
    by_cases atEnd : OnGraph (endAt g (checkpoint t) frames).1 root (endAt g (checkpoint t) frames).2 ws
    · exact .inl atEnd
    · exact .inr ⟨live,atEnd⟩⟩

/-- For a fully resolved source table, using the same finite physical run for
    all four queries preserves exactly the same choices, including after erasure. -/
theorem preserves_iff {g : ActualNet B} (aligned : Aligned g root (checkpoint t) frames)
    (dom : AuxExposureDomain g root (checkpoint t).erase dirs) (closed : t.Closed)
    (cells : Bool → Bool → Cell)
    (valid : ∀ i j v b, (v,b) ∈ cells i j → Source.binderAt t v = some b) (choice : Bool) :
    PreservesBinding (fun i j => cells i j ≠ []) choice ↔
      PreservesBinding (fun i j => Recorded root (cells i j) g (checkpoint t) frames) choice := by
  have eq i j := recorded_iff aligned dom closed (valid i j)
  exact ⟨fun h i j => (h i j).trans (eq i j).symm,fun h i j => (h i j).trans (eq i j)⟩

theorem reachable_domain {t : Lambda.Term} (ct : Lambda.Closed t)
    {g : ActualNet (Boundary t)} (reached : GraphReachable (ActualNet.initial t) g)
    (matchTerm : Matches g.net (.inl ()) u) :
    AuxExposureDomain g (.inl ()) u initialBoundaryPolarity := by
  obtain ⟨_,tr⟩ := reached
  have d := LampingBindingCursor.trace_domain ct tr
  obtain ⟨flow⟩ := encode_flowBalance t 0
  obtain ⟨bal⟩ := encode_indexed_balance t 0
  exact ⟨d.1,matchTerm,d.2.1,tr.flowBalance flow,rfl,_,rfl,tr.indexed_balance bal⟩

/-- The labels constructed on a fixed physical path give a single legal
    source suffix all the way from the contact to its final readback. -/
theorem endpoint_history {g : ActualNet B} (aligned : Aligned g root a frames)
    (dom : AuxExposureDomain g root a.erase dirs) (closed : Lambda.Closed a.erase) :
    (∃ ps, History ps a (endAt g a frames).2) ∧
    Matches (endAt g a frames).1.net root (endAt g a frames).2.erase := by
  induction frames generalizing g a with
  | nil => exact ⟨⟨[],.nil _⟩,dom.matching⟩
  | cons frame rest ih =>
    obtain ⟨s,h,b⟩ := frame
    obtain ⟨⟨_,ev⟩,tail⟩ := aligned
    obtain ⟨⟨_,hist⟩,matchTerm⟩ := ih tail (domain_after dom closed ev) (ev.label_history.closed closed)
    exact ⟨⟨_,ev.label_history.append hist⟩,matchTerm⟩

end S8S10.PortOrigin.LampingBindingLoss
