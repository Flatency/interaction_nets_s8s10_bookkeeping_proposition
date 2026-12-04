import S8S10.PortDomainAdequacy
import S8S10.SourceReportHorizons

namespace S8S10.PortOrigin.PortDomainReference

open PortDomainAdequacy (Domain Exact)
open CopyScopeHistory (developed)
open SourceReportSchedules (reader completion)
open ReachableSourceReference (closedInputs Represents TerminalResult ExpansionClosed)
open SourceReportHorizons (ClosedStages)
open SourceTableReference (paired)

/-- The domain belongs to the reference and is fixed before considering
    any physical BK candidate. The two inputs describing the site are the
    initial wiring and the producer/output-slot histories, without the
    current patch. Returning none makes a site unsupported. -/
abbrev Domains := Term → Net Tag → ProducerBindingTransport.Key → Option Domain

def reports (atPorts : Domains) : SourceReportSchedules.Reports := fun t g k xs out =>
  ∃ d, atPorts t g k = some d ∧ ∃ p, Exact d p ∧ developed p t xs out

/-- A domain specifies sets of occurrences. Different enumerations or
    finite witnesses can produce different lists but exactly the same
    marked variable/binder edges and therefore the same decision. -/
theorem wires (l : reports atPorts t g k xs a) (r : reports atPorts t g k ys b) :
    ∀ i j v owner, (∃ es, a i j = some es ∧ (v,owner) ∈ es) ↔
      (∃ es, b i j = some es ∧ (v,owner) ∈ es) := by
  obtain ⟨d,dh,p,ep,w⟩ := l
  obtain ⟨d',dh',q,eq,w'⟩ := r
  cases Option.some.inj (dh.symm.trans dh')
  exact fun _ _ _ _ => (PortDomainAdequacy.entry_iff ep w).trans (PortDomainAdequacy.entry_iff eq w').symm

private theorem binding_iff (q : FanJointWitness.Cells) (i j : Bool) :
    BindingChoice.binding q i j ↔ ∃ v b es, q i j = some es ∧ (v,b) ∈ es := by
  cases h : q i j with
  | none => simp [BindingChoice.binding,h]
  | some es =>
    cases es with
    | nil => simp [BindingChoice.binding,h]
    | cons x xs =>
      constructor
      · exact fun _ => ⟨x.1,x.2,x::xs,rfl,List.mem_cons_self⟩
      · simp [BindingChoice.binding,h]

theorem consistent (atPorts : Domains) : SourceReportSchedules.Consistent (reports atPorts) := by
  rintro t g k a b ⟨xs,l,rl,selL⟩ ⟨ys,r,rr,selR⟩
  have eq : BindingChoice.binding l = BindingChoice.binding r := by
    funext i j
    apply propext
    rw [binding_iff,binding_iff]
    exact exists_congr fun v => exists_congr fun owner => wires rl rr i j v owner
  have one := (BindingChoice.select_eq_some_iff l a).mp selL
  have two := (BindingChoice.select_eq_some_iff r b).mp selR
  exact (two.2 a).mp (eq ▸ (one.2 a).mpr rfl)

/-- A concrete decoder must recognize the same sites as the proposed
    independent port semantics, and enumerate exactly its two domains.
    In particular returning none at a defined site cannot pass. -/
def Presents (atPorts : Domains) (locate : FamilyWitnessReference.Decoder) : Prop :=
  ∀ t g k, (atPorts t g k).isSome = (locate t g k).isSome ∧
    ∀ d p, atPorts t g k = some d → locate t g k = some p → Exact d p

private def transport (ep : Exact d p) (eq : Exact d q) (w : CopyScopeHistory.Window p s cut) :
    CopyScopeHistory.Window q s cut where
  app := w.app
  body := w.body
  arg := w.arg
  owner := w.owner
  useAt := w.useAt
  inside := w.inside
  redex := (ep.caller.trans eq.caller.symm) ▸ w.redex
  binder := (ep.owner.trans eq.owner.symm) ▸ w.binder
  rows := fun i m h => w.rows i m ((ep.rows i m).mpr ((eq.rows i m).mp h))
  cols := fun j m x h => w.cols j m x ((ep.cols j m x).mpr ((eq.cols j m x).mp h))

theorem transfer (ep : Exact d p) (eq : Exact d q) (window : developed p t xs a) :
    developed q t xs q.cells := by
  obtain ⟨pre,s,_,cut,w,ran,_,path,_⟩ := window
  exact path ▸ CopyScopeHistory.of_window (transport ep eq w) ran

private theorem selected_iff (l : reports atPorts t g k xs a) (r : reports atPorts t g k ys b)
    (totalA : ∀ i j, (a i j).isSome = true) (totalB : ∀ i j, (b i j).isSome = true) :
    BindingChoice.select a = some bit ↔ BindingChoice.select b = some bit := by
  have eq : BindingChoice.binding a = BindingChoice.binding b := by
    funext i j
    apply propext
    rw [binding_iff,binding_iff]
    exact exists_congr fun v => exists_congr fun owner => wires l r i j v owner
  simp only [BindingChoice.select_eq_some_iff,totalA,totalB,implies_true,true_and,eq]

/-- The whole set of native choices is independent of how the four
    domains were enumerated. The proof transports the very same source
    history, including the cut and its location maps. -/
theorem justifies_iff (exact_ : Presents atPorts locate) :
    SourceTableSemantics.Justifies (reader (reports atPorts)) t r i j bit ↔
    SourceTableSemantics.Justifies (FamilyWitnessErasure.source locate) t r i j bit := by
  constructor
  · rintro ⟨xs,a,⟨k,key,d,at_,p,ep,w⟩,sel⟩
    have some_ : (locate t r.initialNet k).isSome = true := (exact_ ..).1 ▸ (at_ ▸ rfl)
    obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp some_
    have eq := (exact_ ..).2 d q at_ found
    have next := transfer ep eq w
    have old := CopyScopeHistory.value w
    refine ⟨xs,q.cells,⟨k,key,q,found,next⟩,?_⟩
    exact (selected_iff (atPorts := atPorts) ⟨d,at_,p,ep,w⟩ ⟨d,at_,q,eq,next⟩
      (fun _ _ => old ▸ rfl) (fun _ _ => rfl)).mp sel
  · rintro ⟨xs,a,⟨k,key,p,loc,w⟩,sel⟩
    have some_ : (atPorts t r.initialNet k).isSome = true := (exact_ ..).1.trans (loc ▸ rfl)
    obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp some_
    exact ⟨xs,a,⟨k,key,d,found,p,(exact_ ..).2 d p found loc,w⟩,sel⟩

theorem fires_eq (exact_ : Presents atPorts locate) (t : Term) :
    SourceTableSemantics.Fires (reader (reports atPorts)) t =
    SourceTableSemantics.Fires (FamilyWitnessErasure.source locate) t := by
  funext r f s
  exact propext (and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => justifies_iff exact_)

/-- Domains may be proved one native rule at a time. On overlap the
    mathematical domain should not depend on the order of registration. -/
def union (a b : Domains) : Domains := fun t g k => a t g k <|> b t g k

def combine (a b : FamilyWitnessReference.Decoder) : FamilyWitnessReference.Decoder :=
  fun t g k => a t g k <|> b t g k

def Compatible (a b : Domains) : Prop :=
  ∀ {t g k l r}, a t g k = some l → b t g k = some r → l = r

theorem order_iff : union a b = union b a ↔ Compatible a b := by
  constructor
  · intro same t g k l r hl hr
    have eq := congrFun (congrFun (congrFun same t) g) k
    simpa [union,hl,hr] using eq
  · intro ok
    funext t g k
    cases l : a t g k <;> cases r : b t g k <;> simp [union,l,r]
    exact ok l r

theorem combine_presents (ea : Presents a implA) (eb : Presents b implB) :
    Presents (union a b) (combine implA implB) := by
  intro t g k
  obtain ⟨dom,ports⟩ := ea t g k
  cases hl : a t g k <;> cases il : implA t g k <;> simp [hl,il] at dom
  · simpa only [union,combine,hl,il,Option.orElse_none] using eb t g k
  · exact ⟨by simp [union,combine,hl,il],fun d p hd hp => ports d p
      (by simpa [union,hl] using hd) (by simpa [combine,il] using hp)⟩

theorem order_independent (ea : Presents a implA) (eb : Presents b implB) (ok : Compatible a b) (t : Term) :
    SourceTableSemantics.Fires (FamilyWitnessErasure.source (combine implA implB)) t =
    SourceTableSemantics.Fires (FamilyWitnessErasure.source (combine implB implA)) t := by
  rw [← fires_eq (combine_presents ea eb),← fires_eq (combine_presents eb ea),order_iff.mpr ok]

/-- This specialization of the public problem places faithfulness of
    each port enumeration before source binding, scheduling and costs.
    It does not assert the existence of domains for every UTLC input. -/
theorem meets_iff (atPorts : Domains) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (physical : Observer L M) (F : Cost.Bound) :
    let D := reports atPorts
    (Represents (reader D) closedInputs (completion D) ∧ MeetsSpec (paired (reader D)) (completion D) B I physical F obs) ↔
      ClosedStages D ∧ TerminalResult (reader D) obs ∧ ExpansionClosed (reader D) ∧
        SourceTableProblem.Work (reader D) B F ∧ ∃ sim : Refinement (completion D) B physical obs,
          (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
          (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) :=
  SourceReportHorizons.meets_iff (consistent atPorts) obs B I physical F

end S8S10.PortOrigin.PortDomainReference
