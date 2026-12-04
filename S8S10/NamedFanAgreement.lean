import S8S10.ReachableReportAgreement
import S8S10.OnePrincipalCorrespondence
import S8S10.FiniteReferenceSites

namespace S8S10.PortOrigin.NamedFanAgreement

open ProducerScheduleCoverage (Event events)
open ReachableReportAgreement (UniqueAt)
open SourceReportSchedules (Reports reader)
open SourceTableSemantics (Fires Justifies)
open SourceDecisionView (Inputs Site)
open OnePrincipalCorrespondence (principal)
open Schedule (Steps Trace Unlabelled)
open LampingReferenceTraces (AnyFire)
open SocketCausality (Tree atNode)

/-- Observable here: the producing tree of the positive principal and the
    committed fan bit. Ordinary steps and unnamed principals add nothing. -/
def signed (e : Event) : Option (Tree × Bool) := do
  let b ← e.charge.commit.bind Action.pairing
  return (← principal .pos e,b)

def choices (past fs : List Frame) := (events past fs).filterMap signed

private def bitOracle (b : Bool) : Oracle := fun _ _ _ => b
abbrev frame (s : RefState) (p n : Nat) (b : Bool) := frameOf (bitOracle b) s p n .dupPos .dupNeg
def event (s : RefState) (p n : Nat) (b : Bool) : Event :=
  ⟨.core .dupPos (ProducerHistoryMachine.labels s p .dupPos),
   .core .dupNeg (ProducerHistoryMachine.labels s n .dupNeg),GroupedReferenceProjection.charge (frame s p n b)⟩

theorem emitted (id : atNode s p .dupPos = some tree) :
    signed (event s p n b) = some (tree,b) := by
  change ((atNode s p .dupPos).bind (fun x => some (x,b))) = some (tree,b)
  rw [id]; rfl

private theorem rawTrace (tr : Trace (Fires R t) fs s u) : Trace AnyFire fs s u := by
  induction tr with
  | nil => exact .nil
  | cons edge _ ih => obtain ⟨_,one⟩ := edge.1; exact .cons ⟨_,one⟩ ih

/-- On any raw continuation the bit committed at this principal is fixed
    once the first frame consumes it. This even permits arbitrary choices
    at all subsequent fans. No assumption on source normalization. -/
theorem first_choice (id : atNode s p .dupPos = some tree)
    (path : Trace AnyFire (frame s p n b :: fs) s u) :
    (tree,d) ∈ choices s.past (frame s p n b :: fs) ↔ d = b := by
  have head : event s p n b ∈ events s.past (frame s p n b :: fs) := List.mem_cons_self ..
  have pos : principal .pos (event s p n b) = some tree := id
  constructor
  · intro h
    obtain ⟨e,mem,hit⟩ := List.mem_filterMap.mp h
    obtain ⟨bit,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tr,atTree,val⟩ := Option.bind_eq_some_iff.mp hit
    cases Option.some.inj val
    obtain ⟨o,native⟩ := FiniteReferenceSites.realize path
    have same := OnePrincipalCorrespondence.unique_event native mem head atTree pos
    subst e
    rename_i picked
    exact Option.some.inj picked.symm
  · rintro rfl
    exact List.mem_filterMap.mpr ⟨_,head,emitted id⟩

/-- Forget port tables, event multiplicity, net isomorphism and even
    source admissibility of the two extensions. Compare just sets of
    named positive fan commitments. -/
def Reconciles (D : Reports) (P : Inputs) : Prop :=
  ∀ {A t m s}, P A t → Steps (Unlabelled (Fires (reader D) t)) m (refInit A t) s →
    ∀ {xs ys r u}, Trace (Fires (reader D) t) xs s r → Trace (Fires (reader D) t) ys s u →
      ∃ fs gs v w, Trace AnyFire fs r v ∧ Trace AnyFire gs u w ∧
        ∀ tree b, (tree,b) ∈ choices s.past (xs ++ fs) ↔ (tree,b) ∈ choices s.past (ys ++ gs)

theorem of_unique (ok : UniqueAt D P) (closed : ∀ {A t}, P A t → t.Closed) : Reconciles D P := by
  intro A t m s input pre xs ys r u left right
  obtain ⟨fs,gs,v,w,l,h,_,perm,_⟩ := ReachableReportAgreement.join ok input (closed input) pre left right
  exact ⟨fs,gs,v,w,rawTrace l,rawTrace h,fun _ _ => (perm.filterMap signed).mem_iff⟩

private def next (s : RefState) (p n : Nat) (b : Bool) :=
  NativeCoverageTree.next (bitOracle b) s ⟨p,n,.dupPos,.dupNeg⟩

private theorem fire (live : HistoryOracle.LiveFan s p n) (why : Justifies R t s p n b) :
    Fires R t s (frame s p n b) (next s p n b) := by
  have one := NativeCoverageTree.next_fire (o := bitOracle b) (m := ⟨p,n,.dupPos,.dupNeg⟩)
    ((First.mem_moves ..).mpr live)
  exact SourceTableSemantics.of_justified one (fun d eq => (Option.some.inj eq : b = d) ▸ why)

/-- If the same live pair allows two answers, the very next step can
    exhibit either one. Its positive principal is named by the report.
    No later continuation can make the two recorded commitments agree. -/
theorem necessary (joins : Reconciles D P) : UniqueAt D P := by
  intro s a b first second
  have names := first
  obtain ⟨_,_,⟨k,named,_⟩,_⟩ := names
  have id := (ProducerBindingTransport.key_iff.mp named).1
  have l := fire s.live first
  have h := fire s.live second
  obtain ⟨fs,gs,_,_,lp,rp,match_⟩ := joins s.allowed s.path.steps (.cons l .nil) (.cons h .nil)
  have left := (first_choice id (rawTrace (.cons l .nil) |>.append lp)).mpr rfl
  exact (first_choice id (rawTrace (.cons h .nil) |>.append rp)).mp ((match_ _ _).mp left)

theorem iff_unique (closed : ∀ {A t}, P A t → t.Closed) : Reconciles D P ↔ UniqueAt D P :=
  ⟨necessary,fun ok => of_unique ok closed⟩

end S8S10.PortOrigin.NamedFanAgreement
