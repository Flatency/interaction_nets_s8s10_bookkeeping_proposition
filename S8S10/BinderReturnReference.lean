import S8S10.BinderSubtreeReference
import S8S10.CombinedBodyReturn
import S8S10.AffineReturnLamping

namespace S8S10.PortOrigin.BinderReturnReference

open SourceReportSchedules (Reports Selects reader completion)
open ProducerBindingTransport (Key key)
open VariablePortReference (Ports)
open BindingChoice (select binding)
open DescendantWindowSpec (add)
open ReachableSourceReference (Represents closedInputs)
open SourceDecisionView (Site)
open Development (Mark)

/-- Use the input graph for both the original return wire and the one
    exposed by a preceding identity call. No priority among methods. -/
def direct : Reports := fun t g k xs w =>
  ((∃ f, MultiOwnerBodyReturn.fromKey t g k = some f ∧ MultiOwnerBodyReturn.HasWindow t f) ∧
     LampingCheckpointWires.reports MultiOwnerBodyReturn.decode t g k xs w) ∨
     LampingCheckpointWires.reports IdentityCallerWindow.decode t g k xs w

abbrev returns := add direct AffineReturnLamping.reports
abbrev sourceReturns := add CombinedBodyReturn.reports AffineReturnReference.reports
abbrev reports := add BinderSubtreeReference.reports returns

theorem return_iff (ct : t.Closed) : returns t g k xs w ↔ sourceReturns t g k xs w := by
  simp only [returns,sourceReturns,add,direct,CombinedBodyReturn.reports,MultiOwnerBodyReturn.reports,
    LampingCheckpointWires.reports_iff ct,AffineReturnLamping.reports_iff ct]

theorem choices (ct : t.Closed) : Selects reports t g k d ↔
    BinderSubtreeReference.allows t g k d ∨ Selects sourceReturns t g k d := by
  rw [SharedInputGraphSpec.selects_add,BinderSubtreeReference.choices ct]
  simp only [Selects,return_iff ct]

/-- Intersections of the actual variable arms. This can exclude a decision
    on *all* source prefixes, but does not witness any successful prefix. -/
def overlap (p : Ports) := fun i j => some ((p.positive.get i).filter (· ∈ p.negative.get j))

private theorem overlap_iff (p : Ports) : binding (overlap p) i j ↔ ∃ x, p.contains i j x := by
  simp [binding,overlap,Ports.contains]

theorem mask (rd : VariablePortReference.reports D t g k xs w) (pick : select w = some d) :
    ∃ p, D t g k = some p ∧ select (overlap p) = some d := by
  obtain ⟨p,s,dec,_,obs⟩ := rd
  obtain ⟨ready,rfl⟩ := VariablePortReference.observed obs
  have eq : binding (overlap p) = binding (VariablePortReference.observe p s) :=
    funext fun _ => funext fun _ => propext ((overlap_iff p).trans (VariablePortReference.occupied ready).symm)
  exact ⟨p,dec,(BindingChoice.select_eq_some_iff ..).mpr ⟨fun _ _ => rfl,eq ▸ ((BindingChoice.select_eq_some_iff ..).mp pick).2⟩⟩

private def edges (f : BodyReturnDomain.Focus) := fun i j => some ((AffineReturnPorts.sites f.row i).filter (· ∈ AffineReturnPorts.sites f.col j))
def possible (t : Term) (g : Net Tag) (k : Key) :=
  ([MultiOwnerBodyReturn.decode,IdentityCallerWindow.decode].filterMap fun D => (D t g k).bind fun p => select (overlap p)) ++
    ((MultiOwnerBodyReturn.fromKey t g k).bind fun f => select (edges f)).toList

theorem necessary (ct : t.Closed) (rd : Selects returns t g k d) : d ∈ possible t g k := by
  obtain ⟨xs,w,r,pick⟩ := rd
  obtain (⟨_,direct⟩ | later) | affine := (return_iff ct).mp r
  · obtain ⟨p,hit,val⟩ := mask direct pick
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,List.mem_cons_self ..,by simp [hit,val]⟩)
  · obtain ⟨p,hit,val⟩ := mask later pick
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨IdentityCallerWindow.decode,by simp,by simp [hit,val]⟩)
  · obtain ⟨f,_,_,_,_,_,_,found,_⟩ := (show AffineReturnReference.reports _ _ _ _ _ from affine)
    have eq : binding (edges f) = binding w := by
      funext i j
      apply propext
      rw [AffineReturnReference.support found affine]
      simp [binding,edges]
    have bit := (BindingChoice.select_eq_some_iff (edges f) d).mpr
      ⟨fun _ _ => rfl,eq ▸ ((BindingChoice.select_eq_some_iff ..).mp pick).2⟩
    exact List.mem_append_right _ (by simp [found,bit])

theorem agree (ct : t.Closed) (old : ∀ b, Selects BinderSubtreeReference.reports t g k b ↔ b = d)
    (compat : (possible t g k).all (· == d) = true) : Selects reports t g k b ↔ b = d := by
  rw [SharedInputGraphSpec.selects_add,old]
  exact ⟨fun h => h.elim id (fun r => beq_iff_eq.mp (List.all_eq_true.mp compat _ (necessary ct r))),Or.inl⟩

theorem no_return (ct : t.Closed) (first : MultiOwnerBodyReturn.decode t g k = none)
    (second : IdentityCallerWindow.decode t g k = none) :
    reports t g k xs w ↔ BinderSubtreeReference.reports t g k xs w := by
  refine ⟨fun rd => rd.elim id (fun extra => ?_),Or.inl⟩
  obtain (⟨_,⟨p,_,dec,_⟩⟩|⟨p,_,dec,_⟩)|⟨f,_,_,_,_,_,_,found,_⟩ := (return_iff ct).mp extra
  · simp [first] at dec
  · simp [second] at dec
  · simp [MultiOwnerBodyReturn.decode,found] at first

theorem only_return (ct : t.Closed) (native : NativeBinderSocketRead.decode t g k = none)
    (tree : InputGraphSocketBindings.exposure t g k = none) (row : GroupedLambdaSockets.fromKey g k = none) :
    reports t g k xs w ↔ sourceReturns t g k xs w := by
  constructor
  · rintro (((n|tr)|rs)|ret)
    · exact (BinderSubtreeReference.absent native n).elim
    · obtain ⟨e,found,_⟩ := (InputGraphSocketBindings.reports_iff ct).mp tr
      simp [tree] at found
    · obtain ⟨e,_,_,found,_⟩ := rs
      simp [row] at found
    · exact (return_iff ct).mp ret
  · exact fun r => .inr ((return_iff ct).mpr r)

/-- Every old report is impossible at these keys. Compare all added
    evidence with a real witness, including all affine histories. -/
theorem return_choice (ct : t.Closed) (eq : ∀ {xs w}, reports t g k xs w ↔ sourceReturns t g k xs w)
    (hit : Selects sourceReturns t g k d) (compat : (possible t g k).all (· == d) = true) :
    Selects reports t g k b ↔ b = d := by
  constructor
  · rintro ⟨ps,w,rd,pick⟩
    exact beq_iff_eq.mp (List.all_eq_true.mp compat _ (necessary ct ⟨ps,w,(return_iff ct).mpr (eq.mp rd),pick⟩))
  · rintro rfl
    obtain ⟨ps,w,rd,pick⟩ := hit
    exact ⟨ps,w,eq.mpr rd,pick⟩

/-- Exact remaining reference obligations for the union; incompatible
    independent reports are visible to the agreement requirement. -/
def admissible (t : Term) (g : Net Tag) (k : Key) (d : Bool) :=
  BinderSubtreeReference.allows t g k d ∨ Selects sourceReturns t g k d

structure Reference (obs : ReferenceObservation) : Prop where
  sites : ∀ s : Site (reader reports) closedInputs, ∃ k,
    key s.state s.positive s.negative = some k ∧ (∃ d, admissible s.term s.state.initialNet k d) ∧
    ¬ (admissible s.term s.state.initialNet k true ∧ admissible s.term s.state.initialNet k false)
  sound : ∀ {A t fs z} (ct : t.Closed), TerminalReportTables.Decisions reports A t fs z →
    ∃ (h : Lamping.Lambda.HasNF (LampingProjection.encode t)) (v : Term), obs.denotes z v ∧
      NeededResultSpec.result ct h = LampingProjection.encode v
  frozen : ∀ {t : Term}, t.Closed → Lamping.Lambda.HasNF (LampingProjection.encode t) →
    ∃ fs z, TerminalReportTables.Decisions reports allLAPP t fs z

theorem reference_iff : NeededResultSpec.Reference reports obs ↔ Reference obs := by
  have local_ (s : Site (reader reports) closedInputs) {k : Key} (id : key s.state s.positive s.negative = some k) (d : Bool) :
      s.allows d ↔ admissible s.term s.state.initialNet k d :=
    (SharedInputGraphSpec.named reports id).trans (choices s.allowed)
  constructor
  · intro h
    refine ⟨?_,h.sound,h.frozen⟩
    intro s
    obtain ⟨d,hit⟩ := h.coverage s
    obtain ⟨_,_,⟨k,id,_⟩,_⟩ := (show SourceTableSemantics.Justifies _ _ _ _ _ _ from hit)
    exact ⟨k,id,⟨d,(local_ s id _).mp hit⟩,fun ⟨a,b⟩ => Bool.noConfusion
      (NamedFanAgreement.necessary h.agreement s ((local_ s id _).mpr a) ((local_ s id _).mpr b))⟩
  · intro h
    refine ⟨fun s => ?_,NamedFanAgreement.of_unique ?_ (fun ct => ct),h.sound,h.frozen⟩
    · obtain ⟨k,id,⟨d,why⟩,_⟩ := h.sites s
      exact ⟨d,(local_ s id _).mpr why⟩
    · intro s a b l r
      obtain ⟨k,id,_,no⟩ := h.sites s
      have one := (local_ s id a).mp l
      have two := (local_ s id b).mp r
      cases a <;> cases b <;> first | rfl | exact (no ⟨one,two⟩).elim | exact (no ⟨two,one⟩).elim

theorem specification_iff (obs : ReferenceObservation) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader reports) closedInputs o ∧ MeetsSpec (SourceTableReference.paired (reader reports)) o B I phys F obs) ↔
      Reference obs ∧ PhysicalAddressReadback.Structural (completion reports) B I ∧ CertifiedBookkeepingSpec.Measured reports B phys F := by
  rw [NeededResultSpec.specification_iff,reference_iff]

end S8S10.PortOrigin.BinderReturnReference
