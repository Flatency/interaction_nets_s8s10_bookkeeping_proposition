import S8S10.BinderAndSubtreeSpec
import S8S10.GroupedSocketLamping

namespace S8S10.PortOrigin.BinderSubtreeReference

open SourceReportSchedules (Reports reader Selects completion)
open ProducerBindingTransport (key Key)
open DescendantWindowSpec (add)
open BinderAndSubtreeReports (socket subtree)
open BinderPortExposure (predict Exposed)
open BindingChoice (select)
open SourceDecisionView (Site Covered Inputs)
open ReachableSourceReference (Represents closedInputs)

abbrev base := add BinderSocketBirth.combined InputGraphSocketBindings.computed
abbrev graphRows := GroupedLambdaSockets.reports GroupedSocketLamping.Graph
abbrev sourceRows := GroupedLambdaSockets.reports GroupedLambdaSockets.At
abbrev reports := add base graphRows

/-- If the syntax test cannot determine the four lists, retain all prior
    source-history evidence, including unaligned copies. -/
def baseAllows (t : Term) (g : Net Tag) (k : Key) (d : Bool) : Prop :=
  let native := match predict t g k with
    | some w => (∃ xs, Exposed t g k xs) ∧ select w = some d
    | none => if BinderSocketSeparation.useBirth t g k then d = false ∧ BinderBirthRectangle.Full t g k
        else Selects NativeBinderSocketRead.computed t g k d
  native ∨ subtree t g k = some d

theorem base_choices (ct : t.Closed) : Selects base t g k d ↔ baseAllows t g k d := by
  rw [SharedInputGraphSpec.selects_add,InputGraphSocketBindings.selects_iff ct]
  apply or_congr_left
  have eq : Selects BinderSocketBirth.combined t g k d ↔ Selects BinderSocketSeparation.reports t g k d := by
    apply exists_congr; intro xs
    apply exists_congr; intro w
    apply and_congr_left; intro pick
    exact (BinderSocketSeparation.decisive_iff ct pick).symm
  rw [eq]
  cases pred : predict t g k with
  | some w => exact BinderPortExposure.selects_iff ct pred
  | none => exact BinderSocketSeparation.coverage_iff ct

/-- The native birth decoder also requires a successful direct-socket
    decode. Failure to name that shape excludes both kinds of witness. -/
theorem absent (no : NativeBinderSocketRead.decode t g k = none) :
    ¬ BinderSocketBirth.combined t g k xs w := by
  rintro (⟨_,a,_,dec,_⟩|⟨_,p,_,_,_,dec,_⟩)
  · simp [no] at dec
  · have h := BinderSocketBirth.native dec
    simp [no] at h

def baseKnown (t : Term) (g : Net Tag) (k : Key) :=
  (predict t g k).isSome || (NativeBinderSocketRead.decode t g k).isNone

theorem baseKnown_iff (ct : t.Closed) (domain_ : baseKnown t g k = true) :
    Selects base t g k d ↔ Selects BinderAndSubtreeReports.reports t g k d := by
  rw [base_choices ct,BinderAndSubtreeReports.choices ct]
  cases pred : predict t g k with
  | some w => simp only [baseAllows,pred,socket,Option.bind_some]
  | none =>
    have miss : NativeBinderSocketRead.decode t g k = none := Option.isNone_iff_eq_none.mp (by simpa [baseKnown,pred] using domain_)
    have no : ¬ Selects BinderSocketBirth.combined t g k d := fun ⟨_,_,rd,_⟩ => absent miss rd
    rw [← base_choices ct,SharedInputGraphSpec.selects_add,InputGraphSocketBindings.selects_iff ct]
    simp [no,socket,pred,subtree]

def allows (t : Term) (g : Net Tag) (k : Key) (d : Bool) :=
  baseAllows t g k d ∨ Selects sourceRows t g k d

theorem choices (ct : t.Closed) : Selects reports t g k d ↔ allows t g k d := by
  rw [SharedInputGraphSpec.selects_add,base_choices ct]
  simp only [allows,Selects,graphRows,sourceRows,GroupedSocketLamping.reports_iff ct]

def known (t : Term) (g : Net Tag) (k : Key) :=
  baseKnown t g k && (GroupedLambdaSockets.fromKey g k).isNone

theorem known_iff (ct : t.Closed) (domain_ : known t g k = true) :
    Selects reports t g k d ↔ Selects BinderAndSubtreeReports.reports t g k d := by
  obtain ⟨ok,off⟩ := Bool.and_eq_true_iff.mp domain_
  have no : ¬ Selects graphRows t g k d := by
    rintro ⟨_,_,⟨s,_,_,dec,_⟩,_⟩
    simp [dec] at off
  rw [SharedInputGraphSpec.selects_add,baseKnown_iff ct ok]
  simp [no]

/-- The negative LAM body auxiliary cannot be an old splitter or LAPP
    auxiliary at the same producer, regardless of the two schedules. -/
theorem disjoint (group : GroupedLambdaSockets.fromKey g k = some s) :
    NativeBinderSocketRead.decode t g k = none := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨_,neg,_⟩ := Option.bind_eq_some_iff.mp rest
  unfold GroupedLambdaSockets.front at neg
  obtain ⟨orig,found,h⟩ := Option.bind_eq_some_iff.mp neg
  cases orig with
  | object => cases h
  | front obj j q =>
    cases obj with
    | splitter => cases h
    | node tag hist =>
      cases tag <;> try cases h
      simp only [NativeBinderSocketRead.decode,found,NativeBinderSocketRead.negative]
      cases FrozenSocketOrigins.locate g k.1 <;> simp [Option.bind]
      split <;> rfl

theorem only_group (ct : t.Closed) (group : GroupedLambdaSockets.fromKey g k = some s) (no : subtree t g k = none) :
    Selects reports t g k d ↔ Selects sourceRows t g k d := by
  have off : ¬ Selects BinderSocketBirth.combined t g k d := fun ⟨_,_,rd,_⟩ => absent (disjoint group) rd
  rw [choices ct]
  have noGraph : ¬ Selects InputGraphSocketBindings.computed t g k d := by
    intro hit
    have yes : subtree t g k = some d := (InputGraphSocketBindings.selects_iff ct).mp hit
    simp [no] at yes
  simp [allows,← base_choices ct,SharedInputGraphSpec.selects_add,off,noGraph]

theorem group_reports (ct : t.Closed) (group : GroupedLambdaSockets.fromKey g k = some s)
    (no : InputGraphSocketBindings.exposure t g k = none) :
    reports t g k xs w ↔ sourceRows t g k xs w := by
  constructor
  · rintro ((native|tree)|row)
    · exact (absent (disjoint group) native).elim
    · obtain ⟨e,dec,_⟩ := (InputGraphSocketBindings.reports_iff ct).mp tree
      simp [no] at dec
    · exact (GroupedSocketLamping.reports_iff ct).mp row
  · exact fun row => Or.inr ((GroupedSocketLamping.reports_iff ct).mpr row)

def AllSites (P : Inputs) := ∀ s : Site (reader reports) P, ∃ k,
  key s.state s.positive s.negative = some k ∧
    (∃ d, allows s.term s.state.initialNet k d) ∧ ¬ (allows s.term s.state.initialNet k true ∧ allows s.term s.state.initialNet k false)

theorem allSites_iff (ct : ∀ {A t}, P A t → t.Closed) :
    AllSites P ↔ Covered (reader reports) P ∧ NamedFanAgreement.Reconciles reports P := by
  rw [NamedFanAgreement.iff_unique ct]
  have site (s : Site (reader reports) P) {k : Key} (named : key s.state s.positive s.negative = some k) (d : Bool) :
      s.allows d ↔ allows s.term s.state.initialNet k d :=
    (SharedInputGraphSpec.named reports named).trans (choices (ct s.allowed))
  constructor
  · intro all
    refine ⟨fun s => ?_,fun s a b l r => ?_⟩
    · obtain ⟨k,id,⟨d,h⟩,_⟩ := all s
      exact ⟨d,(site s id d).mpr h⟩
    · obtain ⟨k,id,_,no⟩ := all s
      have one := (site s id a).mp l
      have two := (site s id b).mp r
      cases a <;> cases b <;> first | rfl | exact (no ⟨one,two⟩).elim | exact (no ⟨two,one⟩).elim
  · rintro ⟨covered,con⟩ s
    obtain ⟨d,rd⟩ := covered s
    obtain ⟨_,_,⟨k,id,_⟩,_⟩ := (show SourceTableSemantics.Justifies _ _ _ _ _ _ from rd)
    exact ⟨k,id,⟨d,(site s id _).mp rd⟩,fun ⟨l,r⟩ => Bool.noConfusion (con s ((site s id _).mpr l) ((site s id _).mpr r))⟩

structure Reference (obs : ReferenceObservation) : Prop where
  sites : AllSites closedInputs
  sound : ∀ {A t fs z} (ct : t.Closed), TerminalReportTables.Decisions reports A t fs z →
    ∃ (h : Lamping.Lambda.HasNF (LampingProjection.encode t)) (v : Term), obs.denotes z v ∧
      NeededResultSpec.result ct h = LampingProjection.encode v
  frozen : ∀ {t : Term}, t.Closed → Lamping.Lambda.HasNF (LampingProjection.encode t) →
    ∃ fs z, TerminalReportTables.Decisions reports allLAPP t fs z

theorem reference_iff : NeededResultSpec.Reference reports obs ↔ Reference obs := by
  exact ⟨fun h => ⟨(allSites_iff (fun h => h)).mpr ⟨h.coverage,h.agreement⟩,h.sound,h.frozen⟩,fun h =>
    let old := (allSites_iff (fun h => h)).mp h.sites
    ⟨old.1,old.2,h.sound,h.frozen⟩⟩

theorem specification_iff (obs : ReferenceObservation) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader reports) closedInputs o ∧ MeetsSpec (SourceTableReference.paired (reader reports)) o B I phys F obs) ↔
      Reference obs ∧ PhysicalAddressReadback.Structural (completion reports) B I ∧ CertifiedBookkeepingSpec.Measured reports B phys F := by
  rw [NeededResultSpec.specification_iff,reference_iff]

end S8S10.PortOrigin.BinderSubtreeReference
