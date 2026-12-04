import S8S10.BinderReturnReference

namespace S8S10.PortOrigin.ReturnPortAgreement

open BodyReturnDomain (Focus)
open Development (Mark)
open MultiOwnerBodyReturn (fromKey ports arm)
open IdentityCallerWindow (request moved)
open VariablePortReference (observe)
open BindingChoice (binding select)
open SourceReportSchedules (Selects)
open FiniteSourceHistory (initial run)
open BinderReturnReference (returns sourceReturns)

/-- Addresses of the original caller uses offered by both native arms.
    A candidate table says nothing about whether a copy event can be exposed. -/
def cells (f : Focus) (i j : Bool) : Option (List Source.Addr) :=
  some ((AffineReturnPorts.sites f.row i).filter (· ∈ AffineReturnPorts.sites f.col j))

private def shared (f : Focus) (i j : Bool) :=
  ∃ m ∈ f.row.uses.get i, m ∈ f.col.uses.get j

private theorem marked (f : Focus) (i j : Bool) :
    (∃ x, (ports f).contains i j x) ↔ shared f i j := by
  have row : (ports f).positive.get i = arm f f.row i := by cases i <;> rfl
  have col : (ports f).negative.get j = arm f f.col j := by cases j <;> rfl
  simp only [VariablePortReference.Ports.contains,row,col,MultiOwnerBodyReturn.mem_arm]
  constructor
  · rintro ⟨x,⟨m,p,_,hm,_,rfl⟩,n,q,_,hn,_,eq⟩
    have path := congrArg Mark.origin eq
    have same : p = q := by simpa [Lineage.inserted,BodyReturnPorts.leafMark] using path
    subst q
    obtain rfl := (CopiedSourceBinder.inserted_injective ..).mp eq
    exact ⟨_,hm,hn⟩
  · rintro ⟨m,hm,hn⟩
    obtain ⟨p,h⟩ := AffineReturnReference.populated f.body
    obtain ⟨n,leaf⟩ := (BodyReturnPorts.mem_leaves ..).mp h
    exact ⟨_,⟨m,p,n,hm,leaf,rfl⟩,m,p,n,hn,leaf,rfl⟩

private theorem moved_shared (f : Focus) (m : Mark) (i j : Bool) :
    shared (moved f m) i j ↔ shared f i j := by
  have mapped (r : SourceSocketPins.Request) (b : Bool) :
      (request m r).uses.get b = (r.uses.get b).map (Lineage.inserted m) := by cases b <;> rfl
  change (∃ x ∈ (request m f.row).uses.get i, x ∈ (request m f.col).uses.get j) ↔ _
  simp only [mapped,List.mem_map]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,y,hy,eq⟩
    have same : y = x := by cases x; cases y; simpa [Lineage.inserted] using eq
    exact ⟨x,hx,same ▸ hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨_,⟨x,hx,rfl⟩,x,hy,rfl⟩

private theorem original (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) (i j : Bool) : shared f i j ↔ binding (cells f) i j := by
  obtain ⟨same,row,col,_⟩ := FrozenRequestBinding.focus input found
  have shape : binding (cells f) i j ↔ ∃ a ∈ AffineReturnPorts.sites f.row i, a ∈ AffineReturnPorts.sites f.col j := by
    simp [cells,binding]
  rw [shape]
  constructor
  · rintro ⟨m,hr,hc⟩
    exact ⟨m.origin,List.mem_map.mpr ⟨m,hr,rfl⟩,List.mem_map.mpr ⟨m,hc,rfl⟩⟩
  · rintro ⟨_,hr,hc⟩
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp hc
    have cp := (col j n hn).1.trans ((congrArg Mark.copies same).trans (row i m hm).1.symm)
    have identical : n = m := by cases n; cases m; simp_all
    exact ⟨m,hm,identical ▸ hn⟩

/-- All three Lamping-based readers give the same occupied cells, on every
    successful script. The witness lists themselves can carry dynamic marks. -/
theorem support (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (read : returns t g k xs w) : ∃ f, fromKey t g k = some f ∧
      (∀ i j, (w i j).isSome = true) ∧ ∀ i j, binding w i j ↔ binding (cells f) i j := by
  obtain (⟨_,⟨p,s,dec,_,obs⟩⟩ | ⟨p,s,dec,_,obs⟩) | aff := (BinderReturnReference.return_iff ct).mp read
  · obtain ⟨f,found,eq⟩ := Option.map_eq_some_iff.mp dec
    cases eq
    obtain ⟨cov,rfl⟩ := VariablePortReference.observed obs
    exact ⟨f,found,fun _ _ => rfl,fun i j => (VariablePortReference.occupied cov).trans
      ((marked ..).trans (original input found i j))⟩
  · obtain ⟨ticket,ok,eq⟩ := Option.map_eq_some_iff.mp dec
    obtain ⟨f,found,two⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨m,_,_,_,focus,_,_⟩ := IdentityCallerWindow.certified two
    cases eq
    obtain ⟨cov,rfl⟩ := VariablePortReference.observed obs
    refine ⟨f,found,fun _ _ => rfl,fun i j => (VariablePortReference.occupied cov).trans ?_⟩
    rw [marked,focus,moved_shared]
    exact original input found i j
  · have witness := aff
    obtain ⟨f,_,_,_,_,_,_,found,_,_,_,_,_,obs⟩ := witness
    obtain ⟨_,eq⟩ := VariablePortReference.observed obs
    refine ⟨f,found,fun i j => eq ▸ rfl,fun i j => (AffineReturnReference.support found aff).trans ?_⟩
    simp [cells,binding]

/-- Evidence of a source copy event. No four-port observations, wiring
    choices, or normal forms occur in these conditions. -/
def Exposed (t : Term) (f : Focus) : Prop :=
  MultiOwnerBodyReturn.HasWindow t f ∨
  (∃ w, IdentityCallerWindow.two f (initial t) = some w) ∨
  ∃ pre s c u, AffineOccurrenceTransport.affine t pre = true ∧ run (initial t) pre = some s ∧
    AffineReturnPorts.expose f s = some (c,u)

theorem exposed_iff (ct : t.Closed) (found : fromKey t g k = some f) :
    Exposed t f ↔ ∃ xs w, returns t g k xs w := by
  constructor
  · rintro (win | ⟨z,two⟩ | ⟨pre,s,c,u,ok,ran,ex⟩)
    · obtain ⟨pre,s,u,ran,⟨w⟩⟩ := win
      exact ⟨_,_,Or.inl (Or.inl ⟨⟨f,found,pre,s,u,ran,⟨w⟩⟩,BodyReturnCheckpoint.report_at_copy ct found ran w⟩)⟩
    · have hit : IdentityCallerWindow.ticket t g k = some z := by
        simp [IdentityCallerWindow.ticket,found,two]
      exact ⟨_,_,Or.inl (Or.inr (IdentityCallerWindow.report ct hit))⟩
    · exact ⟨_,_,(BinderReturnReference.return_iff ct).mpr (.inr (AffineReturnReference.at_copy ct found ran ok ex))⟩
  · rintro ⟨xs,w,rd⟩
    obtain (⟨⟨z,fz,window⟩,_⟩ | ⟨p,_,dec,_,_⟩) | ⟨z,pre,s,c,u,_,_,fz,ok,ran,ex,_⟩ :=
      (BinderReturnReference.return_iff ct).mp rd
    · cases Option.some.inj (fz.symm.trans found)
      exact Or.inl window
    · obtain ⟨z,hit,_⟩ := Option.map_eq_some_iff.mp dec
      unfold IdentityCallerWindow.ticket at hit
      simp only [found] at hit
      exact Or.inr (Or.inl ⟨z,hit⟩)
    · cases Option.some.inj (fz.symm.trans found)
      exact Or.inr (Or.inr ⟨pre,s,c,u,ok,ran,ex⟩)

/-- A decision represents the source-address intersections only once a
    real source event exposes them. This also handles a mask fitting neither patch. -/
def Allows (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) (d : Bool) : Prop :=
  ∃ f, fromKey t g k = some f ∧ Exposed t f ∧ select (cells f) = some d

private theorem same_select {w : FanJointWitness.Cells} (total : ∀ i j, (w i j).isSome = true)
    (agree : ∀ i j, binding w i j ↔ binding (cells f) i j) :
    select w = some d ↔ select (cells f) = some d := by
  have eq : binding w = binding (cells f) := funext fun i => funext fun j => propext (agree i j)
  rw [BindingChoice.select_eq_some_iff,BindingChoice.select_eq_some_iff,eq]
  exact and_congr_left fun _ => ⟨fun _ _ _ => rfl,fun _ => total⟩

theorem selects_iff (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t) :
    Selects returns t g k d ↔ Allows t g k d := by
  constructor
  · rintro ⟨xs,w,rd,pick⟩
    obtain ⟨f,hit,full_,mask⟩ := support ct input rd
    exact ⟨f,hit,(exposed_iff ct hit).mpr ⟨_,_,rd⟩,(same_select full_ mask).mp pick⟩
  · rintro ⟨f,hit,ex,pick⟩
    obtain ⟨xs,w,rd⟩ := (exposed_iff ct hit).mp ex
    obtain ⟨z,hz,full_,mask⟩ := support ct input rd
    cases Option.some.inj (hz.symm.trans hit)
    exact ⟨xs,w,rd,(same_select full_ mask).mpr pick⟩

theorem unique (a : Allows t g k d) (b : Allows t g k e) : d = e := by
  obtain ⟨f,one,_,x⟩ := a
  obtain ⟨z,two,_,y⟩ := b
  cases Option.some.inj (two.symm.trans one)
  exact Option.some.inj (x.symm.trans y)

theorem choices (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t) :
    Selects BinderReturnReference.reports t g k d ↔ BinderSubtreeReference.allows t g k d ∨ Allows t g k d := by
  rw [SharedInputGraphSpec.selects_add,BinderSubtreeReference.choices ct,selects_iff ct input]

/-- For a site at which only return evidence applies, one valid choice
    suffices. No list of other scripts or alternative methods is checked. -/
theorem return_choice (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (only_ : ∀ {xs w}, BinderReturnReference.reports t g k xs w ↔ sourceReturns t g k xs w)
    (one : Selects sourceReturns t g k d) : Selects BinderReturnReference.reports t g k b ↔ b = d := by
  have one_ (bit : Bool) : Selects sourceReturns t g k bit ↔ Allows t g k bit := by
    rw [← selects_iff ct input]
    simp only [Selects,BinderReturnReference.return_iff ct]
  simp only [Selects,only_]
  change Selects sourceReturns t g k b ↔ b = d
  exact ⟨fun h => unique ((one_ b).mp h) ((one_ d).mp one),fun eq => eq ▸ one⟩

private theorem app_producer (hit : fromKey t g k = some f) :
    ∃ h q, FrozenSocketOrigins.locate g k.1 = some (.front (.node .app h) 1 q) := by
  obtain ⟨l,atL,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,_,ok⟩ := Option.bind_eq_some_iff.mp rest
  unfold MultiOwnerBodyReturn.focus? at ok
  split at ok <;> try contradiction
  exact ⟨_,_,atL⟩

/-- The positive producer is an APP return, independently of the source
    history. Neither of the two LAM/splitter readers can claim this key. -/
theorem excludes (found : fromKey t g k = some f) :
    NativeBinderSocketRead.decode t g k = none ∧ GroupedLambdaSockets.fromKey g k = none := by
  obtain ⟨h,q,app⟩ := app_producer found
  simp [NativeBinderSocketRead.decode,app,NativeBinderSocketRead.positive,
    GroupedLambdaSockets.fromKey,GroupedLambdaSockets.front]

/-- When the common-cut decoder finds no source redex, every report at this
    return, including reports that select no patch, is a source return report. -/
theorem only_return (ct : t.Closed) (found : fromKey t g k = some f)
    (tree : InputGraphSocketBindings.exposure t g k = none) :
    BinderReturnReference.reports t g k xs w ↔ sourceReturns t g k xs w :=
  BinderReturnReference.only_return ct (excludes found).1 tree (excludes found).2

/-- At a decoded return the only other possible decision in the entire
    union comes from the existing common-cut reader on the initial Lamping graph. -/
theorem at_return (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) :
    Selects BinderReturnReference.reports t g k d ↔
      BinderAndSubtreeReports.subtree t g k = some d ∨ (Exposed t f ∧ select (cells f) = some d) := by
  obtain ⟨native,row⟩ := excludes found
  have noNative : ¬ Selects BinderSocketBirth.combined t g k d := fun ⟨_,_,rd,_⟩ =>
    BinderSubtreeReference.absent native rd
  have noRow : ¬ Selects BinderSubtreeReference.graphRows t g k d := by
    rintro ⟨_,_,⟨_,_,_,hr,_⟩,_⟩
    simp [row] at hr
  rw [SharedInputGraphSpec.selects_add,selects_iff ct input]
  simp only [BinderSubtreeReference.reports,BinderSubtreeReference.base,SharedInputGraphSpec.selects_add,
    noNative,noRow,false_or,or_false,InputGraphSocketBindings.selects_iff ct,Allows,found,
    Option.some.injEq,exists_eq_left']
  rfl

open ProducerBindingTransport (key)
open ReachableSourceReference (closedInputs)
open SourceReportSchedules (reader)
open SourceDecisionView (Site)

/-- Specialization to a genuine reachable native meeting. Source identity
    and the two excluded readers are derived from the prefix itself. -/
theorem reachable (s : Site (reader BinderReturnReference.reports) closedInputs)
    (named : key s.state s.positive s.negative = some k) (found : fromKey s.term s.state.initialNet k = some f) :
    s.allows d ↔ BinderAndSubtreeReports.subtree s.term s.state.initialNet k = some d ∨
      (Exposed s.term f ∧ select (cells f) = some d) := by
  have src := ReachableSourceReference.source_on_trace (r := refInit s.placement s.term)
    (Readback.graphInput_compile s.placement s.allowed) s.path
  exact (SharedInputGraphSpec.named _ named).trans (at_return s.allowed src found)

/-- The precise remaining compatibility question compares two partial
    answers only when both have witnesses. Neither one is given priority. -/
theorem consistent_at_return (s : Site (reader BinderReturnReference.reports) closedInputs)
    (named : key s.state s.positive s.negative = some k) (found : fromKey s.term s.state.initialNet k = some f) :
    (∀ a b, s.allows a → s.allows b → a = b) ↔
      (Exposed s.term f → ∀ a b, BinderAndSubtreeReports.subtree s.term s.state.initialNet k = some a →
        select (cells f) = some b → a = b) := by
  constructor
  · intro con ex a b one two
    exact con a b ((reachable s named found).mpr (.inl one)) ((reachable s named found).mpr (.inr ⟨ex,two⟩))
  · intro con a b one two
    rcases (reachable s named found).mp one with l | ⟨ex,l⟩ <;>
      rcases (reachable s named found).mp two with r | ⟨ey,r⟩
    · exact Option.some.inj (l.symm.trans r)
    · exact con ey _ _ l r
    · exact (con ex _ _ r l).symm
    · exact Option.some.inj (l.symm.trans r)

/-- A source-side description at any named meeting. Other shapes keep their
    existing interpretation. The return case has no quantifier over reports. -/
def AtKey (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) (d : Bool) : Prop :=
  match fromKey t g k with
  | none => BinderSubtreeReference.allows t g k d
  | some f => BinderAndSubtreeReports.subtree t g k = some d ∨ (Exposed t f ∧ select (cells f) = some d)

theorem site_iff (s : Site (reader BinderReturnReference.reports) closedInputs)
    (named : key s.state s.positive s.negative = some k) :
    s.allows d ↔ AtKey s.term s.state.initialNet k d := by
  cases found : fromKey s.term s.state.initialNet k with
  | some f => simpa only [AtKey,found] using reachable s named found
  | none =>
    have src := ReachableSourceReference.source_on_trace (r := refInit s.placement s.term)
      (Readback.graphInput_compile s.placement s.allowed) s.path
    unfold Site.allows
    rw [SharedInputGraphSpec.named _ named,choices s.allowed src]
    simp [Allows,AtKey,found]

abbrev reports := BinderReturnReference.reports

def Sites : Prop := ∀ s : Site (reader reports) closedInputs, ∃ k,
  key s.state s.positive s.negative = some k ∧ ∃ d, ∀ b, AtKey s.term s.state.initialNet k b ↔ b = d

theorem sites_iff : Sites ↔ SourceDecisionView.Covered (reader reports) closedInputs ∧
    NamedFanAgreement.Reconciles reports closedInputs := by
  constructor
  · intro h
    refine ⟨fun s => ?_,NamedFanAgreement.of_unique ?_ (fun ct => ct)⟩
    · obtain ⟨k,id,d,all_⟩ := h s
      exact ⟨d,(site_iff s id).mpr ((all_ d).mpr rfl)⟩
    · intro s a b x y
      obtain ⟨k,id,d,all_⟩ := h s
      exact ((all_ a).mp ((site_iff s id).mp x)).trans ((all_ b).mp ((site_iff s id).mp y)).symm
  · rintro ⟨cover,con⟩ s
    obtain ⟨d,hit⟩ := cover s
    obtain ⟨_,_,⟨k,id,_⟩,_⟩ := (show SourceTableSemantics.Justifies _ _ _ _ _ _ from hit)
    exact ⟨k,id,d,fun b => ⟨fun w => NamedFanAgreement.necessary con s ((site_iff s id).mpr w) hit,
      fun eq => eq ▸ (site_iff s id).mp hit⟩⟩

/-- Equivalent public contract. Site evidence is independent of the physical
    implementation. Root soundness, conservative normalization and every
    cost obligation are the existing library predicates. -/
theorem specification_iff (obs : ReferenceObservation) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, ReachableSourceReference.Represents (reader reports) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader reports)) o B I phys F obs) ↔
    Sites ∧ CertifiedBookkeepingSpec.Sound reports obs ∧ TerminalReportTables.HasTerminalCertificates reports ∧
      PhysicalAddressReadback.Structural (SourceReportSchedules.completion reports) B I ∧
      CertifiedBookkeepingSpec.Measured reports B phys F := by
  rw [CertifiedBookkeepingSpec.specification_iff,sites_iff]
  exact ⟨fun ⟨h,sim,cost⟩ => ⟨⟨h.coverage,h.agreement⟩,h.sound,h.frozen,sim,cost⟩,
    fun ⟨⟨cover,agree⟩,sound,frozen,sim,cost⟩ => ⟨⟨cover,agree,sound,frozen⟩,sim,cost⟩⟩

end S8S10.PortOrigin.ReturnPortAgreement
