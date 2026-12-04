import S8S10.AddressReadback

namespace S8S10.PortOrigin.AddressLampingPaths

open Lamping
open AddressReadback (Query Fits View Decoder Compatible)
open LampingProjection (encode LampingResult AccessBinds)
open VisibleTerminalReference (Halt Frozen Separates NormalHalts)

variable {B : Type} [Graph.FiniteNames B] {g : AG.ActualNet B} {root : B}

/-- This queries a context-labelled root access, including its binding suffix
    when the endpoint is a variable. No Lamping node is matched to a native ID. -/
def Shape (g : AG.ActualNet B) (root : B) (p : Lambda.Path) (s : AG.AccessShape) : Prop :=
  ∃ access : AG.RootAccess g.net root, AG.accessWord g.net access.val = p ∧ AG.Observes g.net access.val s

theorem shape_iff (m : AG.Matches g.net root t) :
    Shape g root p s ↔ (Lambda.subtermAt t p).map AG.syntaxShape = some s := by
  constructor
  · rintro ⟨path,word,seen⟩
    obtain ⟨_,corr,_⟩ := m
    obtain ⟨pos,node,atPos,obs⟩ := corr path
    rw [← word,pos,atPos]
    exact congrArg some (AG.Observes.unique g.net obs seen)
  · intro eq
    obtain ⟨node,found,rfl⟩ := Option.map_eq_some_iff.mp eq
    let pos : Lambda.Position t := ⟨p,Option.isSome_iff_exists.mpr ⟨_,found⟩⟩
    obtain ⟨path,word,v,atPos,seen⟩ := AG.Matches.observation g.net m pos
    exact ⟨path,word,Option.some.inj (atPos.symm.trans found) ▸ seen⟩

/-- The graph has no observable application whose function is a lambda.
    Administrative Lamping rewrites elsewhere need not have terminated. -/
def Normal (g : AG.ActualNet B) (root : B) := ∀ p, Shape g root p .app → ¬ Shape g root (p ++ [.fn]) .lam

theorem normal_iff (m : AG.Matches g.net root t) : Normal g root ↔ Lambda.BetaNF t := by
  constructor
  · rintro no ⟨p,node,found,red⟩
    cases node with
    | var | lam => cases red
    | app f a =>
      cases f with
      | var | app => cases red
      | lam b =>
        apply no p ((shape_iff m).mpr (by simp [found,AG.syntaxShape]))
        apply (shape_iff m).mpr
        simp [Lambda.subtermAt_append,found,Lambda.subtermAt,AG.syntaxShape]
  · intro nf p here child
    obtain ⟨app,atP,appShape⟩ := Option.map_eq_some_iff.mp ((shape_iff m).mp here)
    have lam := (shape_iff m).mp child
    rw [Lambda.subtermAt_append,atP] at lam
    cases app with
    | lam | var => cases appShape
    | app f a =>
      cases f with
      | var | app => simp [Lambda.subtermAt,AG.syntaxShape] at lam
      | lam b => exact nf ⟨p,_,atP,True.intro⟩

def Covered (ask : Query) (g : AG.ActualNet B) (root : B) :=
  ∀ p s, Shape g root p s → ask p = some s

theorem covered_iff (m : AG.Matches g.net root (encode t)) : Covered ask g root ↔ Fits ask [] t := by
  rw [AddressReadback.fits_iff]
  constructor
  · intro cover p node found
    exact cover p _ ((shape_iff m).mpr (by simp [found]))
  · intro paths p s seen
    obtain ⟨node,found,rfl⟩ := Option.map_eq_some_iff.mp ((shape_iff m).mp seen)
    exact paths p node found

theorem exact_paths (m : AG.Matches g.net root (encode t)) (ok : Covered ask g root) :
    AddressReadback.lookup ask [] p = some s ↔ Shape g root p s := by
  rw [AddressReadback.lookup_of_fits t ((covered_iff m).mp ok),shape_iff m]

def Binds (ask : Query) (v owner : Source.Addr) := ∃ rest, v = owner ++ .body :: rest ∧
  AddressReadback.lookup ask [] (v.map LampingProjection.direction) = some (.var (rest.count .body))

theorem binds_iff (m : AG.Matches g.net root (encode t)) (ok : Covered ask g root) :
    Binds ask v b ↔ AccessBinds g.net root v b := by
  constructor
  · rintro ⟨rest,vb,hit⟩
    obtain ⟨access,word,seen⟩ := (exact_paths m ok).mp hit
    exact ⟨access,rest,vb,word,seen⟩
  · rintro ⟨access,rest,vb,word,seen⟩
    exact ⟨rest,vb,(exact_paths m ok).mpr ⟨access,word,seen⟩⟩

/-- The oracle, a preselected result term and an alignment of the two
    reduction schedules are all absent from the individual certificate. -/
def Certificate (t : Term) (ask : Query) :=
  ∃ g schemas, AG.GraphTrace (AG.ActualNet.initial (Lambda.Labelled.initLabels (encode t)).erase) g schemas ∧
    Normal g (.inl ()) ∧ Covered ask g (.inl ())

theorem certificate_iff (ct : t.Closed) :
    Certificate t ask ↔ ∃ v, Fits ask [] v ∧ t.NormalFormOf v := by
  constructor
  · rintro ⟨g,schemas,trace,normal,cover⟩
    obtain ⟨_,_,u,_,_,_,_,red,matching,_⟩ := LampingProjection.project ct g trace
    exact ⟨u.erase,(covered_iff matching).mp cover,red,
      (LampingProjection.betaNF_encode _).mp ((normal_iff matching).mp normal)⟩
  · rintro ⟨v,fit,nf⟩
    obtain ⟨g,schemas,trace,matching⟩ := LampingTerminalPaths.matching_result ct nf
    exact ⟨g,schemas,trace,(normal_iff matching).mpr ((LampingProjection.betaNF_encode _).mpr nf.2),
      (covered_iff matching).mpr fit⟩

/-- An already specified decoder must pass this geometric test at *every*
    accepted whole-net halt. The witnessing Lamping trace belongs to
    the proof and leaves the S8S10 cost baseline unchanged. -/
theorem fixed_iff (meaning : Paired) (o : Oracle) (view : View V) (answer : Decoder V) :
    ReferenceAdequate meaning o (AddressReadback.observe view answer) ↔ Answers meaning o ∧
      (∀ h : Halt, h.accepted o → Certificate h.term (AddressReadback.query view answer h.last)) ∧ Frozen o := by
  constructor
  · intro base
    refine ⟨base.answers,fun h yes => (certificate_iff h.closed).mpr (base.sound h.closed
      (h.accepted_iff.mp yes).steps ((ref_terminal_iff _ _).mpr h.stopped)),?_⟩
    intro t v ct nf
    obtain ⟨k,r,pre,stop,_⟩ := base.frozenComplete ct ((LampingProjection.lampingResult_iff ct).mp nf)
    exact ⟨k,r,pre,stop⟩
  · rintro ⟨answers,all,frozen⟩
    have sound {A t k r} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
        (halt : Schedule.Terminal (RefStep o) r) :
        ∃ v, Fits (AddressReadback.query view answer r) [] v ∧ t.NormalFormOf v := by
      obtain ⟨_,tr,_⟩ := pre.labels
      exact (certificate_iff ct).mp (all (Halt.ofRun ct tr halt) (Halt.ofRun_accepted ct tr halt))
    refine {answers := answers,sound := sound,frozenComplete := ?_}
    intro t v ct nf
    obtain ⟨k,r,pre,halt⟩ := frozen ct ((LampingProjection.lampingResult_iff ct).mpr nf)
    obtain ⟨w,fit,rnf⟩ := sound ct pre halt
    exact ⟨k,r,pre,halt,rnf.unique nf ▸ fit⟩

/-- With the whole visible terminal value at each address the optional
    interface gives exactly the original information-separation test. -/
theorem constant_view (view : RefState → V) (o : Oracle) :
    Compatible (fun r _ => view r) o ↔ Separates view o := by
  constructor
  · intro ok h j ha ja same v w hv jw
    let get : View V := fun r _ => view r
    have eq : AddressReadback.query get (AddressReadback.decoder get o) h.last =
        AddressReadback.query get (AddressReadback.decoder get o) j.last := by
      funext p
      exact congrArg (AddressReadback.decoder get o p) same
    exact AddressReadback.unique (eq ▸ AddressReadback.decoder_fits ok h ha hv) (AddressReadback.decoder_fits ok j ja jw)
  · intro sep h j ha ja v w hv jw p a b pa pb same
    cases sep h j ha ja same hv jw
    exact congrArg AG.syntaxShape (Option.some.inj (pa.symm.trans pb))

/-- There is a single upstream witness graph across placements and native
    schedules for this source. The caller supplies a native halt, not a
    source-normalization assumption. -/
theorem shared_graph (o : Oracle) (view : View V) (answer : Decoder V)
    (sound : LampingReferenceTraces.TerminalSound o (AddressReadback.observe view answer))
    (h : Halt) (ha : h.accepted o) :
    ∃ g schemas, AG.GraphTrace (AG.ActualNet.initial (Lambda.Labelled.initLabels (encode h.term)).erase) g schemas ∧
      Normal g (.inl ()) ∧ ∀ j : Halt, j.accepted o → j.term = h.term →
      let ask := AddressReadback.query view answer j.last
      (∀ p s, AddressReadback.lookup ask [] p = some s ↔ Shape g (.inl ()) p s) ∧
      (∀ v b, Binds ask v b ↔ AccessBinds g.net (.inl ()) v b) := by
  have read (x : Halt) (ok : x.accepted o) := sound x.closed (x.accepted_iff.mp ok).steps ((ref_terminal_iff _ _).mpr x.stopped)
  obtain ⟨v,_,res⟩ := read h ha
  have nf := (LampingProjection.lampingResult_iff h.closed).mp res
  obtain ⟨g,schemas,trace,matching⟩ := LampingTerminalPaths.matching_result h.closed nf
  refine ⟨g,schemas,trace,(normal_iff matching).mpr ((LampingProjection.betaNF_encode _).mpr nf.2),?_⟩
  intro j ja same
  obtain ⟨w,fit,rw'⟩ := read j ja
  have other : h.term.NormalFormOf w := same ▸ (LampingProjection.lampingResult_iff j.closed).mp rw'
  cases other.unique nf
  have cover := (covered_iff matching).mpr fit
  exact ⟨fun _ _ => exact_paths matching cover, fun _ _ => binds_iff matching cover⟩

/-- Two different finite terms already differ at an address which exists
    in both. An absent child is never required as an extra discriminator. -/
theorem common_addresses (t u : Term) :
    (∀ p a b, Lambda.subtermAt (encode t) p = some a → Lambda.subtermAt (encode u) p = some b →
      AG.syntaxShape a = AG.syntaxShape b) ↔ t = u := by
  constructor
  · intro agree
    let ask : Query := fun p => ((Lambda.subtermAt (encode t) p).map AG.syntaxShape).or
      ((Lambda.subtermAt (encode u) p).map AG.syntaxShape)
    have l : Fits ask [] t := (AddressReadback.fits_iff t []).mpr (fun p a ha => by simp [ask,ha])
    apply AddressReadback.unique l
    apply (AddressReadback.fits_iff u []).mpr
    intro p b hb
    cases ha : Lambda.subtermAt (encode t) p with
    | none => simp [ask,ha,hb]
    | some a => simp [ask,ha,hb,agree p a b ha hb]
  · rintro rfl p a b ha hb
    exact congrArg AG.syntaxShape (Option.some.inj (ha.symm.trans hb))

end S8S10.PortOrigin.AddressLampingPaths
