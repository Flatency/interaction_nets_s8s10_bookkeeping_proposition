import S8S10.AddressLampingPaths
import S8S10.TerminalObservation

namespace S8S10.PortOrigin.PhysicalAddressReadback

open Lamping
open Schedule (Trace Steps Terminal)
open AddressReadback (Fits Decoder Query)
open LampingProjection (LampingResult encode)

/-- Forget both observations, retaining every structural condition,
    including progress of pending physical pairs and arbitrary-order replay. -/
def silent : ReferenceObservation := ⟨fun _ _ => False,fun no => no.elim⟩
def forget {B : Implementation R M} {physical : Observer R M} (sim : Refinement o B physical obs) :
    Refinement o B (fun _ _ => False) silent where
  enabled := sim.enabled
  wiring := sim.wiring
  related := sim.related
  corresponds := sim.corresponds
  initial := sim.initial
  forward := sim.forward
  replay := sim.replay
  finish := sim.finish
  observe := fun _ _ _ => Iff.rfl
  diamond := sim.diamond

def Structural (o : Oracle) (B : Implementation R M) (I : Interpretation R M) :=
  ∃ sim : Refinement o B (fun _ _ => False) silent,
    (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
    (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e)

structure Halt (B : Implementation R M) where
  t : Term
  placement : Placement
  closed : t.Closed
  state : Live B
  charges : List Charge
  trace : Trace (LiveFire B) charges (start B placement t closed) state
  stop : Terminal (RunStep B) state

abbrev View (R M V : Type) := Graph (Cell R M) → Lambda.Path → V

def query (view : View R M V) (answer : Decoder V) (g : Graph (Cell R M)) : Query := fun p => answer p (view g p)

def read (view : View R M V) (answer : Decoder V) : Observer R M := fun g => Fits (query view answer g) []

/-- Knowledge of the two schedules having the same input is used only
    inside the proof. Neither observer can inspect it. -/
def Together (o : Oracle) (B : Implementation R M) (r : RefState) (g : Live B) :=
  ∃ (A : Placement) (t : Term) (ct : t.Closed) (n : Nat) (cs : List Charge),
    Steps (RefStep o) n (refInit A t) r ∧ Trace (LiveFire B) cs (start B A t ct) g

private theorem advance {B : Implementation R M} {r s : RefState} {g h : Live B} (past : Together o B r g)
    (left : Trace (RefFire o) fs r s) (right : Trace (LiveFire B) cs g h) : Together o B s h := by
  obtain ⟨A,t,ct,k,qs,l,r⟩ := past
  obtain ⟨_,pre,_⟩ := l.labels
  exact ⟨A,t,ct,_,_,(pre.append left).steps,r.append right⟩

/-- Reconstruct terminal agreement from source correctness of both outputs.
    The structural proof imposes no condition on outputs at unrelated pairs. -/
def restore {B : Implementation R M} (sim : Refinement o B (fun _ _ => False) silent)
    (base : ReferenceAdequate meaning o obs)
    (correct : ∀ h : Halt B, ∀ v, physical h.state.val v ↔ h.t.NormalFormOf v) :
    Refinement o B physical obs where
  enabled := sim.enabled
  wiring := sim.wiring
  related r g := sim.related r g ∧ Together o B r g
  corresponds := sim.corresponds
  initial A t ct := ⟨sim.initial A t ct,A,t,ct,0,[],.nil,.nil⟩
  forward := by
    rintro r g c h ⟨rel,past⟩ edge
    rcases sim.forward rel edge with ⟨bit,next⟩ | ⟨e,s,bit,site,fire,next⟩
    · exact .inl ⟨bit,next,advance past .nil (.cons edge .nil)⟩
    · exact .inr ⟨e,s,bit,site,fire,next,advance past (.cons fire .nil) (.cons edge .nil)⟩
  replay := by
    rintro r e s g ⟨rel,past⟩ edge
    obtain ⟨cs,m,c,h,path,quiet,mid,fire,bit,site,next⟩ := sim.replay rel edge
    exact ⟨cs,m,c,h,path,quiet,⟨mid,advance past .nil path⟩,fire,bit,site,next,
      advance past (.cons edge .nil) (path.append (.cons fire .nil))⟩
  finish := by
    rintro r g ⟨rel,past⟩ halt
    obtain ⟨cs,h,path,quiet,next,stop⟩ := sim.finish rel halt
    exact ⟨cs,h,path,quiet,⟨next,advance past .nil path⟩,stop⟩
  observe := by
    rintro r g ⟨rel,A,t,ct,n,cs,pre,tr⟩ stop v
    exact (correct ⟨t,A,ct,g,cs,tr,stop⟩ v).trans
      (base.terminal_iff_normalFormOf ct pre (sim.terminal_reflects rel stop)).symm
  diamond := sim.diamond

/-- Equivalence for a *fixed* physical address decoder. Each certificate
    asks only for a reachable Lamping graph with normal root accesses
    covered by the actual queries on the halted labelled physical graph. -/
theorem fixed_iff (o : Oracle) (B : Implementation R M) (I : Interpretation R M)
    (view : View R M V) (answer : Decoder V) (F : Cost.Bound) :
    MeetsSpec meaning o B I (read view answer) F obs ↔ ReferenceAdequate meaning o obs ∧ CostBound o B F ∧
      Structural o B I ∧ ∀ h : Halt B, AddressLampingPaths.Certificate h.t (query view answer h.state.val) := by
  constructor
  · rintro ⟨base,cost,sim,graphs,sites⟩
    refine ⟨base,cost,⟨forget sim,graphs,sites⟩,?_⟩
    intro h
    obtain ⟨⟨v,seen⟩,valid⟩ := completed_sound base sim h.closed h.trace h.stop
    exact (AddressLampingPaths.certificate_iff h.closed).mpr ⟨v,seen,valid v seen⟩
  · rintro ⟨base,cost,⟨sim,nets,sites⟩,checks⟩
    have correct (h : Halt B) (v : Term) : read view answer h.state.val v ↔ h.t.NormalFormOf v := by
      obtain ⟨w,seen,nf⟩ := (AddressLampingPaths.certificate_iff h.closed).mp (checks h)
      exact ⟨fun yes => AddressReadback.unique seen yes ▸ nf, fun other => nf.unique other ▸ seen⟩
    exact ⟨base,cost,restore sim base correct,fun r g rel => nets r g rel.1,sites⟩

/-- Two physical runs need share only the information supplied to this
    individual query. They may use different schedules, placements and
    source inputs, and their whole labelled graphs may be distinct. -/
def Compatible (B : Implementation R M) (view : View R M V) :=
  ∀ (h j : Halt B) {v w}, LampingResult h.t v → LampingResult j.t w → ∀ p a b,
    Lambda.subtermAt (encode v) p = some a → Lambda.subtermAt (encode w) p = some b →
      view h.state.val p = view j.state.val p → AG.syntaxShape a = AG.syntaxShape b

private def Wanted (B : Implementation R M) (view : View R M V) (p : Lambda.Path) (x : V) (s : AG.AccessShape) :=
  ∃ (h : Halt B) (v : Term) (a : Lambda.Term), LampingResult h.t v ∧
    Lambda.subtermAt (encode v) p = some a ∧ view h.state.val p = x ∧ AG.syntaxShape a = s

/-- No effectiveness assumption is used to extract this mathematical reader. -/
theorem exists_iff (o : Oracle) (B : Implementation R M) (I : Interpretation R M)
    (view : View R M V) (F : Cost.Bound) :
    (∃ answer : Decoder V, MeetsSpec meaning o B I (read view answer) F obs) ↔
      ReferenceAdequate meaning o obs ∧ CostBound o B F ∧ Structural o B I ∧ Compatible B view := by
  classical
  constructor
  · rintro ⟨answer,met⟩
    obtain ⟨base,cost,struct,all⟩ := (fixed_iff ..).mp met
    have fit (h : Halt B) {v : Term} (res : LampingResult h.t v) : Fits (query view answer h.state.val) [] v := by
      obtain ⟨w,got,nf⟩ := (AddressLampingPaths.certificate_iff h.closed).mp (all h)
      exact nf.unique ((LampingProjection.lampingResult_iff h.closed).mp res) ▸ got
    refine ⟨base,cost,struct,?_⟩
    intro h j v w hv jw p a b va wb same
    have left : answer p (view h.state.val p) = some (AG.syntaxShape a) := (AddressReadback.fits_iff ..).mp (fit h hv) p a va
    have right : answer p (view j.state.val p) = some (AG.syntaxShape b) := (AddressReadback.fits_iff ..).mp (fit j jw) p b wb
    exact Option.some.inj ((same ▸ left).symm.trans right)
  · rintro ⟨base,cost,struct,agree⟩
    let answer : Decoder V := fun p x => if yes : ∃ s, Wanted B view p x s then some yes.choose else none
    refine ⟨answer,(fixed_iff ..).mpr ⟨base,cost,struct,?_⟩⟩
    obtain ⟨sim,_,_⟩ := struct
    intro h
    obtain ⟨_,r,tr,_,rel⟩ := sim.project (sim.initial h.placement h.t h.closed) h.trace
    obtain ⟨v,_,nf⟩ := base.sound h.closed tr.steps (sim.terminal_reflects rel h.stop)
    have res := (LampingProjection.lampingResult_iff h.closed).mpr nf
    apply (AddressLampingPaths.certificate_iff h.closed).mpr
    refine ⟨v,(AddressReadback.fits_iff ..).mpr ?_,nf⟩
    intro p a found
    have yes : ∃ s, Wanted B view p (view h.state.val p) s := ⟨_,h,v,a,res,found,rfl,rfl⟩
    change answer p (view h.state.val p) = some (AG.syntaxShape a)
    simp only [answer,dif_pos yes,Option.some.injEq]
    obtain ⟨j,w,b,jw,atJ,same,shape⟩ := yes.choose_spec
    exact shape ▸ agree j h jw res p b a atJ found same

/-- Giving each physical query the complete retained graph preserves the
    freedom to use any mathematical terminal observer. No extra path-local
    readback promise is introduced into the public problem. -/
theorem full_graph (o : Oracle) (B : Implementation R M) (I : Interpretation R M) (F : Cost.Bound) :
    (∃ physical : Observer R M, MeetsSpec meaning o B I physical F obs) ↔
      ∃ answer : Decoder (Graph (Cell R M)), MeetsSpec meaning o B I (read (fun g _ => g) answer) F obs := by
  constructor
  · rintro ⟨physical,met⟩
    obtain ⟨base,cost,sim,nets,sites⟩ := met
    apply (exists_iff ..).mpr
    refine ⟨base,cost,⟨forget sim,nets,sites⟩,?_⟩
    intro h j v w hv jw p a b va wb same
    have l := (LampingProjection.lampingResult_iff h.closed).mp hv
    have r := (LampingProjection.lampingResult_iff j.closed).mp jw
    have eq := ((MeetsSpec.same_physical_answers ⟨base,cost,sim,nets,sites⟩
      h.closed j.closed h.trace h.stop j.trace j.stop same).mp l).unique r
    cases eq
    exact congrArg AG.syntaxShape (Option.some.inj (va.symm.trans wb))
  · rintro ⟨answer,met⟩
    exact ⟨_,met⟩

/-- The full BK statement for specified query interfaces on both sides.
    No decoder is assumed, and the structural witness need not have
    an observer that is already correct. Physical locality, arbitrary
    replay, and the original work bound are retained without change. -/
theorem main_iff (meaning : Paired) (o : Oracle) (B : Implementation R M) (I : Interpretation R M)
    (ref : AddressReadback.View W) (physical : View R M V) (F : Cost.Bound) :
    (∃ (a : Decoder W) (b : Decoder V), MeetsSpec meaning o B I (read physical b) F (AddressReadback.observe ref a)) ↔
    Answers meaning o ∧ VisibleTerminalReference.NormalHalts o ∧ AddressReadback.Compatible ref o ∧
      VisibleTerminalReference.Frozen o ∧ CostBound o B F ∧ Structural o B I ∧ Compatible B physical := by
  constructor
  · rintro ⟨a,b,met⟩
    obtain ⟨base,cost,struct,ok⟩ := (exists_iff ..).mp ⟨b,met⟩
    obtain ⟨ans,norm,paths,done_⟩ := (AddressReadback.reference_iff ..).mp ⟨a,base⟩
    exact ⟨ans,norm,paths,done_,cost,struct,ok⟩
  · rintro ⟨ans,norm,paths,done_,cost,struct,ok⟩
    obtain ⟨a,base⟩ := (AddressReadback.reference_iff ..).mpr ⟨ans,norm,paths,done_⟩
    obtain ⟨b,met⟩ := (exists_iff ..).mpr ⟨base,cost,struct,ok⟩
    exact ⟨a,b,met⟩

def Separates (B : Implementation R M) : Prop := ∀ (h j : Halt B) {v w},
  LampingResult h.t v → LampingResult j.t w → h.state.val = j.state.val → v = w

theorem same_graph_iff (B : Implementation R M) :
    Compatible B (fun g _ => g) ↔ Separates B := by
  constructor
  · intro ok h j v w hv jw same
    exact (AddressLampingPaths.common_addresses v w).mp (fun p a b ha hb => ok h j hv jw p a b ha hb same)
  · intro sep h j v w hv jw p a b ha hb same
    exact (AddressLampingPaths.common_addresses v w).mpr (sep h j hv jw same) p a b ha hb

/-- The public specification with no address restriction on either
    observer. The physical test compares the entire retained port graph,
    with all declared metadata and without raw allocation identifiers. -/
theorem unrestricted_iff (meaning : Paired) (o : Oracle) (B : Implementation R M)
    (I : Interpretation R M) (view : RefState → V) (F : Cost.Bound) :
    (∃ (ref : VisibleTerminalReference.Reading V) (physical : Observer R M),
      MeetsSpec meaning o B I physical F (ref.observe view)) ↔
    Answers meaning o ∧ VisibleTerminalReference.NormalHalts o ∧ VisibleTerminalReference.Separates view o ∧
      VisibleTerminalReference.Frozen o ∧ CostBound o B F ∧ Structural o B I ∧ Separates B := by
  constructor
  · rintro ⟨ref,physical,met⟩
    obtain ⟨base,cost,struct,paths⟩ := (exists_iff ..).mp ((full_graph ..).mp ⟨physical,met⟩)
    obtain ⟨answers,sound,done_⟩ := (LampingProjection.referenceAdequate_iff_lamping ..).mp base
    obtain ⟨norm,sep,frozen⟩ := (VisibleTerminalReference.outcomes_iff view o).mp
      ⟨ref,sound,fun ct nf => LampingReferenceTraces.returning_iff.mpr (done_ ct nf)⟩
    exact ⟨answers,norm,sep,frozen,cost,struct,(same_graph_iff B).mp paths⟩
  · rintro ⟨answers,norm,sep,frozen,cost,struct,ok⟩
    obtain ⟨ref,sound,done_⟩ := (VisibleTerminalReference.outcomes_iff view o).mpr ⟨norm,sep,frozen⟩
    have base : ReferenceAdequate meaning o (ref.observe view) :=
      (LampingProjection.referenceAdequate_iff_lamping ..).mpr
        ⟨answers,sound,fun ct nf => LampingReferenceTraces.returning_iff.mp (done_ ct nf)⟩
    exact ⟨ref,(full_graph ..).mpr ((exists_iff ..).mpr ⟨base,cost,struct,(same_graph_iff B).mpr ok⟩)⟩

/-- Specialize to the public source table. Exact replay is required on
    reachable legal prefixes. The table and its finite source histories
    are chosen independently of the candidate's structural proof. -/
theorem source_iff (S : SourceTableSemantics.Reader) (o : Oracle) (B : Implementation R M)
    (I : Interpretation R M) (view : RefState → V) (F : Cost.Bound)
    (rep : ReachableSourceReference.Represents S ReachableSourceReference.closedInputs o) :
    (∃ (ref : VisibleTerminalReference.Reading V) (physical : Observer R M),
      MeetsSpec (SourceTableReference.paired S) o B I physical F (ref.observe view)) ↔
    VisibleTerminalReference.NormalHalts o ∧ VisibleTerminalReference.Separates view o ∧
      VisibleTerminalReference.Frozen o ∧ CostBound o B F ∧ Structural o B I ∧ Separates B := by
  rw [unrestricted_iff]
  exact and_iff_right rep.answers

end S8S10.PortOrigin.PhysicalAddressReadback
