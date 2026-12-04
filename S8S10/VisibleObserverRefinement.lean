import S8S10.VisibleTerminalReference
import S8S10.TerminalObservation

namespace S8S10.PortOrigin.VisibleObserverRefinement

open Schedule (Steps Terminal)
open VisibleTerminalReference (Reading Halt NormalHalts Separates Frozen readings)
open LampingProjection (LampingResult)
open ReachableSourceReference (Represents closedInputs)

/-- Least partial interpretation for a fixed reference and visible interface.
    It is empty on values which no accepted finite halt produces. -/
def canonical {view : RefState → V} (separates : Separates view o) : Reading V :=
  ⟨readings view o,fun ⟨h,ha,x,hv⟩ ⟨j,ja,y,jw⟩ => separates h j ha ja (x.trans y.symm) hv jw⟩

theorem canonical_at (normal : NormalHalts o) (sep : Separates view o) {t : Term}
    (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (halt : Terminal (RefStep o) r) :
    ((canonical sep).observe view).denotes r v ↔ LampingResult t v := by
  obtain ⟨_,tr,_⟩ := pre.labels
  exact VisibleTerminalReference.readings_iff normal sep (Halt.ofRun ct tr halt) (Halt.ofRun_accepted ct tr halt)

def Reached (o : Oracle) (r : RefState) :=
  ∃ (A : Placement) (t : Term) (k : Nat), t.Closed ∧ Steps (RefStep o) k (refInit A t) r

private theorem Reached.next (reach : Reached o r) (edge : RefFire o r e s) : Reached o s := by
  obtain ⟨A,t,k,ct,pre⟩ := reach
  exact ⟨A,t,k+1,ct,pre.snoc ⟨_,edge⟩⟩

/-- Only change the reference observation. A simulation may have related
    extra states, so restrict its invariant to legal reference prefixes
    before using observational agreement at reachable halts. The physical
    rule, observer, costs and committed-site relation are untouched. -/
def reobserve {B : Implementation L M} {physical : Observer L M} (sim : Refinement o B physical old)
    (same : ∀ {r}, Reached o r → Terminal (RefStep o) r → ∀ v, old.denotes r v ↔ obs.denotes r v) :
    Refinement o B physical obs where
  enabled := sim.enabled
  wiring := sim.wiring
  related r g := sim.related r g ∧ Reached o r
  corresponds := sim.corresponds
  initial A t ct := ⟨sim.initial A t ct,A,t,0,ct,.nil⟩
  forward := by
    rintro r g c h ⟨rel,reach⟩ edge
    rcases sim.forward rel edge with ⟨bit,after⟩ | ⟨f,s,bit,site,fire,after⟩
    · exact .inl ⟨bit,after,reach⟩
    · exact .inr ⟨f,s,bit,site,fire,after,reach.next fire⟩
  replay := by
    rintro r e s g ⟨rel,reach⟩ edge
    obtain ⟨cs,m,c,h,path,quiet,middle,step,bit,site,after⟩ := sim.replay rel edge
    exact ⟨cs,m,c,h,path,quiet,⟨middle,reach⟩,step,bit,site,after,reach.next edge⟩
  finish := by
    rintro r g ⟨rel,reach⟩ stop
    obtain ⟨cs,h,path,quiet,after,halt⟩ := sim.finish rel stop
    exact ⟨cs,h,path,quiet,⟨after,reach⟩,halt⟩
  observe := fun ⟨rel,reach⟩ stop v => (sim.observe rel stop v).trans (same reach (sim.terminal_reflects rel stop) v)
  diamond := sim.diamond

theorem meets_iff (meaning : Paired) (o : Oracle) (view : RefState → V) (B : Implementation L M)
    (I : Interpretation L M) (physical : Observer L M) (F : Cost.Bound) :
    (∃ dec : Reading V, MeetsSpec meaning o B I physical F (dec.observe view)) ↔
    Answers meaning o ∧ NormalHalts o ∧ Frozen o ∧ CostBound o B F ∧
      ∃ (sep : Separates view o) (sim : Refinement o B physical ((canonical sep).observe view)),
        (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  constructor
  · rintro ⟨dec,base,work,sim,nets,sites⟩
    obtain ⟨_,sound,frozen⟩ := (LampingProjection.referenceAdequate_iff_lamping ..).mp base
    obtain ⟨normal,sep,done_⟩ := (VisibleTerminalReference.outcomes_iff view o).mp
      ⟨dec,sound,fun ct nf => LampingReferenceTraces.returning_iff.mpr (frozen ct nf)⟩
    have eq : ∀ {r}, Reached o r → Terminal (RefStep o) r → ∀ v,
        (dec.observe view).denotes r v ↔ ((canonical sep).observe view).denotes r v := by
      rintro r ⟨A,t,k,ct,pre⟩ halt v
      exact (base.terminal_iff_normalFormOf ct pre halt).trans
        (((canonical_at normal sep ct pre halt).trans (LampingProjection.lampingResult_iff ct)).symm)
    exact ⟨base.answers,normal,done_,work,sep,reobserve sim eq,fun r g rel => nets r g rel.1,sites⟩
  · rintro ⟨answers,normal,frozen,work,sep,sim,nets,sites⟩
    refine ⟨canonical sep,(LampingProjection.referenceAdequate_iff_lamping ..).mpr ⟨answers,?_,?_⟩,work,sim,nets,sites⟩
    · intro A t k r ct pre halt
      obtain ⟨_,tr,_⟩ := pre.labels
      obtain ⟨v,nf⟩ := normal (Halt.ofRun ct tr halt) (Halt.ofRun_accepted ct tr halt)
      exact ⟨v,(canonical_at normal sep ct pre halt).mpr nf,nf⟩
    · intro t v ct nf
      obtain ⟨k,r,pre,halt⟩ := frozen ct nf
      exact ⟨k,r,pre,halt,(canonical_at normal sep ct pre halt).mpr nf⟩

end S8S10.PortOrigin.VisibleObserverRefinement
