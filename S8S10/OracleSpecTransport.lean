import S8S10.OracleTransport

namespace S8S10.OracleTransport

open Schedule (Steps Terminal)

variable {R M : Type} {B : Implementation R M} {read : Observer R M}

/-- Proof-side agreement at active fan pairs on compiled inputs. Neither
    oracle has to classify malformed states or to terminate. -/
def Agree (o other : Oracle) : Prop :=
  ∀ {A t r k} {prior : Oracle}, t.Closed → Steps (RefStep prior) k (refInit A t) r →
    ∀ p n, ActiveAt nativeSignature r.net p n .dupPos .dupNeg → o r p n = other r p n

theorem Agree.symm (a : Agree o other) : Agree other o :=
  fun ct pre i j live => (a ct pre i j live).symm

theorem Agree.steps (a : Agree o other) (ct : t.Closed) (path : Steps (RefStep o) k (refInit A t) r) :
    Steps (RefStep other) k (refInit A t) r := by
  obtain ⟨fs,run,len⟩ := path.labels
  exact len ▸ (trace run (.nil : Steps _ 0 (refInit A t) _) (fun pre p n live => (a ct pre p n live).symm)).steps

/-- To substitute an oracle in the public specification it suffices to
    compare its decisions on the original oracle's reachable fan pairs. -/
def AgreeOnRuns (o other : Oracle) : Prop :=
  ∀ {A t r k}, t.Closed → Steps (RefStep o) k (refInit A t) r →
    ∀ p n, ActiveAt nativeSignature r.net p n .dupPos .dupNeg → o r p n = other r p n

theorem AgreeOnRuns.trace_iff (a : AgreeOnRuns o other) (ct : t.Closed)
    (pre : Steps (RefStep o) k (refInit A t) r) :
    Schedule.Trace (RefFire o) fs r u ↔ Schedule.Trace (RefFire other) fs r u := by
  constructor
  · intro path
    exact trace path pre (fun reach p n live => (a ct reach p n live).symm)
  · intro path
    induction path generalizing k with
    | nil => exact .nil
    | cons edge _ ih =>
      have next := fire edge o (a ct pre)
      exact .cons next (ih (pre.snoc ⟨_,next⟩))

theorem AgreeOnRuns.steps_iff (a : AgreeOnRuns o other) (ct : t.Closed) :
    Steps (RefStep o) k (refInit A t) r ↔ Steps (RefStep other) k (refInit A t) r := by
  have swap := fun {fs : List Frame} => a.trace_iff (fs := fs) (u := r) ct (.nil (s := refInit A t))
  constructor <;> intro pre <;> obtain ⟨fs,run,rfl⟩ := pre.labels
  · exact (swap.mp run).steps
  · exact (swap.mpr run).steps

theorem AgreeOnRuns.symm (a : AgreeOnRuns o other) : AgreeOnRuns other o :=
  fun ct pre p n live => (a ct ((a.steps_iff ct).mpr pre) p n live).symm

private theorem halt (stop : Terminal (RefStep o) r) (other : Oracle) : Terminal (RefStep other) r :=
  (ref_terminal_iff other r).mpr ((ref_terminal_iff o r).mp stop)

private theorem adequate (a : AgreeOnRuns o other) (base : ReferenceAdequate meaning o obs) :
    ReferenceAdequate meaning other obs where
  answers := fun ct pre live => (a ct ((a.steps_iff ct).mpr pre) _ _ live) ▸ base.answers ct ((a.steps_iff ct).mpr pre) live
  initialWF := base.initialWF
  sound := fun ct path stop => base.sound ct ((a.steps_iff ct).mpr path) (halt stop o)
  frozenComplete := by
    intro t v ct nf
    obtain ⟨k,r,path,stop,read⟩ := base.frozenComplete ct nf
    exact ⟨k,r,(a.steps_iff ct).mp path,halt stop other,read⟩

private def Reached (o : Oracle) (r : RefState) : Prop :=
  ∃ A t k, t.Closed ∧ Steps (RefStep o) k (refInit A t) r

private theorem Reached.snoc (h : Reached o r) (e : RefFire o r f u) : Reached o u := by
  obtain ⟨A,t,k,ct,path⟩ := h
  exact ⟨A,t,k+1,ct,path.snoc ⟨_,e⟩⟩

private theorem Reached.same (h : Reached o r) (a : AgreeOnRuns o other) :
    RefFire o r f u ↔ RefFire other r f u := by
  obtain ⟨_,_,_,ct,pre⟩ := h
  exact ⟨fun e => fire e _ (fun p n live => (a ct pre p n live).symm),fun e => fire e _ (a ct pre)⟩

private def refinement (a : AgreeOnRuns o other) (sim : Refinement o B read obs) :
    Refinement other B read obs where
  enabled := sim.enabled
  wiring := sim.wiring
  related r g := sim.related r g ∧ Reached o r
  corresponds := sim.corresponds
  initial A t ct := ⟨sim.initial A t ct,A,t,0,ct,.nil⟩
  forward := by
    rintro r g c h ⟨rel,pre⟩ step
    rcases sim.forward rel step with silent | ⟨f,u,paid,site,e,after⟩
    · exact .inl ⟨silent.1,silent.2,pre⟩
    · exact .inr ⟨f,u,paid,site,(pre.same a).mp e,after,pre.snoc e⟩
  replay := by
    rintro r f u g ⟨rel,pre⟩ otherEdge
    have edge := (pre.same a).mpr otherEdge
    obtain ⟨cs,m,c,h,path,silent,mid,step,paid,site,after⟩ := sim.replay rel edge
    exact ⟨cs,m,c,h,path,silent,⟨mid,pre⟩,step,paid,site,after,pre.snoc edge⟩
  finish := by
    rintro r g ⟨rel,pre⟩ stop
    obtain ⟨cs,h,path,silent,after,done_⟩ := sim.finish rel (halt stop o)
    exact ⟨cs,h,path,silent,⟨after,pre⟩,done_⟩
  observe := fun h => sim.observe h.1
  diamond := sim.diamond

private theorem transfer (a : AgreeOnRuns o other) (met : MeetsSpec meaning o B I read F obs) :
    MeetsSpec meaning other B I read F obs := by
  obtain ⟨base,cost,sim,graphs,sites⟩ := met
  refine ⟨adequate a base,?_,refinement a sim,fun _ _ h => graphs _ _ h.1,sites⟩
  intro A t ct u r cs h pre stop path done_
  exact cost A t ct u r cs h ((a.steps_iff ct).mpr pre) (halt stop o) path done_

/-- Exact frames preserve the budget's reference count, including garbage;
    the interpretation, local machine, observer and cost function are fixed. -/
theorem AgreeOnRuns.meets_iff (a : AgreeOnRuns o other) :
    MeetsSpec meaning o B I read F obs ↔ MeetsSpec meaning other B I read F obs :=
  ⟨transfer a,transfer a.symm⟩

theorem meets_iff (a : Agree o other) :
    MeetsSpec meaning o B I read F obs ↔ MeetsSpec meaning other B I read F obs :=
  AgreeOnRuns.meets_iff (fun ct pre => a ct pre)

end S8S10.OracleTransport
