import S8S10.FrozenDiscardComponentsIso
import S8S10.DisjointNativeReductionTrace

namespace S8S10.DiscardedScheduleProjection

open Schedule (Trace Terminal)
open DisjointNativeReduction (ComponentStep Components)
open PortOrigin.SourceBranchMerge (Interleave)
open FrozenHeadBeta (afterBeta)

/-- The local trace fixes an answer at each of its own time indices. Outside this
    finite replay the oracle defaults to false. -/
def wordOracle (start : Nat) (word : List Action) : Oracle := fun r _ _ =>
  (word[r.past.length-start]?.bind Action.pairing).getD false

private theorem pair_decision (a b : Tag) (bit : Bool) :
    actionOf a b ((actionOf a b bit).pairing.getD false) = actionOf a b bit ∧
    nativeRhs ((actionOf a b bit).pairing.getD false) a b = nativeRhs bit a b := by
  by_cases fan : a = .dupPos ∧ b = .dupNeg
  · obtain ⟨rfl,rfl⟩ := fan
    simp [actionOf]
  · cases bit with
    | false => simp [actionOf,fan]
    | true => simp [actionOf,fan,oracle_irrelevant_off_fans a b fan]

/-- Realize each projected contraction on the current concrete representative, making
    a single oracle agree with the decisions recorded throughout the projected word. -/
private theorem run_word {start : Nat} (path : Trace ComponentStep xs G H) (seen : List Action)
    (word : all = seen ++ xs) (clock : r.past.length = start + seen.length)
    (repr : graphOf r.net = G) (wf : r.net.WellFormed nativeSignature bd) :
    ∃ fs z, Trace (RefFire (wordOracle start all)) fs r z ∧ fs.map Frame.action = xs ∧ graphOf z.net = H := by
  induction path generalizing r seen with
  | nil => exact ⟨[],r,.nil,rfl,repr⟩
  | @cons G c J xs H edge _ ih =>
    cases edge with
    | @fire g i j a b bit rhs live rule =>
      obtain ⟨p,n,actual,_,endEq⟩ := FrozenResidualTransfer.relocate repr.symm (.of_wellFormed wf)
        (.of_wellFormed (nativeRhs_valid _ _ _ _ rule)) live
      let c := actionOf a b bit
      have index : r.past.length - start = seen.length := by omega
      have read : wordOracle start all r p n = c.pairing.getD false := by
        simp [wordOracle,index,word,c]
      have chosen : nativeRhs (wordOracle start all r p n) a b = some rhs := by
        rw [read,(pair_decision a b bit).2,rule]
      let o := wordOracle start all
      let f := frameOf o r p n a b
      let s : RefState := ⟨contract nativeSignature r.net p n a b rhs,f :: r.past⟩
      have fire : RefFire o r f s := .fire actual chosen
      have action : f.action = c := by
        change actionOf a b (wordOracle start all r p n) = c
        exact read ▸ (pair_decision a b bit).1
      obtain ⟨fs,z,tail,actions,end_⟩ := ih (r := s) (seen ++ [c])
        (by simpa only [List.append_assoc,List.singleton_append] using word)
        (by simp [s,clock,Nat.add_assoc]) endEq (fire.wellFormed wf)
      exact ⟨_ :: _,z,.cons fire tail,by simp only [List.map_cons,action,actions,c],end_⟩

theorem realize (path : Trace ComponentStep xs (graphOf r.net) G) (wf : r.net.WellFormed nativeSignature bd) :
    ∃ fs z, Trace (RefFire (wordOracle r.past.length xs)) fs r z ∧
      fs.map Frame.action = xs ∧ graphOf z.net = G :=
  run_word path [] rfl (by simp) rfl wf

private theorem initial_only (cx : x.Closed) : ErasureRegion.OnlyErasing (FrozenGarbage.startErase x).net :=
  fun _ _ _ _ live => .inr (FrozenGarbage.active_eraser cx live).2

private theorem eraser_trace (run : Trace (RefFire p) fs r v) (wf : r.net.WellFormed nativeSignature [])
    (only : ErasureRegion.OnlyErasing r.net) (q : Oracle) :
    Trace (RefFire q) fs r v ∧ ∀ f ∈ fs, f.action.positive = .eraPos ∨ f.action.negative = .eraNeg := by
  induction run with
  | nil => exact ⟨.nil,by simp⟩
  | cons step _ ih =>
    obtain ⟨tail,events⟩ := ih (step.wellFormed wf) (ErasureRegion.preserve wf only step)
    have (f : Frame) {r s} (fire : RefFire p r f s) (only : ErasureRegion.OnlyErasing r.net) :
        (f.action.positive = .eraPos ∨ f.action.negative = .eraNeg) ∧ f.action.pairing = none := by
      cases fire with
      | fire live rule =>
        rcases only _ _ _ _ live with h|h <;> subst_vars <;> simp [frameOf,actionOf]
    obtain ⟨erase,plain⟩ := this _ step only
    exact ⟨.cons (FixedReference.switch_nonfan step plain q) tail,fun f m =>
      (List.mem_cons.mp m).elim (fun eq => eq ▸ erase) (events f)⟩

/-- Two actual runs in isolation and the presentation of their components inside
    the last whole net. Trace multiplicities are retained in the interleaving. -/
structure Projection (o : Oracle) (b x : Term) (fs : List Frame) (r : RefState) where
  bodyOracle : Oracle
  deadFrames : List Frame
  bodyFrames : List Frame
  dead : RefState
  body : RefState
  deadTrace : Trace (RefFire o) deadFrames (FrozenGarbage.startErase x) dead
  bodyTrace : Trace (RefFire bodyOracle) bodyFrames (refInit allLAPP b) body
  interleave : Interleave (deadFrames.map Frame.action) (bodyFrames.map Frame.action) (fs.map Frame.action)
  components : Components (graphOf dead.net) (graphOf body.net) (graphOf r.net)
  erasers : ∀ f ∈ deadFrames, f.action.positive = .eraPos ∨ f.action.negative = .eraNeg
  balance : dead.net.wires.length + deadFrames.length = (FrozenGarbage.net x).wires.length

theorem Projection.deadBound (v : Projection o b x fs r) : v.deadFrames.length ≤ (FrozenGarbage.net x).wires.length := by
  have := v.balance
  omega

/-- Each ambient interaction is charged to exactly one of the component traces. -/
theorem Projection.totalLength (v : Projection o b x fs r) : fs.length = v.deadFrames.length + v.bodyFrames.length := by
  simpa using v.interleave.perm.length_eq.symm

/-- Every finite post-beta prefix of the actual frozen discard has two concrete
    projected schedules. No normalization hypothesis on either source is needed. -/
theorem «prefix» (cb : b.Closed) (cx : x.Closed) (path : Trace (RefFire o) fs (afterBeta b x) r) :
    Nonempty (Projection o b x fs r) := by
  obtain ⟨dead,body,whole,apart,d,b,dd,db⟩ := PortOrigin.FrozenDiscardComponents.components cb cx
  have start : Components (graphOf (FrozenGarbage.net x)) (graphOf (compileRoot allLAPP _))
      (graphOf (afterBeta _ x).net) := ⟨dead,body,apart,dd,db,d,b,whole.symm⟩
  obtain ⟨ds,bs,u,v,dt,bt,schedule,finish⟩ := DisjointNativeReduction.project start path
  obtain ⟨df,s,ed,da,endD⟩ := realize (r := FrozenGarbage.startErase x) dt (FrozenGarbage.wellFormed cx)
  obtain ⟨bf,z,eb,ba,endB⟩ := realize (r := refInit allLAPP _) bt (compileRoot_wellFormed _ _ cb)
  obtain ⟨erased,erasers⟩ := eraser_trace ed (FrozenGarbage.wellFormed cx) (initial_only cx) o
  exact ⟨⟨_,df,bf,s,z,erased,eb,da ▸ ba ▸ schedule,endD ▸ endB ▸ finish,erasers,
    ErasureRegion.wire_balance (FrozenGarbage.wellFormed cx) (initial_only cx) erased.steps⟩⟩

private theorem quiet_iso {g h : Net Tag} (same : graphOf g = graphOf h)
    (quiet : NoActivePair nativeSignature g) : NoActivePair nativeSignature h := by
  intro i j a b live
  have exists_ : GraphHasActive nativeSignature (fun _ _ => True) (graphOf h) :=
    ⟨i,j,a,b,live,trivial⟩
  rw [← same] at exists_
  obtain ⟨p,n,c,d,found,_⟩ := exists_
  exact quiet _ _ _ _ found

/-- Whole-graph termination gives two individual terminal nets. This is independent
    of the oracle used to test termination of a native component. -/
private theorem quiet_components {g h z : Net Tag}
    (parts : Components (graphOf g) (graphOf h) (graphOf z)) (stuck : NoActivePair nativeSignature z) :
    NoActivePair nativeSignature g ∧ NoActivePair nativeSignature h := by
  obtain ⟨u,v,sep,du,dv,gu,hv,full⟩ := parts
  have quiet := quiet_iso full.symm stuck
  exact ⟨quiet_iso gu (fun i j a b p => quiet i j a b ((DisjointNativeReduction.active_beside sep du dv).mpr (.inl p))),
    quiet_iso hv (fun i j a b p => quiet i j a b ((DisjointNativeReduction.active_beside sep du dv).mpr (.inr p)))⟩

/-- At every ambient whole-net halt the complete cleanup cost has been paid.
    The terminal graph is the terminal graph of the independently replayed body. -/
theorem halt (cb : b.Closed) (cx : x.Closed) (path : Trace (RefFire o) fs (afterBeta b x) r)
    (stop : Terminal (RefStep o) r) : ∃ v : Projection o b x fs r,
      v.dead.net = ⟨[],[]⟩ ∧ v.deadFrames.length = (FrozenGarbage.net x).wires.length ∧
      Terminal (RefStep v.bodyOracle) v.body ∧ graphOf r.net = graphOf v.body.net := by
  obtain ⟨v⟩ := «prefix» cb cx path
  obtain ⟨deadStop,bodyStop⟩ := quiet_components v.components ((ref_terminal_iff o r).mp stop)
  have deadHalt := (ref_terminal_iff o v.dead).mpr deadStop
  obtain ⟨z,_,same,empty,_,_⟩ := (FrozenGarbage.cleanup cx o).2 _ (.finite v.deadTrace.steps deadHalt)
  have ze : v.dead = z := (Prod.mk.inj (Option.some.inj same)).2
  have erased : v.dead.net = ⟨[],[]⟩ := ze ▸ empty
  refine ⟨v,erased,by simpa [erased] using v.balance,(ref_terminal_iff _ _).mpr bodyStop,?_⟩
  obtain ⟨dg,bg,sep,dd,bd,de,be,whole⟩ := v.components
  have wf := reference_compiled_wellFormed (PortOrigin.FrozenDiscardComponents.closedSource cb cx)
    (FrozenHeadBeta.trace o (PortOrigin.FrozenDiscardComponents.closedSource cb cx)).1.steps
  have finalWF := reference_wellFormed path.steps wf
  obtain ⟨es,last,tail,cleared,_⟩ := DisjointNativeReduction.clear_trace o
    (path := Trace.nil (E := RefFire o) (s := v.dead)) (by simp) erased bd finalWF
    ⟨dg,sep,dd,de,whole⟩
  have sameState : ∀ {y es}, Trace (RefFire o) es r y → y = r := by
    intro y es run
    cases run with
    | nil => rfl
    | cons step _ => exact False.elim (stop _ ⟨_,step⟩)
  exact (congrArg (fun s : RefState => graphOf s.net) (sameState tail).symm).trans (cleared.trans be)

end S8S10.DiscardedScheduleProjection
