import S8S10.RepeatedIdentityCoverage
import S8S10.RepeatedNextAllSchedules

namespace S8S10.PortOrigin.RepeatedSourceCrossing

open Schedule (Steps Trace)
open RepeatedTrace (initial)
open RepeatedCoverageFrontier (closed)
open FrontCopyFanHistory (compareRequests)
open GroupedReferenceProjection (charge)
open RepeatedIdentityCoverage (lookup)
open FanJointWitness (Cells)
open SourcePrefixReplay (completeWith)

/-- Two ways to obtain the actual four auxiliary-port lists from marked
    lambda syntax. The indexed proposition mentions no pairing decision. -/
inductive Reads (r : RefState) (p n : Nat) : Cells → Prop
  | atSource (script : List Source.Addr) (bound : script.length ≤ 1)
      (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial RepeatedSource.source) script = some s) :
      Reads r p n (FanJointWitness.cells r p n s)
  | afterCopy (script : List Source.Addr) (bound : script.length ≤ 1)
      (found : GeneralIdentityBindings.locate r p n = some d)
      (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial RepeatedSource.source) script = some s)
      (w : GeneralIdentityBindings.Window d s cut) (fire : FiniteSourceHistory.step s cut = some u) :
      Reads r p n (w.cell u)

/-- Any reported table has a finite source witness. Inspect the table
    separately to determine which native patch preserves its bindings. -/
theorem table (pre : Steps (RefStep compareRequests) k initial r)
    (hit : lookup 1 r p n = some bit) :
    ∃ rows, Reads r p n rows ∧ BindingChoice.select rows = some bit := by
  have src := RefState.source_of_steps (A := RepeatedTrace.placement) closed pre
  cases old : FanBindingSearch.answer r p n 1 with
  | some b =>
    have same : b = bit := Option.some.inj (by simpa [lookup,old] using hit)
    obtain ⟨xs,bound,seen⟩ := FanBindingSearch.answer_iff.mp old
    obtain ⟨s,legal,_⟩ := (FanBindingSearch.witness_iff src).mp seen
    exact ⟨_,.atSource xs bound legal,FanJointWitness.select_cells.trans
      (((FanBindingPrefix.probe_iff src legal).mpr seen).trans (congrArg some same))⟩
  | none =>
    have newHit : GeneralIdentityBindings.answer r p n 1 = some bit := by simpa [lookup,old] using hit
    obtain ⟨xs,d,s,cut,w,u,bound,found,legal,_,fire,_,_,_,selected,_⟩ :=
      GeneralIdentityBindings.readback (A := RepeatedTrace.placement) closed pre newHit
    exact ⟨_,.afterCopy xs bound found legal w fire,selected⟩

/-- A reference reading each fan from source syntax replays the very same
    charged frames. Its default is unobservable on these prefixes. -/
theorem replay (pre : Steps (RefStep compareRequests) k initial r)
    (path : Trace (RefFire compareRequests) fs r u) (fallback : Oracle) :
    Trace (RefFire (completeWith (lookup 1) fallback)) fs r u := by
  apply OracleTransport.trace path pre
  intro j s reached p n live
  simp [completeWith,RepeatedIdentityCoverage.covered reached live]

attribute [local irreducible] RepeatedAllScheduleContacts.producer RepeatedAllScheduleContacts.donor

private abbrev firstTree := (RepeatedAllScheduleContacts.producer 0).1

/-- The original COMM consumes a specific named principal, regardless of
    its position in this trace. Follow consumption through the actual suffix. -/
private theorem used_first (path : Trace (RefFire compareRequests) fs r u)
    (pre : Steps (RefStep compareRequests) k initial r)
    (comm : ∃ f ∈ fs, f.action.pairing = some false) :
    ProducerLinearity.Used u.initialNet u.past firstTree := by
  induction path generalizing k with
  | nil => obtain ⟨_,no,_⟩ := comm; contradiction
  | @cons r f v fs u edge tail ih =>
    obtain ⟨e,mem,bit⟩ := comm
    rcases List.mem_cons.mp mem with rfl | later
    · have touch : ProducerLinearity.Touches r.initialNet r.past e firstTree := by
        
        cases edge with
        | @fire i j a b rhs active rule =>
          by_cases both : a = .dupPos ∧ b = .dupNeg
          · obtain ⟨rfl,rfl⟩ := both
            have actual : compareRequests r i j = false := by simpa [frameOf,actionOf] using bit
            obtain ⟨idx,key,site⟩ := RepeatedAllScheduleContacts.live_class pre active
            have kind := RepeatedAllScheduleContacts.decision pre active site
            have zero : idx = 0 := by simpa [actual] using kind.symm
            subst idx
            exact Or.inl (ProducerBindingTransport.key_iff.mp key).1
          · simp [frameOf,actionOf,both] at bit
      have hv : v.past = e :: r.past := by cases edge; rfl
      have gu : u.initialNet = r.initialNet :=
        (RefState.initialNet_steps tail.steps).trans edge.initialNet_eq
      rw [gu,FixedReference.past_of_trace tail,hv]
      exact ProducerLinearity.used_append (show ProducerLinearity.Used r.initialNet (e :: r.past) firstTree from Or.inl touch) _
    · exact ih (pre.snoc ⟨_,edge⟩) ⟨e,later,bit⟩

/-- A live pair cannot reuse the principal already consumed by the first COMM. -/
theorem after_first_not_original (path : Trace (RefFire compareRequests) fs initial r)
    (comm : ∃ f ∈ fs, f.action.pairing = some false)
    (hit : RepeatedAllScheduleContacts.classify r p n = some i) : i ≠ 0 := by
  rintro rfl
  have pair := RepeatedAllScheduleContacts.classify_iff.mp hit
  exact ProducerLinearity.fresh (ProducerBindingTransport.key_iff.mp pair).1 (used_first path .nil comm)

/-- Recover the diagonal table before firing. After the original positive
    principal was consumed, freshness rules out its class appearing again.
    The remaining source cases read either the copied frozen operand or
    the two binders belonging to one actual identity spread. -/
theorem after_first (path : Trace (RefFire compareRequests) fs initial r)
    (comm : ∃ f ∈ fs, f.action.pairing = some false) (live : HistoryOracle.LiveFan r p n) :
    ∃ rows, Reads r p n rows ∧ BindingChoice.select rows = some true := by
  have pre := path.steps
  obtain ⟨i,key,site⟩ := RepeatedAllScheduleContacts.live_class pre live
  have nz := after_first_not_original path comm site
  by_cases grid : i.val < 3
  · have choices : i = 1 ∨ i = 2 := by
      have h : i.val ≠ 0 := fun z => nz (Fin.ext z)
      have v : i.val = 1 ∨ i.val = 2 := by omega
      exact v.imp Fin.ext Fin.ext
    obtain ⟨d,found,cells⟩ := RepeatedAllScheduleContacts.grid_wires pre live site choices
    have selected := FrozenFanContact.choice (fun i j => by rw [cells i j]; rfl)
    refine ⟨_,.atSource [] (by decide) rfl,?_⟩
    simpa only [FanJointWitness.cells,FrozenFanContact.exclusive found,found] using selected
  · have hit := RepeatedIdentityCoverage.query pre live site (by omega)
    have src := RefState.source_of_steps (A := RepeatedTrace.placement) closed pre
    obtain ⟨⟨d,s,cut,found,legal,⟨w⟩⟩,_⟩ := (GeneralIdentityBindings.query_iff src).mp hit
    obtain ⟨u,fire⟩ := CompiledForkBeta.step_here w.redex
    have bound : (RepeatedIdentityCoverage.script i).length ≤ 1 := by
      by_cases h : i = 3 <;> simp [RepeatedIdentityCoverage.script,h]
    exact ⟨_,.afterCopy _ bound found legal w fire,GeneralIdentityBindings.select w fire⟩

/-- Start from a physical prefix that already contains COMM. At its next
    fan firing, the four source routes force ANN. Continue from that same
    fired state under any finite physical schedule and any oracle default. -/
theorem next (before : Trace (Fire FrontCopyMachine.machine) cs
    (graphOf (GroupedRequestMachine.init RepeatedTrace.placement RepeatedSource.source)) g)
    (comm : ∃ cost ∈ cs, cost.commit.bind Action.pairing = some false)
    (edge : Fire FrontCopyMachine.machine g c h)
    (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ fs r f u rows, Trace (RefFire compareRequests) fs initial r ∧ cs = fs.map charge ∧
      graphOf (FrontCopyReplay.decode r) = g ∧ RefFire compareRequests r f u ∧
      c = charge f ∧ graphOf (FrontCopyReplay.decode u) = h ∧ f.action.pairing = some true ∧
      Reads r f.positiveId f.negativeId rows ∧
      (∀ i j, (rows i j).isSome = true) ∧
      (∀ d, PreservesBinding (BindingChoice.binding rows) d ↔ d = true) ∧
      ∀ {ds target}, Trace (Fire FrontCopyMachine.machine) ds h target →
        ∃ hs z, ds = hs.map charge ∧
          (∀ fallback, Trace (RefFire (completeWith (lookup 1) fallback)) (fs ++ f :: hs) initial z) ∧
          (∀ fuel, FrontCopyTerminal.atFuel z fuel = GroupedKeyedObservation.atFuel target fuel) ∧
          ∀ term, FrontCopyTerminal.fanObservation.denotes z term ↔ RetainedRoot.physical target term := by
  obtain ⟨fs,r,path,paid,here,f,u,native,cost,after_,ann,_,_⟩ :=
    RepeatedNextAllSchedules.scheduled before comm edge fan
  have live := SourcePrefixReplay.fan_active native ann
  obtain ⟨c₀,mem,bit⟩ := comm
  obtain ⟨f₀,mf,rfl⟩ := List.mem_map.mp (paid ▸ mem)
  obtain ⟨rows,read,selected⟩ := after_first path ⟨f₀,mf,bit⟩ live
  have ⟨allCells,onlyAnn⟩ := (BindingChoice.select_eq_some_iff ..).mp selected
  refine ⟨fs,r,f,u,rows,path,paid,here,native,cost,after_,ann,read,allCells,onlyAnn,?_⟩
  intro ds target tail
  obtain ⟨hs,z,rest,charges,_,fuel,root⟩ := FrontCopyPrefixRead.lift (A := RepeatedTrace.placement)
    closed (path.steps.snoc ⟨_,native⟩) (after_.symm ▸ tail)
  exact ⟨hs,z,charges,replay .nil (path.append (.cons native rest)),fuel,root⟩

end S8S10.PortOrigin.RepeatedSourceCrossing
