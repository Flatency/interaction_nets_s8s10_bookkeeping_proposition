import S8S10.NativeKeyedProtectedInput
import S8S10.NativeKeyedLappCopy

/-! Moving the chosen negative request preserves its uniqueness whenever
the actual patch contains at most one negative node. -/
namespace S8S10.PortOrigin.NativeKeyedProtectedFlow
open NativeKeyedProtectedInput (UniqueRequest DisjointStep)
open NativeRetainedFanNames (labelKey)
open LampingReadbackConstruction (ForkKey)
open Schedule (Trace)

def AtMostOneNegative (f : Frame) : Prop :=
  (((TotalProducerHistory.rhs f.action).getD default).nodes.filter
    (fun cell => cell.2 == .dupNeg)).length ≤ 1

theorem lam_single (h : f.action = ⟨.lam,.dupNeg,none⟩) : AtMostOneNegative f := by
  unfold AtMostOneNegative
  rw [h]
  decide +kernel

theorem demand_single (h : f.action = ⟨.nfrcPos,.dupNeg,none⟩) : AtMostOneNegative f := by
  unfold AtMostOneNegative
  rw [h]
  decide +kernel

theorem frozen_not_single (h : f.action = ⟨.lapp,.dupNeg,none⟩) : ¬ AtMostOneNegative f := by
  unfold AtMostOneNegative
  rw [h]
  decide +kernel

/-- The frozen-copy boundary is semantic, not just a conservative
counting guard. Both actual new negative nodes inherit the same old
decoded request key, so uniqueness genuinely fails on the full net. -/
theorem frozen_splits_key (edge : RefFire o r f s)
    (rule : f.action.positive = .lapp ∧ f.action.negative = .dupNeg)
    (records : NativeKeyedFanControl.Recorded r)
    (matched : labelKey r f.negativeId .dupNeg = some name) :
    ¬ UniqueRequest s name := by
  have keys := NativeKeyedLappCopy.front_keys edge rule records
  have resident (b : Bool) : (f.before.nextId+(2+b.toNat),Tag.dupNeg) ∈ s.net.nodes := by
    cases edge with
    | @fire p n pos neg rhs pair selected =>
      obtain ⟨rfl,rfl⟩ := rule
      rw [FrozenCopyRead.native_patch] at selected
      cases selected
      apply FanExchangeGraph.contract_member.mpr
      exact .inr ⟨2+b.toNat,by cases b <;> decide,rfl⟩
  intro unique
  have eq := unique (resident false) (resident true)
    ((keys false).trans matched) ((keys true).trans matched)
  change f.before.nextId+2 = f.before.nextId+3 at eq
  omega

private theorem one_slot {rhs : Net Tag} (tail : (rhs.nodes.filter (fun x => x.2 == .dupNeg)).length ≤ 1)
    (left : (i,.dupNeg) ∈ rhs.nodes) (right : (j,.dupNeg) ∈ rhs.nodes) : i = j := by
  let xs := rhs.nodes.filter (fun x => x.2 == .dupNeg)
  have left' : (i,.dupNeg) ∈ xs := List.mem_filter.mpr ⟨left,rfl⟩
  have right' : (j,.dupNeg) ∈ xs := List.mem_filter.mpr ⟨right,rfl⟩
  have positive := List.length_pos_of_mem left'
  have len : xs.length = 1 := by change xs.length ≤ 1 at tail; omega
  obtain ⟨x,one⟩ := List.length_eq_one_iff.mp len
  rw [one,List.mem_singleton] at left' right'
  exact congrArg Prod.fst (left'.trans right'.symm)

/-- The old protected negative request is consumed, so any remaining
matching negative is newborn. Count the actual negative birth slots. -/
theorem reallocate (old : UniqueRequest r name) (edge : RefFire o r f s)
    (consume : f.action.negative = .dupNeg)
    (matched : labelKey r f.negativeId .dupNeg = some name)
    (single : AtMostOneNegative f) : UniqueRequest s name := by
  cases edge with
  | @fire p n a b rhs live selected =>
    obtain rfl := consume
    have count : (rhs.nodes.filter (fun cell => cell.2 == .dupNeg)).length ≤ 1 := by
      change (((nativeRhs ((actionOf a .dupNeg (o r p n)).pairing.getD false) a .dupNeg).getD default).nodes.filter
        (fun cell => cell.2 == .dupNeg)).length ≤ 1 at single
      rw [Lineage.actual_patch,selected] at single
      exact single
    have born {i} (node : (i,.dupNeg) ∈ (contract nativeSignature r.net p n a .dupNeg rhs).nodes)
        (found : labelKey ⟨contract nativeSignature r.net p n a .dupNeg rhs,
            frameOf o r p n a .dupNeg :: r.past⟩ i .dupNeg = some name) :
        ∃ slot, (slot,.dupNeg) ∈ rhs.nodes ∧ i = r.net.nextId+slot := by
      rcases FanExchangeGraph.contract_member.mp node with ⟨was,hp,hn⟩|⟨slot,mem,eq⟩
      · have back := NativeRetainedFanNames.labelKey_survives (o := o)
          (.fire live selected) was hp hn
        exact (hn (old was live.2.2.1 (back.symm.trans found) matched)).elim
      · exact ⟨slot,mem,eq⟩
    intro i j ni nj ki kj
    obtain ⟨x,aMem,rfl⟩ := born ni ki
    obtain ⟨y,bMem,rfl⟩ := born nj kj
    rw [one_slot count aMem bMem]

def Allowed (r : RefState) (f : Frame) (site : CompiledSiteNames.Name) : Prop :=
  DisjointStep r f (.input site) ∨
    (f.action.negative = .dupNeg ∧ labelKey r f.negativeId .dupNeg = some (.input site) ∧ AtMostOneNegative f)

inductive Flow (name : CompiledSiteNames.Name) : {fs : List Frame} → {r s : RefState} →
    Trace (RefFire o) fs r s → Prop where
  | nil : Flow name (.nil (s := r))
  | cons {edge : RefFire o r f u} {rest : Trace (RefFire o) fs u s}
      (allowed : Allowed r f name) (tail : Flow name rest) : Flow name (.cons edge rest)

theorem compiled (closed : source.Closed)
    (run : Trace (RefFire o) fs (refInit A source) s) (flow : Flow name run) :
    UniqueRequest s (.input name) := by
  have go {pf fs r s} (pre : Trace (RefFire o) pf (refInit A source) r)
      (segment : Trace (RefFire o) fs r s) (check : Flow name segment)
      (old : UniqueRequest r (.input name)) : UniqueRequest s (.input name) := by
    induction check generalizing pf with
    | nil => exact old
    | @cons r f u fs s edge rest allowed tail ih =>
      apply ih (pre.append (.cons edge .nil))
      rcases allowed with no | ⟨neg,active,patch⟩
      · exact NativeKeyedProtectedInput.preserve old
          (NativeKeyedFanControl.compiled_recorded closed pre.steps) edge no
      · exact reallocate old edge neg active patch
  have initial : UniqueRequest (refInit A source) (.input name) := by
    intro i j left right lkey rkey
    exact NativeKeyedProtectedInput.compiled closed
      (show Trace (RefFire o) [] (refInit A source) (refInit A source) from .nil)
      .nil left right lkey rkey
  intro i j left right lkey rkey
  exact go .nil run flow initial left right lkey rkey

/-- The same outermost syntax provider works when the protected negative
request moved in the actual history, as long as its uniqueness was
preserved by the admissible flow. -/
theorem frontier (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (flow : Flow input pre)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some (.input input))
    (app : (appId,.app) ∈ r.net.nodes)
    (outerBody : r.net.HasWire (.port f.positiveId 2) (.port appId 2))
    (use : r.net.HasWire (.port j 1) (.port f.positiveId 1))
    (away : (Endpoint.port j 1).away f.positiveId f.negativeId)
    (live : ActiveAt nativeSignature s.net i j .lam .app)
    (old : NativeBalancedFanRead.rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t)
    (syntaxAt : ∀ {env other q},
      NativeKeyedSyntaxFrontier.BeforeSelection s.net (labelKey s) j [] ctx (.pin 0) env other q →
      Readback.mate s.net q = some (.port j 2) →
      ∃ w, Compiler.SyntaxAt s.net (i::env) (.port i 2) w) :
    NativeKeyedUseFrontier.Residual s.net (labelKey s) i j fuel [] ctx (.pin 0) := by
  have unq : UniqueRequest r (.input input) := compiled closed pre flow
  have participant : (f.negativeId,.dupNeg) ∈ r.net.nodes := by
    cases step with
    | @fire p n pos neg rhs oldPair selected =>
      obtain rfl := rule.2
      exact oldPair.2.2.1
  have barrier := NativeKeyedInputFanHistory.app_fronts_of_sole closed pre step rule
    (fun _ node hit => unq node participant hit request) app outerBody
  exact NativeKeyedSyntaxFrontier.frontier_of_barrier closed pre step rule request
    barrier use away live old syntaxAt

end S8S10.PortOrigin.NativeKeyedProtectedFlow
