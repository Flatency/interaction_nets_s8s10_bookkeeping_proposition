import S8S10.NativeKeyedInputFanHistory
import S8S10.NativeKeyedSyntaxFrontier

/-! Negative input-producer preservation is a birth condition, not a
beta-only condition. Structural, erasure, demand and ANN steps may be
interleaved when their actual native patch does not create DUP-. -/
namespace S8S10.PortOrigin.NativeKeyedBirthFreeHistory
open NativeKeyedInputFanHistory (InputFans)
open NativeRetainedFanNames (record labelKey)

def NoNegativeBirth (f : Frame) : Prop :=
  ((nativeRhs (f.action.pairing.getD false)
    f.action.positive f.action.negative).getD default).nodes.all (fun node => node.2 != .dupNeg) = true

theorem preserve (old : InputFans r) (step : RefFire o r f s)
    (noBirth : NoNegativeBirth f) : InputFans s := by
  cases step with
  | @fire p n a b rhs live selected =>
    have none : ∀ m, (m,.dupNeg) ∉ rhs.nodes := by
      intro m born
      unfold NoNegativeBirth at noBirth
      change ((nativeRhs ((actionOf a b (o r p n)).pairing.getD false) a b).getD default).nodes.all _ = true at noBirth
      rw [Lineage.actual_patch,selected] at noBirth
      have bad := (List.all_eq_true.mp noBirth) (m,.dupNeg) born
      cases bad
    intro v node
    rcases FanExchangeGraph.contract_member.mp node with ⟨was,hp,hn⟩|⟨slot,born,_⟩
    · obtain ⟨name,found⟩ := old v was
      exact ⟨name,(NativeResidualBetaGarbage.record_survives (.fire live selected) was hp hn).trans found⟩
    · exact (none slot born).elim

theorem trace (old : InputFans r) (run : Schedule.Trace (RefFire o) fs r s)
    (noBirth : ∀ f ∈ fs, NoNegativeBirth f) : InputFans s := by
  induction run with
  | nil => exact old
  | cons one tail ih => exact ih (preserve old one (noBirth _ (.head _))) (fun f h => noBirth f (.tail _ h))

theorem compiled (closed : source.Closed) (run : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (noBirth : ∀ f ∈ fs, NoNegativeBirth f) : InputFans r :=
  trace (NativeKeyedInputFanHistory.initial o closed) run noBirth

/-- The exact old native patch may be inspected from its framed action.
This is a proof-side criterion; it adds no tag or runtime metadata. -/
theorem beta_birth_free (beta : f.action = ⟨.lam,.app,none⟩) : NoNegativeBirth f := by
  unfold NoNegativeBirth
  rw [beta]
  decide +kernel

theorem ann_birth_free (ann : f.action = ⟨.dupPos,.dupNeg,some true⟩) : NoNegativeBirth f := by
  unfold NoNegativeBirth
  rw [ann]
  decide +kernel

theorem erasure_birth_free (pos : f.action.positive.principal = .pos)
    (neg : f.action.negative.principal = .neg)
    (era : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg) : NoNegativeBirth f := by
  rcases f with ⟨before,i,j,⟨a,b,c⟩⟩
  have table : ∀ bit, (a.principal = .pos) → (b.principal = .neg) →
      (a = .eraPos ∨ b = .eraNeg) →
      ((nativeRhs bit a b).getD default).nodes.all (fun node => node.2 != .dupNeg) = true := by
    intro bit hp hn er
    cases a <;> cases b <;> cases bit <;> first | decide +kernel | (exfalso; simp_all [Tag.principal])
  exact table (c.getD false) pos neg era

/-- Mixed actual prefixes are allowed before the selected copy.  The
condition is exactly that the framed history has produced no negative
fan. No favored dispatch, metadata update, or projected schedule is
substituted for the actual edges. -/
theorem mixed_frontier (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (noBirth : ∀ f ∈ fs, NoNegativeBirth f)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some name)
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
    NativeKeyedUseFrontier.Residual s.net (labelKey s) i j fuel [] ctx (.pin 0) :=
  NativeKeyedSyntaxFrontier.frontier_of_inputs closed pre (compiled closed pre noBirth)
    step rule request app outerBody use away live old syntaxAt

/-- Shallow finite structural evidence that covers the old caller paths.
At a selected APP, the contents are the physical SyntaxAt certificate;
evaluation cannot replace that field with a read of the reduced net. -/
def BoundedSites [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat) :
    Nat → List Nat → FanContext.Context K →
    Endpoint → Prop
  | 0,_,_,_ => False
  | k+1,env,ctx,e =>
    if Readback.mate g e = some (.port j 2) then
      ∃ w, Compiler.SyntaxAt g (i::env) (.port i 2) w
    else
      let (v,next) := NativeBalancedFanRead.rawMove g key e ctx
      match v with
      | .abstraction n => BoundedSites g key i j k (n::env) next (.port n 2)
      | .application f a => BoundedSites g key i j k env next f ∧ BoundedSites g key i j k env next a
      | .follow q => BoundedSites g key i j k env next q
      | _ => True

theorem BoundedSites.provides [DecidableEq K] {key : Nat → Tag → K}
    (path : NativeKeyedSyntaxFrontier.BeforeSelection g key j env ctx e targetEnv targetCtx target)
    (selected : Readback.mate g target = some (.port j 2))
    (whole : BoundedSites g key i j fuel env ctx e) :
    ∃ w, Compiler.SyntaxAt g (i::targetEnv) (.port i 2) w := by
  induction path generalizing fuel with
  | here => cases fuel <;> simp_all only [BoundedSites,if_pos]
  | lam outer step rest ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [BoundedSites,if_neg outer,step] at whole
      exact ih selected whole
  | fn outer step rest ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [BoundedSites,if_neg outer,step] at whole
      exact ih selected whole.1
  | arg outer step rest ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [BoundedSites,if_neg outer,step] at whole
      exact ih selected whole.2
  | follow outer step rest ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [BoundedSites,if_neg outer,step] at whole
      exact ih selected whole

end S8S10.PortOrigin.NativeKeyedBirthFreeHistory
