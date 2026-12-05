import S8S10.NativeLambdaReturnAncestry
import S8S10.MultiOwnerBodyReturn

namespace S8S10.PortOrigin.NativeReturnDescriptorWitness
open Schedule (Trace)
open SourceTableSemantics (Fires)
open NativeLambdaReturnAncestry
open NativeInputForkBridge (Untouched)
open PortOrigin.Trace (Move runScript)

/-- The existing CaptureBodyReturn source, written here to avoid importing
its heavy report/graph certificates. No term enumeration is used. -/
def obj : Term := .lam (.app (.var 0) (.lam (.app (.var 0) (.var 2))))
def payload : Term := .app (.lam (.app (.var 0) (.var 0))) obj
def term : Term := .lam (.app (.app (.var 0) payload) (.app (.lam (.var 0)) (.var 0)))
def seed := refInit (fun _ => true) term
def moves : List Move := [⟨1,0,.lam,.nfrcNeg⟩,⟨17,14,.nfrcPos,.dupNeg⟩,
  ⟨20,15,.nfrcPos,.dupNeg⟩,⟨19,3,.nfrcPos,.app⟩,⟨27,2,.nfrcPos,.app⟩,
  ⟨30,18,.nfrcPos,.nfrcNeg⟩,⟨5,4,.lam,.app⟩]
def before := runScript seed moves
def born := (Move.mk 8 7 .lam .dupNeg).fire before
def middle := (Move.mk 30 6 .lam .app).fire born
def site := (Move.mk 32 9 .dupPos .app).fire middle
def lamFrame := frameOf (fun _ _ _ => false) before 8 7 .lam .dupNeg
def betaFrame := frameOf (fun _ _ _ => false) born 30 6 .lam .app
def appFrame := frameOf (fun _ _ _ => false) middle 32 9 .dupPos .app
def frames := before.past.reverse

theorem closed : term.Closed := by simp [term,payload,obj,Term.Closed,Term.Scoped]

private theorem native_prefix (o : Oracle) : Trace (RefFire o) frames seed before := by
  have steps := PortOrigin.Trace.script_reachable o seed moves (by decide +kernel)
  obtain ⟨fs,path,_⟩ := steps.labels
  have log : before.past = fs.reverse := by simpa [seed,refInit] using FixedReference.past_of_trace path
  have same : frames = fs := by simp [frames,log]
  exact same.symm ▸ path

private theorem public_plain (run : Trace (RefFire o) fs r u)
    (plain : ∀ f ∈ fs, f.action.pairing = none) : Trace (Fires R term) fs r u := by
  induction run with
  | nil => exact .nil
  | cons fire _ ih =>
    refine .cons (SourceTableSemantics.of_justified fire ?_) (ih (fun f mem => plain f (.tail _ mem)))
    intro b bit
    rw [plain _ (.head _)] at bit
    cases bit

theorem initial_prefix : Trace (Fires R term) frames seed before := by
  apply public_plain (native_prefix (fun _ _ _ => false))
  have checked : frames.all (fun f => f.action.pairing.isNone) = true := by decide +kernel
  exact fun f mem => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp checked f mem)

private instance (g : Net Tag) (u v : Endpoint) : Decidable (g.HasWire u v) := by
  unfold Net.HasWire; infer_instance
private instance (g : Net Tag) (p n : Nat) (a b : Tag) : Decidable (ActiveAt nativeSignature g p n a b) := by
  unfold ActiveAt; infer_instance

private theorem native_lam : RefFire (fun _ _ _ => false) before lamFrame born :=
  RefFire.fire (by decide +kernel) rfl
private theorem native_beta : RefFire (fun _ _ _ => false) born betaFrame middle :=
  RefFire.fire (by decide +kernel) rfl
private theorem native_app : RefFire (fun _ _ _ => false) middle appFrame site :=
  RefFire.fire (by decide +kernel) rfl

theorem lambda_birth : Fires R term before lamFrame born :=
  SourceTableSemantics.of_justified native_lam (by intro b h; cases h)
theorem beta : Fires R term born betaFrame middle :=
  SourceTableSemantics.of_justified native_beta (by intro b h; cases h)
theorem app_birth : Fires R term middle appFrame site :=
  SourceTableSemantics.of_justified native_app (by intro b h; cases h)

theorem public_prefix : Trace (Fires R term) (frames ++ [lamFrame,betaFrame,appFrame]) seed site :=
  initial_prefix.append (.cons lambda_birth (.cons beta (.cons app_birth .nil)))

/-- Concrete identities and non-consumption, checked on the actual frames. -/
theorem runtime_binding : appFrame.positiveId = lamFrame.before.nextId + 2 ∧
    Untouched (lamFrame.before.nextId + 2) [betaFrame] ∧
    Untouched (lamFrame.before.nextId + 3) [betaFrame,appFrame] ∧
    lamFrame.before.nextId + 3 = 33 ∧ appFrame.before.nextId + 3 = 37 := by
  unfold Untouched
  decide +kernel

/-- The two physical branches of this lambda-copy keep their native grid
order at both binder and body fronts. No source-list inversion is used. -/
theorem birth_branches (b : Bool) :
    (30 + b.toNat,Tag.lam) ∈ born.net.nodes ∧
    born.net.HasWire (.port (30 + b.toNat) 1) (.port 32 (if b then 2 else 1)) ∧
    born.net.HasWire (.port (30 + b.toNat) 2) (.port 33 (if b then 2 else 1)) := by
  cases b <;> decide +kernel

theorem common_ancestry : ∃ p n app name front,
    LampingReadbackConstruction.fork n = some (name,front) ∧
    NativeRetainedFanNames.record site 37 .dupPos =
      some (.output appCopyAction 3 (.output copyAction 2 p n) app) ∧
    NativeRetainedFanNames.record site 33 .dupNeg = some (.output copyAction 3 p n) ∧
    NativeRetainedFanNames.key site 37 .dupPos = some name ∧
    NativeRetainedFanNames.key site 33 .dupNeg = some name := by
  have result := app_return_ancestry closed (initial_prefix (R := fun _ _ _ _ _ _ => False))
    lambda_birth rfl (.cons beta .nil) app_birth rfl runtime_binding.1
    (.nil : Trace (Fires (fun _ _ _ _ _ _ => False) term) [] site site)
    runtime_binding.2.1 runtime_binding.2.2.1 (by intro f h; cases h)
  simpa only [runtime_binding.2.2.2.1,runtime_binding.2.2.2.2] using result

def key := (ProducerBindingTransport.key site 37 33).get (by decide +kernel)
def focus := (MultiOwnerBodyReturn.fromKey term site.initialNet key).get (by decide +kernel)
theorem named : ProducerBindingTransport.key site 37 33 = some key := (Option.some_get _).symm
theorem descriptor : MultiOwnerBodyReturn.fromKey term site.initialNet key = some focus := (Option.some_get _).symm

def oldLambda := (SocketCausality.atNode before 8 .lam).get (by decide +kernel)
def oldIncoming := (SocketCausality.atNode before 7 .dupNeg).get (by decide +kernel)
def oldApp := (SocketCausality.atNode middle 9 .app).get (by decide +kernel)
/-- The actual old descriptor key carries the very same lambda-copy frame
and RHS branches identified by the runtime proof. -/
theorem old_key_ancestry : key =
    (.output appCopyAction 3 (.output copyAction 2 oldLambda oldIncoming) oldApp,
     .output copyAction 3 oldLambda oldIncoming) := by decide +kernel

def cut : Source.Addr := [.body,.fn,.arg]
/-- The descriptor's row and column retain the same original caller and
its two ordered source occurrences. This is checked on the actual key. -/
theorem descriptor_arms (b : Bool) :
    focus.owner = ⟨cut ++ [.arg],[]⟩ ∧
    focus.row.caller = ⟨cut ++ [.fn],[]⟩ ∧
    focus.col.caller = ⟨cut ++ [.fn],[]⟩ ∧
    focus.row.uses.get b = [⟨cut ++ [.fn,.body,if b then .arg else .fn],[]⟩] ∧
    focus.col.uses.get b = [⟨cut ++ [.fn,.body,if b then .arg else .fn],[]⟩] := by
  cases b <;> decide +kernel

theorem prefix_length : (frames ++ [lamFrame,betaFrame,appFrame]).length = 10 := by decide +kernel

def snapshot := (FiniteSourceHistory.run (FiniteSourceHistory.initial term) [cut]).get (by decide +kernel)
def domain := MultiOwnerBodyReturn.ports focus
def rows := VariablePortReference.observe domain snapshot

def window : MultiOwnerBodyReturn.Window focus (FiniteSourceHistory.initial term) snapshot where
  cut := cut
  host := []
  usePath m := m.origin.drop (cut.length + 2)
  app := ⟨cut,[]⟩
  callerBody := (RepeatedLocalHistory.subtree (FiniteSourceHistory.initial term) (cut ++ [.fn,.body])).get (by decide +kernel)
  arg := (RepeatedLocalHistory.subtree (FiniteSourceHistory.initial term) (cut ++ [.arg])).get (by decide +kernel)
  objectBody := (RepeatedLocalHistory.subtree (FiniteSourceHistory.initial term) (cut ++ [.arg,.body])).get (by decide +kernel)
  step := by rfl
  redex := by rfl
  caller := by rfl
  object := by rfl
  shape := by rfl
  leaves := by decide +kernel
  boundUses := by decide +kernel

abbrev reader := SourceReportSchedules.reader MultiOwnerBodyReturn.reports

theorem report : reader term site 37 33 [cut] rows := by
  refine ⟨key,named,⟨focus,descriptor,[],_,_,rfl,⟨window⟩⟩,domain,snapshot,?_,?_,?_⟩
  · simp [MultiOwnerBodyReturn.decode,descriptor,domain]
  · exact (Option.some_get _).symm
  · have covered : domain.all.all (fun x => (VariablePortReference.owner snapshot x).isSome) = true := by decide +kernel
    simp [VariablePortReference.observe?,covered,guard,rows]

theorem selects : BindingChoice.select rows = some true := by decide +kernel

def annFrame := frameOf (fun _ _ _ => true) site 37 33 .dupPos .dupNeg
def after : RefState := ⟨contract nativeSignature site.net 37 33 .dupPos .dupNeg
  ((nativeRhs true .dupPos .dupNeg).getD default),annFrame :: site.past⟩
theorem public_ann : Fires reader term site annFrame after := by
  apply SourceTableSemantics.of_justified (RefFire.fire (by decide +kernel) rfl)
  intro b h
  have same : b = true := Option.some.inj h.symm
  subst b
  exact ⟨[cut],rows,report,selects⟩

theorem root_equiv (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    NativeCommReachableRoot.Reads site ctx value ↔ NativeCommReachableRoot.Reads after ctx value := by
  obtain ⟨_,_,_,_,_,_,_,_,p,n⟩ := common_ancestry
  apply NativeFanPublicTrace.root_equiv_step closed public_prefix ⟨public_ann,Or.inl ⟨rfl,?_⟩⟩ ctx
  exact p.trans n.symm

end S8S10.PortOrigin.NativeReturnDescriptorWitness
