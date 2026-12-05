import S8S10.NativeFanPublicTrace

namespace S8S10.PortOrigin.NativeInputForkBridge

open Schedule (Trace)
open SourceTableSemantics (Fires)
open NativeRetainedFanNames (record key)
open ResidualRequests (history advance requestAt)
open NativeFanPublicTrace (Gate)

variable {id : Nat}

/-- An observable history condition, not a key or report assumption.
The original node is never consumed by either principal. -/
def Untouched (id : Nat) (fs : List Frame) : Prop :=
  ∀ f ∈ fs, id ≠ f.positiveId ∧ id ≠ f.negativeId

private theorem kept_node (fire : RefFire o r f u) (live : (id,tag) ∈ r.net.nodes)
    (hp : id ≠ f.positiveId) (hn : id ≠ f.negativeId) : (id,tag) ∈ u.net.nodes := by
  cases fire
  exact contract_retains_node live hp hn

private theorem kept_history (fire : RefFire o r f u) (live : (id,tag) ∈ r.net.nodes)
    (hp : id ≠ f.positiveId) (hn : id ≠ f.negativeId) :
    history base u.past id = history base r.past id := by
  cases fire
  simp only [frameOf] at hp hn
  simp [history,advance,frameOf,Net.lt_nextId_of_mem live,hp,hn]

/-- Full producer records and requests of a physically untouched resident
survive an arbitrary actual trace, even if other nodes undergo COMM. -/
theorem survives (run : Trace (RefFire o) fs r u) (live : (id,tag) ∈ r.net.nodes)
    (untouched : Untouched id fs) :
    (id,tag) ∈ u.net.nodes ∧ record u id tag = record r id tag ∧
      ∀ base, history base u.past id = history base r.past id := by
  induction run with
  | nil => exact ⟨live,rfl,fun _ => rfl⟩
  | cons fire tail ih =>
    have away := untouched _ (.head _)
    obtain ⟨last,saved,requests⟩ := ih (kept_node fire live away.1 away.2)
      (fun f mem => untouched f (.tail _ mem))
    exact ⟨last,saved.trans (NativeResidualBetaGarbage.record_survives fire live away.1 away.2),
      fun base => (requests base).trans (kept_history fire live away.1 away.2)⟩

/-- An original compiler fork kept by the literal public prefix still has
its original source request, including front=false and both address lists. -/
theorem public_request (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (original : (id,Tag.dupNeg) ∈ (compileRoot A source).nodes)
    (untouched : Untouched id fs) :
    ∃ q, SourceForkRequests.lookup A source id = some q ∧
      requestAt r id = some (ResidualRequests.Descriptor.initial q) ∧
      record r id .dupNeg = record (refInit A source) id .dupNeg := by
  obtain ⟨o,native⟩ := FiniteNativeReplay.fixed pre
  obtain ⟨_,saved,requests⟩ := survives native original untouched
  obtain ⟨q,lookup⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain A source id).mpr original)
  refine ⟨q,lookup,?_,saved⟩
  rw [NativeResidualRequests.requestAt_history closed native.steps,requests]
  simp [refInit,history,lookup]

/-- The retained actual key is the input constructor of the original
compiler seed. No COMM copy constructor is hidden by the request projection. -/
theorem public_input_key (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (original : (id,Tag.dupNeg) ∈ (compileRoot A source).nodes)
    (untouched : Untouched id fs) :
    ∃ name, CompiledSiteNames.seed (SourcePlacementRecovery.placement (refInit A source))
        source id .dupNeg = some name ∧
      key r id .dupNeg = some (.input name) := by
  obtain ⟨o,native⟩ := FiniteNativeReplay.fixed pre
  obtain ⟨live,saved,_⟩ := survives native original untouched
  obtain ⟨tree,name,d,hit,decoded,_,keyHit⟩ :=
    NativeRetainedFanNames.resident closed native.steps live (.inr rfl)
  have initial := saved.symm.trans hit
  have src : (refInit A source).source? = some source :=
    RefState.source_of_steps (o := o) closed (.nil (s := refInit A source))
  simp only [record,src,Option.bind_some] at initial
  have seedHit : TotalProducerHistory.extract
      (CompiledSiteNames.seed (SourcePlacementRecovery.placement (refInit A source)) source)
      (compileRoot A source) [] id .dupNeg = some tree := by
    simpa only [CompleteMeetingKeys.vertex,refInit,
      RefState.initialNet,List.foldl_nil] using initial
  obtain ⟨seedName,rfl,_,seed⟩ := TotalProducerHistory.base_input seedHit
  have named : name = LampingReadbackConstruction.ForkKey.input seedName := by
    cases seedName with
    | root => simp [LampingReadbackConstruction.fork] at decoded
    | site addr role =>
      cases role <;> simp [LampingReadbackConstruction.fork] at decoded
      exact decoded.1.symm
  exact ⟨seedName,seed,named ▸ keyHit⟩

/-- No live positive fan can share the key of this untouched original
negative fork. This class discharges COMM, not an ANN same-key obligation. -/
theorem positive_distinct (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (original : (id,Tag.dupNeg) ∈ (compileRoot A source).nodes)
    (untouched : Untouched id fs) (positive : (pos,Tag.dupPos) ∈ r.net.nodes) :
    key r pos .dupPos ≠ key r id .dupNeg := by
  obtain ⟨o,native⟩ := FiniteNativeReplay.fixed pre
  obtain ⟨negative,_,_⟩ := survives native original untouched
  obtain ⟨base,_,request,_⟩ := public_request closed pre original untouched
  obtain ⟨x,p,d,left,px,_,kp⟩ := NativeRetainedFanNames.resident closed native.steps positive (.inl rfl)
  obtain ⟨y,q,e,right,qy,actual,kq⟩ := NativeRetainedFanNames.resident closed native.steps negative (.inr rfl)
  have req : e = ResidualRequests.Descriptor.initial base := Option.some.inj (actual.symm.trans request)
  have nonfront : e.front = false := req ▸ rfl
  rw [nonfront] at qy
  have different := (NativeCommNonfrontIsolation.meeting_distinct left right px qy).2
  intro same
  rw [kp,kq] at same
  exact different (Option.some.inj same)

/-- The public COMM gate follows from original-node membership and the
actual non-consumption history; no key/front premise is supplied. -/
theorem gate_comm (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (original : (f.negativeId,Tag.dupNeg) ∈ (compileRoot A source).nodes)
    (untouched : Untouched f.negativeId fs)
    (comm : f.action = CommInstalledPorts.comm) : Gate r f := by
  obtain ⟨q,_,request,_⟩ := public_request closed pre original untouched
  apply NativeFanPublicTrace.gate_comm_nonfront comm
  rw [request]
  rfl

/-- Any genuinely admitted public COMM in this structural class preserves
keyed whole-root readability, with no residual semantic key gate. -/
theorem root_equiv_comm (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (edge : Fires R source r f u)
    (original : (f.negativeId,Tag.dupNeg) ∈ (compileRoot A source).nodes)
    (untouched : Untouched f.negativeId fs)
    (comm : f.action = CommInstalledPorts.comm)
    (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    NativeCommReachableRoot.Reads r ctx term ↔ NativeCommReachableRoot.Reads u ctx term :=
  NativeFanPublicTrace.root_equiv_step closed pre
    ⟨edge,gate_comm closed pre original untouched comm⟩ ctx

end S8S10.PortOrigin.NativeInputForkBridge
