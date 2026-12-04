import S8S10.LocalFanPatch
import S8S10.SourceDecisionView
import S8S10.SourceTableProblem
import S8S10.SourceTableSearch

namespace S8S10.PortOrigin.LocalFanPatch

open Schedule (Steps Trace Terminal)
open SourceTableSemantics (Fires Compatible)
open FrontCopyFanHistory (compareRequests)
open TraceSourceJoin (contacts)
open SocketCausality (Tree atNode)

variable (K : Policy R)

/-- Evaluate a producer tree with the same seed and the same two-record
    updates that actually run on the net. -/
def eval (g : Net Tag) (seed : Nat → Option SourceForkRequests.Request) : Tree → Option R
  | .input name => (SocketCausality.resolve g name).bind fun (id,_) => (seed id).map K.seed
  | .output a slot pos neg => newborn K a (eval g seed pos) (eval g seed neg) slot

theorem history_of_tree {id : Nat} (found : SocketCausality.extract g fs id tag = some tree) :
    history K seed fs id = eval K g seed tree := by
  induction fs generalizing id tag tree with
  | nil =>
    obtain ⟨_,rfl,_,eq⟩ := SocketCausality.base_input found
    simp [history,eval,eq]
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨away,earlier⟩ := SocketCausality.old_input old found
      simpa [history,advance,old,away] using ih earlier
    · obtain ⟨_,_,_,_,_,pos,neg,rfl⟩ := SocketCausality.born old found
      simp [history,advance,old,eval,ih pos,ih neg]

def view (r : RefState) (p n : Nat) := (records K r p, records K r n)

def decision (v : Option R × Option R) := K.decidePair v.1 v.2

private theorem same_view (ct : t.Closed)
    (left : Steps (RefStep o) k (refInit A t) r) (right : Steps (RefStep o') j (refInit A t) u)
    (l : ProducerBindingTransport.key r p n = some pair)
    (h : ProducerBindingTransport.key u a b = some pair) : view K r p n = view K u a b := by
  have seed (v : RefState) {d oracle} (reach : Steps (RefStep oracle) d (refInit A t) v) :
      input v = SourceForkRequests.lookup A t := by
    funext i
    rw [input,SourcePlacementRecovery.fork_of_steps ct reach i]; rfl
  have base := (RefState.initialNet_steps left).trans (RefState.initialNet_steps right).symm
  obtain ⟨lp,ln⟩ := ProducerBindingTransport.key_iff.mp l
  obtain ⟨hp,hn⟩ := ProducerBindingTransport.key_iff.mp h
  simp only [view,records,history_of_tree K lp,history_of_tree K ln,history_of_tree K hp,
    history_of_tree K hn,base,seed r left,seed u right]

/-- Proof-only conjunction. The source reader is supplied independently;
    agreement checks the candidate against the selected table. -/
private def audit (S : SourceTableSemantics.Reader) : SourceTableSemantics.Reader := fun t r p n xs rows =>
  S t r p n xs rows ∧ BindingChoice.select rows = some (oracle K r p n)

private theorem audit_ok (ok : Compatible S) : Compatible (audit K S) where
  agrees ct pre w sel := ok.agrees ct pre w.1 sel
  named ct pre w sel := ok.named ct pre w.1 sel
  transport ct left right live there px nx w := by
    obtain ⟨k,lk⟩ := Option.isSome_iff_exists.mp (ok.named ct left w.1 w.2)
    obtain ⟨lp,ln⟩ := ProducerBindingTransport.key_iff.mp lk
    have same := same_view K ct left right lk (ProducerBindingTransport.key_iff.mpr
      ⟨px.symm.trans lp,nx.symm.trans ln⟩)
    exact ⟨ok.transport ct left right live there px nx w.1,w.2.trans (congrArg (fun v => some (decision K v)) same)⟩

private theorem audit_trace (ok : Compatible S) (ct : t.Closed)
    (run : Trace (RefFire compareRequests) fs (refInit A t) z) :
    Trace (Fires (audit K S) t) fs (refInit A t) z ↔ Trace (Fires S t) fs (refInit A t) z ∧
      SourcePrefixReplay.accepts (fun r p n => some (oracle K r p n)) [] fs = true := by
  rw [TraceSourceJoin.accepts_iff_contacts]
  constructor
  · intro checked
    refine ⟨SourceTableSemantics.mono_trace (fun w => w.1) checked,?_⟩
    intro c mem
    obtain ⟨_,_,w,sel⟩ := ((SourceTableSemantics.explained_iff (audit_ok K ok) ct .nil).mp checked).2 c mem
    exact w.2.symm.trans sel
  · rintro ⟨strict,bits⟩
    apply SourceTableSemantics.realize run
    intro c mem
    obtain ⟨xs,rows,w,sel⟩ := ((SourceTableSemantics.explained_iff ok ct .nil).mp strict).2 c mem
    exact ⟨xs,rows,⟨w,sel.trans (bits c mem).symm⟩,sel⟩

private theorem exact_iff_audit (ok : Compatible S) (ct : t.Closed) :
    SourceDecisionView.Exact S (fun B s => B = A ∧ s = t) (view K) (decision K) ↔
      SourceTableReference.Covered (audit K S) A t := by
  constructor
  · intro policy fs r p n path live
    have prior := SourceTableSemantics.mono_trace (Q := S) (fun w => w.1) path
    let site : SourceDecisionView.Site S (fun B s => B = A ∧ s = t) := ⟨A,t,⟨rfl,rfl⟩,_,r,p,n,prior,live⟩
    obtain ⟨xs,rows,w,sel⟩ := (policy site _).mpr rfl
    exact ⟨_,xs,rows,⟨w,sel⟩,sel⟩
  · intro cov site bit
    rcases site with ⟨_,_,⟨rfl,rfl⟩,_,r,p,n,path,live⟩
    have pre := ((SourceTableSemantics.explained_iff ok ct .nil).mp path).1
    obtain ⟨b,xs,rows,⟨w,agrees⟩,sel⟩ := cov ((SourceTableNativeCoverage.native_iff (audit_ok K ok) ct cov).mpr pre) live
    change SourceTableSemantics.Justifies _ _ _ _ _ bit ↔ oracle K r p n = bit
    exact ⟨fun ⟨_,_,w',sel'⟩ => (ok.agrees ct pre.steps w agrees).symm.trans (ok.agrees ct pre.steps w' sel'),
      fun eq => ⟨xs,rows,w,agrees.trans (congrArg some eq)⟩⟩

/-- One source-justified halt certifies all waiting pairs of this input if
    the actual two-record decoder passes on that single trace. -/
theorem exact_of_halt (ok : Compatible S) (ct : t.Closed)
    (full : Trace (Fires S t) fs (refInit A t) z) (stop : ReferenceCertificate.stopped z.net = true)
    (accepted : SourcePrefixReplay.accepts (fun r p n => some (oracle K r p n)) [] fs = true) :
    SourceDecisionView.Exact S (fun B s => B = A ∧ s = t) (view K) (decision K) := by
  have run := ((SourceTableSemantics.explained_iff ok ct .nil).mp full).1
  exact (exact_iff_audit K ok ct).mpr (SourceTableReference.covered_of_halt (audit_ok K ok) ct
    ((audit_trace K ok ct run).mpr ⟨full,accepted⟩) stop)

/-- For a possibly divergent input, exactness for every physical scheduling
    choice is equivalent to two separate tests on one executable cofinal
    chain. Only the source search budget may vary with the checkpoint. -/
theorem exact_iff_checkpoints (search : SourceTableSearch.Search S) (ok : Compatible S) (ct : t.Closed) :
    SourceDecisionView.Exact S (fun B s => B = A ∧ s = t) (view K) (decision K) ↔
      ∀ h, let stage := ExecutableProducerSchedule.chain A t h
        (∃ m, search.check m stage.frames = true) ∧
        SourcePrefixReplay.accepts (fun r p n => some (oracle K r p n)) [] stage.frames = true := by
  rw [exact_iff_audit K ok ct,SourceTableCofinal.on_chain (audit_ok K ok) ct A]
  apply forall_congr'
  intro h
  let stage := ExecutableProducerSchedule.chain A t h
  exact (audit_trace K ok ct stage.path).trans (and_congr_left' (search.trace_iff ok ct stage.path))

/-- Exact local decisions couple independently scheduled terminal runs at
    unit work per reference interaction, including erasure and structural
    rules. This statement makes no assumption on the source normal form. -/
theorem source_work_eq (exact : SourceDecisionView.Exact S P (view K) (decision K)) (admitted : P A t)
    (ct : t.Closed) (path : Trace (Fires S t) fs (refInit A t) z) (stop : ReferenceCertificate.stopped z.net = true)
    (actual : Trace (LiveFire (implementation K)) cs (start _ A t ct) h) (ended : Terminal (RunStep (implementation K)) h) :
    Cost.work (managerCount ((implementation K).initial A t)) cs = fs.length := by
  have native := (SourceDecisionView.exact_iff_traces.mp exact admitted fs z).mpr path
  obtain ⟨g,eq,_,paid⟩ := maximal K ct native ((ReferenceCertificate.stopped_iff ..).mp stop) (.finite actual.steps ended)
  cases (Prod.mk.inj (Option.some.inj eq)).2
  exact paid actual

theorem work (exact : SourceDecisionView.Exact S (fun _ t => t.Closed) (view K) (decision K))
    (bound : ∀ n u, u ≤ F n u) : SourceTableProblem.Work S (implementation K) F := by
  intro A t fs z cs h ct path stop actual ended
  rw [source_work_eq K exact ct ct path stop actual ended]
  exact bound _ _

end S8S10.PortOrigin.LocalFanPatch
