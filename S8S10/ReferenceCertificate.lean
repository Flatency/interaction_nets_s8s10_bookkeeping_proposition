import S8S10.CompiledInput
import S8S10.FiniteSourceHistory
import S8S10.LambdaConfluence

namespace S8S10.ReferenceCertificate

open PortOrigin.Source (Addr)
open PortOrigin.FiniteSourceHistory (run initial)

private instance (g : Net Tag) (i j : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g i j a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

/-- Inspect every possible pair of resident principals, also in garbage. -/
def stopped (g : Net Tag) : Bool :=
  g.nodes.all fun p => g.nodes.all fun n => !decide (ActiveAt nativeSignature g p.1 n.1 p.2 n.2)

theorem stopped_iff (o : Oracle) (r : RefState) : stopped r.net = true ↔ Schedule.Terminal (RefStep o) r := by
  rw [ref_terminal_iff]
  simp only [stopped,List.all_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  exact ⟨fun all i j a b pair => all (i,a) pair.2.1 (j,b) pair.2.2.1 pair,
    fun no p _ n _ => no p.1 n.1 p.2 n.2⟩

/-- A finite list of source redex addresses is a checkable certificate for
    an actual stopped reference state. Both input and output are read from
    the run. The witness contains neither term nor any fan decisions. -/
def check (r : RefState) (moves : List Addr) : Option Term := do
  guard (stopped r.net)
  let source ← r.source?
  let result ← Readback.graphRoot? (graphOf r.net)
  let marked ← run (initial source) moves
  guard (marked.erase == result && result.normal)
  return result

private theorem check_spec (decoded : r.source? = some t) :
    check r moves = some v ↔ stopped r.net = true ∧ ReadsRoot r.net v ∧
      ∃ marked, run (initial t) moves = some marked ∧ marked.erase = v ∧ v.normal = true := by
  have root (v : Term) : ReadsRoot r.net v ↔ Readback.graphRoot? (graphOf r.net) = some v :=
    Readback.graphRoot_spec (graphOf r.net) v
  rw [root]
  cases halted : stopped r.net <;> cases read : Readback.graphRoot? (graphOf r.net) <;>
    cases history : run (initial t) moves <;> simp [check,decoded,halted,read,history,guard,failure]
  rename_i actual marked
  by_cases equal : actual = v <;> by_cases norm : actual.normal = true <;>
    by_cases same : marked.erase = actual <;> simp_all

/-- For any reachable finite history, having a certificate is equivalent to
    the exact soundness conclusion for that state, including terminality.
    No normalization strategy or upper bound on source steps is assumed. -/
theorem exists_check_iff (closed : t.Closed) (prefixRun : Schedule.Steps (RefStep o) k (refInit A t) r) :
    (∃ moves, check r moves = some v) ↔
      Schedule.Terminal (RefStep o) r ∧ ReadsRoot r.net v ∧ t.NormalFormOf v := by
  have decoded := RefState.source_of_steps closed prefixRun
  constructor
  · rintro ⟨moves,h⟩
    obtain ⟨halt,root,u,legal,erase,norm⟩ := (check_spec decoded).mp h
    have reduces := (PortOrigin.FiniteSourceHistory.reach_of_run legal).erase
    rw [PortOrigin.FiniteSourceHistory.initial_erase,erase] at reduces
    exact ⟨(stopped_iff o r).mp halt,root,reduces,norm⟩
  · rintro ⟨halt,root,reach,norm⟩
    obtain ⟨u,steps,erase⟩ := PortOrigin.FiniteSourceHistory.lift_reduces (initial t)
      (by simpa only [PortOrigin.FiniteSourceHistory.initial_erase] using reach)
    obtain ⟨moves,legal⟩ := steps.exists_run
    exact ⟨moves,(check_spec decoded).mpr ⟨(stopped_iff o r).mpr halt,root,u,legal,erase,norm⟩⟩

/-- Two certificates for one source agree even with different placements,
    fan oracles, physical schedules and source beta witnesses. -/
theorem same_result (ht : t.Closed)
    (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep o') k' (refInit B t) r')
    (cert : check r ps = some v) (cert' : check r' qs = some w) : v = w :=
  ((exists_check_iff ht left).mp ⟨ps,cert⟩).2.2.unique
    ((exists_check_iff ht right).mp ⟨qs,cert'⟩).2.2

/-- An equivalent form of the public adequacy obligation. An all-LAPP
    termination proof need only find a stopped reference execution.
    Certification there and beta confluence identify its exact result. -/
theorem adequate_iff (meaning : Paired) (o : Oracle) :
    ReferenceAdequate meaning o ↔ Answers meaning o ∧
      (∀ {A t k r}, t.Closed → Schedule.Steps (RefStep o) k (refInit A t) r →
        Schedule.Terminal (RefStep o) r → ∃ moves v, check r moves = some v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) →
        ∃ k r, Schedule.Steps (RefStep o) k (refInit allLAPP t) r ∧ Schedule.Terminal (RefStep o) r) := by
  constructor
  · intro base
    refine ⟨base.answers,?_,?_⟩
    · intro A t k r ht pre halt
      obtain ⟨v,read,nf⟩ := base.sound ht pre halt
      obtain ⟨ps,cert⟩ := (exists_check_iff ht pre).mpr ⟨halt,read,nf⟩
      exact ⟨ps,v,cert⟩
    · rintro t ht ⟨v,nf⟩
      obtain ⟨k,r,pre,halt,_⟩ := base.frozenComplete ht nf
      exact ⟨k,r,pre,halt⟩
  · rintro ⟨answers,certifies,terminates⟩
    refine { answers := answers, sound := ?_, frozenComplete := ?_ }
    · intro A t k r ht pre halt
      obtain ⟨ps,v,cert⟩ := certifies ht pre halt
      exact ⟨v,((exists_check_iff ht pre).mp ⟨ps,cert⟩).2⟩
    · intro t v ht nf
      obtain ⟨k,r,pre,halt⟩ := terminates ht ⟨v,nf⟩
      obtain ⟨ps,w,cert⟩ := certifies ht pre halt
      obtain ⟨_,root,nf'⟩ := (exists_check_iff ht pre).mp ⟨ps,cert⟩
      exact ⟨k,r,pre,halt,nf'.unique nf ▸ root⟩

end S8S10.ReferenceCertificate
