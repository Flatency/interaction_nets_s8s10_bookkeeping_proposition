import S8S10.LampingReferenceTraces

namespace S8S10.PortOrigin.LampingErasedReferenceChoices

open Schedule (Steps Terminal MaximalRun Trace)
open LampingReadingObstructions.ErasedArgument (source closed contact live reached normal_form)
open LampingForkSourceSquare (forkStage forkCells variableAt binder)
open LampingForkEndpoint (FromHistory)
open LampingProjection (encode)
open ReferenceExamples (idTerm)
open ProducerPolicySchedules (Policy oracle)

private abbrev seed := refInit (fun _ => true) source
private abbrev g := contact.initialNet
def pair := (ProducerBindingTransport.key contact 16 13).get (by decide +kernel)

/-- Choose at the named pair of producer trees. Both policies use ANN elsewhere. -/
def policy (d : Bool) : Policy := fun p n =>
  if p = some pair.1 ∧ n = some pair.2 then d else true

theorem at_contact (d : Bool) : oracle (policy d) contact 16 13 = d := by
  have id : ProducerBindingTransport.key contact 16 13 = some pair := (Option.some_get _).symm
  obtain ⟨p,n⟩ := ProducerBindingTransport.key_iff.mp id
  simp [oracle,policy,p,n]

private def move : PortOrigin.Trace.Move := ⟨16,13,.dupPos,.dupNeg⟩
def afterFan (d : Bool) := NativeCoverageTree.next (oracle (policy d)) contact move

theorem takes_choice (d : Bool) : RefFire (oracle (policy d)) contact
    (frameOf (oracle (policy d)) contact 16 13 .dupPos .dupNeg) (afterFan d) :=
  NativeCoverageTree.next_fire (m := move) ((First.mem_moves ..).mpr live)

def finish (d : Bool) := (ReferenceDriver.finish? (oracle (policy d)) 12 (afterFan d)).get
  (by cases d <;> decide +kernel)

theorem completed (d : Bool) :
    Steps (RefStep (oracle (policy d))) (if d then 9 else 15) seed (finish d) ∧
    Terminal (RefStep (oracle (policy d))) (finish d) ∧ ReadsRoot (finish d).net idTerm := by
  have found : ReferenceDriver.finish? (oracle (policy d)) 12 (afterFan d) = some (finish d) := (Option.some_get _).symm
  obtain ⟨⟨_,_,suffix⟩,stop⟩ := ReferenceDriver.sound found
  obtain ⟨ps,pre,_⟩ := ((reached (oracle (policy d))).snoc ⟨_,takes_choice d⟩).labels
  obtain ⟨qs,post,_⟩ := suffix.labels
  have path := pre.append post
  have count := congrArg List.length (FixedReference.past_of_trace path)
  have finalCount : (finish d).past.length = (if d then 9 else 15) := by cases d <;> decide +kernel
  change (finish d).past.length = _ at count
  simp only [List.length_append,List.length_reverse] at count
  refine ⟨?_,stop,8,?_⟩
  · change (finish d).past.length = ps.length + qs.length + 0 at count
    have len : (ps ++ qs).length = (if d then 9 else 15) := by rw [List.length_append]; omega
    exact len ▸ path.steps
  · cases d <;> decide +kernel

/-- Both choices at the same live pair lead every maximal schedule to I.
    Structural work includes every interaction in the erased argument. -/
theorem all_orders (d : Bool) (run : MaximalRun (RefStep (oracle (policy d))) seed out) :
    ∃ r, out = some ((if d then 9 else 15),r) ∧ ReadsRoot r.net idTerm ∧ source.NormalFormOf idTerm := by
  obtain ⟨path,stop,reads⟩ := completed d
  obtain ⟨r,h,_,eq⟩ := ProducerPolicySchedules.all_schedules closed path stop run
  have root : GraphReadsRoot (graphOf (finish d).net) idTerm := reads
  exact ⟨r,h,(eq.symm ▸ root : GraphReadsRoot (graphOf r.net) idTerm),normal_form⟩

def joinedTerm : Term := .app (.lam idTerm) ReferenceExamples.omega
def rows (x y : Bool) : Option (List (Source.Addr × Source.Addr)) :=
  some [(.arg :: variableAt x y,.arg :: binder x)]

theorem exposed : ∃ st, FromHistory source [] [] g pair st := by
  let s := FiniteSourceHistory.initial source
  let st := (forkStage source [] g s pair).get (by decide +kernel)
  exact ⟨st,s,s,rfl,by decide +kernel,by decide +kernel,(Option.some_get _).symm⟩

theorem bindings (seen : FromHistory source pre post g pair st) :
    st.endpoint = some joinedTerm ∧ forkCells g pair st = rows := by
  obtain ⟨old,ran,fork⟩ := LampingForkEndpoint.audited_prefix seen
  let test (ps : List Lamping.Lambda.Path) (old : LampingPrefixObservation.Stage) :=
    (forkStage source ps g old.before pair).all fun s =>
      s.endpoint == some joinedTerm && decide (∀ x y, forkCells g pair s x y = rows x y)
  have audit : LampingRebasedHistory.auditHistory source g pair 2 test = true := by decide +kernel
  have yes := LampingRebasedHistory.all_histories audit ran
  simp only [test,fork,Option.all_some,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  exact ⟨yes.1,funext fun x => funext fun y => yes.2 x y⟩

/-- The bindings in the argument exist before erasure on a reachable Lamping graph. -/
theorem lexical (legal : LampingContactAudit.Legal source (pre ++ post)) (seen : FromHistory source pre post g pair st) :
    BindingChoice.select (forkCells g pair st) = some false ∧
    ∃ target : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode source)),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (encode source)) target ∧
      Lamping.AG.Matches target.net (.inl ()) (encode joinedTerm) ∧ ∀ x y, ∃ es,
        LampingBindingCursor.LexicalLoop target.net (.inl ()) (.arg :: variableAt x y) (.arg :: binder x) es := by
  obtain ⟨atU,table⟩ := bindings seen
  obtain ⟨_,atV,target,path,matching⟩ := LampingForkEndpoint.reachable closed legal seen
  cases Option.some.inj (atV.symm.trans atU)
  refine ⟨by rw [table]; decide +kernel,target,path,matching,fun x y => ?_⟩
  apply (fun h => ((LampingForkEndpoint.all_graphs (net := g) (key := pair) (x := x) (y := y) atU matching).mp h).1)
  rw [table]
  exact ⟨_,rfl,.head _⟩

theorem read_distinct (seen : FromHistory source pre post g pair st)
    (graph : LampingBindingExperiment.State (encode source))
    (read : LampingContactAgreement.readState closed graph joinedTerm (forkCells g pair st) = some (i,j)) : i ≠ j := by
  rw [(bindings seen).2] at read
  intro same
  have diagonal := (LampingContactAgreement.classified_state closed graph read).mp same
  exact Bool.noConfusion (diagonal false true _ rfl (by decide))

theorem source_view : LampingReferencePaths.SourceView source contact 16 13 rows joinedTerm := by
  obtain ⟨st,seen⟩ := exposed
  have legal : LampingContactAudit.Legal source ([] ++ []) := ⟨_,.nil _,.nil _,rfl⟩
  exact .inr ⟨pair,[],[],st,(Option.some_get _).symm,legal,seen,(bindings seen).2,(bindings seen).1⟩

theorem permits_requires_comm (graph : LampingBindingExperiment.State (encode source))
    (read : LampingContactAgreement.readState closed graph joinedTerm rows = some (i,j))
    (permitted : LampingReferencePaths.Permits closed contact 16 13 d) : d = false := by
  obtain ⟨st,seen⟩ := exposed
  have bit := permitted rows i j ⟨joinedTerm,source_view,graph,read⟩
  have ne := read_distinct seen graph (by rwa [(bindings seen).2])
  simpa [ne] using bit.symm

/-- The full four-cell choice and the root-only specification on the same input.
    Each policy has an actual firing at the common prefix and satisfies the
    bidirectional Lamping root observation on every maximal execution. -/
theorem terminal_and_binding :
    (∃ st, FromHistory source [] [] g pair st ∧ BindingChoice.select (forkCells g pair st) = some false) ∧
    ∀ d : Bool, oracle (policy d) contact 16 13 = d ∧
      ∀ {out}, MaximalRun (RefStep (oracle (policy d))) seed out →
        ∃ r, out = some ((if d then 9 else 15),r) ∧
          ∀ v, ReadsRoot r.net v ↔ LampingProjection.LampingResult source v := by
  obtain ⟨st,seen⟩ := exposed
  refine ⟨⟨st,seen,by rw [(bindings seen).2]; decide +kernel⟩,fun d => ⟨at_contact d,?_⟩⟩
  intro out run
  obtain ⟨r,finishAt,read,nf⟩ := all_orders d run
  refine ⟨r,finishAt,fun v => ?_⟩
  rw [LampingProjection.lampingResult_iff closed]
  exact ⟨fun other => read.unique other ▸ nf,fun other => nf.unique other ▸ read⟩

#guard [ [[.arg,.arg,.body],[.arg]], [[.arg],[.arg,.fn,.body]] ].all fun ps => Id.run do
  let some graph := LampingBindingExperiment.run source closed ps | return false
  return LampingContactAgreement.readState closed graph joinedTerm rows == some (1,2)

end S8S10.PortOrigin.LampingErasedReferenceChoices
