import S8S10.BodyPlacementGap
import S8S10.EagerBodyCriterion

namespace S8S10.PortOrigin.GateOperandSchedules

open GroupedSelfLive (src nf closed)
open BodyPlacementGap (seed g place producer stop)
open ProducerBindingTransport (Key key)
open TraceSourceJoin (contacts)
open GroupedResidualCertificate (entry)
open SourceReportSchedules (Reports Selects reader)
open SourceTableSemantics (Fires Justifies)
open Schedule (Trace MaximalRun Unlabelled)
open ResidualRequestReadback (observation)
open TerminalReportTables (Decisions)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The inner fork travels through the function port of the frozen gate,
    then through the binder and body ports of the two nested lambdas. -/
def inner : Key :=
  let lam := actionOf .lam .dupNeg false
  let fork : SocketCausality.Tree := .input (.fork [.arg,.body,.fn] (GroupedResidualPins.innerUse true))
  let front := SocketCausality.Tree.output (actionOf .lapp .dupNeg false) 3 (.input (.application BodyPlacementGap.gate)) fork
  let fn : SocketCausality.Tree := .input (.lambda [.arg,.body,.arg,.fn])
  (.output lam 2 fn front,.output lam 3 (.input (.lambda GroupedResidualPins.bodyLambda)) (.output lam 3 fn front))

/-- The fan leaving the first auxiliary of the COMM patch faces the body
    front of the original argument lambda, with the same outer fork. -/
def child : Key :=
  (.output (actionOf .dupPos .dupNeg false) 2 producer.1 producer.2,
   .output (actionOf .lam .dupNeg false) 3 (.input (.lambda [.arg]))
     (.input (.fork [.fn] (GroupedResidualPins.outerUse true))))

def table : List (Option Key × Bool) := [(some producer,false),(some inner,true),(some child,true)]

private abbrev constant (d : Bool) : Oracle := fun _ _ _ => d
private abbrev step (d : Bool) := NativeCoverageTree.next (constant d)
private abbrev frame (s : RefState) (m : PortOrigin.Trace.Move) (d : Bool) :=
  frameOf (constant d) s m.i m.j m.a m.b

/-- Choose this single already enabled gate at the common four-frame prefix. -/
private def gateMove : PortOrigin.Trace.Move := ⟨18,22,.dupPos,.dupNeg⟩
private def innerMove : PortOrigin.Trace.Move := ⟨32,37,.dupPos,.dupNeg⟩
private def childMove : PortOrigin.Trace.Move := ⟨26,19,.dupPos,.dupNeg⟩
private def witnessOracle : Oracle := fun s p n => !(s.past.length == 4 && p == 18 && n == 22)
def afterGate := step false stop gateMove
def atStep (n : Nat) := Nat.repeat (ReferenceDriver.tick witnessOracle) n afterGate
abbrev good := atStep 26
private def beforeInner := atStep 5
private def beforeChild := atStep 6
private def records (s : RefState) := (contacts [] s.past.reverse).map entry

theorem path (n : Nat) : Trace (RefFire witnessOracle) (atStep n).past.reverse seed (atStep n) := by
  have edge : RefFire witnessOracle stop (frame stop gateMove false) afterGate :=
    NativeCoverageTree.next_fire (o := witnessOracle) (m := gateMove) ((First.mem_moves ..).mpr BodyPlacementGap.live.1)
  obtain ⟨_,post⟩ := ReferenceDriver.repeat_prefix witnessOracle n afterGate
  obtain ⟨fs,tr,_⟩ := post.labels
  have full := (BodyPlacementGap.native witnessOracle).append (.cons edge tr)
  have back : (atStep n).past = _ := FixedReference.past_of_trace full
  simp only [seed,refInit,List.append_nil] at back
  simpa only [back,List.reverse_reverse] using full

theorem names : records good = table := by decide +kernel

theorem endpoint : ReferenceCertificate.stopped good.net = true ∧ good.past.length = 31 ∧
    Readback.graphRoot? (graphOf good.net) = some nf := by decide +kernel

def Choices (D : Reports) := (∀ b, Selects D src g producer b ↔ b = false) ∧
  (∀ b, Selects D src g inner b ↔ b = true) ∧ (∀ b, Selects D src g child b ↔ b = true)

theorem certificate (ok : Choices D) : Decisions D place src good.past.reverse good := by
  refine ⟨⟨_,path 26⟩,(ref_terminal_iff (constant false) good).mp ((ReferenceCertificate.stopped_iff _ _).mp endpoint.1),?_⟩
  intro c mem
  have listed : entry c ∈ records good := List.mem_map_of_mem mem
  rw [names] at listed
  simp only [table,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,entry] at listed
  rcases listed with ⟨k,bit⟩ | ⟨k,bit⟩ | ⟨k,bit⟩
  · exact ⟨_,k,bit ▸ ok.1⟩
  · exact ⟨_,k,bit ▸ ok.2.1⟩
  · exact ⟨_,k,bit ▸ ok.2.2⟩

theorem maximal (ok : Choices D) (tr : MaximalRun (Unlabelled (Fires (reader D) src)) seed out) :
    ∃ z, out = some (31,z) ∧ graphOf z.net = graphOf good.net ∧
      ∀ v, observation.denotes z v ↔ v = nf := by
  obtain ⟨z,fin,graph⟩ := (certificate ok).maximal closed tr
  refine ⟨z,by simpa only [List.length_reverse,endpoint.2.1] using fin,graph,fun v => ?_⟩
  change RetainedRoot.atRoot _ _ _ ↔ _
  simp [RetainedRoot.atRoot,graph,endpoint.2.2,eq_comm]

/-- An undefined cursor visit certifies failure for every amount of read
    fuel. The search checks both operands when the cursor sees an application. -/
private def blocked [DecidableEq K] (net : Net Tag) (keys : Nat → Option K) :
    Nat → LineageRootObservation.Cursor K → Bool
  | 0,_ => false
  | k+1,c => match LineageRootObservation.visit net keys c with
    | none => true
    | some (.var _) => false
    | some (.lam h) | some (.hop h) => blocked net keys k h
    | some (.app f x) => blocked net keys k f || blocked net keys k x

private theorem clear [DecidableEq K] {keys : Nat → Option K}
    (read : LineageRootObservation.read net keys fuel c = some t) (k : Nat) :
    blocked net keys k c = false := by
  induction fuel generalizing c t k with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases v : LineageRootObservation.visit net keys c with
      | none => simp [LineageRootObservation.read,v] at read
      | some q =>
        cases q <;> simp only [LineageRootObservation.read,v] at read <;> simp only [blocked,v]
        case lam => obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp read; exact ih h k
        case hop => exact ih read k
        case app =>
          obtain ⟨_,h,tail⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨_,j,_⟩ := Option.map_eq_some_iff.mp tail
          simp [ih h k,ih j k]

private def unreadable (r : RefState) : Bool :=
  (Readback.graphRoot? (graphOf r.net)).isNone && !SoleFanAncestry.separate r.past &&
    (!FanStackDepth.feasible r.net 10 0 (.pin 0) ||
      blocked r.net (ResidualRequestAlignment.keyAt r) 12 ⟨[],fun _ => [],.pin 0⟩)

private theorem unreadable_sound (bad : unreadable r = true) : ¬ observation.denotes r v := by
  simp only [unreadable,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',Bool.or_eq_true] at bad
  change ¬ RetainedRoot.atRoot _ (IntervalRoot.shared _ _) _
  simp only [RetainedRoot.atRoot,bad.1.1,IntervalRoot.shared,bad.1.2,Bool.false_eq_true,if_false]
  rintro ⟨fuel,got⟩
  rcases bad.2 with bound | exact_
  · rw [FanStackDepth.no_keyed_read bound _ fuel] at got
    cases got
  · exact Bool.noConfusion (exact_.symm.trans (clear got 12))

/-- At each state take the first enabled pair. Explore both possible wirings
    of every fan. Coverage ensures this particular order always has an
    admitted continuation. A timeout supplies no obstruction. -/
private def allBad : Nat → RefState → Bool
  | 0,_ => false
  | k+1,r => match (First.moves r.net).head? with
    | none => unreadable r
    | some m => allBad k (step false r m) &&
      (!(m.a == .dupPos && m.b == .dupNeg) || allBad k (step true r m))

private theorem permitMove {r : RefState} {m : PortOrigin.Trace.Move} {d : Bool}
    (mem : m ∈ First.moves r.net)
    (ok : m.a = .dupPos → m.b = .dupNeg → Justifies R t r m.i m.j d) :
    Fires R t r (frame r m d) (step d r m) := by
  apply SourceTableSemantics.of_justified (NativeCoverageTree.next_fire mem)
  intro b paid
  change (actionOf m.a m.b d).pairing = some b at paid
  by_cases fan : m.a = .dupPos ∧ m.b = .dupNeg
  · have eq : d = b := by simpa [actionOf,fan] using paid
    exact eq ▸ ok fan.1 fan.2
  · simp [actionOf,fan] at paid

private theorem obstruction (sound : EagerBodyCriterion.InputSound D A t observation)
    (pre : Trace (Fires (reader D) t) fs (refInit A t) r) (bad : allBad k r = true) : False := by
  induction k generalizing fs r with
  | zero => contradiction
  | succ k ih =>
    cases h : (First.moves r.net).head? with
    | none =>
      have dead : NoActivePair nativeSignature r.net := by
        intro i j a b live
        have mem := (First.mem_moves r.net ⟨i,j,a,b⟩).mpr live
        simp [List.head?_eq_none_iff.mp h] at mem
      obtain ⟨_,seen,_⟩ := sound.sound pre dead
      exact unreadable_sound (by simpa [allBad,h] using bad) seen
    | some m =>
      have mem := List.mem_of_mem_head? h
      simp only [allBad,h,Bool.and_eq_true] at bad
      by_cases paired : m.a = .dupPos ∧ m.b = .dupNeg
      · have live : HistoryOracle.LiveFan r m.i m.j := by simpa [paired.1,paired.2] using (First.mem_moves ..).mp mem
        obtain ⟨d,chosen⟩ := sound.covered pre live
        have one := permitMove (m := m) mem (fun _ _ => chosen)
        apply ih (pre.append (.cons one .nil))
        cases d with
        | false => exact bad.1
        | true => simpa [paired.1,paired.2] using bad.2
      · exact ih (pre.append (.cons (permitMove (d := false) mem (fun p n => (paired ⟨p,n⟩).elim)) .nil)) bad.1

/-- The three counterfactual checks branch on every later fan bit at the
    chosen legal pair order. They never consult a source table. -/
private theorem wrongGate : allBad 34 (step true stop gateMove) = true := by decide +kernel
private theorem wrongInner : allBad 42 (step false beforeInner innerMove) = true := by decide +kernel
private theorem wrongChild : allBad 26 (step false beforeChild childMove) = true := by decide +kernel

private theorem forced (read : EagerBodyCriterion.InputSound D A t observation)
    (pre : Trace (Fires (reader D) t) fs (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) (id_ : key r p n = some k)
    (bad : allBad fuel (step (!answer) r ⟨p,n,.dupPos,.dupNeg⟩) = true) :
    ∀ b, Selects D t (compileRoot A t) k b ↔ b = answer := by
  let m : PortOrigin.Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  have base := DynamicCopyExtension.initial_on_trace pre
  have pick (b : Bool) : Justifies (reader D) t r p n b ↔ Selects D t (compileRoot A t) k b := by
    rw [SharedInputGraphSpec.named _ id_,base]; rfl
  have forbidden (h : Selects D t (compileRoot A t) k (!answer)) : False := by
    have edge := permitMove (m := m) ((First.mem_moves ..).mpr live) (fun _ _ => (pick _).mpr h)
    exact obstruction read (pre.append (.cons edge .nil)) bad
  obtain ⟨d,hit⟩ := read.covered pre live
  have must {b} (ok : Selects D t (compileRoot A t) k b) : b = answer := by
    cases b <;> cases answer <;> first | rfl | exact (forbidden ok).elim
  have yes := (pick d).mp hit
  have eq := must yes
  exact fun b => ⟨must,fun e => e ▸ eq ▸ yes⟩

/-- Coverage and correctness of the retained root on every admitted native
    halt force the complete table. The report family can be inconsistent
    or partial elsewhere, including elsewhere on this same input. -/
theorem necessary (read : EagerBodyCriterion.InputSound D place src observation) : Choices D := by
  have one := forced (answer := false) read (BodyPlacementGap.prefix_ _) BodyPlacementGap.live.1 BodyPlacementGap.live.2 wrongGate
  have p2 : Trace (Fires (reader D) src) beforeInner.past.reverse seed beforeInner := by
    apply EagerBodyObservation.permit (path 5)
    intro e mem
    have seen : records beforeInner = [(some producer,false)] := by decide +kernel
    change e ∈ records beforeInner at mem
    rw [seen,List.mem_singleton] at mem
    subst e
    exact ⟨_,rfl,(one _).mpr rfl⟩
  have two := forced (answer := true) (k := inner) read p2
    (show HistoryOracle.LiveFan beforeInner 32 37 by decide +kernel) (by decide +kernel) wrongInner
  have p3 : Trace (Fires (reader D) src) beforeChild.past.reverse seed beforeChild := by
    apply EagerBodyObservation.permit (path 6)
    intro e mem
    have seen : records beforeChild = [(some producer,false),(some inner,true)] := by decide +kernel
    change e ∈ records beforeChild at mem
    rw [seen] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_,rfl,(one _).mpr rfl⟩
    · exact ⟨_,rfl,(two _).mpr rfl⟩
  exact ⟨one,two,forced (answer := true) (k := child) read p3
    (show HistoryOracle.LiveFan beforeChild 26 19 by decide +kernel) (by decide +kernel) wrongChild⟩

theorem input_iff : EagerBodyCriterion.InputSound D place src observation ↔ Choices D := by
  refine ⟨necessary,fun choices => ⟨?_,?_⟩⟩
  · intro fs r p n path live
    have cert := certificate choices
    have pre := (SourceAllowedRuns.AgreesFrom.prefixes (cert.agrees closed)).mp path.steps
    obtain ⟨c,mem,k,orig,now⟩ := cert.enabled closed pre live
    obtain ⟨_,id_,ok⟩ := cert.choices c mem
    cases Option.some.inj (orig.symm.trans id_)
    exact ⟨c.answer,(SharedInputGraphSpec.named _ now).mpr ((RefState.initialNet_of_steps pre).symm ▸ (ok c.answer).mpr rfl)⟩
  · intro fs z path end_
    have halt : Schedule.Terminal (Unlabelled (Fires (reader D) src)) z := by
      rintro v ⟨f,⟨b,e⟩,_⟩
      exact (ref_terminal_iff (constant b) _).mpr end_ v ⟨f,e⟩
    obtain ⟨out,fin,_,read⟩ := maximal choices (.finite path.steps halt)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj fin)
    exact ⟨nf,(read _).mpr rfl,(LampingProjection.lampingResult_iff closed).mpr GroupedSelfLive.normalized⟩

/-- The slot-2 output of the gate COMM already gives a different missing
    producer. No old report exists here, even one with undecided cells. -/
theorem child_no_raw (xs w) : ¬ BodyReportExtension.raw src g child xs w := by
  have miss : ReturnCoverageAudit.missing src g child = true ∧
      (DynamicCopySockets.pin g child.1 false).isNone = true ∧
      (LampingBinderCut.window g child).isNone = true ∧
      (GroupedResidualPins.decode g child).isNone = true ∧ (EagerBodyPins.decode g child).isNone = true := by decide +kernel
  obtain ⟨old,pin,window_,res,eager⟩ := miss
  rintro ((((early|copy)|local_)|residual)|fresh)
  · exact ReturnCoverageAudit.missing_no_report closed old early
  · exact CopiedReturnCalls.silent (j := false) (Or.inl (Option.isNone_iff_eq_none.mp pin)) copy
  · obtain ⟨_,_,_,_,hit,_⟩ := local_
    simp [hit] at window_
  · obtain ⟨_,_,hit,_⟩ := residual
    simp [hit] at res
  · obtain ⟨_,_,_,_,_,hit,_⟩ := fresh
    simp [hit] at eager

end S8S10.PortOrigin.GateOperandSchedules


