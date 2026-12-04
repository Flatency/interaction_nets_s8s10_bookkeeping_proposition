import S8S10.GateOperandSchedules
import S8S10.BodyPlacementAudit
import S8S10.ThreeCallsTerminal

namespace S8S10.PortOrigin.GateOperandPlacements

open GroupedSelfLive (src nf closed)
open GateOperandSchedules (inner child)
open BodyPlacementGap (producer)
open ProducerBindingTransport (Key)
open SocketCausality (Tree)
open SourceReportSchedules (Reports Selects reader)
open SourceTableSemantics (Fires)
open Schedule (Trace MaximalRun Unlabelled)
open TraceSourceJoin (contacts)
open GroupedResidualCertificate (entry)
open FrontCopyFanHistory (compareRequests)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The four application marks left free by the mixed gate prefix. -/
def argumentBody : Source.Addr := [.arg,.body,.fn,.body]
private def freePaths : List Source.Addr := [[],[.fn,.body,.body],[.fn,.body,.body,.fn]]

private def lamSplit := actionOf .lam .dupNeg false
private def appSplit := actionOf .lapp .dupNeg false
private def innerFan : Tree := .input (.fork [.arg,.body,.fn] (GroupedResidualPins.innerUse true))
private def gate : Tree := .input (.application BodyPlacementGap.gate)
private def gateFn : Tree := .input (.lambda [.arg,.body,.arg,.fn])
private def gateBody : Tree := .input (.lambda GroupedResidualPins.bodyLambda)
private def gateFront := Tree.output appSplit 3 gate innerFan
private def outerFront := Tree.output lamSplit 3 (.input (.lambda [.arg]))
  (.input (.fork [.fn] (GroupedResidualPins.outerUse true)))
private def bodyAppFront (b : Bool) := Tree.output appSplit (if b then 2 else 3) (.input (.application argumentBody)) outerFront
private def gateCopyFront (b : Bool) (slot : Nat) :=
  Tree.output appSplit slot (.output appSplit b.toNat gate innerFan) (bodyAppFront b)

/-- The copy of the two nested gate lambdas on the chosen input arm. -/
def copiedInner (b : Bool) : Key :=
  let fn := Tree.output lamSplit b.toNat gateFn gateFront
  let body := Tree.output lamSplit b.toNat gateBody (.output lamSplit 3 gateFn gateFront)
  let moving := gateCopyFront b 3
  (.output lamSplit 2 fn moving,.output lamSplit 3 body (.output lamSplit 3 fn moving))

/-- At a frozen argument body each COMM output faces one copied gate. -/
def copiedGate (b : Bool) : Key :=
  (.output (actionOf .dupPos .dupNeg false) (2+b.toNat) producer.1 producer.2,gateCopyFront b 2)

def entries (eager : Bool) : List (Key × Bool) :=
  if eager then [(inner,true),(producer,false),(child,true)] else
    [(inner,true),(copiedInner true,true),(copiedInner false,true),(producer,false),
     (copiedGate true,true),(copiedGate false,true)]

def cost (A : Placement) := (if A argumentBody then 31 else 52) + freePaths.countP (fun p => !(A p))

def finish (A : Placement) := ReferenceDriver.finish? compareRequests 55 (refInit A src)

private def profile (r : RefState) := (r.past.length,(contacts [] r.past.reverse).map entry,Readback.graphRoot? (graphOf r.net))
private def target (A : Placement) :=
  (cost A,(entries (A argumentBody)).map (fun (k,b) => (some k,b)),some nf)

private def check (A : Placement) : Bool := !(BodyPlacementAudit.expected A) ||
  (finish A).any (fun r => profile r == target A)

set_option maxHeartbeats 0 in
private theorem finite_audit : (AffinePlacements.markings src).all (fun m => check (AffinePlacements.place m)) = true :=
  by decide +kernel

private theorem driver (marked : BodyPlacementAudit.expected A = true) :
    ∃ z, finish A = some z ∧ profile z = target A := by
  let m := (AffinePlacements.appPaths [] src).filter A
  obtain ⟨mem,same⟩ := AffinePlacements.filtered_marking src A
  have at_ (p) (h : p ∈ AffinePlacements.appPaths [] src) : AffinePlacements.place m p = A p := by
    simp [m,AffinePlacements.place,h]
  have k0 := at_ [] (by decide +kernel)
  have k1 := at_ [.fn,.body,.body] (by decide +kernel)
  have k2 := at_ [.fn,.body,.body,.fn] (by decide +kernel)
  have k3 := at_ argumentBody (by decide +kernel)
  have k4 := at_ [.arg,.body] (by decide +kernel)
  have k5 := at_ BodyPlacementGap.gate (by decide +kernel)
  have h := List.all_eq_true.mp finite_audit m mem
  have eq : finish (AffinePlacements.place m) = finish A :=
    congrArg (fun g => ReferenceDriver.finish? compareRequests 55 (RefState.mk g [])) same
  have eq1 : BodyPlacementAudit.expected (AffinePlacements.place m) = BodyPlacementAudit.expected A := by
    simp only [BodyPlacementAudit.expected,k4,k5]
  have eq2 : target (AffinePlacements.place m) = target A := by
    simp [target,cost,freePaths,List.countP_cons,k0,k1,k2,k3]
  simp only [check,eq1,marked,Bool.not_true,Bool.false_or,eq,eq2] at h
  obtain ⟨z,found,values⟩ := (Option.any_eq_true ..).mp h
  exact ⟨z,found,beq_iff_eq.mp values⟩

/-- One complete run records every concrete producer by source addresses.
    No fan decision or terminal root is supplied by a source report. -/
theorem witness (marked : BodyPlacementAudit.expected A = true) :
    ∃ z, finish A = some z ∧ Trace (RefFire compareRequests) z.past.reverse (refInit A src) z ∧
      NoActivePair nativeSignature z.net ∧ z.past.length = cost A ∧
      (contacts [] z.past.reverse).map entry = (entries (A argumentBody)).map (fun (k,b) => (some k,b)) ∧
      Readback.graphRoot? (graphOf z.net) = some nf := by
  obtain ⟨z,found,values⟩ := driver marked
  obtain ⟨⟨k,_,pre⟩,stop⟩ := ReferenceDriver.sound found
  obtain ⟨fs,path,_⟩ := pre.labels
  have hist : z.past.reverse = fs := by simp [FixedReference.past_of_trace path,refInit]
  simp only [profile,target,Prod.mk.injEq] at values
  exact ⟨z,found,hist.symm ▸ path,(ref_terminal_iff _ _).mp stop,values⟩

/-- All interleavings of the native baseline have the indicated cost and
    result. A native agreement on its three or six answers does not itself
    produce source evidence for any of them. -/
theorem native_maximal (marked : BodyPlacementAudit.expected A = true)
    (run : MaximalRun (RefStep compareRequests) (refInit A src) out) :
    ∃ u, out = some (cost A,u) ∧ Readback.graphRoot? (graphOf u.net) = some nf ∧
      ∀ v, ResidualRequestReadback.observation.denotes u v ↔ v = nf := by
  obtain ⟨z,found,path,stop,cost_,_,root⟩ := witness marked
  obtain ⟨n,_,pre,all⟩ := NativeDriverBound.maximal_length closed found
  obtain ⟨fs,tr,len⟩ := pre.labels
  have number : z.past.length = n := by simp [FixedReference.past_of_trace tr,refInit,len]
  obtain ⟨u,rfl⟩ := all run
  cases run with
  | finite other halted =>
    have eq := ThreeCallsTerminal.terminal_graphs closed other halted path.steps ((ref_terminal_iff _ _).mpr stop)
    have rd := (congrArg Readback.graphRoot? eq).trans root
    exact ⟨u,by rw [← number,cost_],rd,fun v => by
      change RetainedRoot.atRoot _ _ _ ↔ _
      simp [RetainedRoot.atRoot,rd,eq_comm]⟩

/-- Exact selections at these finitely many keys suffice for all maximal
    schedules of the report reader, independently for each placement. -/
theorem report_maximal (marked : BodyPlacementAudit.expected A = true)
    (choices : ∀ k d, (k,d) ∈ entries (A argumentBody) → ∀ b, Selects D src (compileRoot A src) k b ↔ b = d)
    (run : MaximalRun (Unlabelled (Fires (reader D) src)) (refInit A src) out) :
    ∃ u, out = some (cost A,u) ∧ Readback.graphRoot? (graphOf u.net) = some nf ∧
      ∀ v, ResidualRequestReadback.observation.denotes u v ↔ v = nf := by
  obtain ⟨z,_,path,stop,time,keys,root⟩ := witness marked
  have cert : TerminalReportTables.Decisions D A src z.past.reverse z := by
    refine ⟨⟨_,path⟩,stop,fun c member => ?_⟩
    have seen := List.mem_map_of_mem (f := entry) member
    rw [keys] at seen
    obtain ⟨⟨k,d⟩,inside,hit⟩ := List.mem_map.mp seen
    refine ⟨k,(congrArg Prod.fst hit).symm,fun b => (choices k d inside b).trans ?_⟩
    exact congrArg (b = ·) (congrArg Prod.snd hit) |> Eq.to_iff
  obtain ⟨u,fin,graph⟩ := cert.maximal closed run
  have rd := (congrArg Readback.graphRoot? graph).trans root
  exact ⟨u,by simpa only [List.length_reverse,time] using fin,rd,fun v => by
    change RetainedRoot.atRoot _ _ _ ↔ _
    simp [RetainedRoot.atRoot,rd,eq_comm]⟩

end S8S10.PortOrigin.GateOperandPlacements

