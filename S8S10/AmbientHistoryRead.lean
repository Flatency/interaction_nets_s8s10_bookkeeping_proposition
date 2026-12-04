import S8S10.AmbientCopyObservation
import S8S10.FrontCopyFanHistory
import S8S10.PassiveReadNormal
import S8S10.ContractWellFormed

namespace S8S10.PortOrigin.AmbientHistoryRead

open GroupedRequestOrigins (History Request)
open GroupedStackOrder (Key)
open GroupedRequestMachine (erase)
variable {r : RefState}
open AmbientCopyRead (relative pop)

/-- A fan contributes its request reconstructed from its seed and producing interactions. -/
def request (r : RefState) (id : Nat) : Option Request :=
  (FrontCopyFanHistory.requestAt r id).map ResidualRequests.Descriptor.physical

/-- Query just the syntax history of a lambda entered on this traversal. -/
private def enter (r : RefState) (id : Nat) (ambient : List History) : List History :=
  match FrontCopyReplay.records r id .lam with
  | some (.syntax h) => h :: ambient
  | _ => ambient

/-- Traverse native ports. Lambda syntax histories and the variable environment
    are extended together, so an application in another branch cannot enter either. -/
def read (r : RefState) : Nat → List Nat → List History → FanContext.Context Key → Endpoint → Option Term
  | 0,_,_,_,_ => none
  | k+1,env,ambient,stack,sink => do
    match Readback.view r.net sink with
    | .binder n => (env.finIdxOf? n).map (fun i => .var i.val)
    | .abstraction n => return .lam (← read r k (n::env) (enter r n ambient) stack (.port n 2))
    | .application l h => return .app (← read r k env ambient stack l) (← read r k env ambient stack h)
    | .follow (.port n 0) =>
      let q ← request r n
      let key := (relative ambient q.owner,q.cut)
      read r k env ambient (FanContext.push key (GroupedStackOrder.branch r.net sink) stack) (.port n 0)
    | .follow _ => none
    | .stuck =>
      let some (.port n 0) := Readback.mate r.net sink | none
      guard (Readback.label r.net n == some .dupPos)
      let q ← request r n
      let (bit,rest) ← pop q ambient stack
      read r k env ambient rest (.port n (if bit then 2 else 1))

def atFuel (r : RefState) (k : Nat) := read r k [] [] (fun _ => []) (.pin 0)

private theorem lookup_node {ns : List (Nat × α)} (nd : (ns.map Prod.fst).Nodup)
    (mem : (i,v) ∈ ns) : ns.lookup i = some v := by
  induction ns with
  | nil => contradiction
  | cons node ns ih =>
    obtain ⟨n,a⟩ := node
    rcases List.mem_cons.mp mem with eq | old
    · cases eq; simp
    · obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      have ne : i ≠ n := fun eq => fresh (eq ▸ List.mem_map_of_mem (a := (i,v)) (f := Prod.fst) old)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,ih tail old]

private theorem names (nd : (r.net.nodes.map Prod.fst).Nodup) :
    ((FrontCopyReplay.decode r).nodes.map Prod.fst).Nodup := by
  simpa [FrontCopyReplay.decode,GroupedRequestMachine.decorate,List.map_map,Function.comp_def] using nd

private theorem record_of_live (nd : (r.net.nodes.map Prod.fst).Nodup) (mem : (n,tag) ∈ r.net.nodes) :
    AmbientCopyRead.record (FrontCopyReplay.decode r) n = FrontCopyReplay.records r n tag := by
  have node : (n,.core tag (FrontCopyReplay.records r n tag)) ∈ (FrontCopyReplay.decode r).nodes :=
    List.mem_map.mpr ⟨(n,tag),mem,rfl⟩
  simp [AmbientCopyRead.record,lookup_node (names nd) node]

private theorem fan_request (ct : t.Closed) (pre : Schedule.Steps (RefStep o) i (refInit A t) r)
    (nd : (r.net.nodes.map Prod.fst).Nodup) (mem : (n,tag) ∈ r.net.nodes) (fan : SoleFanAncestry.Fan tag) :
    request r n = (AmbientCopyRead.record (FrontCopyReplay.decode r) n).bind GroupedRequestOrigins.Label.request := by
  obtain ⟨d,found,rep⟩ := FrontCopyFanHistory.represents ct pre mem fan
  simp [request,found,record_of_live nd mem,ResidualCommPatch.stored rep]

private theorem enclosing_lam (nd : (r.net.nodes.map Prod.fst).Nodup) (mem : (n,.lam) ∈ r.net.nodes) :
    enter r n (AmbientCopyRead.enclosing (FrontCopyReplay.decode r) env) = AmbientCopyRead.enclosing (FrontCopyReplay.decode r) (n::env) := by
  simp only [enter,AmbientCopyRead.enclosing,List.filterMap_cons,record_of_live nd mem]
  cases FrontCopyReplay.records r n .lam with
  | none => rfl
  | some l => cases l <;> rfl

theorem read_eq (ct : t.Closed) (pre : Schedule.Steps (RefStep o) i (refInit A t) r)
    (k env st sink) :
    read r k env (AmbientCopyRead.enclosing (FrontCopyReplay.decode r) env) st sink = AmbientCopyRead.read (FrontCopyReplay.decode r) k env st sink := by
  have nd := ReachableNodeIds.of_wellFormed (reference_compiled_wellFormed ct pre)
  have bare : erase (FrontCopyReplay.decode r) = r.net := GroupedRequestMachine.erase_decorate ..
  induction k generalizing env st sink with
  | zero => rfl
  | succ k ih =>
    simp only [read,AmbientCopyRead.read,bare]
    have geom := PassiveReadNormal.geometry r.net sink
    cases how : Readback.view r.net sink with
    | binder => rfl
    | abstraction n =>
      rw [how] at geom
      cases geom with
      | lam tag _ => simp only [enclosing_lam nd (PassiveReadNormal.label_live tag),ih]
    | application => simp only [ih]
    | follow e =>
      rw [how] at geom
      cases geom with
      | follow tag _ =>
        simp only [fan_request ct pre nd (PassiveReadNormal.label_live tag) (.inr rfl),ih]
    | stuck =>
      cases atMate : Readback.mate r.net sink with
      | none => rfl
      | some e =>
        cases e with
        | pin => rfl
        | port n s =>
          cases s with
          | succ => rfl
          | zero =>
            by_cases tag : Readback.label r.net n = some .dupPos
            · simp [tag,guard,fan_request ct pre nd (PassiveReadNormal.label_live tag) (.inl rfl),ih]
            · simp [guard,tag,failure]

/-- Pointwise equality includes failure as well as success at every fuel.
    Each prefix may come from any native oracle. -/
theorem agreement (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) (fuel : Nat) :
    atFuel r fuel = AmbientCopyObservation.atFuel (graphOf (FrontCopyReplay.decode r)) fuel := by
  rw [AmbientCopyObservation.representative _ (names (ReachableNodeIds.of_wellFormed (reference_compiled_wellFormed ct pre)))]
  exact read_eq ct pre fuel [] _ _

end S8S10.PortOrigin.AmbientHistoryRead
