import S8S10.CompilerForkWire
import S8S10.CommForkPartition
import S8S10.CommForkSpecification

namespace S8S10.PortOrigin.CommForkSubdivision

open CommForkRecognition (Site Exposed)
open CommForkReport (table)
open CommForkHistories (Window)
open CommResidualPorts (cell)
open FiniteSourceHistory (step initial)
open FrozenSocketOrigins (locate)
open GroupedRequestMachine (rootRequest)
open SourcePlacementRecovery (fromGraph)
open SocketCausality (resolve)

def child (a : Site) (side : Bool) (divider : Source.Addr) : Site :=
  { a with spine := .next a.spine side divider }

theorem parent (ok : Exposed g t (child a side divider)) : Exposed g t a :=
  { ok with path := (Bool.and_eq_true_iff.mp ok.path).1 }

private theorem cells (ok : Exposed g t a) (fire : step (initial t) a.cut = some s)
    (outer : locate g (.input (.fork a.caller a.divider)) = some (.object (.splitter q)))
    (neg : locate g a.key.2 = some (.object (.splitter r))) (i j : Bool) :
    table g a.key s i j = some (cell q r i j) := by
  obtain ⟨u,d,e,q',r',_,_,o,_,_,ev,fork,req,owner,hp,moving,hn⟩ := CommForkReport.model ok
  obtain rfl := Option.some.inj (ev.fire.symm.trans fire)
  obtain ⟨o',_,_,_,pos,through,_⟩ := CommForkWalk.decoded ok.input outer ok.path
  obtain rfl := Option.some.inj (hp.symm.trans pos)
  obtain rfl := Option.some.inj (moving.symm.trans through)
  cases Option.some.inj (hn.symm.trans neg)
  exact CommResidualBinding.total ev fork req owner hp moving hn i j

/-- When two consecutive dividers are recognized, filtering the parent's
    observed wire gives precisely the child's observed wire. The two source
    histories are independent. Neither a matching of rows nor a lexical
    interval check is an input. -/
theorem rows {g : Net Tag} {a : Site} (comp : compileRoot (fromGraph g) t = g)
    (ok : Exposed g t (child a side divider))
    (fire : step (initial t) a.cut = some s)
    (win₁ : Window t a.cut xs u) (win₂ : Window t a.cut ys v) :
    ∃ cid z, resolve g (.fork a.object divider) = some (cid,.dupNeg) ∧
      rootRequest (fromGraph g) t cid = some z ∧ ∀ i j,
        (table g a.key u i side).map (fun ws => ws.filter fun w => (z.uses.get j).contains w.1.origin) =
          table g (child a side divider).key v i j := by
  have par := parent ok
  obtain ⟨n,k,pnode,cnode,wire⟩ := CommForkWalk.joins_spec (Bool.and_eq_true_iff.mp ok.path).2
  obtain ⟨_,r,_,_,pr,pn⟩ := FirstForkNative.request par.input pnode
  obtain ⟨_,z,_,_,cr,cn⟩ := FirstForkNative.request ok.input cnode
  obtain ⟨_,out⟩ := par.callerNode
  obtain ⟨_,q,_,_,_,outer⟩ := FirstForkNative.request par.input out
  have w : (compileRoot (fromGraph g) t).HasWire (.port n (if side then 2 else 1)) (.port k 0) := by
    rw [comp]; cases side <;> exact wire
  have edge := CompilerForkWire.edge_of_wire
    ((GroupedRequestMachine.rootRequest_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,pr⟩))
    ((GroupedRequestMachine.rootRequest_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,cr⟩)) w
  refine ⟨k,z,cnode,cr,fun i j => ?_⟩
  rw [CommForkHistories.same par fire win₁,CommForkHistories.same ok fire win₂,
    cells par fire outer pn,cells ok fire outer cn,Option.map_some,
    CommForkPartition.inherited q edge pr cr i j]

theorem compile_again (ct : t.Closed) :
    compileRoot (fromGraph (compileRoot A t)) t = compileRoot A t := by
  exact congrArg (fun res : Compiler.Builder × Compiler.Uses =>
    (⟨res.1.nodes.reverse,res.1.wires.reverse⟩ : Net Tag))
    (SourcePlacementRecovery.emit_eq t [] (.port 0 0) _ (SourcePlacementRecovery.agrees A ct))

theorem request_recovered (ct : t.Closed) (n : Nat) :
    rootRequest (fromGraph (compileRoot A t)) t n = rootRequest A t n := by
  have pre : Schedule.Steps (RefStep (fun _ _ _ => false)) 0 (refInit A t) (refInit A t) := .nil
  have eq := SourcePlacementRecovery.fork_of_steps ct pre n
  simp only [SourcePlacementRecovery.fork?,RefState.source_of_steps ct pre,Option.bind_some] at eq
  unfold rootRequest
  rw [show Compiler.CompiledForks.rootLookup (fromGraph (compileRoot A t)) t n = _ from eq]

open Lamping
open LampingProjection (AccessBinds encode)
open LampingCheckpointWires (seed)

/-- One upstream exposure suffices for every physical subdivision at this
    source cut. Both observations point into that graph, including when
    obtained through different finite source windows. -/
theorem witnessed (A : Placement) (ct : t.Closed) (fire : step (initial t) cut = some s) :
    let g := compileRoot A t
    ∃ (graph : AG.ActualNet (AG.Boundary (encode t))) (schemas : List AG.Schema),
      LampingProjection.FirstExposure (encode t) (cut.map LampingProjection.direction) graph schemas ∧
      AG.GraphTrace (AG.ActualNet.initial (encode t)) graph schemas ∧
      ∀ {a : Site} {side divider xs ys u v}, a.cut = cut → Exposed g t (child a side divider) →
        Window t cut xs u → Window t cut ys v →
        ∃ cid q, resolve g (.fork a.object divider) = some (cid,.dupNeg) ∧
          rootRequest (fromGraph g) t cid = some q ∧ ∀ i j, ∃ before after_,
            table g a.key u i side = some before ∧ table g (child a side divider).key v i j = some after_ ∧
            before.filter (fun w => (q.uses.get j).contains w.1.origin) = after_ ∧
            ∀ ws ∈ [before,after_], ∀ x b, (x,b) ∈ ws → ∀ rival,
              seed s (AccessBinds graph.net (.inl ())) x rival ↔ rival = b := by
  let g := compileRoot A t
  obtain ⟨z,ss,exp,tr,check_⟩ := CommForkReport.graph (g := g) ct fire
  refine ⟨z,ss,exp,tr,?_⟩
  intro a side divider xs ys u v cut_ ok one two
  subst cut
  obtain ⟨cid,q,res,req,part⟩ := rows (compile_again (A := A) ct) ok fire one two
  refine ⟨cid,q,res,req,fun i j => ?_⟩
  obtain ⟨before,bh,accessB⟩ := (check_ a (parent ok) rfl).2 i side
  obtain ⟨after_,ah,accessA⟩ := (check_ _ ok rfl).2 i j
  have rb := congrFun (congrFun (CommForkHistories.same (parent ok) fire one) i) side
  have ra := congrFun (congrFun (CommForkHistories.same ok fire two) i) j
  have pre := rb.trans bh.1
  have post := ra.trans ah.1
  have eq := part i j
  rw [pre,post] at eq
  refine ⟨before,after_,pre,post,Option.some.inj eq,?_⟩
  intro ws inside
  rcases List.mem_cons.mp inside with rfl | tail
  · exact accessB
  · obtain rfl := List.mem_singleton.mp tail
    exact accessA

/-- On the graph side of the public specification the two reports may
    choose different graph witnesses, schedules and source windows. Merely
    relating the producer keys as parent and child entails the same filter. -/
theorem graph_reports (A : Placement) (ct : t.Closed) {a : Site}
    (older : CommForkSpecification.graphs t (compileRoot A t) a.key xs w)
    (newer : CommForkSpecification.graphs t (compileRoot A t) (child a side divider).key ys v) :
    ∃ cid q, resolve (compileRoot A t) (.fork a.object divider) = some (cid,.dupNeg) ∧
      rootRequest A t cid = some q ∧ ∀ i j,
        (w i side).map (fun ws => ws.filter fun e => (q.uses.get j).contains e.1.origin) = v i j := by
  have hp := (CommForkSpecification.graphs_iff ct).mp older
  have hc := (CommForkSpecification.graphs_iff ct).mp newer
  obtain ⟨b,_,named,check_,_⟩ := hc
  cases Option.some.inj (named.symm.trans (CommForkRecognition.named _))
  have ok := CommForkRecognition.check_iff.mp check_
  obtain ⟨s,_,_,fire,_⟩ := CommForkReport.exposure ok
  obtain ⟨_,_,rfl⟩ := (CommForkHistories.reports_iff (CommForkRecognition.named a) fire).mp hp
  obtain ⟨_,_,rfl⟩ := (CommForkHistories.reports_iff (CommForkRecognition.named _) fire).mp
    ((CommForkSpecification.graphs_iff ct).mp newer)
  have win := CommForkHistories.first fire
  obtain ⟨cid,q,res,req,part⟩ := rows (compile_again (A := A) ct) ok fire win win
  exact ⟨cid,q,res,(request_recovered ct cid).symm.trans req,part⟩

end S8S10.PortOrigin.CommForkSubdivision
