import S8S10.GroupedStackOrder
import S8S10.LambdaConfluence
import S8S10.ReferenceCertificate
import S8S10.RepresentativeFire

namespace S8S10.PortOrigin.InterleavedErasureCollision

open Term (var lam app)
open Trace (Move runScript scriptOK script_reachable)
open GroupedRequestMachine (Node init erase)
open GroupedThreeUseRuns (replay replay_trace trace_physical)

/-- Both inputs use precisely these two copying contexts.
    Under λh a b, callBoth is λf.(f a)(f b), and hx is open under one extra λx. -/
private def dup := lam (app (var 0) (var 0))
private def callBoth := lam (app (app (var 0) (var 2)) (app (var 0) (var 1)))
private def hx := app (var 3) (var 0)
private def close (body : Term) := lam (lam (lam body))
private def eager : Placement := fun _ => true

def rows := close (app callBoth (lam (app dup hx)))
def columns := close (app dup (app callBoth (lam hx)))

private def ha := app (var 2) (var 1)
private def hb := app (var 2) (var 0)
def rowsNF := close (app (app ha ha) (app hb hb))
def columnsNF := close (app (app ha hb) (app ha hb))

theorem sources : rows.Closed ∧ columns.Closed ∧
    rows.NormalFormOf rowsNF ∧ columns.NormalFormOf columnsNF := by
  refine ⟨?_, ?_, Term.normalizeFor_sound (fuel := 10) (by decide +kernel),
    Term.normalizeFor_sound (fuel := 10) (by decide +kernel)⟩ <;>
    simp [rows,columns,close,callBoth,dup,hx,Term.Closed,Term.Scoped]

/-- The argument of the second h on the left is a in rows and b in columns. -/
def leaf : Source.Addr := [.body,.body,.body,.fn,.arg,.arg]

theorem different_binders :
    Source.subtermAt rowsNF leaf = some (var 1) ∧
    Source.subtermAt columnsNF leaf = some (var 0) ∧
    Source.binderAt rowsNF leaf = some [.body] ∧
    Source.binderAt columnsNF leaf = some [.body,.body] := by decide +kernel

theorem different_nf : rowsNF ≠ columnsNF := by decide +kernel

private def rowsMoves : List Move :=
  [⟨1,0,.lam,.nfrcNeg⟩, ⟨2,18,.lam,.nfrcNeg⟩, ⟨3,21,.lam,.nfrcNeg⟩,
    ⟨17,15,.nfrcPos,.app⟩, ⟨5,4,.lam,.app⟩, ⟨10,9,.lam,.dupNeg⟩,
    ⟨29,8,.lam,.app⟩, ⟨28,7,.lam,.app⟩, ⟨30,26,.dupPos,.nfrcNeg⟩,
    ⟨23,33,.nfrcPos,.nfrcNeg⟩, ⟨20,32,.nfrcPos,.nfrcNeg⟩, ⟨12,11,.lam,.app⟩,
    ⟨27,14,.nfrcPos,.dupNeg⟩, ⟨35,13,.nfrcPos,.app⟩, ⟨40,31,.nfrcPos,.dupNeg⟩,
    ⟨41,6,.nfrcPos,.app⟩, ⟨46,24,.nfrcPos,.nfrcNeg⟩, ⟨42,45,.nfrcPos,.nfrcNeg⟩,
    ⟨36,39,.nfrcPos,.nfrcNeg⟩]

private def columnsMoves : List Move :=
  [⟨1,0,.lam,.nfrcNeg⟩, ⟨2,18,.lam,.nfrcNeg⟩, ⟨3,21,.lam,.nfrcNeg⟩,
    ⟨17,15,.nfrcPos,.app⟩, ⟨5,4,.lam,.app⟩, ⟨9,8,.lam,.app⟩,
    ⟨14,13,.lam,.dupNeg⟩, ⟨29,12,.lam,.app⟩, ⟨28,11,.lam,.app⟩,
    ⟨27,31,.nfrcPos,.dupNeg⟩, ⟨32,10,.nfrcPos,.app⟩, ⟨37,7,.nfrcPos,.dupNeg⟩,
    ⟨38,6,.nfrcPos,.app⟩, ⟨43,24,.nfrcPos,.nfrcNeg⟩, ⟨39,42,.nfrcPos,.nfrcNeg⟩,
    ⟨33,36,.nfrcPos,.nfrcNeg⟩, ⟨30,26,.dupPos,.nfrcNeg⟩, ⟨23,43,.nfrcPos,.nfrcNeg⟩,
    ⟨20,42,.nfrcPos,.nfrcNeg⟩]

def rowsEnd := runScript (refInit eager rows) rowsMoves
def columnsEnd := runScript (refInit eager columns) columnsMoves

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Replay is valid for every oracle: scriptOK rejects fan/fan steps outright. -/
theorem reference_runs (o : Oracle) :
    Schedule.Steps (RefStep o) 19 (refInit eager rows) rowsEnd ∧
    Schedule.Terminal (RefStep o) rowsEnd ∧
    Schedule.Steps (RefStep o) 19 (refInit eager columns) columnsEnd ∧
    Schedule.Terminal (RefStep o) columnsEnd := by
  exact ⟨script_reachable o _ rowsMoves (by decide +kernel),
    (ReferenceCertificate.stopped_iff o _).mp (by decide +kernel),
    script_reachable o _ columnsMoves (by decide +kernel),
    (ReferenceCertificate.stopped_iff o _).mp (by decide +kernel)⟩

private def names : RepresentativeFire.Names :=
  let same : RepresentativeFire.Names := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  ((((same.adjust 34 37).adjust 37 44).adjust 37 41).adjust 38 35).adjust 43 40

/-- A permutation of whole node and wire tables after a bijection of addresses.
    The rename fixes every slot and every interface pin. -/
theorem bare_iso : graphOf rowsEnd.net = graphOf columnsEnd.net := by
  refine (graphOf_rename _ names.name names.undo names.left names.right).trans ?_
  exact Quot.sound (.order (by decide +kernel) (by decide +kernel))

private def addresses (ms : List Move) := ms.map fun m => (m.i,m.j)
private def rowsRun := replay (init eager rows) (addresses rowsMoves)
private def columnsRun := replay (init eager columns) (addresses columnsMoves)
def rowsColored := (rowsRun.get (by decide +kernel)).2
def columnsColored := (columnsRun.get (by decide +kernel)).2

private theorem colored_run {t : Term} {ms : List Move}
    (valid : (replay (init eager t) (addresses ms)).isSome)
    (passive : (((replay (init eager t) (addresses ms)).get valid).2).wires.all PassiveGraph.passive = true) :
    ∃ cs, Schedule.Trace (Fire GroupedRequestMachine.machine) cs
        (graphOf (init eager t)) (graphOf ((replay (init eager t) (addresses ms)).get valid).2) ∧ cs.length = ms.length ∧
        Schedule.Terminal (PhysStep GroupedRequestMachine.machine) (graphOf ((replay (init eager t) (addresses ms)).get valid).2) := by
  obtain ⟨tr,len⟩ := replay_trace (Option.some_get valid).symm
  exact ⟨_,trace_physical tr,by simpa [addresses] using len,
    PassiveGraph.terminal_of_passive _ _ passive⟩

theorem colored_collision :
    (∃ cs, Schedule.Trace (Fire GroupedRequestMachine.machine) cs
        (graphOf (init eager rows)) (graphOf rowsColored) ∧ cs.length = 19 ∧
        Schedule.Terminal (PhysStep GroupedRequestMachine.machine) (graphOf rowsColored)) ∧
    (∃ cs, Schedule.Trace (Fire GroupedRequestMachine.machine) cs
        (graphOf (init eager columns)) (graphOf columnsColored) ∧ cs.length = 19 ∧
        Schedule.Terminal (PhysStep GroupedRequestMachine.machine) (graphOf columnsColored)) ∧
    graphOf (erase rowsColored) = graphOf (erase columnsColored) := by
  refine ⟨colored_run (ms := rowsMoves) (t := rows) (by decide +kernel) (by decide +kernel),
    colored_run (ms := columnsMoves) (t := columns) (by decide +kernel) (by decide +kernel),?_⟩
  have left : erase rowsColored = rowsEnd.net := by decide +kernel
  have right : erase columnsColored = columnsEnd.net := by decide +kernel
  rw [left,right,bare_iso]

theorem keyed_reads :
    GroupedStackOrder.keyedRead rowsColored 12 [] (fun _ => []) (.pin 0) = some rowsNF ∧
    GroupedStackOrder.keyedRead columnsColored 12 [] (fun _ => []) (.pin 0) = some columnsNF := by
  decide +kernel

/-- Identify the request from the physical records only after checking the
    reaches and the bare isomorphism. The first negative fan below the root
    application is 43 in rows and 40 in columns. -/
private def requestKey (g : Net Node) (i : Nat) : Option GroupedStackOrder.Key := do
  let .core _ (some data) ← g.nodes.lookup i | none
  let request ← data.request
  return (request.owner,request.cut)

theorem terminal_shape :
    rowsEnd.net.nodes.length = 9 ∧ rowsEnd.net.wires.length = 14 ∧
    (rowsEnd.net.nodes.map Prod.snd).count .dupPos = 1 ∧
    (rowsEnd.net.nodes.map Prod.snd).count .dupNeg = 2 ∧
    names.name 34 = 44 ∧ names.name 43 = 40 ∧ names.name 37 = 34 := by decide +kernel

theorem request_correlations :
    (requestKey rowsColored 34).isSome ∧
    requestKey rowsColored 34 = requestKey rowsColored 43 ∧
    requestKey rowsColored 34 ≠ requestKey rowsColored 37 ∧
    (requestKey columnsColored 44).isSome ∧
    requestKey columnsColored 44 = requestKey columnsColored 34 ∧
    requestKey columnsColored 44 ≠ requestKey columnsColored 40 := by decide +kernel

/-- Even a partial observer on bare whole graphs cannot deliver a source β-NF
    on both of these terminal runs. -/
theorem no_bare_decoder (read : Graph Tag → Option Term) :
    ¬ ((∃ v, read (graphOf rowsEnd.net) = some v ∧ rows.NormalFormOf v) ∧
       (∃ v, read (graphOf columnsEnd.net) = some v ∧ columns.NormalFormOf v)) := by
  rintro ⟨⟨r,hr,nr⟩,⟨c,hc,nc⟩⟩
  rw [bare_iso,hc] at hr
  exact different_nf ((sources.2.2.1.unique nr).trans
    ((Option.some.inj hr).symm.trans (nc.unique sources.2.2.2)))

end S8S10.PortOrigin.InterleavedErasureCollision
