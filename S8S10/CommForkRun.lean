import S8S10.CommForkSubdivision
import S8S10.GroupedOmegaHistories

namespace S8S10.PortOrigin.CommForkRun

open Source (Addr)
open ReferenceExamples (omega)

def two := Term.app (.var 0) (.var 0)
def three := Term.app two (.var 0)
def four := Term.app two two
def left := Term.app (.lam three) (.lam four)
def source := Term.lam (.app (.app (.var 0) left) omega)
def cut : Addr := [.body,.fn,.arg]
def placement : Placement := fun p => p == cut
def start := refInit placement source
def early : List Trace.Move := [⟨5,4,.lam,.app⟩,⟨10,8,.lam,.dupNeg⟩]
def demand : Trace.Move := ⟨1,0,.lam,.nfrcNeg⟩
def early_ (swap : Bool) := if swap then demand :: early else early
def parent_ (swap : Bool) := Trace.runScript start (early_ swap)
def parentP (swap : Bool) := if swap then 29 else 26
def cross (p n : Nat) (r : RefState) := (Trace.Move.mk p n .dupPos .dupNeg).fire r
def crossed (swap : Bool) := cross (parentP swap) 14 (parent_ swap)
def frontier (swap : Bool) := if swap then crossed swap else demand.fire (crossed swap)
def kidP (swap side : Bool) := (if swap then 33 else 30) + side.toNat
def kidN (side : Bool) := if side then 16 else 15

def obj := cut ++ [Branch.arg]
def rootDiv := obj ++ [.body,.arg,.fn]
def outerDiv := cut ++ [.fn,.body,.fn,.arg]
def root : CommForkRecognition.Site := ⟨obj,cut ++ [.fn],outerDiv,.start rootDiv⟩
def child (j : Bool) : CommForkRecognition.Site :=
  {root with spine := .next root.spine j (obj ++ [.body,(if j then .arg else .fn),.arg])}

def firstMove (swap : Bool) := Trace.Move.mk (parentP swap) 14 .dupPos .dupNeg
def lastMove (swap j : Bool) := Trace.Move.mk (kidP swap j) (kidN j) .dupPos .dupNeg
def before (swap : Bool) := early_ swap ++ [firstMove swap] ++ (if swap then [] else [demand])

theorem closed : source.Closed := by simp [source,left,three,four,two,Term.Closed,Term.Scoped,omega,ReferenceExamples.dupTerm]
theorem diverges (nf : Term) : ¬ source.NormalFormOf nf := SourceHistoryContext.no_normal_form_under_binder left nf

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Includes both earlier and current COMM, with each fan step
    individually justified from the source report just before it fires. -/
theorem two_crossings (swap j : Bool) :
    Schedule.Steps (Schedule.Unlabelled (SourceTableSemantics.Fires (SourceReportSchedules.reader CommForkHistories.reports) source))
      5 start ((lastMove swap j).fire (frontier swap)) := by
  have ok : CommForkScript.accepts source start (before swap ++ [lastMove swap j]) = true := by
    cases swap <;> cases j <;> decide +kernel
  have reached := CommForkScript.reachable ok
  cases swap <;> exact reached

theorem named (swap j : Bool) : ProducerBindingTransport.key (frontier swap) (kidP swap j) (kidN j) = some (child j).key := by
  cases swap <;> cases j <;> decide +kernel

theorem same_net (swap : Bool) : (frontier swap).initialNet = start.net := by cases swap <;> rfl

theorem accepted (j : Bool) : CommForkRecognition.Exposed start.net source (child j) :=
  CommForkRecognition.check_iff.mp (by cases j <;> decide +kernel)

def afterBeta := (FiniteSourceHistory.step (FiniteSourceHistory.initial source) cut).get (by decide +kernel)
def wires (j : Bool) := CommForkReport.table start.net (child j).key afterBeta

theorem counts (side i j : Bool) : ((wires side i j).map List.length) = some (if i then 2 else 1) := by
  cases side <;> cases i <;> cases j <;> decide +kernel

theorem child_edge (side : Bool) : CompilerForkPath.edge start.net
    (Compiler.CompiledForks.rootLookup placement source) 14 side (kidN side) = true := by
  apply CompilerForkWire.edge_of_wire (A := placement) (t := source)
  · decide +kernel
  · cases side <;> decide +kernel
  · cases side <;> exact Or.inl (by decide +kernel)

/-- Filter the parent's actual observation at the physical child divider.
    The test compares the full lists, including both dynamic marks. -/
theorem inherited (side i j : Bool) :
    let sites := (GroupedRequestMachine.rootRequest placement source (kidN side)).map fun r => r.uses.get j
    (CommForkReport.table start.net root.key afterBeta i side).map (fun ws =>
      ws.filter fun w => (sites.getD []).contains w.1.origin) = wires side i j := by
  have fire : FiniteSourceHistory.step (FiniteSourceHistory.initial source) root.cut = some afterBeta := (Option.some_get _).symm
  have ok : CommForkRecognition.Exposed start.net source
      (CommForkSubdivision.child root side (obj ++ [.body,(if side then .arg else .fn),.arg])) := accepted side
  obtain ⟨cid,z,res,req,sub⟩ := CommForkSubdivision.rows (CommForkSubdivision.compile_again (A := placement) closed) ok fire
    (CommForkHistories.first fire) (CommForkHistories.first fire)
  have found : SocketCausality.resolve start.net (.fork obj (obj ++ [.body,(if side then .arg else .fn),.arg]))
      = some (kidN side,.dupNeg) := by cases side <;> decide +kernel
  obtain rfl := (Prod.mk.inj (Option.some.inj (res.symm.trans found))).1
  rw [CommForkSubdivision.request_recovered (A := placement) closed] at req
  simp only [req,Option.map_some,Option.getD_some]
  exact sub i j

/-- Independently delay the source beta by any number of omega steps. -/
theorem delayed (n : Nat) : ∃ u, CommForkHistories.Window source cut
    (List.replicate n GroupedSocketOmega.right ++ [cut]) u := by
  let orig := CompiledForkBeta.stamp cut left
  have delay : FiniteSourceHistory.run (FiniteSourceHistory.initial source) (List.replicate n GroupedSocketOmega.right) =
      some (GroupedOmegaHistories.place orig (GroupedSocketOmega.loop n)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have one : FiniteSourceHistory.step (GroupedOmegaHistories.place orig (GroupedSocketOmega.loop n)) GroupedSocketOmega.right =
          some (GroupedOmegaHistories.place orig (GroupedSocketOmega.loop (n+1))) := by
        simp only [GroupedSocketOmega.right,GroupedOmegaHistories.place,SourceHistoryContext.wrap,
          FiniteSourceHistory.step_body,FiniteSourceHistory.step_arg,OmegaDynamicSource.beta]; rfl
      rw [List.replicate_succ',CompiledIdentityBinding.after_script ih,one]
  have dis (p : Addr) (mem : p ∈ List.replicate n GroupedSocketOmega.right) : SourceDisjointHistory.Apart p cut := by
    have eq := (List.mem_replicate.mp mem).2
    subst p
    unfold SourceDisjointHistory.Apart
    decide
  obtain ⟨u,_,window⟩ := CommForkHistories.independent (s := afterBeta) (Option.some_get _).symm delay dis
  exact ⟨u,window⟩

/-- Characterize the entire table on both actual physical prefixes and
    unboundedly many source schedules, without comparing allocation IDs. -/
theorem observed (swap side : Bool) (n : Nat) :
    SourceReportSchedules.reader CommForkHistories.reports source (frontier swap) (kidP swap side) (kidN side)
      (List.replicate n GroupedSocketOmega.right ++ [cut]) w ↔ w = wires side := by
  have name := named swap side
  have fire : FiniteSourceHistory.step (FiniteSourceHistory.initial source) (child side).cut = some afterBeta := (Option.some_get _).symm
  have hit := CommForkRecognition.named (child side)
  constructor
  · rintro ⟨k,h,rep⟩
    cases Option.some.inj (h.symm.trans name)
    rw [same_net] at rep
    exact ((CommForkHistories.reports_iff hit fire).mp rep).2.2
  · rintro rfl
    refine ⟨_,name,?_⟩
    rw [same_net]
    exact (CommForkHistories.reports_iff hit fire).mpr ⟨accepted side,delayed n,rfl⟩

end S8S10.PortOrigin.CommForkRun
