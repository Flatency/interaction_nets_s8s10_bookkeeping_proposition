import S8S10.LampingCheckpointWires
import S8S10.LoopingCaptureSite

namespace S8S10.PortOrigin.BodyReturnCheckpoint

open Development (Mark Marked)
open Source (Addr subtermAt)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run)
open MultiOwnerBodyReturn (Window ports arm uses)
open VariablePortReference (owner observe observe?)

/-- Every reported leaf of either actual return arm is born at a substitution
    into one of the uses accepted on that arm. The source test is made
    before the contraction, including for a captured variable. -/
theorem arm_birth (w : Window f s u) (side : r = f.row ∨ r = f.col) (inside : x ∈ arm f r i) :
    ∃ m y, VariableCopyBirth.From s w.cut m y ∧ x = Lineage.inserted m y := by
  obtain ⟨m,p,n,use,leaf,rfl⟩ := MultiOwnerBodyReturn.mem_arm.mp inside
  have mem : m ∈ uses r := by cases i <;> simp_all [uses,Branches.get]
  have inBoth : m ∈ uses f.row ++ uses f.col := by
    rcases side with rfl | rfl
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ mem
  have pos := List.all_eq_true.mp w.boundUses m inBoth
  simp only [Bool.and_eq_true,beq_iff_eq] at pos
  have atLeaf := beq_iff_eq.mp (List.all_eq_true.mp w.leaves p ((BodyReturnPorts.mem_leaves ..).mpr ⟨n,leaf⟩))
  have loc := (DynamicBinderPorts.under w.object (.body :: p)).trans atLeaf
  have obj : subtermAt w.arg.erase w.host = some (.lam w.objectBody.erase) := by
    rw [CompiledIdentityWindows.erased_subtree,w.object]; rfl
  exact ⟨m,_,⟨_,_,_,_,_,_,_,w.redex,pos.1,pos.2,loc,
    (LampingProjection.descend obj (.body :: p)).trans (w.shape ▸ leaf)⟩,rfl⟩

private theorem on_arm (inside : x ∈ (ports f).all) :
    ∃ r i, (r = f.row ∨ r = f.col) ∧ x ∈ arm f r i := by
  simp only [ports,VariablePortReference.Ports.all,List.mem_append] at inside
  rcases inside with ((h | h) | h) | h
  · exact ⟨_,false,.inl rfl,h⟩
  · exact ⟨_,true,.inl rfl,h⟩
  · exact ⟨_,false,.inr rfl,h⟩
  · exact ⟨_,true,.inr rfl,h⟩

/-- A reachable input window gives total readback on all four arms of
    this socket. No post-state coverage or successful report is assumed. -/
theorem window_reads (ct : t.Closed) (ran : run (initial t) ps = some s) (w : Window f s u) :
    observe? (ports f) u = some (VariablePortReference.observe (ports f) u) := by
  have covered (x) (inside : x ∈ (ports f).all) : (owner u x).isSome = true := by
    obtain ⟨r,i,side,mem⟩ := on_arm inside
    obtain ⟨m,y,h,rfl⟩ := arm_birth w side mem
    obtain ⟨hist,real,rfl⟩ := SourceVariableHistory.complete ran (VariableCopyBirth.parent_var h)
    obtain ⟨b,_,bound⟩ := real.sound ct
    obtain ⟨_,_,_,_,_,_,_,redex,use,atM,atY,_⟩ := h
    exact Option.isSome_iff_exists.mpr ⟨_,SourceCopyOwner.at_beta ran w.step redex use atM atY bound⟩
  simp [observe?,List.all_eq_true.mpr covered,guard]

/-- Resolving the two native producers and exhibiting only the source
    input window suffices to obtain a report with the input graph. This
    makes no decision about which patch a table supports. -/
theorem report_at_copy (ct : t.Closed) (found : MultiOwnerBodyReturn.fromKey t g k = some f)
    (ran : run (initial t) ps = some s) (w : Window f s u) :
    LampingCheckpointWires.reports MultiOwnerBodyReturn.decode t g k (ps ++ [w.cut]) (VariablePortReference.observe (ports f) u) := by
  apply (LampingCheckpointWires.reports_iff ct).mpr
  exact ⟨ports f,u,by simp [MultiOwnerBodyReturn.decode,found],
    by simp [FiniteSourceHistory.run_append,ran,run,w.step],window_reads ct ran w⟩

/-- Every successful report at the native contact of the divergent example
    has the known six wires when reconstructed from the *initial* graph.
    No complete-family script for the chosen history is needed. -/
theorem looping_wires {xs rows} (hit : CaptureBodyReturn.reader AmbientCaptureReturn.looping
    LoopingCaptureSite.site 38 34 xs rows) (i j : Bool) (x b : Mark) :
    (x,b) ∈ CaptureBodyReturn.expected i j ↔ CaptureBodyReturn.domain.contains i j x ∧
      LampingCheckpointWires.after (LampingCheckpointWires.inputWire AmbientCaptureReturn.looping)
        (initial AmbientCaptureReturn.looping) xs x b := by
  have eq := LoopingCaptureSite.exact_rows hit
  obtain ⟨k,key,_,p,u,decoded,ran,seen⟩ := hit
  rw [LoopingCaptureSite.named] at key
  cases key
  simp only [MultiOwnerBodyReturn.decode,LoopingCaptureSite.found,Option.map_some,Option.some.injEq] at decoded
  subst p
  have atCell := congrFun (congrFun ((VariablePortReference.observed seen).2.symm.trans eq) i) j
  rw [CaptureBodyReturn.wires] at atCell
  have ct : AmbientCaptureReturn.looping.Closed := by
    simp [AmbientCaptureReturn.looping,AmbientCaptureReturn.input,CaptureBodyReturn.payload,
      CaptureBodyReturn.obj,ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  rw [← Option.some.inj atCell]
  exact LampingCheckpointWires.input_cell ct ran _

end S8S10.PortOrigin.BodyReturnCheckpoint
