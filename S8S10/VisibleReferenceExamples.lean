import S8S10.FiniteVisibleReference
import S8S10.LocalFanPatchReadCollision
import S8S10.LampingReadingObstructions
import S8S10.ThreeCallsIncidence

namespace S8S10.PortOrigin.VisibleReferenceExamples

open Schedule (Steps Trace Terminal)
open VisibleTerminalReference (Mode Halt Reading)
open FiniteVisibleReference (Test holds Suites)
open FiniteReferenceSites (Site Assignment oracle)
open SourceTableSemantics (Reader Justifies)
open InterleavedErasureCollision (rows columns rowsNF columnsNF rowsEnd columnsEnd)

private theorem frames {t : Term} (pre : Steps (RefStep o) k (refInit A t) z) :
    Trace (RefFire o) z.past.reverse (refInit A t) z := by
  obtain ⟨fs,path,len⟩ := pre.labels
  have hist : z.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace path
  simpa only [hist,List.reverse_reverse] using path

private abbrev arbitrary : Oracle := fun _ _ _ => false
private abbrev eager : Placement := fun _ => true

private def rowsH : Halt :=
  Halt.ofRun InterleavedErasureCollision.sources.1
    (frames (InterleavedErasureCollision.reference_runs arbitrary).1) (InterleavedErasureCollision.reference_runs arbitrary).2.1
private def colsH : Halt :=
  Halt.ofRun InterleavedErasureCollision.sources.2.1
    (frames (InterleavedErasureCollision.reference_runs arbitrary).2.2.1) (InterleavedErasureCollision.reference_runs arbitrary).2.2.2

/-- One test containing two executable terminal prefixes. Neither has a
    fan choice, so no finite answer table can make either one disappear. -/
def collision {view : RefState → V} (eq : view rowsEnd = view columnsEnd) : Test view :=
  .distinguish rowsH colsH eq ((LampingProjection.lampingResult_iff InterleavedErasureCollision.sources.1).mpr
    InterleavedErasureCollision.sources.2.2.1) ((LampingProjection.lampingResult_iff InterleavedErasureCollision.sources.2.1).mpr
    InterleavedErasureCollision.sources.2.2.2) InterleavedErasureCollision.different_nf

theorem collision_fails {view : RefState → V} (eq : view rowsEnd = view columnsEnd) (mode : Mode) (R : Reader)
    (fuel : Term → Nat) (f : Assignment) : ¬ holds mode R fuel (collision eq) f := by
  have both := InterleavedErasureCollision.reference_runs (oracle f)
  exact fun rejects => rejects ⟨rowsH.accepted_iff.mpr (frames both.1),colsH.accepted_iff.mpr (frames both.2.2.1)⟩

theorem no_erased_reference {view : RefState → V} (eq : view rowsEnd = view columnsEnd)
    (key : Site → K) (mode : Mode) (R : Reader) : ¬ Suites mode R key view := by
  rintro ⟨fuel,all⟩
  obtain ⟨yes,test⟩ := all [collision eq]
  exact collision_fails eq mode R fuel _ (test _ (.head _))

theorem bare (key : Site → K) (mode : Mode) (R : Reader) :
    ¬ Suites mode R key (fun r => graphOf r.net) :=
  no_erased_reference InterleavedErasureCollision.bare_iso key mode R

/-- For this pair the stored bit and the actual stack traversal suffice.
    Only the first 12 levels of the readback are requested. -/
def labelled (r : RefState) := graphOf (LocalFanPatch.decode LocalFanPatchReadCollision.bitPolicy r)

set_option maxRecDepth 100000 in
theorem bit_separates : LocalFanPatchReadCollision.bitRead (labelled rowsEnd) rowsNF ∧
    LocalFanPatchReadCollision.bitRead (labelled columnsEnd) columnsNF ∧ labelled rowsEnd ≠ labelled columnsEnd := by
  have l : LocalFanPatchReadCollision.bitRead (labelled rowsEnd) rowsNF := ⟨12,by decide +kernel⟩
  have r : LocalFanPatchReadCollision.bitRead (labelled columnsEnd) columnsNF := ⟨12,by decide +kernel⟩
  exact ⟨l,r,fun eq => InterleavedErasureCollision.different_nf
    (GroupedKeyedObservation.unique (show LocalFanPatchReadCollision.bitRead (labelled columnsEnd) rowsNF from eq ▸ l) r)⟩

namespace FalseHalt

open LampingReadingObstructions.MissingCrossing (source closed contact endpoint no_nf halt_of_ann)
private abbrev ann : Oracle := fun _ _ _ => true
private def witness : Halt := Halt.ofRun closed (frames (halt_of_ann (o := ann) rfl).1) (halt_of_ann (o := ann) rfl).2

theorem accepted : witness.accepted o ↔ o contact 14 11 = true := by
  have one : TraceSourceJoin.contacts [] endpoint.past.reverse = [⟨contact,14,11,true⟩] := rfl
  change LampingReferenceTraces.Accepts o (TraceSourceJoin.contacts [] endpoint.past.reverse) ↔ _
  rw [one]
  simp [LampingReferenceTraces.Accepts]

/-- This single terminal test forces COMM by ruling out a false halt.
    No terminal observer, even one retaining the whole past, can fix ANN. -/
theorem test_iff (view : RefState → V) (mode : Mode) (R : Reader) (fuel : Term → Nat) (f : Assignment) :
    holds mode R fuel (.normal witness : Test view) f ↔ f (contact,14,11) = false := by
  change (witness.accepted (oracle f) → ∃ v, LampingProjection.LampingResult source v) ↔ _
  rw [accepted]
  have bad : ¬ ∃ v, LampingProjection.LampingResult source v :=
    fun ⟨v,nf⟩ => no_nf v ((LampingProjection.lampingResult_iff closed).mp nf)
  cases d : f (contact,14,11) <;> simp [oracle,d,bad]

end FalseHalt

def firstThree (view : RefState → V) (e : Bool) : Test view :=
  .live ThreeCallsIncidence.closed (LampingReferenceTraces.forget (ThreeCallsIncidence.native e)) (ThreeCallsIncidence.waiting e)

/-- This live test forces COMM directly from the four lexical bindings,
    even when the assignment at other sites has no adequate observer. -/
theorem three_calls (view : RefState → V) (mode : Mode) (fuel : Term → Nat) (f : Assignment) (e : Bool) :
    holds mode GroupedIncidenceReport.extended fuel (firstThree view e) f ↔
      f (ThreeCallsIncidence.site e,ThreeCallsIncidence.pos e,11) = false := by
  let o := oracle f
  have no : LampingReferenceTraces.Accepts o (TraceSourceJoin.contacts [] (ThreeCallsIncidence.frames e)) := by
    simp [LampingReferenceTraces.Accepts,(ThreeCallsIncidence.no_earlier_choice e).2]
  have law := (ThreeCallsIncidence.restored e).1
  change (_ → _) ↔ _
  rw [imp_iff_right no]
  cases mode with
  | admitted => exact law _
  | exact =>
    constructor
    · exact fun all => (law _).mp ((all _).mpr rfl)
    · intro yes b
      exact (law b).trans (by rw [yes]; exact eq_comm)

end S8S10.PortOrigin.VisibleReferenceExamples
