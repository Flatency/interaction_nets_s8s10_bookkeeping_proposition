import S8S10.AddressLampingPaths
import S8S10.InterleavedEtaReadback
import S8S10.AmbientCopyObservation

namespace S8S10.PortOrigin.EtaTerminalQueries

open Lamping
open InterleavedEtaReadback (Kind Label project step clear erase unfoldGraph)
open FrontCopySoundnessTest (source terminalNet normalForm)

-- This rule selector is the existing, optional post-processing pass.
-- Inspect each actual step, stopping before a graph with no positive fans.
def follow : List Kind → Net Label → Option (Net Label)
  | [],g => some g
  | e::es,g => do
    guard (!clear g)
    let (got,h) ← step g
    guard (got == e)
    follow es h

/-- A finite trace to a genuinely stuck graph with a positive fan rules
    out a successful result at *every* fuel of this post-processing pass. -/
theorem no_unfold (path : follow es g = some z) (positive : clear z = false) (stuck : step z = none)
    (fuel : Nat) : unfoldGraph fuel g = none := by
  induction es generalizing g fuel with
  | nil =>
    cases path
    cases fuel <;> simp [unfoldGraph,positive,stuck]
  | cons e es ih =>
    cases pos : clear g with
    | true => simp [follow,pos,guard,failure] at path
    | false =>
      cases edge : step g with
      | none => simp [follow,pos,edge,guard] at path
      | some pair =>
        obtain ⟨got,h⟩ := pair
        by_cases eq : got = e
        · have tail : follow es h = some z := by simpa [follow,pos,edge,eq,guard] using path
          cases fuel with
          | zero => simp [unfoldGraph,pos]
          | succ k => simp [unfoldGraph,pos,edge,ih tail k]
        · simp [follow,pos,edge,eq,guard,failure] at path

/-- Retain only the static cut of each fan; ordinary nodes and all wires
    stay unchanged. The original terminal with full records remains available
    to the ambient reader below. -/
def cutOnly (g : Net GroupedRequestMachine.Node) : Net Label :=
  (project g).mapLabels fun (t,k) => (t,k.map fun q => (.source [],q.2))

def events : List Kind :=
  [.spreadApp,.spreadApp,.spreadApp,.spreadApp,.annihilate,.annihilate,
   .spreadApp,.spreadApp,.spreadApp,.spreadApp,.annihilate,.annihilate]

def endpoint := (follow events (cutOnly terminalNet)).getD (cutOnly terminalNet)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : follow events (cutOnly terminalNet) = some endpoint ∧
    clear endpoint = false ∧ step endpoint = none ∧
    endpoint.nodes.filterMap (fun (n,t,_) => if t == .dupPos then some n else none) = [140,143] ∧
    Readback.mate (erase endpoint) (.port 140 0) = some (.port 174 1) ∧ Readback.label (erase endpoint) 174 = some .app ∧
    Readback.mate (erase endpoint) (.port 143 0) = some (.port 158 1) ∧ Readback.label (erase endpoint) 158 = some .app := by
  refine ⟨?_,by decide +kernel,Option.isNone_iff_eq_none.mp (by decide +kernel),by decide +kernel⟩
  have hit : (follow events (cutOnly terminalNet)).isSome = true := by decide +kernel
  obtain ⟨g,eq⟩ := Option.isSome_iff_exists.mp hit
  simp [endpoint,eq]

theorem cut_only_fails (fuel : Nat) : unfoldGraph fuel (cutOnly terminalNet) = none :=
  no_unfold checked.1 checked.2.1 checked.2.2.1 fuel

/-- A decoder whose queries may see the entire retained graph can first
    read the root with enclosing-copy histories, then answer any address. -/
def ambient (g : Graph GroupedRequestMachine.Node) : AddressReadback.Query := fun p => do
  let t ← AmbientCopyObservation.atFuel g 80
  let node ← Lambda.subtermAt (LampingProjection.encode t) p
  return AG.syntaxShape node

/-- One upstream normal graph certifies every address of this physical
    terminal, even though the cut-only pass above is permanently stuck. -/
theorem covered : AddressLampingPaths.Certificate source (ambient (graphOf terminalNet)) := by
  apply (AddressLampingPaths.certificate_iff FrontCopySoundnessTest.closed).mpr
  refine ⟨normalForm,(AddressReadback.fits_iff ..).mpr ?_,FrontCopySoundnessTest.normalizes⟩
  intro p a sub
  simp [ambient,AmbientCopyObservation.terminal_read,sub]

end S8S10.PortOrigin.EtaTerminalQueries
