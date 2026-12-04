import S8S10.GeneralPortAuditKernel

namespace S8S10.PortOrigin.GeneralPortAuditFinite

open GroupedSelfLive (src)
open GatePlacementCoverage (table core)
open GeneralPortAuditData (check safe profile)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
private theorem congr_input (A B : Placement) (es : GeneralPortAuditData.Entries)
    (net : compileRoot A src = compileRoot B src) (place : A [.arg,.body] = B [.arg,.body]) :
    check A es = check B es := by
  have miss : GeneralPortAuditData.missing A = GeneralPortAuditData.missing B := by
    funext e; simp only [GeneralPortAuditData.missing,net]
  simp only [check,safe,profile,miss,net,place]

attribute [local irreducible] check table

theorem all_masks (A : Placement) : check A (table (core A)) = true := by
  let m := (AffinePlacements.appPaths [] src).filter A
  obtain ⟨mem,net⟩ := AffinePlacements.filtered_marking src A
  have at_ (p) (h : p ∈ AffinePlacements.appPaths [] src) : AffinePlacements.place m p = A p := by
    simp [m,AffinePlacements.place,h]
  have c : core (AffinePlacements.place m) = core A := by
    simp only [core,at_ [.arg,.body] (by decide +kernel),at_ GateOperandPlacements.argumentBody (by decide +kernel),
      at_ BodyPlacementGap.gate (by decide +kernel)]
  have e := at_ [.arg,.body] (by decide +kernel)
  have seen := List.all_eq_true.mp finite m mem
  change check (AffinePlacements.place m) (table (core (AffinePlacements.place m))) = true at seen
  change compileRoot (AffinePlacements.place m) src = compileRoot A src at net
  rw [c,congr_input _ A _ net e] at seen
  exact seen

end S8S10.PortOrigin.GeneralPortAuditFinite
