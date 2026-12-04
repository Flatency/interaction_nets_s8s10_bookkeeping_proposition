import S8S10.ThreeCallsPlacementReplay

namespace S8S10.PortOrigin.ThreeCallsAllPlacements
open ThreeCallsIncidence (term)

private def marking (i : Nat) := (AffinePlacements.markings term)[i]!
private def check (i : Nat) := accepted (refInit (AffinePlacements.place (marking i)) term)

-- Each closed kernel calculation has its own declaration. Keeping the
-- reductions sequential bounds memory while checking the five source bits.
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem m00 : check 0 = true := by decide +kernel
private theorem m01 : check 1 = true := by decide +kernel
private theorem m02 : check 2 = true := by decide +kernel
private theorem m03 : check 3 = true := by decide +kernel
private theorem m04 : check 4 = true := by decide +kernel
private theorem m05 : check 5 = true := by decide +kernel
private theorem m06 : check 6 = true := by decide +kernel
private theorem m07 : check 7 = true := by decide +kernel
private theorem m08 : check 8 = true := by decide +kernel
private theorem m09 : check 9 = true := by decide +kernel
private theorem m10 : check 10 = true := by decide +kernel
private theorem m11 : check 11 = true := by decide +kernel
private theorem m12 : check 12 = true := by decide +kernel
private theorem m13 : check 13 = true := by decide +kernel
private theorem m14 : check 14 = true := by decide +kernel
private theorem m15 : check 15 = true := by decide +kernel
private theorem m16 : check 16 = true := by decide +kernel
private theorem m17 : check 17 = true := by decide +kernel
private theorem m18 : check 18 = true := by decide +kernel
private theorem m19 : check 19 = true := by decide +kernel
private theorem m20 : check 20 = true := by decide +kernel
private theorem m21 : check 21 = true := by decide +kernel
private theorem m22 : check 22 = true := by decide +kernel
private theorem m23 : check 23 = true := by decide +kernel
private theorem m24 : check 24 = true := by decide +kernel
private theorem m25 : check 25 = true := by decide +kernel
private theorem m26 : check 26 = true := by decide +kernel
private theorem m27 : check 27 = true := by decide +kernel
private theorem m28 : check 28 = true := by decide +kernel
private theorem m29 : check 29 = true := by decide +kernel
private theorem m30 : check 30 = true := by decide +kernel
private theorem m31 : check 31 = true := by decide +kernel

private def indices : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]

private theorem collect (p : List Source.Addr → Bool)
    (pass : indices.all (p ∘ marking) = true) : (AffinePlacements.markings term).all p = true := by
  have enum : indices.map marking = AffinePlacements.markings term := by decide +kernel
  rw [← enum,List.all_map]
  exact pass

private theorem all32 (p : Nat → Bool)
    (p0 : p 0 = true) (p1 : p 1 = true) (p2 : p 2 = true) (p3 : p 3 = true) (p4 : p 4 = true) (p5 : p 5 = true) (p6 : p 6 = true) (p7 : p 7 = true) (p8 : p 8 = true) (p9 : p 9 = true) (p10 : p 10 = true) (p11 : p 11 = true) (p12 : p 12 = true) (p13 : p 13 = true) (p14 : p 14 = true) (p15 : p 15 = true) (p16 : p 16 = true) (p17 : p 17 = true) (p18 : p 18 = true) (p19 : p 19 = true) (p20 : p 20 = true) (p21 : p 21 = true) (p22 : p 22 = true) (p23 : p 23 = true) (p24 : p 24 = true) (p25 : p 25 = true) (p26 : p 26 = true) (p27 : p 27 = true) (p28 : p 28 = true) (p29 : p 29 = true) (p30 : p 30 = true) (p31 : p 31 = true) : indices.all p = true := by
  simp only [indices,List.all_cons,List.all_nil,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,Bool.and_self]

theorem all_checked : (AffinePlacements.markings term).all (fun m => accepted (refInit (AffinePlacements.place m) term)) = true :=
  collect _ (all32 check m00 m01 m02 m03 m04 m05 m06 m07 m08 m09 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 m21 m22 m23 m24 m25 m26 m27 m28 m29 m30 m31)
end S8S10.PortOrigin.ThreeCallsAllPlacements
