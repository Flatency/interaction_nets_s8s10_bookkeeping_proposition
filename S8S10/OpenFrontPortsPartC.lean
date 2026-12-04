import S8S10.OpenFrontPortsPartB

/- The import chain deliberately serializes these bounded kernel checks under
   ordinary `lake build`, avoiding simultaneous memory-heavy certificates. -/
namespace S8S10.PortOrigin.OpenFrontPorts.Certificate

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Kernel check of the subtree with prefix [1, 0, 0]; 4 first-meeting histories. -/
theorem certificate_100 : First.check check 8 First.Certificate.branch_100 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 0, 1, 0, 0, 0]; 5 first-meeting histories. -/
theorem certificate_101000 : First.check check 5 First.Certificate.branch_101000 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 0, 1, 0, 0, 1]; 1 first-meeting histories. -/
theorem certificate_101001 : First.check check 5 First.Certificate.branch_101001 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 0, 1, 0, 0, 2]; 3 first-meeting histories. -/
theorem certificate_101002 : First.check check 5 First.Certificate.branch_101002 = true := by
  decide +kernel

theorem certificate_10100 : First.check check 6 First.Certificate.branch_10100 = true := by
  apply First.check_of_moves (ms := [⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨16, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_101000 && (First.check check 5 First.Certificate.branch_101001 && (First.check check 5 First.Certificate.branch_101002 && true))) = true
    simp only [certificate_101000, certificate_101001, certificate_101002, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 0, 1, 0, 1]; 1 first-meeting histories. -/
theorem certificate_10101 : First.check check 6 First.Certificate.branch_10101 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 0, 1, 0, 2]; 4 first-meeting histories. -/
theorem certificate_10102 : First.check check 6 First.Certificate.branch_10102 = true := by
  decide +kernel

theorem certificate_1010 : First.check check 7 First.Certificate.branch_1010 = true := by
  apply First.check_of_moves (ms := [⟨3, 19, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨16, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_10100 && (First.check check 6 First.Certificate.branch_10101 && (First.check check 6 First.Certificate.branch_10102 && true))) = true
    simp only [certificate_10100, certificate_10101, certificate_10102, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 0, 1, 1]; 4 first-meeting histories. -/
theorem certificate_1011 : First.check check 7 First.Certificate.branch_1011 = true := by
  decide +kernel

theorem certificate_101 : First.check check 8 First.Certificate.branch_101 = true := by
  apply First.check_of_moves (ms := [⟨2, 18, S8S10.Tag.lam, S8S10.Tag.app⟩, ⟨16, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 7 First.Certificate.branch_1010 && (First.check check 7 First.Certificate.branch_1011 && true)) = true
    simp only [certificate_1010, certificate_1011, Bool.and_self]

theorem certificate_10 : First.check check 9 First.Certificate.branch_10 = true := by
  apply First.check_of_moves (ms := [⟨16, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨1, 0, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 8 First.Certificate.branch_100 && (First.check check 8 First.Certificate.branch_101 && true)) = true
    simp only [certificate_100, certificate_101, Bool.and_self]

end S8S10.PortOrigin.OpenFrontPorts.Certificate
