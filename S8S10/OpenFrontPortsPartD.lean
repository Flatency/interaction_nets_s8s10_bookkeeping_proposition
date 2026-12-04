import S8S10.OpenFrontPortsPartC

/- The import chain deliberately serializes these bounded kernel checks under
   ordinary `lake build`, avoiding simultaneous memory-heavy certificates. -/
namespace S8S10.PortOrigin.OpenFrontPorts.Certificate

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 0, 0, 0]; 7 first-meeting histories. -/
theorem certificate_1100000 : First.check check 4 First.Certificate.branch_1100000 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 0, 0, 1]; 2 first-meeting histories. -/
theorem certificate_1100001 : First.check check 4 First.Certificate.branch_1100001 = true := by
  decide +kernel

theorem certificate_110000 : First.check check 5 First.Certificate.branch_110000 = true := by
  apply First.check_of_moves (ms := [⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_1100000 && (First.check check 4 First.Certificate.branch_1100001 && true)) = true
    simp only [certificate_1100000, certificate_1100001, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 0, 1, 0]; 4 first-meeting histories. -/
theorem certificate_1100010 : First.check check 4 First.Certificate.branch_1100010 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 0, 1, 1]; 7 first-meeting histories. -/
theorem certificate_1100011 : First.check check 4 First.Certificate.branch_1100011 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 0, 1, 2]; 1 first-meeting histories. -/
theorem certificate_1100012 : First.check check 4 First.Certificate.branch_1100012 = true := by
  decide +kernel

theorem certificate_110001 : First.check check 5 First.Certificate.branch_110001 = true := by
  apply First.check_of_moves (ms := [⟨10, 24, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_1100010 && (First.check check 4 First.Certificate.branch_1100011 && (First.check check 4 First.Certificate.branch_1100012 && true))) = true
    simp only [certificate_1100010, certificate_1100011, certificate_1100012, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 0, 2]; 5 first-meeting histories. -/
theorem certificate_110002 : First.check check 5 First.Certificate.branch_110002 = true := by
  decide +kernel

theorem certificate_11000 : First.check check 6 First.Certificate.branch_11000 = true := by
  apply First.check_of_moves (ms := [⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_110000 && (First.check check 5 First.Certificate.branch_110001 && (First.check check 5 First.Certificate.branch_110002 && true))) = true
    simp only [certificate_110000, certificate_110001, certificate_110002, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 1, 0]; 5 first-meeting histories. -/
theorem certificate_110010 : First.check check 5 First.Certificate.branch_110010 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 1, 1, 0]; 7 first-meeting histories. -/
theorem certificate_1100110 : First.check check 4 First.Certificate.branch_1100110 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 1, 1, 1]; 4 first-meeting histories. -/
theorem certificate_1100111 : First.check check 4 First.Certificate.branch_1100111 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 1, 1, 2]; 1 first-meeting histories. -/
theorem certificate_1100112 : First.check check 4 First.Certificate.branch_1100112 = true := by
  decide +kernel

theorem certificate_110011 : First.check check 5 First.Certificate.branch_110011 = true := by
  apply First.check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨10, 22, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_1100110 && (First.check check 4 First.Certificate.branch_1100111 && (First.check check 4 First.Certificate.branch_1100112 && true))) = true
    simp only [certificate_1100110, certificate_1100111, certificate_1100112, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 1, 2]; 1 first-meeting histories. -/
theorem certificate_110012 : First.check check 5 First.Certificate.branch_110012 = true := by
  decide +kernel

theorem certificate_11001 : First.check check 6 First.Certificate.branch_11001 = true := by
  apply First.check_of_moves (ms := [⟨10, 22, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_110010 && (First.check check 5 First.Certificate.branch_110011 && (First.check check 5 First.Certificate.branch_110012 && true))) = true
    simp only [certificate_110010, certificate_110011, certificate_110012, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 2, 0]; 3 first-meeting histories. -/
theorem certificate_110020 : First.check check 5 First.Certificate.branch_110020 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 2, 1]; 5 first-meeting histories. -/
theorem certificate_110021 : First.check check 5 First.Certificate.branch_110021 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 0, 2, 2]; 1 first-meeting histories. -/
theorem certificate_110022 : First.check check 5 First.Certificate.branch_110022 = true := by
  decide +kernel

theorem certificate_11002 : First.check check 6 First.Certificate.branch_11002 = true := by
  apply First.check_of_moves (ms := [⟨21, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_110020 && (First.check check 5 First.Certificate.branch_110021 && (First.check check 5 First.Certificate.branch_110022 && true))) = true
    simp only [certificate_110020, certificate_110021, certificate_110022, Bool.and_self]

theorem certificate_1100 : First.check check 7 First.Certificate.branch_1100 = true := by
  apply First.check_of_moves (ms := [⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_11000 && (First.check check 6 First.Certificate.branch_11001 && (First.check check 6 First.Certificate.branch_11002 && true))) = true
    simp only [certificate_11000, certificate_11001, certificate_11002, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 0, 1, 0]; 6 first-meeting histories. -/
theorem certificate_11010 : First.check check 6 First.Certificate.branch_11010 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 1, 1, 0, 0]; 7 first-meeting histories. -/
theorem certificate_1101100 : First.check check 4 First.Certificate.branch_1101100 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 1, 1, 0, 1]; 4 first-meeting histories. -/
theorem certificate_1101101 : First.check check 4 First.Certificate.branch_1101101 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 1, 1, 0, 2]; 1 first-meeting histories. -/
theorem certificate_1101102 : First.check check 4 First.Certificate.branch_1101102 = true := by
  decide +kernel

theorem certificate_110110 : First.check check 5 First.Certificate.branch_110110 = true := by
  apply First.check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_1101100 && (First.check check 4 First.Certificate.branch_1101101 && (First.check check 4 First.Certificate.branch_1101102 && true))) = true
    simp only [certificate_1101100, certificate_1101101, certificate_1101102, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 0, 1, 1, 1]; 5 first-meeting histories. -/
theorem certificate_110111 : First.check check 5 First.Certificate.branch_110111 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 1, 1, 2]; 1 first-meeting histories. -/
theorem certificate_110112 : First.check check 5 First.Certificate.branch_110112 = true := by
  decide +kernel

theorem certificate_11011 : First.check check 6 First.Certificate.branch_11011 = true := by
  apply First.check_of_moves (ms := [⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_110110 && (First.check check 5 First.Certificate.branch_110111 && (First.check check 5 First.Certificate.branch_110112 && true))) = true
    simp only [certificate_110110, certificate_110111, certificate_110112, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 0, 1, 2]; 1 first-meeting histories. -/
theorem certificate_11012 : First.check check 6 First.Certificate.branch_11012 = true := by
  decide +kernel

theorem certificate_1101 : First.check check 7 First.Certificate.branch_1101 = true := by
  apply First.check_of_moves (ms := [⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_11010 && (First.check check 6 First.Certificate.branch_11011 && (First.check check 6 First.Certificate.branch_11012 && true))) = true
    simp only [certificate_11010, certificate_11011, certificate_11012, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 0, 2, 0]; 4 first-meeting histories. -/
theorem certificate_11020 : First.check check 6 First.Certificate.branch_11020 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 2, 1, 0]; 5 first-meeting histories. -/
theorem certificate_110210 : First.check check 5 First.Certificate.branch_110210 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 2, 1, 1]; 3 first-meeting histories. -/
theorem certificate_110211 : First.check check 5 First.Certificate.branch_110211 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 0, 2, 1, 2]; 1 first-meeting histories. -/
theorem certificate_110212 : First.check check 5 First.Certificate.branch_110212 = true := by
  decide +kernel

theorem certificate_11021 : First.check check 6 First.Certificate.branch_11021 = true := by
  apply First.check_of_moves (ms := [⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_110210 && (First.check check 5 First.Certificate.branch_110211 && (First.check check 5 First.Certificate.branch_110212 && true))) = true
    simp only [certificate_110210, certificate_110211, certificate_110212, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 0, 2, 2]; 1 first-meeting histories. -/
theorem certificate_11022 : First.check check 6 First.Certificate.branch_11022 = true := by
  decide +kernel

theorem certificate_1102 : First.check check 7 First.Certificate.branch_1102 = true := by
  apply First.check_of_moves (ms := [⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_11020 && (First.check check 6 First.Certificate.branch_11021 && (First.check check 6 First.Certificate.branch_11022 && true))) = true
    simp only [certificate_11020, certificate_11021, certificate_11022, Bool.and_self]

theorem certificate_110 : First.check check 8 First.Certificate.branch_110 = true := by
  apply First.check_of_moves (ms := [⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 7 First.Certificate.branch_1100 && (First.check check 7 First.Certificate.branch_1101 && (First.check check 7 First.Certificate.branch_1102 && true))) = true
    simp only [certificate_1100, certificate_1101, certificate_1102, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 1, 0]; 4 first-meeting histories. -/
theorem certificate_1110 : First.check check 7 First.Certificate.branch_1110 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 1, 1, 0, 0]; 5 first-meeting histories. -/
theorem certificate_111100 : First.check check 5 First.Certificate.branch_111100 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 1, 1, 0, 1]; 1 first-meeting histories. -/
theorem certificate_111101 : First.check check 5 First.Certificate.branch_111101 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 1, 1, 0, 2]; 3 first-meeting histories. -/
theorem certificate_111102 : First.check check 5 First.Certificate.branch_111102 = true := by
  decide +kernel

theorem certificate_11110 : First.check check 6 First.Certificate.branch_11110 = true := by
  apply First.check_of_moves (ms := [⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_111100 && (First.check check 5 First.Certificate.branch_111101 && (First.check check 5 First.Certificate.branch_111102 && true))) = true
    simp only [certificate_111100, certificate_111101, certificate_111102, Bool.and_self]

/-- Kernel check of the subtree with prefix [1, 1, 1, 1, 1]; 1 first-meeting histories. -/
theorem certificate_11111 : First.check check 6 First.Certificate.branch_11111 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [1, 1, 1, 1, 2]; 4 first-meeting histories. -/
theorem certificate_11112 : First.check check 6 First.Certificate.branch_11112 = true := by
  decide +kernel

theorem certificate_1111 : First.check check 7 First.Certificate.branch_1111 = true := by
  apply First.check_of_moves (ms := [⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_11110 && (First.check check 6 First.Certificate.branch_11111 && (First.check check 6 First.Certificate.branch_11112 && true))) = true
    simp only [certificate_11110, certificate_11111, certificate_11112, Bool.and_self]

theorem certificate_111 : First.check check 8 First.Certificate.branch_111 = true := by
  apply First.check_of_moves (ms := [⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨2, 14, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 7 First.Certificate.branch_1110 && (First.check check 7 First.Certificate.branch_1111 && true)) = true
    simp only [certificate_1110, certificate_1111, Bool.and_self]

theorem certificate_11 : First.check check 9 First.Certificate.branch_11 = true := by
  apply First.check_of_moves (ms := [⟨2, 14, S8S10.Tag.lam, S8S10.Tag.app⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 8 First.Certificate.branch_110 && (First.check check 8 First.Certificate.branch_111 && true)) = true
    simp only [certificate_110, certificate_111, Bool.and_self]

theorem certificate_1 : First.check check 10 First.Certificate.branch_1 = true := by
  apply First.check_of_moves (ms := [⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨1, 0, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 9 First.Certificate.branch_10 && (First.check check 9 First.Certificate.branch_11 && true)) = true
    simp only [certificate_10, certificate_11, Bool.and_self]

theorem certificate_ : First.check check 11 Trace.openStart = true := by
  apply First.check_of_moves (ms := [⟨1, 0, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 10 First.Certificate.branch_0 && (First.check check 10 First.Certificate.branch_1 && true)) = true
    simp only [certificate_0, certificate_1, Bool.and_self]

end S8S10.PortOrigin.OpenFrontPorts.Certificate
