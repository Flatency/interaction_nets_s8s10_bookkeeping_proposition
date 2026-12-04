import S8S10.PortOriginFirstPartA

/- The import chain deliberately serializes these bounded kernel checks under
   ordinary `lake build`, avoiding simultaneous memory-heavy certificates. -/
namespace S8S10.PortOrigin.First.Certificate

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Kernel check of the subtree with prefix [0, 1, 0, 0]; 4 first-meeting histories. -/
theorem certificate_0100 : check openGoal 7 branch_0100 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 0, 1, 0, 0]; 5 first-meeting histories. -/
theorem certificate_010100 : check openGoal 5 branch_010100 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 0, 1, 0, 1]; 1 first-meeting histories. -/
theorem certificate_010101 : check openGoal 5 branch_010101 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 0, 1, 0, 2]; 3 first-meeting histories. -/
theorem certificate_010102 : check openGoal 5 branch_010102 = true := by
  decide +kernel

theorem certificate_01010 : check openGoal 6 branch_01010 = true := by
  apply check_of_moves (ms := [⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 5 branch_010100 && (check openGoal 5 branch_010101 && (check openGoal 5 branch_010102 && true))) = true
    simp only [certificate_010100, certificate_010101, certificate_010102, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 0, 1, 1]; 1 first-meeting histories. -/
theorem certificate_01011 : check openGoal 6 branch_01011 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 0, 1, 2]; 4 first-meeting histories. -/
theorem certificate_01012 : check openGoal 6 branch_01012 = true := by
  decide +kernel

theorem certificate_0101 : check openGoal 7 branch_0101 = true := by
  apply check_of_moves (ms := [⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 6 branch_01010 && (check openGoal 6 branch_01011 && (check openGoal 6 branch_01012 && true))) = true
    simp only [certificate_01010, certificate_01011, certificate_01012, Bool.and_self]

theorem certificate_010 : check openGoal 8 branch_010 = true := by
  apply check_of_moves (ms := [⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨2, 14, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 7 branch_0100 && (check openGoal 7 branch_0101 && true)) = true
    simp only [certificate_0100, certificate_0101, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 0, 0, 0]; 7 first-meeting histories. -/
theorem certificate_0110000 : check openGoal 4 branch_0110000 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 0, 0, 1]; 2 first-meeting histories. -/
theorem certificate_0110001 : check openGoal 4 branch_0110001 = true := by
  decide +kernel

theorem certificate_011000 : check openGoal 5 branch_011000 = true := by
  apply check_of_moves (ms := [⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 4 branch_0110000 && (check openGoal 4 branch_0110001 && true)) = true
    simp only [certificate_0110000, certificate_0110001, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 0, 1, 0]; 4 first-meeting histories. -/
theorem certificate_0110010 : check openGoal 4 branch_0110010 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 0, 1, 1]; 7 first-meeting histories. -/
theorem certificate_0110011 : check openGoal 4 branch_0110011 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 0, 1, 2]; 1 first-meeting histories. -/
theorem certificate_0110012 : check openGoal 4 branch_0110012 = true := by
  decide +kernel

theorem certificate_011001 : check openGoal 5 branch_011001 = true := by
  apply check_of_moves (ms := [⟨10, 24, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 4 branch_0110010 && (check openGoal 4 branch_0110011 && (check openGoal 4 branch_0110012 && true))) = true
    simp only [certificate_0110010, certificate_0110011, certificate_0110012, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 0, 2]; 5 first-meeting histories. -/
theorem certificate_011002 : check openGoal 5 branch_011002 = true := by
  decide +kernel

theorem certificate_01100 : check openGoal 6 branch_01100 = true := by
  apply check_of_moves (ms := [⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 5 branch_011000 && (check openGoal 5 branch_011001 && (check openGoal 5 branch_011002 && true))) = true
    simp only [certificate_011000, certificate_011001, certificate_011002, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 1, 0]; 5 first-meeting histories. -/
theorem certificate_011010 : check openGoal 5 branch_011010 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 1, 1, 0]; 7 first-meeting histories. -/
theorem certificate_0110110 : check openGoal 4 branch_0110110 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 1, 1, 1]; 4 first-meeting histories. -/
theorem certificate_0110111 : check openGoal 4 branch_0110111 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 1, 1, 2]; 1 first-meeting histories. -/
theorem certificate_0110112 : check openGoal 4 branch_0110112 = true := by
  decide +kernel

theorem certificate_011011 : check openGoal 5 branch_011011 = true := by
  apply check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨10, 22, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 4 branch_0110110 && (check openGoal 4 branch_0110111 && (check openGoal 4 branch_0110112 && true))) = true
    simp only [certificate_0110110, certificate_0110111, certificate_0110112, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 1, 2]; 1 first-meeting histories. -/
theorem certificate_011012 : check openGoal 5 branch_011012 = true := by
  decide +kernel

theorem certificate_01101 : check openGoal 6 branch_01101 = true := by
  apply check_of_moves (ms := [⟨10, 22, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 5 branch_011010 && (check openGoal 5 branch_011011 && (check openGoal 5 branch_011012 && true))) = true
    simp only [certificate_011010, certificate_011011, certificate_011012, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 2, 0]; 3 first-meeting histories. -/
theorem certificate_011020 : check openGoal 5 branch_011020 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 2, 1]; 5 first-meeting histories. -/
theorem certificate_011021 : check openGoal 5 branch_011021 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 0, 2, 2]; 1 first-meeting histories. -/
theorem certificate_011022 : check openGoal 5 branch_011022 = true := by
  decide +kernel

theorem certificate_01102 : check openGoal 6 branch_01102 = true := by
  apply check_of_moves (ms := [⟨21, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 5 branch_011020 && (check openGoal 5 branch_011021 && (check openGoal 5 branch_011022 && true))) = true
    simp only [certificate_011020, certificate_011021, certificate_011022, Bool.and_self]

theorem certificate_0110 : check openGoal 7 branch_0110 = true := by
  apply check_of_moves (ms := [⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 6 branch_01100 && (check openGoal 6 branch_01101 && (check openGoal 6 branch_01102 && true))) = true
    simp only [certificate_01100, certificate_01101, certificate_01102, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 1, 1, 0]; 6 first-meeting histories. -/
theorem certificate_01110 : check openGoal 6 branch_01110 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 1, 1, 0, 0]; 7 first-meeting histories. -/
theorem certificate_0111100 : check openGoal 4 branch_0111100 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 1, 1, 0, 1]; 4 first-meeting histories. -/
theorem certificate_0111101 : check openGoal 4 branch_0111101 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 1, 1, 0, 2]; 1 first-meeting histories. -/
theorem certificate_0111102 : check openGoal 4 branch_0111102 = true := by
  decide +kernel

theorem certificate_011110 : check openGoal 5 branch_011110 = true := by
  apply check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 4 branch_0111100 && (check openGoal 4 branch_0111101 && (check openGoal 4 branch_0111102 && true))) = true
    simp only [certificate_0111100, certificate_0111101, certificate_0111102, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 1, 1, 1, 1]; 5 first-meeting histories. -/
theorem certificate_011111 : check openGoal 5 branch_011111 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 1, 1, 2]; 1 first-meeting histories. -/
theorem certificate_011112 : check openGoal 5 branch_011112 = true := by
  decide +kernel

theorem certificate_01111 : check openGoal 6 branch_01111 = true := by
  apply check_of_moves (ms := [⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 5 branch_011110 && (check openGoal 5 branch_011111 && (check openGoal 5 branch_011112 && true))) = true
    simp only [certificate_011110, certificate_011111, certificate_011112, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 1, 1, 2]; 1 first-meeting histories. -/
theorem certificate_01112 : check openGoal 6 branch_01112 = true := by
  decide +kernel

theorem certificate_0111 : check openGoal 7 branch_0111 = true := by
  apply check_of_moves (ms := [⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 6 branch_01110 && (check openGoal 6 branch_01111 && (check openGoal 6 branch_01112 && true))) = true
    simp only [certificate_01110, certificate_01111, certificate_01112, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 1, 2, 0]; 4 first-meeting histories. -/
theorem certificate_01120 : check openGoal 6 branch_01120 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 2, 1, 0]; 5 first-meeting histories. -/
theorem certificate_011210 : check openGoal 5 branch_011210 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 2, 1, 1]; 3 first-meeting histories. -/
theorem certificate_011211 : check openGoal 5 branch_011211 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 1, 1, 2, 1, 2]; 1 first-meeting histories. -/
theorem certificate_011212 : check openGoal 5 branch_011212 = true := by
  decide +kernel

theorem certificate_01121 : check openGoal 6 branch_01121 = true := by
  apply check_of_moves (ms := [⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 5 branch_011210 && (check openGoal 5 branch_011211 && (check openGoal 5 branch_011212 && true))) = true
    simp only [certificate_011210, certificate_011211, certificate_011212, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 1, 1, 2, 2]; 1 first-meeting histories. -/
theorem certificate_01122 : check openGoal 6 branch_01122 = true := by
  decide +kernel

theorem certificate_0112 : check openGoal 7 branch_0112 = true := by
  apply check_of_moves (ms := [⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 6 branch_01120 && (check openGoal 6 branch_01121 && (check openGoal 6 branch_01122 && true))) = true
    simp only [certificate_01120, certificate_01121, certificate_01122, Bool.and_self]

theorem certificate_011 : check openGoal 8 branch_011 = true := by
  apply check_of_moves (ms := [⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 7 branch_0110 && (check openGoal 7 branch_0111 && (check openGoal 7 branch_0112 && true))) = true
    simp only [certificate_0110, certificate_0111, certificate_0112, Bool.and_self]

theorem certificate_01 : check openGoal 9 branch_01 = true := by
  apply check_of_moves (ms := [⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨2, 14, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 8 branch_010 && (check openGoal 8 branch_011 && true)) = true
    simp only [certificate_010, certificate_011, Bool.and_self]

theorem certificate_0 : check openGoal 10 branch_0 = true := by
  apply check_of_moves (ms := [⟨2, 14, S8S10.Tag.lam, S8S10.Tag.app⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (check openGoal 9 branch_00 && (check openGoal 9 branch_01 && true)) = true
    simp only [certificate_00, certificate_01, Bool.and_self]

end S8S10.PortOrigin.First.Certificate
