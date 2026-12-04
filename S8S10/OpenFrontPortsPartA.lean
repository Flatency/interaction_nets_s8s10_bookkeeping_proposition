import S8S10.OpenFrontPortsCore
import S8S10.PortOriginFirstStates

/- The import chain deliberately serializes these bounded kernel checks under
   ordinary `lake build`, avoiding simultaneous memory-heavy certificates. -/
namespace S8S10.PortOrigin.OpenFrontPorts.Certificate

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 0, 0, 0]; 3 first-meeting histories. -/
theorem certificate_0000000 : First.check check 4 First.Certificate.branch_0000000 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 0, 0, 1]; 7 first-meeting histories. -/
theorem certificate_0000001 : First.check check 4 First.Certificate.branch_0000001 = true := by
  decide +kernel

theorem certificate_000000 : First.check check 5 First.Certificate.branch_000000 = true := by
  apply First.check_of_moves (ms := [⟨23, 21, S8S10.Tag.lam, S8S10.Tag.app⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0000000 && (First.check check 4 First.Certificate.branch_0000001 && true)) = true
    simp only [certificate_0000000, certificate_0000001, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 0, 1, 0]; 2 first-meeting histories. -/
theorem certificate_0000010 : First.check check 4 First.Certificate.branch_0000010 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 0, 1, 1]; 7 first-meeting histories. -/
theorem certificate_0000011 : First.check check 4 First.Certificate.branch_0000011 = true := by
  decide +kernel

theorem certificate_000001 : First.check check 5 First.Certificate.branch_000001 = true := by
  apply First.check_of_moves (ms := [⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0000010 && (First.check check 4 First.Certificate.branch_0000011 && true)) = true
    simp only [certificate_0000010, certificate_0000011, Bool.and_self]

theorem certificate_00000 : First.check check 6 First.Certificate.branch_00000 = true := by
  apply First.check_of_moves (ms := [⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_000000 && (First.check check 5 First.Certificate.branch_000001 && true)) = true
    simp only [certificate_000000, certificate_000001, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 1, 0, 0]; 3 first-meeting histories. -/
theorem certificate_0000100 : First.check check 4 First.Certificate.branch_0000100 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 1, 0, 1]; 7 first-meeting histories. -/
theorem certificate_0000101 : First.check check 4 First.Certificate.branch_0000101 = true := by
  decide +kernel

theorem certificate_000010 : First.check check 5 First.Certificate.branch_000010 = true := by
  apply First.check_of_moves (ms := [⟨21, 25, S8S10.Tag.lam, S8S10.Tag.app⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0000100 && (First.check check 4 First.Certificate.branch_0000101 && true)) = true
    simp only [certificate_0000100, certificate_0000101, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 1, 1, 0]; 4 first-meeting histories. -/
theorem certificate_0000110 : First.check check 4 First.Certificate.branch_0000110 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 1, 1, 1]; 1 first-meeting histories. -/
theorem certificate_0000111 : First.check check 4 First.Certificate.branch_0000111 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 1, 1, 2]; 7 first-meeting histories. -/
theorem certificate_0000112 : First.check check 4 First.Certificate.branch_0000112 = true := by
  decide +kernel

theorem certificate_000011 : First.check check 5 First.Certificate.branch_000011 = true := by
  apply First.check_of_moves (ms := [⟨10, 24, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0000110 && (First.check check 4 First.Certificate.branch_0000111 && (First.check check 4 First.Certificate.branch_0000112 && true))) = true
    simp only [certificate_0000110, certificate_0000111, certificate_0000112, Bool.and_self]

theorem certificate_00001 : First.check check 6 First.Certificate.branch_00001 = true := by
  apply First.check_of_moves (ms := [⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_000010 && (First.check check 5 First.Certificate.branch_000011 && true)) = true
    simp only [certificate_000010, certificate_000011, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 2, 0]; 5 first-meeting histories. -/
theorem certificate_000020 : First.check check 5 First.Certificate.branch_000020 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 2, 1, 0]; 2 first-meeting histories. -/
theorem certificate_0000210 : First.check check 4 First.Certificate.branch_0000210 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 2, 1, 1]; 7 first-meeting histories. -/
theorem certificate_0000211 : First.check check 4 First.Certificate.branch_0000211 = true := by
  decide +kernel

theorem certificate_000021 : First.check check 5 First.Certificate.branch_000021 = true := by
  apply First.check_of_moves (ms := [⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0000210 && (First.check check 4 First.Certificate.branch_0000211 && true)) = true
    simp only [certificate_0000210, certificate_0000211, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 2, 2, 0]; 4 first-meeting histories. -/
theorem certificate_0000220 : First.check check 4 First.Certificate.branch_0000220 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 2, 2, 1]; 1 first-meeting histories. -/
theorem certificate_0000221 : First.check check 4 First.Certificate.branch_0000221 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 0, 2, 2, 2]; 7 first-meeting histories. -/
theorem certificate_0000222 : First.check check 4 First.Certificate.branch_0000222 = true := by
  decide +kernel

theorem certificate_000022 : First.check check 5 First.Certificate.branch_000022 = true := by
  apply First.check_of_moves (ms := [⟨10, 24, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0000220 && (First.check check 4 First.Certificate.branch_0000221 && (First.check check 4 First.Certificate.branch_0000222 && true))) = true
    simp only [certificate_0000220, certificate_0000221, certificate_0000222, Bool.and_self]

theorem certificate_00002 : First.check check 6 First.Certificate.branch_00002 = true := by
  apply First.check_of_moves (ms := [⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_000020 && (First.check check 5 First.Certificate.branch_000021 && (First.check check 5 First.Certificate.branch_000022 && true))) = true
    simp only [certificate_000020, certificate_000021, certificate_000022, Bool.and_self]

theorem certificate_0000 : First.check check 7 First.Certificate.branch_0000 = true := by
  apply First.check_of_moves (ms := [⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_00000 && (First.check check 6 First.Certificate.branch_00001 && (First.check check 6 First.Certificate.branch_00002 && true))) = true
    simp only [certificate_00000, certificate_00001, certificate_00002, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 1, 0, 0, 0]; 3 first-meeting histories. -/
theorem certificate_0001000 : First.check check 4 First.Certificate.branch_0001000 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 1, 0, 0, 1]; 7 first-meeting histories. -/
theorem certificate_0001001 : First.check check 4 First.Certificate.branch_0001001 = true := by
  decide +kernel

theorem certificate_000100 : First.check check 5 First.Certificate.branch_000100 = true := by
  apply First.check_of_moves (ms := [⟨19, 25, S8S10.Tag.lam, S8S10.Tag.app⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0001000 && (First.check check 4 First.Certificate.branch_0001001 && true)) = true
    simp only [certificate_0001000, certificate_0001001, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 1, 0, 1, 0]; 4 first-meeting histories. -/
theorem certificate_0001010 : First.check check 4 First.Certificate.branch_0001010 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 1, 0, 1, 1]; 1 first-meeting histories. -/
theorem certificate_0001011 : First.check check 4 First.Certificate.branch_0001011 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 1, 0, 1, 2]; 7 first-meeting histories. -/
theorem certificate_0001012 : First.check check 4 First.Certificate.branch_0001012 = true := by
  decide +kernel

theorem certificate_000101 : First.check check 5 First.Certificate.branch_000101 = true := by
  apply First.check_of_moves (ms := [⟨10, 22, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0001010 && (First.check check 4 First.Certificate.branch_0001011 && (First.check check 4 First.Certificate.branch_0001012 && true))) = true
    simp only [certificate_0001010, certificate_0001011, certificate_0001012, Bool.and_self]

theorem certificate_00010 : First.check check 6 First.Certificate.branch_00010 = true := by
  apply First.check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_000100 && (First.check check 5 First.Certificate.branch_000101 && true)) = true
    simp only [certificate_000100, certificate_000101, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 1, 1, 0]; 5 first-meeting histories. -/
theorem certificate_000110 : First.check check 5 First.Certificate.branch_000110 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 1, 1, 1]; 1 first-meeting histories. -/
theorem certificate_000111 : First.check check 5 First.Certificate.branch_000111 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 1, 1, 2, 0]; 7 first-meeting histories. -/
theorem certificate_0001120 : First.check check 4 First.Certificate.branch_0001120 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 1, 1, 2, 1]; 4 first-meeting histories. -/
theorem certificate_0001121 : First.check check 4 First.Certificate.branch_0001121 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 1, 1, 2, 2]; 1 first-meeting histories. -/
theorem certificate_0001122 : First.check check 4 First.Certificate.branch_0001122 = true := by
  decide +kernel

theorem certificate_000112 : First.check check 5 First.Certificate.branch_000112 = true := by
  apply First.check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨10, 22, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0001120 && (First.check check 4 First.Certificate.branch_0001121 && (First.check check 4 First.Certificate.branch_0001122 && true))) = true
    simp only [certificate_0001120, certificate_0001121, certificate_0001122, Bool.and_self]

theorem certificate_00011 : First.check check 6 First.Certificate.branch_00011 = true := by
  apply First.check_of_moves (ms := [⟨10, 22, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_000110 && (First.check check 5 First.Certificate.branch_000111 && (First.check check 5 First.Certificate.branch_000112 && true))) = true
    simp only [certificate_000110, certificate_000111, certificate_000112, Bool.and_self]

theorem certificate_0001 : First.check check 7 First.Certificate.branch_0001 = true := by
  apply First.check_of_moves (ms := [⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_00010 && (First.check check 6 First.Certificate.branch_00011 && true)) = true
    simp only [certificate_00010, certificate_00011, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 0, 0]; 3 first-meeting histories. -/
theorem certificate_000200 : First.check check 5 First.Certificate.branch_000200 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 0, 1]; 5 first-meeting histories. -/
theorem certificate_000201 : First.check check 5 First.Certificate.branch_000201 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 0, 2]; 1 first-meeting histories. -/
theorem certificate_000202 : First.check check 5 First.Certificate.branch_000202 = true := by
  decide +kernel

theorem certificate_00020 : First.check check 6 First.Certificate.branch_00020 = true := by
  apply First.check_of_moves (ms := [⟨21, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_000200 && (First.check check 5 First.Certificate.branch_000201 && (First.check check 5 First.Certificate.branch_000202 && true))) = true
    simp only [certificate_000200, certificate_000201, certificate_000202, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 1, 0, 0]; 2 first-meeting histories. -/
theorem certificate_0002100 : First.check check 4 First.Certificate.branch_0002100 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 1, 0, 1]; 7 first-meeting histories. -/
theorem certificate_0002101 : First.check check 4 First.Certificate.branch_0002101 = true := by
  decide +kernel

theorem certificate_000210 : First.check check 5 First.Certificate.branch_000210 = true := by
  apply First.check_of_moves (ms := [⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0002100 && (First.check check 4 First.Certificate.branch_0002101 && true)) = true
    simp only [certificate_0002100, certificate_0002101, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 1, 1]; 5 first-meeting histories. -/
theorem certificate_000211 : First.check check 5 First.Certificate.branch_000211 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 1, 2, 0]; 4 first-meeting histories. -/
theorem certificate_0002120 : First.check check 4 First.Certificate.branch_0002120 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 1, 2, 1]; 7 first-meeting histories. -/
theorem certificate_0002121 : First.check check 4 First.Certificate.branch_0002121 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 1, 2, 2]; 1 first-meeting histories. -/
theorem certificate_0002122 : First.check check 4 First.Certificate.branch_0002122 = true := by
  decide +kernel

theorem certificate_000212 : First.check check 5 First.Certificate.branch_000212 = true := by
  apply First.check_of_moves (ms := [⟨10, 24, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0002120 && (First.check check 4 First.Certificate.branch_0002121 && (First.check check 4 First.Certificate.branch_0002122 && true))) = true
    simp only [certificate_0002120, certificate_0002121, certificate_0002122, Bool.and_self]

theorem certificate_00021 : First.check check 6 First.Certificate.branch_00021 = true := by
  apply First.check_of_moves (ms := [⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_000210 && (First.check check 5 First.Certificate.branch_000211 && (First.check check 5 First.Certificate.branch_000212 && true))) = true
    simp only [certificate_000210, certificate_000211, certificate_000212, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 2, 0]; 5 first-meeting histories. -/
theorem certificate_000220 : First.check check 5 First.Certificate.branch_000220 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 2, 1]; 1 first-meeting histories. -/
theorem certificate_000221 : First.check check 5 First.Certificate.branch_000221 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 2, 2, 0]; 7 first-meeting histories. -/
theorem certificate_0002220 : First.check check 4 First.Certificate.branch_0002220 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 2, 2, 1]; 4 first-meeting histories. -/
theorem certificate_0002221 : First.check check 4 First.Certificate.branch_0002221 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 0, 2, 2, 2, 2]; 1 first-meeting histories. -/
theorem certificate_0002222 : First.check check 4 First.Certificate.branch_0002222 = true := by
  decide +kernel

theorem certificate_000222 : First.check check 5 First.Certificate.branch_000222 = true := by
  apply First.check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨10, 22, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0002220 && (First.check check 4 First.Certificate.branch_0002221 && (First.check check 4 First.Certificate.branch_0002222 && true))) = true
    simp only [certificate_0002220, certificate_0002221, certificate_0002222, Bool.and_self]

theorem certificate_00022 : First.check check 6 First.Certificate.branch_00022 = true := by
  apply First.check_of_moves (ms := [⟨10, 22, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_000220 && (First.check check 5 First.Certificate.branch_000221 && (First.check check 5 First.Certificate.branch_000222 && true))) = true
    simp only [certificate_000220, certificate_000221, certificate_000222, Bool.and_self]

theorem certificate_0002 : First.check check 7 First.Certificate.branch_0002 = true := by
  apply First.check_of_moves (ms := [⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_00020 && (First.check check 6 First.Certificate.branch_00021 && (First.check check 6 First.Certificate.branch_00022 && true))) = true
    simp only [certificate_00020, certificate_00021, certificate_00022, Bool.and_self]

theorem certificate_000 : First.check check 8 First.Certificate.branch_000 = true := by
  apply First.check_of_moves (ms := [⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 7 First.Certificate.branch_0000 && (First.check check 7 First.Certificate.branch_0001 && (First.check check 7 First.Certificate.branch_0002 && true))) = true
    simp only [certificate_0000, certificate_0001, certificate_0002, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 1, 0, 0, 0, 0]; 3 first-meeting histories. -/
theorem certificate_0010000 : First.check check 4 First.Certificate.branch_0010000 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 0, 0, 0, 1]; 7 first-meeting histories. -/
theorem certificate_0010001 : First.check check 4 First.Certificate.branch_0010001 = true := by
  decide +kernel

theorem certificate_001000 : First.check check 5 First.Certificate.branch_001000 = true := by
  apply First.check_of_moves (ms := [⟨16, 25, S8S10.Tag.lam, S8S10.Tag.app⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0010000 && (First.check check 4 First.Certificate.branch_0010001 && true)) = true
    simp only [certificate_0010000, certificate_0010001, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 1, 0, 0, 1, 0]; 4 first-meeting histories. -/
theorem certificate_0010010 : First.check check 4 First.Certificate.branch_0010010 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 0, 0, 1, 1]; 1 first-meeting histories. -/
theorem certificate_0010011 : First.check check 4 First.Certificate.branch_0010011 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 0, 0, 1, 2]; 7 first-meeting histories. -/
theorem certificate_0010012 : First.check check 4 First.Certificate.branch_0010012 = true := by
  decide +kernel

theorem certificate_001001 : First.check check 5 First.Certificate.branch_001001 = true := by
  apply First.check_of_moves (ms := [⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0010010 && (First.check check 4 First.Certificate.branch_0010011 && (First.check check 4 First.Certificate.branch_0010012 && true))) = true
    simp only [certificate_0010010, certificate_0010011, certificate_0010012, Bool.and_self]

theorem certificate_00100 : First.check check 6 First.Certificate.branch_00100 = true := by
  apply First.check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_001000 && (First.check check 5 First.Certificate.branch_001001 && true)) = true
    simp only [certificate_001000, certificate_001001, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 1, 0, 1, 0]; 5 first-meeting histories. -/
theorem certificate_001010 : First.check check 5 First.Certificate.branch_001010 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 0, 1, 1]; 1 first-meeting histories. -/
theorem certificate_001011 : First.check check 5 First.Certificate.branch_001011 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 0, 1, 2, 0]; 7 first-meeting histories. -/
theorem certificate_0010120 : First.check check 4 First.Certificate.branch_0010120 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 0, 1, 2, 1]; 4 first-meeting histories. -/
theorem certificate_0010121 : First.check check 4 First.Certificate.branch_0010121 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 0, 1, 2, 2]; 1 first-meeting histories. -/
theorem certificate_0010122 : First.check check 4 First.Certificate.branch_0010122 = true := by
  decide +kernel

theorem certificate_001012 : First.check check 5 First.Certificate.branch_001012 = true := by
  apply First.check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0010120 && (First.check check 4 First.Certificate.branch_0010121 && (First.check check 4 First.Certificate.branch_0010122 && true))) = true
    simp only [certificate_0010120, certificate_0010121, certificate_0010122, Bool.and_self]

theorem certificate_00101 : First.check check 6 First.Certificate.branch_00101 = true := by
  apply First.check_of_moves (ms := [⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_001010 && (First.check check 5 First.Certificate.branch_001011 && (First.check check 5 First.Certificate.branch_001012 && true))) = true
    simp only [certificate_001010, certificate_001011, certificate_001012, Bool.and_self]

theorem certificate_0010 : First.check check 7 First.Certificate.branch_0010 = true := by
  apply First.check_of_moves (ms := [⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_00100 && (First.check check 6 First.Certificate.branch_00101 && true)) = true
    simp only [certificate_00100, certificate_00101, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 1, 1, 0]; 6 first-meeting histories. -/
theorem certificate_00110 : First.check check 6 First.Certificate.branch_00110 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 1, 1]; 1 first-meeting histories. -/
theorem certificate_00111 : First.check check 6 First.Certificate.branch_00111 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 1, 2, 0, 0]; 7 first-meeting histories. -/
theorem certificate_0011200 : First.check check 4 First.Certificate.branch_0011200 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 1, 2, 0, 1]; 4 first-meeting histories. -/
theorem certificate_0011201 : First.check check 4 First.Certificate.branch_0011201 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 1, 2, 0, 2]; 1 first-meeting histories. -/
theorem certificate_0011202 : First.check check 4 First.Certificate.branch_0011202 = true := by
  decide +kernel

theorem certificate_001120 : First.check check 5 First.Certificate.branch_001120 = true := by
  apply First.check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0011200 && (First.check check 4 First.Certificate.branch_0011201 && (First.check check 4 First.Certificate.branch_0011202 && true))) = true
    simp only [certificate_0011200, certificate_0011201, certificate_0011202, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 1, 1, 2, 1]; 5 first-meeting histories. -/
theorem certificate_001121 : First.check check 5 First.Certificate.branch_001121 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 1, 1, 2, 2]; 1 first-meeting histories. -/
theorem certificate_001122 : First.check check 5 First.Certificate.branch_001122 = true := by
  decide +kernel

theorem certificate_00112 : First.check check 6 First.Certificate.branch_00112 = true := by
  apply First.check_of_moves (ms := [⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_001120 && (First.check check 5 First.Certificate.branch_001121 && (First.check check 5 First.Certificate.branch_001122 && true))) = true
    simp only [certificate_001120, certificate_001121, certificate_001122, Bool.and_self]

theorem certificate_0011 : First.check check 7 First.Certificate.branch_0011 = true := by
  apply First.check_of_moves (ms := [⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_00110 && (First.check check 6 First.Certificate.branch_00111 && (First.check check 6 First.Certificate.branch_00112 && true))) = true
    simp only [certificate_00110, certificate_00111, certificate_00112, Bool.and_self]

theorem certificate_001 : First.check check 8 First.Certificate.branch_001 = true := by
  apply First.check_of_moves (ms := [⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 7 First.Certificate.branch_0010 && (First.check check 7 First.Certificate.branch_0011 && true)) = true
    simp only [certificate_0010, certificate_0011, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 2, 0, 0]; 4 first-meeting histories. -/
theorem certificate_00200 : First.check check 6 First.Certificate.branch_00200 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 0, 1, 0]; 5 first-meeting histories. -/
theorem certificate_002010 : First.check check 5 First.Certificate.branch_002010 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 0, 1, 1]; 3 first-meeting histories. -/
theorem certificate_002011 : First.check check 5 First.Certificate.branch_002011 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 0, 1, 2]; 1 first-meeting histories. -/
theorem certificate_002012 : First.check check 5 First.Certificate.branch_002012 = true := by
  decide +kernel

theorem certificate_00201 : First.check check 6 First.Certificate.branch_00201 = true := by
  apply First.check_of_moves (ms := [⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_002010 && (First.check check 5 First.Certificate.branch_002011 && (First.check check 5 First.Certificate.branch_002012 && true))) = true
    simp only [certificate_002010, certificate_002011, certificate_002012, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 2, 0, 2]; 1 first-meeting histories. -/
theorem certificate_00202 : First.check check 6 First.Certificate.branch_00202 = true := by
  decide +kernel

theorem certificate_0020 : First.check check 7 First.Certificate.branch_0020 = true := by
  apply First.check_of_moves (ms := [⟨18, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_00200 && (First.check check 6 First.Certificate.branch_00201 && (First.check check 6 First.Certificate.branch_00202 && true))) = true
    simp only [certificate_00200, certificate_00201, certificate_00202, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 0, 0, 0]; 2 first-meeting histories. -/
theorem certificate_0021000 : First.check check 4 First.Certificate.branch_0021000 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 0, 0, 1]; 7 first-meeting histories. -/
theorem certificate_0021001 : First.check check 4 First.Certificate.branch_0021001 = true := by
  decide +kernel

theorem certificate_002100 : First.check check 5 First.Certificate.branch_002100 = true := by
  apply First.check_of_moves (ms := [⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0021000 && (First.check check 4 First.Certificate.branch_0021001 && true)) = true
    simp only [certificate_0021000, certificate_0021001, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 0, 1]; 5 first-meeting histories. -/
theorem certificate_002101 : First.check check 5 First.Certificate.branch_002101 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 0, 2, 0]; 4 first-meeting histories. -/
theorem certificate_0021020 : First.check check 4 First.Certificate.branch_0021020 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 0, 2, 1]; 7 first-meeting histories. -/
theorem certificate_0021021 : First.check check 4 First.Certificate.branch_0021021 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 0, 2, 2]; 1 first-meeting histories. -/
theorem certificate_0021022 : First.check check 4 First.Certificate.branch_0021022 = true := by
  decide +kernel

theorem certificate_002102 : First.check check 5 First.Certificate.branch_002102 = true := by
  apply First.check_of_moves (ms := [⟨10, 24, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0021020 && (First.check check 4 First.Certificate.branch_0021021 && (First.check check 4 First.Certificate.branch_0021022 && true))) = true
    simp only [certificate_0021020, certificate_0021021, certificate_0021022, Bool.and_self]

theorem certificate_00210 : First.check check 6 First.Certificate.branch_00210 = true := by
  apply First.check_of_moves (ms := [⟨5, 19, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_002100 && (First.check check 5 First.Certificate.branch_002101 && (First.check check 5 First.Certificate.branch_002102 && true))) = true
    simp only [certificate_002100, certificate_002101, certificate_002102, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 1, 0]; 3 first-meeting histories. -/
theorem certificate_002110 : First.check check 5 First.Certificate.branch_002110 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 1, 1]; 5 first-meeting histories. -/
theorem certificate_002111 : First.check check 5 First.Certificate.branch_002111 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 1, 2]; 1 first-meeting histories. -/
theorem certificate_002112 : First.check check 5 First.Certificate.branch_002112 = true := by
  decide +kernel

theorem certificate_00211 : First.check check 6 First.Certificate.branch_00211 = true := by
  apply First.check_of_moves (ms := [⟨21, 13, S8S10.Tag.dupPos, S8S10.Tag.eraNeg⟩, ⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_002110 && (First.check check 5 First.Certificate.branch_002111 && (First.check check 5 First.Certificate.branch_002112 && true))) = true
    simp only [certificate_002110, certificate_002111, certificate_002112, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 2, 0]; 5 first-meeting histories. -/
theorem certificate_002120 : First.check check 5 First.Certificate.branch_002120 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 2, 1, 0]; 7 first-meeting histories. -/
theorem certificate_0021210 : First.check check 4 First.Certificate.branch_0021210 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 2, 1, 1]; 4 first-meeting histories. -/
theorem certificate_0021211 : First.check check 4 First.Certificate.branch_0021211 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 2, 1, 2]; 1 first-meeting histories. -/
theorem certificate_0021212 : First.check check 4 First.Certificate.branch_0021212 = true := by
  decide +kernel

theorem certificate_002121 : First.check check 5 First.Certificate.branch_002121 = true := by
  apply First.check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨10, 22, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0021210 && (First.check check 4 First.Certificate.branch_0021211 && (First.check check 4 First.Certificate.branch_0021212 && true))) = true
    simp only [certificate_0021210, certificate_0021211, certificate_0021212, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 2, 1, 2, 2]; 1 first-meeting histories. -/
theorem certificate_002122 : First.check check 5 First.Certificate.branch_002122 = true := by
  decide +kernel

theorem certificate_00212 : First.check check 6 First.Certificate.branch_00212 = true := by
  apply First.check_of_moves (ms := [⟨10, 22, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_002120 && (First.check check 5 First.Certificate.branch_002121 && (First.check check 5 First.Certificate.branch_002122 && true))) = true
    simp only [certificate_002120, certificate_002121, certificate_002122, Bool.and_self]

theorem certificate_0021 : First.check check 7 First.Certificate.branch_0021 = true := by
  apply First.check_of_moves (ms := [⟨4, 18, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_00210 && (First.check check 6 First.Certificate.branch_00211 && (First.check check 6 First.Certificate.branch_00212 && true))) = true
    simp only [certificate_00210, certificate_00211, certificate_00212, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 2, 2, 0]; 6 first-meeting histories. -/
theorem certificate_00220 : First.check check 6 First.Certificate.branch_00220 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 2, 1]; 1 first-meeting histories. -/
theorem certificate_00221 : First.check check 6 First.Certificate.branch_00221 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 2, 2, 0, 0]; 7 first-meeting histories. -/
theorem certificate_0022200 : First.check check 4 First.Certificate.branch_0022200 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 2, 2, 0, 1]; 4 first-meeting histories. -/
theorem certificate_0022201 : First.check check 4 First.Certificate.branch_0022201 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 2, 2, 0, 2]; 1 first-meeting histories. -/
theorem certificate_0022202 : First.check check 4 First.Certificate.branch_0022202 = true := by
  decide +kernel

theorem certificate_002220 : First.check check 5 First.Certificate.branch_002220 = true := by
  apply First.check_of_moves (ms := [⟨5, 23, S8S10.Tag.lapp, S8S10.Tag.app⟩, ⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 4 First.Certificate.branch_0022200 && (First.check check 4 First.Certificate.branch_0022201 && (First.check check 4 First.Certificate.branch_0022202 && true))) = true
    simp only [certificate_0022200, certificate_0022201, certificate_0022202, Bool.and_self]

/-- Kernel check of the subtree with prefix [0, 0, 2, 2, 2, 1]; 5 first-meeting histories. -/
theorem certificate_002221 : First.check check 5 First.Certificate.branch_002221 = true := by
  decide +kernel

/-- Kernel check of the subtree with prefix [0, 0, 2, 2, 2, 2]; 1 first-meeting histories. -/
theorem certificate_002222 : First.check check 5 First.Certificate.branch_002222 = true := by
  decide +kernel

theorem certificate_00222 : First.check check 6 First.Certificate.branch_00222 = true := by
  apply First.check_of_moves (ms := [⟨4, 22, S8S10.Tag.lapp, S8S10.Tag.nfrcNeg⟩, ⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 5 First.Certificate.branch_002220 && (First.check check 5 First.Certificate.branch_002221 && (First.check check 5 First.Certificate.branch_002222 && true))) = true
    simp only [certificate_002220, certificate_002221, certificate_002222, Bool.and_self]

theorem certificate_0022 : First.check check 7 First.Certificate.branch_0022 = true := by
  apply First.check_of_moves (ms := [⟨10, 19, S8S10.Tag.lapp, S8S10.Tag.dupNeg⟩, ⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 6 First.Certificate.branch_00220 && (First.check check 6 First.Certificate.branch_00221 && (First.check check 6 First.Certificate.branch_00222 && true))) = true
    simp only [certificate_00220, certificate_00221, certificate_00222, Bool.and_self]

theorem certificate_002 : First.check check 8 First.Certificate.branch_002 = true := by
  apply First.check_of_moves (ms := [⟨12, 11, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 7 First.Certificate.branch_0020 && (First.check check 7 First.Certificate.branch_0021 && (First.check check 7 First.Certificate.branch_0022 && true))) = true
    simp only [certificate_0020, certificate_0021, certificate_0022, Bool.and_self]

theorem certificate_00 : First.check check 9 First.Certificate.branch_00 = true := by
  apply First.check_of_moves (ms := [⟨3, 15, S8S10.Tag.lam, S8S10.Tag.nfrcNeg⟩, ⟨7, 6, S8S10.Tag.lam, S8S10.Tag.dupNeg⟩, ⟨9, 8, S8S10.Tag.lam, S8S10.Tag.app⟩])
  · decide +kernel
  · decide +kernel
  · rfl
  · change (First.check check 8 First.Certificate.branch_000 && (First.check check 8 First.Certificate.branch_001 && (First.check check 8 First.Certificate.branch_002 && true))) = true
    simp only [certificate_000, certificate_001, certificate_002, Bool.and_self]

end S8S10.PortOrigin.OpenFrontPorts.Certificate
