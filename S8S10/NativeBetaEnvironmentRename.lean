import S8S10.NativeResidualBetaNonDirect

/-! One-way transport of successful first-index lookups. No nodup assumption
is imposed; shadowing is handled by the exact lookup relation. Weakening by
an extra prefix needs freshness with respect to the original environment.
The beta corollaries first use #9's physical read transfer in the old stack,
then rename the resulting read. They never assume a target readback.
-/
namespace S8S10.PortOrigin.NativeBetaEnvironmentRename

open DemandTransparentRead (readAt view ReadsAt)
open NativeResidualBetaNonDirect (ReadSafe)

/-- Only successful first-index lookups must correspond. Failed lookups may
become successful; therefore the resulting read theorem is one-way. -/
def LookupMap (Γ Δ : List Nat) (ρ : Nat → Nat) : Prop :=
  ∀ n i, Γ.idxOf? n = some i → Δ.idxOf? n = some (ρ i)

/-- Pushing the same physical binder lifts the de Bruijn renaming, including
when that binder shadows an existing name in either stack. -/
theorem LookupMap.cons (h : LookupMap Γ Δ ρ) (n : Nat) :
    LookupMap (n :: Γ) (n :: Δ) (Term.liftRename ρ) := by
  intro m i hit
  by_cases eq : n = m
  · subst m
    have zero : i = 0 := by simpa [List.idxOf?_cons] using hit.symm
    subst i
    simp [List.idxOf?_cons,Term.liftRename]
  · simp only [List.idxOf?_cons,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,if_false] at hit ⊢
    obtain ⟨k,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    simp only [h m k found,Option.map_some,Term.liftRename]

/-- Environment renaming follows the executable reader at the same fuel.
At a lambda the lookup relation is lifted, so local variables stay local. -/
theorem read_rename (h : LookupMap Γ Δ ρ) (hit : readAt g fuel Γ e = some t) :
    readAt g fuel Δ e = some (t.rename ρ) := by
  induction fuel generalizing Γ Δ ρ e t with
  | zero => contradiction
  | succ k ih =>
    cases layer : view g e <;> simp only [readAt,layer] at hit ⊢
    case stuck => contradiction
    case binder n =>
      obtain ⟨i,index,rfl⟩ := Option.map_eq_some_iff.mp hit
      have old : Γ.idxOf? n = some i.val := by
        rw [List.idxOf?_eq_map_finIdxOf?_val,index]; rfl
      have moved := h n i.val old
      rw [List.idxOf?_eq_map_finIdxOf?_val,Option.map_eq_some_iff] at moved
      obtain ⟨j,found,eq⟩ := moved
      simp only [found,Option.map_some,Term.rename,eq]
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp only [ih (h.cons n) read,Option.map_some,Term.rename]
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [ih h left,ih h right,Option.bind_some,Option.map_some,Term.rename]
    case follow next => exact ih h hit

theorem reads_rename (h : LookupMap Γ Δ ρ) (hit : ReadsAt g Γ e t) :
    ReadsAt g Δ e (t.rename ρ) := by
  obtain ⟨fuel,read⟩ := hit
  exact ⟨fuel,read_rename h read⟩

private theorem append_index (pre : List Nat) (fresh : n ∉ pre)
    (hit : Γ.idxOf? n = some i) : (pre ++ Γ).idxOf? n = some (pre.length+i) := by
  induction pre with
  | nil => simpa using hit
  | cons a xs ih =>
    have ne : a ≠ n := by rintro rfl; exact fresh (.head _)
    have no : n ∉ xs := fun mem => fresh (.tail _ mem)
    simp [List.idxOf?_cons,ne,ih no,Nat.add_assoc,Nat.add_comm]

/-- Freshness is about names visible in the original stack, not only about
its length. Repeated names within either stack are permitted. -/
theorem lookup_weaken (fresh : ∀ n ∈ Γ, n ∉ Ξ) :
    LookupMap Γ (Ξ ++ Γ) (fun i => Ξ.length+i) := by
  intro n i hit
  have mem : n ∈ Γ := List.isSome_idxOf?.mp (by simp [hit])
  exact append_index Ξ (fresh n mem) hit

theorem read_weaken (fresh : ∀ n ∈ Γ, n ∉ Ξ) (hit : readAt g fuel Γ e = some t) :
    readAt g fuel (Ξ ++ Γ) e = some (t.rename (fun i => Ξ.length+i)) :=
  read_rename (lookup_weaken fresh) hit

/-- The repeated-name counterexample rules out unconditional uniform shift. -/
theorem shadowing_not_shift : ¬ LookupMap [1] ([1] ++ [1]) Nat.succ := by
  intro h
  have bad := h 1 0 (by decide)
  contradiction

/-- The same shadowing failure occurs in the actual reader on the compiled
identity's body: adding the same binder name does not shift index zero. -/
theorem shadowing_read_counterexample :
    let g := compileRoot (fun _ => true) (.lam (.var 0))
    readAt g 1 [1] (.port 1 2) = some (.var 0) ∧
    readAt g 1 ([1] ++ [1]) (.port 1 2) ≠ some ((Term.var 0).rename Nat.succ) := by
  decide +kernel

/-- Physical beta support is transferred in Γ first, then renamed into Δ.
This preserves #9's same-fuel guarantee and its explicit old-net conditions. -/
theorem transfer_rename (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (safe : ReadSafe g i j fuel e) (hit : readAt g fuel Γ e = some t)
    (head : ∀ n k, g.HasWire e (.port n k) → (IdentityBetaContext.after g i j).HasWire e' (.port n k))
    (h : LookupMap Γ Δ ρ) :
    readAt (IdentityBetaContext.after g i j) fuel Δ e' = some (t.rename ρ) :=
  read_rename h (NativeResidualBetaNonDirect.read_transfer wf live safe hit head)

theorem transfer_weaken (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (safe : ReadSafe g i j fuel e) (hit : readAt g fuel Γ e = some t)
    (head : ∀ n k, g.HasWire e (.port n k) → (IdentityBetaContext.after g i j).HasWire e' (.port n k))
    (fresh : ∀ n ∈ Γ, n ∉ Ξ) :
    readAt (IdentityBetaContext.after g i j) fuel (Ξ ++ Γ) e' = some (t.rename (fun k => Ξ.length+k)) :=
  transfer_rename wf live safe hit head (lookup_weaken fresh)

/-- At a surviving entry, the head-wire premise is discharged from the old
read support. This also transports existing outer-variable reads. -/
theorem retained_rename (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (safe : ReadSafe g i j fuel e) (hit : readAt g fuel Γ e = some t)
    (away : e.away i j) (h : LookupMap Γ Δ ρ) :
    readAt (IdentityBetaContext.after g i j) fuel Δ e = some (t.rename ρ) := by
  apply transfer_rename wf live safe hit ?_ h
  intro n k wire
  have nodeAway : n ≠ i ∧ n ≠ j := by
    cases fuel with
    | zero => contradiction
    | succ fuel => exact safe.1 n k (ReadbackSockets.mate_of_wire (.of_wellFormed wf) wire)
  exact wire.elim (fun mem => .inl (contract_retains_wire mem away nodeAway))
    (fun mem => .inr (contract_retains_wire mem nodeAway away))

/-- Substituting at a binder use under extra fresh physical binders shifts
only free indices of the open argument, including when it contains lambdas. -/
theorem argument_at_use_weaken (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (path : Compiler.BinderReadPath g use (.port i 1)) (away : use.away i j)
    (safe : ReadSafe g i j fuel (.port j 1)) (hit : readAt g fuel Γ (.port j 1) = some a)
    (fresh : ∀ n ∈ Γ, n ∉ Ξ) :
    ReadsAt (IdentityBetaContext.after g i j) (Ξ ++ Γ) use (a.rename (fun k => Ξ.length+k)) :=
  reads_rename (lookup_weaken fresh)
    (NativeResidualBetaNonDirect.argument_at_use wf live path away safe hit)

end S8S10.PortOrigin.NativeBetaEnvironmentRename
