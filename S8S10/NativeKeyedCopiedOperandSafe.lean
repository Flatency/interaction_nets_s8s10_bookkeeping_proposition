import S8S10.NativeKeyedTopOperand
import S8S10.NativeKeyedBetaScopeDemand

namespace S8S10.PortOrigin.NativeKeyedCopiedOperandSafe

open NativeBalancedFanRead (rawMove rawRead positions action setStack)
open NativeKeyedCopiedOperand (output patch native_patch layers)
open NativeKeyedBetaLeaf (ReadSafe RenameSafe)
open NativeKeyedBetaBody (Compatible)
open NativeKeyedBetaScopeDemand (queried)
open FanNativeWires (route Regular)

private theorem after_mates (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (wire : g.HasWire e (.port p 1)) (entry : route .lam p n g.nextId e = some z) :
    Readback.mate (output g p n) z = some (.port (g.nextId+2) 0) ∧
      ∀ b : Bool, Readback.mate (output g p n) (.port (g.nextId+2) (if b then 2 else 1)) =
        some (.port (g.nextId+b.toNat) 1) := by
  have before := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf copy
    (nativeRhs_valid _ _ false _ (native_patch false)))
  have moved : (output g p n).HasWire z (.port (g.nextId+2) 0) :=
    (FanNativeWires.wire_iff before copy (.inr rfl) (native_patch false) _ _).mpr
      (.inl ⟨e,.port p 1,wire,entry,by simp [route]⟩)
  refine ⟨ReadbackSockets.mate_of_wire after moved,?_⟩
  intro b
  have grid : (output g p n).HasWire
      (.port (g.nextId+2) (if b then 2 else 1)) (.port (g.nextId+b.toNat) 1) :=
    (FanNativeWires.wire_iff before copy (.inr rfl) (native_patch false) _ _).mpr
      (.inr ⟨b.toNat,0,by cases b <;> decide,by decide,.inr ⟨rfl,by cases b <;> rfl⟩⟩)
  exact ReadbackSockets.mate_of_wire after grid

private theorem born_front (g : Net Tag) (p n : Nat) :
    (g.nextId+2,Tag.dupPos) ∈ (output g p n).nodes :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(2,Tag.dupPos),by decide,rfl⟩)

private theorem born_copy (g : Net Tag) (p n : Nat) (b : Bool) :
    (g.nextId+b.toNat,Tag.lam) ∈ (output g p n).nodes :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(b.toNat,Tag.lam),by cases b <;> decide,rfl⟩)

/-- The two visited layers of this physical nonempty-stack operand are
outside the retired beta pair, as a consequence of successful old
reading. The selected new binder appears in the caller environment,
which excludes the soon-retired lambda; the unselected binder may not
satisfy that condition and is not constrained. -/
theorem read_safe [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (live : ActiveAt nativeSignature (output g p n) i j .lam .app)
    (use : g.HasWire e (.port p 1)) (entry : route .lam p n g.nextId e = some z)
    (fresh : i ∉ Γ)
    (old : rawRead (output g p n) key fuel Γ ctx z = some t) :
    ReadSafe (output g p n) key i j fuel ctx z := by
  have rg := Regular.of_wellFormed (contract_wellFormed wf copy
    (nativeRhs_valid _ _ false _ (native_patch false)))
  have f := born_front g p n
  have front_i : g.nextId+2 ≠ i := by
    intro bad
    rw [bad] at f
    cases rg.tag_eq live.2.1 f
  have front_j : g.nextId+2 ≠ j := by
    intro bad
    rw [bad] at f
    cases rg.tag_eq live.2.2.1 f
  have exactWire := after_mates wf copy use entry
  obtain ⟨head,binders⟩ := layers (key := key) wf copy use entry ctx
  cases fuel with
  | zero => trivial
  | succ k =>
    cases stack : ctx (key (g.nextId+2) .dupPos) with
    | nil =>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,head,action,stack] at old
      contradiction
    | cons b tail =>
      have hp : ∀ owner slot, Readback.mate (output g p n) z = some (.port owner slot) → owner ≠ i ∧ owner ≠ j := by
        intro owner slot eq
        rw [exactWire.1] at eq
        obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj eq)
        exact ⟨front_i,front_j⟩
      refine ⟨hp,?_⟩
      simp only [head,action,stack]
      refine ⟨⟨front_i,front_j⟩,?_⟩
      cases k with
      | zero => trivial
      | succ k =>
        have branch := binders b (setStack ctx (key (g.nextId+2) .dupPos) tail)
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,head,action,stack,branch] at old
        have mem : g.nextId+b.toNat ∈ Γ := by
          split at old <;> try contradiction
          rename_i idx found
          have hit : idx ∈ positions Γ (g.nextId+b.toNat) := by rw [found]; exact .head _
          exact List.mem_of_getElem? (NativeKeyedBetaBody.positions_at hit)
        have selected_i : g.nextId+b.toNat ≠ i := fun bad => fresh (bad ▸ mem)
        have selected_j : g.nextId+b.toNat ≠ j := by
          intro bad
          have copyOwner := born_copy g p n b
          rw [bad] at copyOwner
          cases rg.tag_eq live.2.2.1 copyOwner
        refine ⟨?_,?_⟩
        · intro owner slot eq
          rw [exactWire.2 b] at eq
          obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj eq)
          exact ⟨selected_i,selected_j⟩
        · rw [branch]
          trivial

/-- Once the observed top is preserved, this physically installed
operand supplies stack compatibility and retained-wire safety. The
only remaining selected-operand condition is exact lexical query
avoidance at the cut, not empty-stack readability. -/
theorem operand_support [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (live : ActiveAt nativeSignature (output g p n) i j .lam .app)
    (use : g.HasWire e (.port p 1)) (entry : route .lam p n g.nextId e = some z)
    (fresh : i ∉ Γ)
    (old : rawRead (output g p n) key (fuel+1) Γ ctx z = some t)
    (head : (ctx (key (g.nextId+2) .dupPos)).head? = (cutCtx (key (g.nextId+2) .dupPos)).head?)
    (avoid : ∀ owner ∈ queried (rawMove (output g p n) key) (fuel+1) cutCtx z, owner ∉ locals) :
    Compatible (rawMove (output g p n) key) (fuel+1) ctx cutCtx z ∧
      ReadSafe (output g p n) key i j (fuel+1) cutCtx z ∧
      RenameSafe (rawMove (output g p n) key) (fuel+1) (fun idx => locals.length+idx)
        Γ (locals++Γ) cutCtx z := by
  have same := (NativeKeyedTopOperand.compatible_iff_head (fuel := fuel) wf copy use entry).mpr head
  have atCut := NativeKeyedBetaBody.compatible_read same old
  exact ⟨same,read_safe wf copy live use entry fresh atCut,NativeKeyedBetaScopeDemand.rename_safe avoid⟩

end S8S10.PortOrigin.NativeKeyedCopiedOperandSafe
