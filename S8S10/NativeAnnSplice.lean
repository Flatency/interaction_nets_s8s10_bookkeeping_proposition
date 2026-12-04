import S8S10.NativeAnnCorridor
import S8S10.ContractWirePath
import S8S10.PassiveReadNormal

/-! Physical ANN socket suppression, independent of any pairing selector. -/
namespace S8S10.PortOrigin.NativeAnnSplice

open ContractWire ContractWire.Connectivity ContractWirePath
open NativeAnnCorridor (slot)

def patch : Net Tag := ⟨[],[(.pin 0,.pin 2),(.pin 1,.pin 3)]⟩
theorem native_patch : nativeRhs true .dupPos .dupNeg = some patch := rfl
private theorem typed : ValidRHS nativeSignature .dupPos .dupNeg patch :=
  nativeRhs_valid _ _ true _ native_patch

abbrev after (g : Net Tag) (i j : Nat) := contract nativeSignature g i j .dupPos .dupNeg patch

private abbrev seam (g : Net Tag) (i j : Nat) := staged nativeSignature g i j .dupPos patch
private def ps (b : Bool) : Joint := .socket (slot b - 1)
private def ns (b : Bool) : Joint := .socket (2 + (slot b - 1))

private theorem outer (h : e.away i j) : oldEnd i j 2 e = some (.outer e) := by
  cases e with
  | pin => rfl
  | port n k => obtain ⟨hi,hj⟩ := h; simp [oldEnd,hi,hj]
private theorem pos (j : Nat) : oldEnd i j 2 (.port i (slot b)) = some (ps b) := by
  cases b <;> simp [oldEnd,slot,ps]
private theorem neg (ne : i ≠ j) : oldEnd i j 2 (.port j (slot b)) = some (ns b) := by
  cases b <;> simp [oldEnd,slot,ns,Ne.symm ne]

private theorem wire (w : g.HasWire e f) (he : oldEnd i j 2 e = some u)
    (hf : oldEnd i j 2 f = some v) : Walk (seam g i j) u v := by
  have insert {x y a b} (mem : (x,y) ∈ g.wires)
      (hx : oldEnd i j 2 x = some a) (hy : oldEnd i j 2 y = some b) :
      Walk (seam g i j) a b :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(x,y),mem,by
      change both (oldEnd i j 2) (x,y) = some (a,b)
      simp [both,hx,hy]⟩))
  exact w.elim (fun m => insert m he hf) (fun m => (insert m hf he).symm)

private theorem patch_path (b : Bool) : Walk (seam g i j) (ns b) (ps b) := by
  apply Walk.symm
  cases b
  · exact .edge (List.mem_append_right _ (.head _))
  · exact .edge (List.mem_append_right _ (.tail _ (.head _)))

/-- Any directly open branch of an actual ANN splice replaces the two old
reader hops by the installed wire, irrespective of the other branch. -/
theorem direct (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .dupPos .dupNeg)
    (entry : g.HasWire e (.port j (slot b))) (out : g.HasWire (.port i (slot b)) f)
    (he : e.away i j) (hf : f.away i j) (ne : e ≠ f) :
    (after g i j).HasWire e f :=
  (hasWire_iff wf live typed e f).mpr ⟨ne,(wire entry (outer he) (neg live.1)).trans
    ((patch_path b).trans (wire out (pos j) (outer hf)))⟩

/-- With one crossed internal wire the actual ANN patch joins the
opposite exterior branch rather than blindly using the entry index. -/
theorem crossed (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .dupPos .dupNeg)
    (entry : g.HasWire e (.port j (slot b)))
    (inside : g.HasWire (.port i (slot b)) (.port j (slot !b)))
    (out : g.HasWire (.port i (slot !b)) f)
    (he : e.away i j) (hf : f.away i j) (ne : e ≠ f) :
    (after g i j).HasWire e f :=
  (hasWire_iff wf live typed e f).mpr ⟨ne,(wire entry (outer he) (neg live.1)).trans
    ((patch_path b).trans ((wire inside (pos j) (neg live.1)).trans
      ((patch_path (!b)).trans (wire out (pos j) (outer hf)))))⟩

/-- Interpret an actual newly installed wire at the same layer as the
old outgoing wire. The exterior node keeps its tag by locality; the
retained-key agreement is explicit rather than inferred from ANN. -/
theorem installed_move [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .dupPos .dupNeg)
    (oldExit : Readback.mate g exitPort = some (.port n s))
    (newWire : (after g i j).HasWire e (.port n s))
    (oldLabel : Readback.label g n = some tag)
    (retained : n ≠ i ∧ n ≠ j) (sameKey : oldKey n tag = key n tag)
    (ctx : FanContext.Context K) :
    NativeBalancedFanRead.rawMove g oldKey exitPort ctx =
      NativeBalancedFanRead.rawMove (after g i j) key e ctx := by
  have regular := FanNativeWires.Regular.of_wellFormed (contract_wellFormed wf live typed)
  have newMate := ReadbackSockets.mate_of_wire regular newWire
  have resident : (n,tag) ∈ (after g i j).nodes := contract_retains_node (PassiveReadNormal.label_live oldLabel) retained.1 retained.2
  have newLabel := ReadbackSockets.label_of_mem regular resident
  exact NativeAnnCorridor.installed_layer oldExit newMate oldLabel newLabel sameKey ctx

end S8S10.PortOrigin.NativeAnnSplice
