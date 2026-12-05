import S8S10.NativeCopiedBinderCorridor

/-! Actual terminal binder paths after a lambda-copy. Each old negative
push survives along its physical route. At the newly installed front,
the reported last write selects the actual copied binder. -/
namespace S8S10.PortOrigin.NativeCopiedBinderLeaf
open NativeKeyedCopiedOperand (output native_patch)
open NativeKeyedBinderLastWrite (Corridor)
open NativeBalancedFanRead (rawMove action setStack)
open NativeKeyedBodyHeads (Descends)
open NativeAnnRetainedLayer (RetainedKeys)
open FanNativeWires (Regular route)
open FanContext (push)

private theorem fan_route {gain p n i slot : Nat} (hp : i ≠ p) (hn : i ≠ n) :
    route .lam p n gain (.port i slot) = some (.port i slot) := by
  simp [route,hp,hn]

private theorem visible [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (w : g.HasWire e (.port v slot)) (fan : (v,.dupNeg) ∈ g.nodes) :
    rawMove g key e ctx = action (some (.dupNeg,key v .dupNeg)) v slot ctx := by
  simp only [rawMove,ReadbackSockets.mate_of_wire reg w,ReadbackSockets.label_of_mem reg fan,Option.map_some]

set_option maxHeartbeats 700000 in
/-- The exact last-write report determines which new lambda binder
this physically transported use reaches. Body and lexical reading
beyond this leaf are not assumed. No whole-net key uniqueness or ban
on a newly active interior contact is needed. -/
theorem installed_leaf [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (keep : RetainedKeys g p n oldKey key)
    (front : key (g.nextId+2) .dupPos = name)
    (path : Corridor g oldKey name p e written)
    (entry : route .lam p n g.nextId e = some z)
    (selected : written.or (ctx name).head? = some b) :
    ∃ target next, Descends (rawMove (output g p n) key) env ctx z env next target ∧
      (rawMove (output g p n) key target next).1 = .binder (g.nextId+b.toNat) := by
  have reg := Regular.of_wellFormed wf
  have newReg : Regular (output g p n) := Regular.of_wellFormed (contract_wellFormed wf copy
    (nativeRhs_valid _ _ false _ (native_patch false)))
  induction path generalizing ctx z with
  | direct wire =>
    have head : (ctx name).head? = some b := selected
    cases stack : ctx name with
    | nil => rw [stack] at head; cases head
    | cons bit tail =>
      rw [stack] at head
      have eq : bit = b := Option.some.inj head
      subst bit
      obtain ⟨begin,finish⟩ := NativeKeyedCopiedOperand.layers (key := key) wf copy wire entry ctx
      let next := setStack ctx name tail
      have step : rawMove (output g p n) key z ctx =
          (.follow (.port (g.nextId+2) (if b then 2 else 1)),next) := by
        rw [begin,front]
        simp only [action,stack,next]
      refine ⟨.port (g.nextId+2) (if b then 2 else 1),next,.follow step .here,?_⟩
      rw [finish b]
  | @via endpoint v later bit wire fan tail ih =>
    have hp : v ≠ p := by intro eq; subst v; cases reg.tag_eq fan copy.2.1
    have hn : v ≠ n := by
      intro eq
      subst v
      exact NativeKeyedOldSyntaxCopy.binder_not_principal reg
        (NativeBinderCorridorPersistence.Corridor.to_binder_path tail) copy.2.2.2.2.2.symm
    have afterWire : (output g p n).HasWire z (.port v (bit.toNat+1)) := (FanNativeWires.wire_iff reg copy (.inr rfl) (native_patch false) _ _).mpr
      (.inl ⟨_,_,wire,entry,fan_route hp hn⟩)
    have still : (v,.dupNeg) ∈ (output g p n).nodes := by
      unfold output
      exact contract_retains_node (s := nativeSignature) (a := .lam) (b := .dupNeg)
        (i := p) (j := n) (g := g) (rhs := NativeKeyedCopiedOperand.patch) fan hp hn
    let next := push (oldKey v .dupNeg) bit ctx
    have step : rawMove (output g p n) key z ctx = (.follow (.port v 0),next) := by
      rw [visible (key := key) (ctx := ctx) newReg afterWire still,←keep v .dupNeg fan hp hn]
      cases bit <;> rfl
    have head : later.or (next name).head? = some b := by
      change (later.or (if oldKey v .dupNeg = name then some bit else none)).or
        (ctx name).head? = some b at selected
      unfold next push
      by_cases same : oldKey v .dupNeg = name
      · rw [same] at selected ⊢
        cases later <;> simpa using selected
      · have orient := Ne.symm same
        cases later <;> simpa [same,orient] using selected
    obtain ⟨target,final,trace,hit⟩ := ih (fan_route hp hn) head
    exact ⟨target,final,.follow step trace,hit⟩

end S8S10.PortOrigin.NativeCopiedBinderLeaf
