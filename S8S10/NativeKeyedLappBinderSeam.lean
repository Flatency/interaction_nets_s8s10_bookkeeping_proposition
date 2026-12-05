import S8S10.NativeKeyedBinderLastWrite
import S8S10.NativeKeyedLappCopy
import S8S10.NativeKeyedOldSyntaxCopy

/-! Frozen copying moves one producer write from the branch entrance
to the two child entrances. A retained terminal binder corridor need
not have a globally unique request key to transport its last write. -/
namespace S8S10.PortOrigin.NativeKeyedLappBinderSeam
open FrozenCopyRead (output routed)
open NativeAnnRetainedLayer (RetainedKeys)
open NativeKeyedBinderLastWrite (Corridor)
open NativeBalancedFanRead (rawMove)
open NativeKeyedBodyHeads (Descends)
open FanContext (push)
open FanNativeWires (Regular route)

inductive StableTail [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K)
    (name : K) (p n owner : Nat) : Endpoint → Option Bool → Prop where
  | direct (hp : owner ≠ p) (hn : owner ≠ n) (wire : g.HasWire e (.port owner 1)) :
      StableTail g key name p n owner e none
  | via (hp : v ≠ p) (hn : v ≠ n) (wire : g.HasWire e (.port v (b.toNat+1)))
      (node : (v,.dupNeg) ∈ g.nodes) (tail : StableTail g key name p n owner (.port v 0) later) :
      StableTail g key name p n owner e (later.or (if key v .dupNeg = name then some b else none))

theorem StableTail.old [DecidableEq K] {key : Nat → Tag → K}
    (tail : StableTail g key name p n owner e last) : Corridor g key name owner e last := by
  induction tail with
  | direct _ _ wire => exact .direct wire
  | via _ _ wire node _ ih => exact .via wire node ih

/-- A negative fan on a compiler binder corridor points to an auxiliary
port, so its principal cannot belong to the current active pair. A
retained terminal lambda is also distinct from both LAPP-copy parents
by its tag. No per-fan survival premise is needed. -/
theorem StableTail.of_binder_path [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (copy : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (ownerNode : (owner,.lam) ∈ g.nodes) (path : Compiler.BinderReadPath g e (.port owner 1)) :
    ∃ report, StableTail g key name p n owner e report := by
  have op : owner ≠ p := by intro eq; subst owner; cases reg.tag_eq ownerNode copy.2.1
  have on : owner ≠ n := by intro eq; subst owner; cases reg.tag_eq ownerNode copy.2.2.1
  have go {e z} (path : Compiler.BinderReadPath g e z) (ends : z = .port owner 1) :
      ∃ report, StableTail g key name p n owner e report := by
    induction path with
    | direct wire => exact ⟨none,.direct op on (ends ▸ wire)⟩
    | @via sink source id slot wire aux fan rest ih =>
      have hp : id ≠ p := by intro eq; subst id; cases reg.tag_eq fan copy.2.1
      have hn : id ≠ n := by
        intro eq
        subst id
        exact NativeKeyedOldSyntaxCopy.binder_not_principal reg (ends ▸ rest) copy.2.2.2.2.2.symm
      obtain ⟨written,suffix⟩ := ih ends
      rcases aux with rfl|rfl
      · exact ⟨_,.via (b := false) hp hn wire fan suffix⟩
      · exact ⟨_,.via (b := true) hp hn wire fan suffix⟩
  exact go path rfl

theorem StableTail.report_direct [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (ownerNode : (owner,.lam) ∈ g.nodes)
    (wire : g.HasWire e (.port owner 1))
    (tail : StableTail g key name p n owner e report) : report = none := by
  cases tail with
  | direct => rfl
  | via _ _ other fan _ =>
    have same := unique_mate reg.unique wire other
    have own := (Endpoint.port.inj same).1
    cases reg.tag_eq ownerNode (own.symm ▸ fan)

private theorem route_survives (hp : owner ≠ p) (hn : owner ≠ n) :
    routed g p n (.port owner slot) = some (.port owner slot) := by
  simp [routed,route,hp,hn]

private theorem keep_wire
    (reg : Regular g) (copy : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (wire : g.HasWire e (.port owner slot)) (r : routed g p n e = some z)
    (hp : owner ≠ p) (hn : owner ≠ n) :
    (output g p n).HasWire z (.port owner slot) :=
  (FrozenCopyRead.wires reg copy _ _).mpr
    (.inl ⟨_,_,wire,r,route_survives hp hn⟩)

/-- The suffix may start at the retired LAPP child socket. Every later
visited owner is retained; actual wire installation rehomes just the
entry, so the reported last write is unchanged. -/
theorem StableTail.transport [DecidableEq K] {oldKey key : Nat → Tag → K}
    (reg : Regular g) (copy : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (keep : RetainedKeys g p n oldKey key)
    (tail : StableTail g oldKey name p n owner e last)
    (r : routed g p n e = some z) : Corridor (output g p n) key name owner z last := by
  induction tail generalizing z with
  | direct hp hn wire =>
    exact .direct (keep_wire reg copy wire r hp hn)
  | @via v inlet b later hp hn wire node tail ih =>
    have front := keep_wire reg copy wire r hp hn
    have retained := contract_retains_node (s := nativeSignature) (a := .lapp) (b := .dupNeg) (rhs := FrozenCopyRead.patch) node hp hn
    have rest := ih (route_survives hp hn)
    rw [keep v .dupNeg node hp hn]
    exact .via front retained rest

private theorem StableTail.owner_retained [DecidableEq K] {key : Nat → Tag → K}
    (tail : StableTail g key name p n owner e last) :
    owner ≠ p ∧ owner ≠ n := by
  induction tail with
  | direct hp hn _ => exact ⟨hp,hn⟩
  | via _ _ _ _ _ ih => exact ih

/-- Both sides reach the same retained binder with exactly the same top
bit. In the old graph the request writes before descent to the child;
in the new graph the actual child front writes the very same branch.
Later writes along the certified tail override it equally on both sides. -/
theorem paired_heads [DecidableEq K] {oldKey key : Nat → Tag → K} {j : Bool}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (keep : RetainedKeys g p n oldKey key)
    (front : ∀ side : Bool, key (g.nextId+(2+side.toNat)) .dupNeg = oldKey n .dupNeg)
    (arm : g.HasWire e (.port n (b.toNat+1))) (r : routed g p n e = some z)
    (ownerNode : (owner,.lam) ∈ g.nodes)
    (tail : StableTail g oldKey name p n owner (.port p (j.toNat+1)) last)
    (ctx : FanContext.Context K) (env : List Nat) :
    ∃ oldEnd newEnd oldCtx newCtx,
      Descends (rawMove g oldKey) env ctx e env oldCtx oldEnd ∧
      Descends (rawMove (output g p n) key) env ctx z env newCtx newEnd ∧
      (rawMove g oldKey oldEnd oldCtx).1 = .binder owner ∧
      (rawMove (output g p n) key newEnd newCtx).1 = .binder owner ∧
      (oldCtx name).head? = last.or ((push (oldKey n .dupNeg) b ctx name).head?) ∧
      (newCtx name).head? = (oldCtx name).head? := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf copy (nativeRhs_valid _ _ false _ (FrozenCopyRead.native_patch false)))
  have near : routed g p n (.port p (j.toNat+1)) = some (.port (g.nextId+(2+j.toNat)) 0) := by
    cases j <;> simp [routed,route]
  have newTail := tail.transport reg copy keep near
  have oldTail := tail.old
  have ownerKept := tail.owner_retained
  have newOwner := contract_retains_node (s := nativeSignature) (a := .lapp) (b := .dupNeg) (rhs := FrozenCopyRead.patch)
    ownerNode ownerKept.1 ownerKept.2
  obtain ⟨oldArm,oldApp,newApp,newArm⟩ := NativeKeyedLappCopy.arm_layers wf copy front _ arm r ctx
  obtain ⟨oldCtx,oldEnd,oldPath,oldHit,oldHead⟩ := NativeKeyedBinderLastWrite.actual reg ownerNode oldTail
    (push (oldKey n .dupNeg) b ctx) env
  obtain ⟨newCtx,newEnd,newPath,newHit,newHead⟩ := NativeKeyedBinderLastWrite.actual after newOwner newTail
    (push (oldKey n .dupNeg) b ctx) env
  refine ⟨oldEnd,newEnd,oldCtx,newCtx,?_ ,?_ ,oldHit,newHit,oldHead,newHead.trans oldHead.symm⟩
  · cases j
    · exact .follow oldArm (.arg oldApp oldPath)
    · exact .follow oldArm (.fn oldApp oldPath)
  · have child := newArm j
    cases j
    · exact .arg newApp (.follow child newPath)
    · exact .fn newApp (.follow child newPath)

/-- Variant demanding only the actual compiler binder path at a child.
The active geometry discharges survival of each inspected owner. -/
theorem paired_heads_on_path [DecidableEq K] {oldKey key : Nat → Tag → K} {j b : Bool}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (keep : RetainedKeys g p n oldKey key)
    (front : ∀ side : Bool, key (g.nextId+(2+side.toNat)) .dupNeg = oldKey n .dupNeg)
    (arm : g.HasWire e (.port n (b.toNat+1))) (r : routed g p n e = some z)
    (ownerNode : (owner,.lam) ∈ g.nodes)
    (path : Compiler.BinderReadPath g (.port p (j.toNat+1)) (.port owner 1))
    (ctx : FanContext.Context K) (env : List Nat) (name : K) :
    ∃ oldEnd newEnd oldCtx newCtx,
      Descends (rawMove g oldKey) env ctx e env oldCtx oldEnd ∧
      Descends (rawMove (output g p n) key) env ctx z env newCtx newEnd ∧
      (rawMove g oldKey oldEnd oldCtx).1 = .binder owner ∧
      (rawMove (output g p n) key newEnd newCtx).1 = .binder owner ∧
      (newCtx name).head? = (oldCtx name).head? := by
  obtain ⟨_,tail⟩ := StableTail.of_binder_path (key := oldKey) (name := name)
    (.of_wellFormed wf) copy ownerNode path
  obtain ⟨oldEnd,newEnd,oldCtx,newCtx,pold,pnew,oldBinder,newBinder,_,same⟩ :=
    paired_heads wf copy keep front arm r ownerNode tail ctx env
  exact ⟨oldEnd,newEnd,oldCtx,newCtx,pold,pnew,oldBinder,newBinder,same⟩

end S8S10.PortOrigin.NativeKeyedLappBinderSeam
