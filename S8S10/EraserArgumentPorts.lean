import S8S10.FrozenHeadBeta
import S8S10.LazyIdentitySpine

namespace S8S10.EraserArgumentPorts

open Compiler FrozenHeadBeta
open FanNativeWires (Regular ends)
open ContractWire ContractWire.Connectivity ContractWirePath

private abbrev ident : Term := .lam (.var 0)
private abbrev header : Builder := (rootFragment allLAPP (.app (.lam ident) (.var 0))).1

private def boundaryWires : List Wire := (.port 1 1,.port 5 0) :: header.wires

/-- Argument type information is unnecessary: every newly compiled wire
    below its root has a suspended argument auxiliary port at one end. -/
private def aux : Endpoint → Prop
  | .port j (_+1) => 5 ≤ j
  | _ => False

private def quiet (s : Builder) := 5 ≤ s.next ∧ ∀ w ∈ s.wires,
  w ∈ boundaryWires ∨ aux w.1 ∨ aux w.2

private theorem addCell (q : quiet s) {a : Tag} (hw : w ∈ boundaryWires ∨ aux w.1 ∨ aux w.2) :
    quiet ((s.cell a).link w.1 w.2) := by
  refine ⟨Nat.le_succ_of_le q.1,?_⟩
  intro v mem
  rcases List.mem_cons.mp mem with h | old
  · simpa [h] using hw
  · exact q.2 _ old

private theorem bindQuiet (fuel : Nat) (s : Builder) (src : Endpoint) (uses : List Endpoint)
    (fits : uses.length ≤ fuel) (q : quiet s) (ok : aux src) :
    quiet (bindTreeAux fuel s src uses fits) := by
  induction fuel,s,src,uses,fits using bindTreeAux.induct with
  | case1 => simp only [bindTreeAux]; exact addCell q (w := (_, _)) (.inr (.inl ok))
  | case2 =>
    simp only [bindTreeAux]
    refine ⟨q.1,?_⟩
    intro w mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact .inr (.inl ok)
    · exact q.2 _ old
  | case3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r =>
    exact r (l (addCell q (w := (_, _)) (.inr (.inl ok))) q.1) q.1

private theorem emitQuiet (t : Term) (path : List Branch) (dst : Endpoint) (s : Builder)
    (q : quiet s) (ok : aux dst) : quiet (emit allLAPP path dst s t).1 := by
  induction t generalizing path dst s with
  | var => exact q
  | lam b ih =>
    exact bindQuiet _ _ _ _ _ (ih _ _ _ (addCell q (w := (_, _)) (.inr (.inl ok))) q.1) q.1
  | app f a hf ha =>
    exact ha _ _ _ (hf _ _ _ (addCell q (w := (_, _)) (.inr (.inl ok))) q.1) q.1

private theorem closed_program (ct : t.Closed) : (source ident t).Closed := ⟨by change 0 < 2; decide,ct⟩

private theorem start (tag : Tag) : quiet ((header.cell tag).link (.port 1 1) (.port 5 0)) :=
  ⟨by change 5 ≤ 6; decide,fun _ h => .inl h⟩

private theorem initial_quiet (ct : t.Closed) : quiet (rootFragment allLAPP (source ident t)).1 := by
  cases t with
  | var i => exact (Nat.not_lt_zero _ ct).elim
  | lam b =>
    exact bindQuiet _ _ _ _ _ (emitQuiet b _ _ _ (start .lam) (by change 5 ≤ 5; decide)) (by change 5 ≤ 5; decide)
  | app f a =>
    exact emitQuiet a _ _ _ (emitQuiet f _ _ _ (start .lapp) (by change 5 ≤ 5; decide)) (by change 5 ≤ 5; decide)

private theorem principal_mate {g : Net Tag} (wf : g.WellFormed nativeSignature boundary)
    (node : (k,tag) ∈ g.nodes) : ∃ e, g.HasWire (.port k 0) e := by
  have hit : .port k 0 ∈ ends g.wires := by
    apply (ContractInventory.declared_ends wf).mem_iff.mpr
    rw [ContractInventory.keys]
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨_,node,List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩⟩
  obtain ⟨⟨a,b⟩,wire,atEnd⟩ := List.mem_flatMap.mp hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atEnd
  rcases atEnd with rfl | rfl
  · exact ⟨_,.inl wire⟩
  · exact ⟨_,.inr wire⟩

private theorem header_small : ∀ w ∈ boundaryWires, ∀ e ∈ [w.1,w.2],
    (match e with | .pin _ => true | .port n _ => decide (n ≤ 5)) = true := by decide +kernel

theorem initial_aux (ct : t.Closed) (node : (k,tag) ∈ (initial ident t).net.nodes) (internal : 5 < k) :
    ∃ j s, 5 ≤ j ∧ (initial ident t).net.HasWire (.port k 0) (.port j (s+1)) := by
  obtain ⟨e,wire⟩ := principal_mate (compileRoot_wellFormed _ _ (closed_program ct)) node
  have q := (initial_quiet ct).2
  have ok : aux e := by
    rcases wire with w | w
    · rcases q _ (List.mem_reverse.mp w) with h | no | yes
      · exact (Nat.not_le_of_lt internal (of_decide_eq_true (header_small _ h _ (List.mem_cons_self ..)))).elim
      · exact no.elim
      · exact yes
    · rcases q _ (List.mem_reverse.mp w) with h | yes | no
      · exact (Nat.not_le_of_lt internal (of_decide_eq_true (header_small _ h (.port k 0) (by simp)))).elim
      · exact yes
      · exact no.elim
  cases e with
  | pin => exact ok.elim
  | port j s => cases s with
    | zero => exact ok.elim
    | succ s => exact ⟨j,s,ok,wire⟩


private theorem starts (ct : t.Closed) :
    ∃ a, let first := (header.cell a).link (.port 1 1) (.port 5 0)
         CompiledForks.Extends first (rootFragment allLAPP (source ident t)).1 := by
  cases t with
  | var i => exact (Nat.not_lt_zero i ct).elim
  | lam b =>
    let st := (header.cell .lam).link (.port 1 1) (.port 5 0)
    let body := emit allLAPP [.arg,.body] (.port 5 2) st b
    have l := CompiledForks.emit_extends allLAPP [.arg,.body] (.port 5 2) st b
    have f := CompiledForks.bind_extends body.1 (.port 5 1) (binderSinks body.2)
    exact ⟨.lam,⟨fun h => f.nodes (l.nodes h),fun h => f.wires (l.wires h)⟩⟩
  | app a b =>
    let st := (header.cell .lapp).link (.port 1 1) (.port 5 0)
    let fn := emit allLAPP [.arg,.fn] (.port 5 2) st a
    have l := CompiledForks.emit_extends allLAPP [.arg,.fn] (.port 5 2) st a
    have f := CompiledForks.emit_extends allLAPP [.arg,.arg] (.port 5 1) fn.1 b
    exact ⟨.lapp,⟨fun h => f.nodes (l.nodes h),fun h => f.wires (l.wires h)⟩⟩

private theorem frameWalk (w : g.HasWire e f)
    (left : oldEnd i j (nativeSignature.aux a).length e = some x)
    (right : oldEnd i j (nativeSignature.aux a).length f = some y) :
    Walk (staged nativeSignature g i j a rhs) x y := by
  have edge {u v : Endpoint} {c d : Joint} (mem : (u,v) ∈ g.wires)
      (hu : oldEnd i j (nativeSignature.aux a).length u = some c)
      (hv : oldEnd i j (nativeSignature.aux a).length v = some d) :
      Walk (staged nativeSignature g i j a rhs) c d :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(u,v),mem,by simp [both,hu,hv]⟩))
  exact w.elim (fun mem => edge mem left right) (fun mem => (edge mem right left).symm)

/-- Immediately after the two native head interactions the old suspended
    operand is connected on its principal port to the actual unused binder's eraser. -/
theorem erasing_edge (ct : t.Closed) :
    (afterBeta ident t).net.HasWire (.port 4 0) (.port 5 0) := by
  let g := (initial ident t).net
  let b := g.nextId
  let h := (rotated ident t).net
  have wf : g.WellFormed nativeSignature [.neg] := compileRoot_wellFormed _ _ (closed_program ct)
  have rot := rotation_active ident t
  have beta := beta_active (closed_program ct)
  obtain ⟨tag,ext⟩ := starts ct
  have greater : 5 < b := g.lt_nextId_of_mem (List.mem_reverse.mpr (ext.nodes (List.mem_cons_self ..)))
  have sourceArg : g.HasWire (.port 1 1) (.port 5 0) :=
    .inl (List.mem_reverse.mpr (ext.wires (List.mem_cons_self ..)))
  have sourceEra : (.port 2 1,.port 4 0) ∈ g.wires :=
    List.mem_reverse.mpr (ext.wires (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have rTyped : ValidRHS nativeSignature .lapp .nfrcNeg LazyIdentitySpine.patch :=
    nativeRhs_valid _ _ false _ rfl
  have old := frameWalk (a := .lapp) (rhs := LazyIdentitySpine.patch)
    (i := 1) (j := 0) sourceArg (x := .socket 0) (y := .outer (.port 5 0)) rfl rfl
  have plug : Walk (staged nativeSignature g 1 0 .lapp LazyIdentitySpine.patch)
      (.socket 0) (.outer (.port b 1)) :=
    .edge (List.mem_append_right _ (List.mem_cons_self ..))
  have arg : h.HasWire (.port b 1) (.port 5 0) :=
    (hasWire_iff wf rot rTyped ..).mpr ⟨by simp,plug.symm.trans old⟩
  have erase : h.HasWire (.port 2 1) (.port 4 0) :=
    .inl (contract_retains_wire sourceEra ⟨by decide,by decide⟩ ⟨by decide,by decide⟩)
  have midWF := ((two_firings (fun _ _ _ => false) (closed_program ct)).1).wellFormed wf
  have bTyped : ValidRHS nativeSignature .lam .app IdentityBetaContext.patch :=
    nativeRhs_valid _ _ false _ rfl
  have startWire := frameWalk (a := .lam) (rhs := IdentityBetaContext.patch) (i := 2) (j := b)
    erase.symm (x := .outer (.port 4 0)) (y := .socket 0)
    (by simp [oldEnd,show 4 ≠ b by omega]) rfl
  have finalWire := frameWalk (a := .lam) (rhs := IdentityBetaContext.patch) (i := 2) (j := b)
    arg (x := .socket 2) (y := .outer (.port 5 0))
    (by simp [oldEnd,show b ≠ 2 by omega]; rfl) (by simp [oldEnd,Nat.ne_of_lt greater])
  have join : Walk (staged nativeSignature h 2 b .lam IdentityBetaContext.patch) (.socket 0) (.socket 2) :=
    .edge (List.mem_append_right _ (List.mem_cons_self ..))
  exact (hasWire_iff midWF beta bTyped ..).mpr ⟨by decide,startWire.trans (join.trans finalWire)⟩


theorem initial_eraser (ct : t.Closed) : (4,.eraNeg) ∈ (initial ident t).net.nodes := by
  obtain ⟨tag,ext⟩ := starts ct
  exact List.mem_reverse.mpr (ext.nodes (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem initial_root (ct : t.Closed) : ∃ tag, (5,tag) ∈ (initial ident t).net.nodes := by
  obtain ⟨tag,ext⟩ := starts ct
  exact ⟨tag,List.mem_reverse.mpr (ext.nodes (List.mem_cons_self ..))⟩

end S8S10.EraserArgumentPorts
