import S8S10.NativePrefixPublicRead

namespace S8S10.PortOrigin.NativeResidualBetaGarbage

open LampingReadbackConstruction (Component Wiring nextNode discover number nodeOf componentOf)
open RootComponentProjection (Visible names part row)
open NativeRetainedFanNames (record labelKey)
open LampingPublicCriterion (retained)

/-- Extending the actual history by a native firing leaves each surviving
    node's full producer tree unchanged. -/
theorem record_survives (fire : RefFire o r f s) (node : (n,a) ∈ r.net.nodes)
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) : record s n a = record r n a := by
  have src : s.source? = r.source? := congrArg (fun g => Readback.graphInput? (graphOf g)) fire.initialNet_eq
  have past : s.past = f :: r.past := by cases fire; rfl
  have first : f.before = r.net := by cases fire; rfl
  have bound := r.net.lt_nextId_of_mem node
  simp [record,src,CompleteMeetingKeys.vertex,SourcePlacementRecovery.placement,fire.initialNet_eq,
    past,TotalProducerHistory.extract,first,bound,hp,hn,guard]

private theorem side (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (off : f.positiveId ∉ names r.net) : f.negativeId ∉ names r.net := by
  cases fire with
  | @fire i j a b rhs active _ =>
    intro neg
    have mate := ReadbackSockets.mate_of_wire (.of_wellFormed wf) active.2.2.2.2.2.symm
    exact off ((RootComponentProjection.target_visible wf (e := .port j 0) ⟨neg,by decide⟩ mate).1)

private theorem away {g : Net Tag} {e : Endpoint} (vis : Visible g e) (hi : i ∉ names g) (hj : j ∉ names g) :
    e.away i j := by
  cases e with
  | pin => trivial
  | port n k => exact ⟨fun eq => hi (eq ▸ vis.1),fun eq => hj (eq ▸ vis.1)⟩

private theorem exceeds (reg : FanNativeWires.Regular g) (node : (n,a) ∈ g.nodes) (high : ¬ k ≤ a.aux.length) :
    Readback.mate g (.port n k) = none := by
  cases hit : Readback.mate g (.port n k) with
  | none => rfl
  | some end_ => exact (high (FanNativeWires.slot_of_wire reg node (PassiveReadNormal.mate_wire hit))).elim

private theorem visible_mate (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (off : f.positiveId ∉ names r.net) (vis : Visible r.net e) : Readback.mate s.net e = Readback.mate r.net e := by
  have outside := side wf fire off
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rs := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  cases fire with
  | @fire i j a b rhs active rule =>
    have used (decl : RootComponentProjection.RawSocket r.net e) :
        Readback.mate (contract nativeSignature r.net i j a b rhs) e = Readback.mate r.net e := by
      obtain ⟨d,w⟩ := RootComponentProjection.connected wf decl
      have before := ReadbackSockets.mate_of_wire rg w
      have he := away vis off outside
      have hd := away (RootComponentProjection.target_visible wf vis before) off outside
      have kept : (contract nativeSignature r.net i j a b rhs).HasWire e d :=
        w.elim (fun m => .inl (contract_retains_wire m he hd)) (fun m => .inr (contract_retains_wire m hd he))
      exact (ReadbackSockets.mate_of_wire rs kept).trans before.symm
    cases e with
    | pin k => exact used vis
    | port n k =>
      obtain ⟨⟨n,t⟩,node,rfl⟩ := List.mem_map.mp ((RootComponentProjection.discovered rg).2.1 vis.1)
      by_cases fits : k ≤ t.aux.length
      · exact used ⟨_,node,fits⟩
      · have h := away vis off outside
        have keep := contract_retains_node (s := nativeSignature) (i := i) (j := j) (a := a) (b := b) (rhs := rhs)
          node h.1 h.2
        exact (exceeds rs keep fits).trans (exceeds rg node fits).symm

private theorem search_congr {xs : List α} {h f : α → Option β} (agree : ∀ a ∈ xs, h a = f a) :
    xs.findSome? h = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.findSome?_cons,agree a (.head _),ih (fun x m => agree x (.tail _ m))]

private theorem next_congr (incl : seen ⊆ names g)
    (mat : ∀ {e}, Visible g e → Readback.mate h e = Readback.mate g e) :
    nextNode (Readback.mate h) seen = nextNode (Readback.mate g) seen := by
  apply search_congr
  intro n m
  apply search_congr
  intro k slot
  have small : k ≤ 2 := by simp at slot; omega
  rw [mat (e := .port n k) ⟨incl m,small⟩]

private theorem contains (w : Wiring) (fuel : Nat) (seed : List Nat) : seed ⊆ discover w fuel seed := by
  induction fuel generalizing seed with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    simp only [discover]
    cases nextNode w seed with
    | none => exact List.Subset.refl _
    | some n => exact fun {i} m => ih _ (List.mem_append_left _ m)

private theorem stable (w : Wiring) (stop : nextNode w seen = none) (fuel : Nat) : discover w fuel seen = seen := by
  cases fuel <;> simp [discover,stop]

private theorem discover_add (w : Wiring) (k m : Nat) (seed : List Nat) :
    discover w (k+m) seed = discover w m (discover w k seed) := by
  induction k generalizing seed with
  | zero => simp [discover]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [discover]
    cases head : nextNode w seed with
    | none => exact (stable w head m).symm
    | some n => exact ih _

private theorem transfer_discover (fuel : Nat) (seed : List Nat) (incl : discover (Readback.mate g) fuel seed ⊆ names g)
    (mat : ∀ {e}, Visible g e → Readback.mate h e = Readback.mate g e) :
    discover (Readback.mate h) fuel seed = discover (Readback.mate g) fuel seed := by
  induction fuel generalizing seed with
  | zero => rfl
  | succ k ih =>
    have seedIn : seed ⊆ names g := fun {_} m => incl (contains _ _ _ m)
    simp only [discover,next_congr seedIn mat] at incl ⊢
    cases move : nextNode (Readback.mate g) seed with
    | none => rfl
    | some n => exact ih _ (by simpa only [move] using incl)

private theorem enlarge (wf : g.WellFormed nativeSignature [pol]) (m : Nat) :
    discover (Readback.mate g) (g.nodes.length + m) ((Readback.mate g (.pin 0)).bind nodeOf).toList = names g := by
  rw [discover_add]
  exact stable _ (RootComponentProjection.discovered (.of_wellFormed wf)).2.2.2 m

theorem names_eq (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (off : f.positiveId ∉ names r.net) : names s.net = names r.net := by
  have root := visible_mate wf fire off (e := .pin 0) rfl
  have front := enlarge wf s.net.nodes.length
  have back := enlarge (fire.wellFormed wf) r.net.nodes.length
  rw [root,Nat.add_comm] at back
  rw [← back,← front]
  exact transfer_discover _ _ (front ▸ List.Subset.refl _) (visible_mate wf fire off)

private theorem rootMate (g : Net Tag) (key : Nat → Tag → K) :
    (part g key).rootMate = (Readback.mate g (.pin 0)).bind (number (names g)) := by
  change (Readback.mate g (.pin 0)).bind (number (discover _ (g.nodes.map _).length _)) = _
  rw [List.length_map]
  rfl

private theorem equal_components {a b : Component K} (root : a.rootMate = b.rootMate) (rows : a.rows = b.rows) : a = b := by
  cases a; cases b
  simp_all

/-- A native interaction outside the output component preserves the complete
    canonical component, including its numbering, all physical wires, and
    the retained two-parent producer key of each fan. Both fan patches and
    all other native rules are covered. -/
theorem component (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (off : f.positiveId ∉ names r.net) :
    componentOf (retained s) = componentOf (retained r) := by
  have ids := names_eq wf fire off
  have neg := side wf fire off
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rs := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  rw [NativePrefixPublicRead.component_eq,NativePrefixPublicRead.component_eq]
  apply equal_components
  · rw [rootMate,rootMate,ids,visible_mate wf fire off (e := .pin 0) rfl]
  · rw [RootComponentProjection.rows_eq,RootComponentProjection.rows_eq,ids]
    apply List.map_congr_left
    intro n here
    obtain ⟨⟨n,tag⟩,node,rfl⟩ := List.mem_map.mp ((RootComponentProjection.discovered rg).2.1 here)
    have hi : n ≠ f.positiveId := fun eq => off (eq ▸ here)
    have hj : n ≠ f.negativeId := fun eq => neg (eq ▸ here)
    have alive : (n,tag) ∈ s.net.nodes := by cases fire; exact contract_retains_node node hi hj
    have namesAt : labelKey s n tag = labelKey r n tag := by
      simp only [labelKey,NativeRetainedFanNames.key,record_survives fire node hi hj]
    simp only [row,RootComponentProjection.label_mark,ReadbackSockets.label_of_mem rg node,ReadbackSockets.label_of_mem rs alive,
      Option.map_some,ids,namesAt]
    congr 1
    apply List.map_congr_left
    intro k slot
    have small : k ≤ 2 := by simp at slot; omega
    rw [visible_mate wf fire off (e := .port n k) ⟨here,small⟩]

/-- Flatency's public scope search has exactly the same result at every
    budget, including failures and readbacks through positive fans. -/
theorem public_read (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (off : f.positiveId ∉ names r.net) (fuel : Nat) :
    NativeTerminalScopeBound.read (retained s) fuel = NativeTerminalScopeBound.read (retained r) fuel := by
  simp only [NativeTerminalScopeBound.read,LampingReadbackConstruction.translate,component wf fire off]

end S8S10.PortOrigin.NativeResidualBetaGarbage
