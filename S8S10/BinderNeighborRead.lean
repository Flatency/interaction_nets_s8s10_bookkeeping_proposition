import S8S10.LastSplitRead

namespace S8S10.PortOrigin.BinderNeighborRead

open GroupedRequestMachine (Node erase)
open GroupedRequestOrigins (History Request)

/-- The compact representation already encodes the last copier and arm
    in the fan's owner field. Inspect the principal opposite LAM slot 1. -/
def neighbor (g : Net Node) (i : Nat) : Option History := do
  let some (.port j 0) := Readback.mate (erase g) (.port i 1) | none
  let some (.core .dupNeg (some (.fork q))) := g.nodes.lookup j | none
  return q.owner

/-- Pending branches are indexed by the static cut. An enclosing copy
    edge can supply an arm when that cut has no pending branch. -/
def byCut (q : Request) : Request :=
  ⟨.source q.cut,q.cut,⟨[[.fn]],[[.arg]]⟩⟩

private def annotate (g : Net Node) (i : Nat) : Node → Node
  | .core .lam _ => .core .lam ((neighbor g i).map .syntax)
  | .core t rec => .core t ((rec.bind GroupedRequestOrigins.Label.request).map (fun q => .fork (byCut q)))
  | .manager _ m => nomatch m

def decorate (g : Net Node) : Net Node :=
  ⟨g.nodes.map (fun (i,t) => (i,annotate g i t)),g.wires⟩

theorem erase_decorate (g : Net Node) : erase (decorate g) = erase g := by
  have same (i : Nat) (x : Node) : GroupedRequestMachine.eraseTag (annotate g i x) = GroupedRequestMachine.eraseTag x := by
    cases x with | core t r => cases t <;> rfl | manager _ m => exact nomatch m
  simp [decorate,erase,Net.mapLabels,List.map_map,Function.comp_def,same]

private theorem annotation {f : Nat → Nat} {g h : Net Node}
    (wire : ∀ e, Readback.mate (erase h) (renameEndpoint f e) =
      (Readback.mate (erase g) e).map (renameEndpoint f))
    (tags : ∀ n, h.nodes.lookup (f n) = g.nodes.lookup n) (i : Nat) (t : Node) :
    annotate h (f i) t = annotate g i t := by
  have nw := wire (.port i 1)
  change Readback.mate (erase h) (.port (f i) 1) = _ at nw
  have near : neighbor h (f i) = neighbor g i := by
    simp only [neighbor,nw]
    cases Readback.mate (erase g) (.port i 1) with
    | none => rfl
    | some ep => cases ep with
      | pin => rfl
      | port n slot => cases slot with
        | succ => rfl
        | zero => simp only [Option.map_some,renameEndpoint,tags]
  cases t with | core a rec => cases a <;> simp [annotate,near] | manager _ m => exact nomatch m

private theorem congr_id {g h : Net Node}
    (wire : ∀ e, Readback.mate (erase h) e = Readback.mate (erase g) e)
    (tags : ∀ n, h.nodes.lookup n = g.nodes.lookup n) (i t) : annotate h i t = annotate g i t := by
  have ident : renameEndpoint id = id := by funext e; cases e <;> rfl
  exact annotation (f := id) (fun e => by simpa only [ident,id_eq,Option.map_id] using wire e) tags i t

private def onRaw (g : Net Node) : Graph Node :=
  if (g.nodes.map Prod.fst).Nodup then graphOf (decorate g) else graphOf ⟨[],[]⟩

private theorem invariant (p : Presentation g h) : onRaw g = onRaw h := by
  have ids : (g.nodes.map Prod.fst).Nodup = (h.nodes.map Prod.fst).Nodup :=
    congrArg ReachableNodeIds.graphUnique (Quot.sound p)
  unfold onRaw
  by_cases nd : (g.nodes.map Prod.fst).Nodup
  · rw [if_pos nd,if_pos (ids ▸ nd)]
    cases p with
    | rename f inv l r =>
      have inj : Function.Injective f := fun _ _ eq => by simpa only [l] using congrArg inv eq
      have marks := annotation (g := g) (h := g.renameNodes f) (f := f)
        (fun e => by rw [GroupedKeyedObservation.erase_rename]; exact Readback.mate_rename _ (fun eq => inj eq) _)
        (GroupedKeyedObservation.lookup_rename inj g.nodes)
      apply (graphOf_rename (decorate g) f inv l r).trans
      apply congrArg graphOf
      simp [decorate,Net.renameNodes,List.map_map,Function.comp_def] at marks ⊢
      exact fun i t _ => (marks i t).symm
    | order ns ws =>
      have same := congr_id (g := g) (h := h) (fun _ => Readback.unique_perm (ws.symm.filterMap _))
        (fun n => by
          apply Option.ext
          intro a
          rw [GroupedKeyedObservation.lookup_spec (ids ▸ nd),GroupedKeyedObservation.lookup_spec nd]
          exact ns.symm.mem_iff)
      apply Quot.sound (Presentation.order (g := decorate g) (h := decorate h) ?_ ws)
      simpa only [decorate,same] using ns.map (fun x => (x.1,annotate g x.1 x.2))
    | flip x y rest eq =>
      let h : Net Node := ⟨g.nodes,(y,x)::rest⟩
      have same := congr_id (g := g) (h := h)
        (fun e => by by_cases hx : x = e <;> by_cases hy : y = e <;> simp_all [h,Readback.mate,erase,Net.mapLabels]) (fun _ => rfl)
      have flip := Quot.sound (Presentation.flip (decorate g) x y rest eq)
      change graphOf (decorate g) = graphOf (decorate h)
      exact flip.trans (congrArg graphOf (by simp only [decorate,same]; rfl))
  · rw [if_neg nd,if_neg (fun hnd => nd (ids.symm ▸ hnd))]

def prepare (g : Graph (LocalFanPatch.Node LastSplitDecision.Request)) : Graph Node :=
  Quot.lift onRaw (fun _ _ p => invariant p) (Graph.mapLabels LastSplitRead.node g)

def atFuel (g : Graph (LocalFanPatch.Node LastSplitDecision.Request)) := AmbientCopyObservation.atFuel (prepare g)
def observes (g : Graph (LocalFanPatch.Node LastSplitDecision.Request)) := AmbientCopySpec.physical (prepare g)

theorem representative (nd : ((LastSplitRead.compact r).nodes.map Prod.fst).Nodup) :
    prepare (graphOf (LocalFanPatch.decode LastSplitDecision.policy r)) = graphOf (decorate (LastSplitRead.compact r)) :=
  if_pos nd

end S8S10.PortOrigin.BinderNeighborRead
