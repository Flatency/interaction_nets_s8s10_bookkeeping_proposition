import S8S10.GroupedDynamicBinding

namespace S8S10.PortOrigin.CopiedForkSubdivision

open Source (Addr)
open Development (Marked)
open SocketCausality (Tree)
open ProducerBindingTransport (Key)
open GroupedRequestOrigins (Route)
open Lamping

/-- Interpret only past fan outputs. The two coordinates come from the
    wires of the native COMM patch, including the order of its auxiliaries. -/
private def previous (tree : Tree) : Option (Route × Tree × Tree) := do
  let .output a slot pos neg := tree | none
  guard (a == actionOf .dupPos .dupNeg false)
  let patch ← nativeRhs false .dupPos .dupNeg
  return (← GroupedRequestOrigins.route patch true .dupNeg slot,pos,neg)

structure Split where
  parent : Key
  rows : Branches Bool
  side : Bool
  uses : Branches (List Addr)

/-- Recognize a copied compiler edge. The two negative copies must be on
    corresponding branches of the earlier moving request. The child must
    lie on the very auxiliary selected by the new positive residual. -/
def locate (g : Net Tag) (site : Key) : Option Split := do
  let (.front side rows, pos, neg) ← previous site.1 | none
  guard (side < 2)
  let (.copy parentBranch, copier, .input parent) ← previous neg | none
  let (.copy childBranch, moved, .input child) ← previous site.2 | none
  let (.front aux order, prior, crossed) ← previous moved | none
  guard (copier == prior && crossed == .input parent && aux == side &&
    order.get childBranch == parentBranch)
  let (pid,.dupNeg) ← SocketCausality.resolve g parent | none
  let (cid,.dupNeg) ← SocketCausality.resolve g child | none
  let t ← Readback.graphInput? (graphOf g)
  let fork := Compiler.CompiledForks.rootLookup (SourcePlacementRecovery.fromGraph g) t
  guard (CompilerForkPath.edge g fork pid (side == 1) cid)
  let arms := SocketCausality.groups g (.input child)
  return ⟨(pos,neg),rows,side == 1,⟨← arms false,← arms true⟩⟩

/-- Subdivide the parent's actual wires using the origin of the variable
    in the marked successor. Both endpoints and their copy history survive. -/
def Split.cell (c : Split) (g : Net Tag) (s u : Marked) (cut owner : Addr) (i j : Bool) := do
  let ws ← GroupedDynamicBinding.table g c.parent s cut owner (c.rows.get i) c.side
  return ws.filter fun (w : Addr × Addr) => (RepeatedSource.markAt u w.1).any fun (m : Development.Mark) =>
    (c.uses.get j).contains m.origin

def read (r : RefState) (p n : Nat) (s u : Marked) (cut owner : Addr) (i j : Bool) := do
  let pair ← ProducerBindingTransport.key r p n
  let c ← locate r.initialNet pair
  c.cell r.initialNet s u cut owner i j

theorem cell_mem (parent : GroupedDynamicBinding.table g c.parent s cut owner (c.rows.get i) c.side = some ws)
    (child : Split.cell c g s u cut owner i j = some vs) :
    (v,b) ∈ vs ↔ (v,b) ∈ ws ∧ ∃ m, RepeatedSource.markAt u v = some m ∧ m.origin ∈ c.uses.get j := by
  simp [Split.cell,parent] at child
  rw [← child,List.mem_filter]
  simp [Option.any_eq_true]

/-- A child port inherits the parent's dynamic names. It only restricts
    the original occurrence of the variable, preserving the full binder mark. -/
theorem cell_names (child : Split.cell c g s u cut owner i j = some vs)
    (fire : FiniteSourceHistory.step s cut = some u) :
    GroupedDynamicBinding.Names u vs x y ↔
      (∃ p ∈ GroupedDynamicBinding.sockets g c.parent, p.names (c.rows.get i) c.side = (x,y)) ∧
      x.origin ∈ c.uses.get j := by
  obtain ⟨ws,parent,_⟩ := Option.bind_eq_some_iff.mp child
  have eq := GroupedDynamicBinding.names_iff (x := x) (y := y) parent fire
  constructor
  · rintro ⟨v,b,mem,hx,hy⟩
    obtain ⟨old,m,atV,sel⟩ := (cell_mem parent child).mp mem
    exact ⟨eq.mp ⟨v,b,old,hx,hy⟩,Option.some.inj (atV.symm.trans hx) ▸ sel⟩
  · rintro ⟨p,sel⟩
    obtain ⟨v,b,old,hx,hy⟩ := eq.mpr p
    exact ⟨v,b,(cell_mem parent child).mpr ⟨old,x,hx,sel⟩,hx,hy⟩

theorem cell_loop {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    {net : Graph.Net AG.signature N B W} {root : B}
    (matching : AG.Matches net root (LampingProjection.encode u.erase))
    (fire : FiniteSourceHistory.step s cut = some u)
    (hit : Split.cell c g s u cut owner i j = some ws) (member : (v,b) ∈ ws) :
    (∃ edges, LampingBindingCursor.LexicalLoop net root v rival edges) ↔ rival = b := by
  obtain ⟨ps,found,_⟩ := Option.bind_eq_some_iff.mp hit
  have lexical := GroupedDynamicBinding.table_bound found ((cell_mem found hit).mp member).1 fire
  rw [← LampingBindingCursor.binding_iff matching,lexical,Option.some.injEq,eq_comm]

theorem read_loop {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    {net : Graph.Net AG.signature N B W} {root : B}
    (matching : AG.Matches net root (LampingProjection.encode u.erase))
    (fire : FiniteSourceHistory.step s cut = some u)
    (hit : read r p n s u cut owner i j = some ws) (member : (v,b) ∈ ws) :
    (∃ edges, LampingBindingCursor.LexicalLoop net root v rival edges) ↔ rival = b := by
  unfold read at hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,cell⟩ := Option.bind_eq_some_iff.mp rest
  exact cell_loop matching fire cell member

theorem read_same (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (alt : Schedule.Steps (RefStep q) h (refInit A t) z)
    (same : ProducerBindingTransport.Same r p n z a b) : read r p n = read z a b := by
  obtain ⟨pair,left,right⟩ := same
  funext s u cut owner i j
  simp only [read,left,right,RefState.initialNet_of_steps pre,RefState.initialNet_of_steps alt]

/-- The two source events may occur at different addresses in different
    reducts. Only the native producers and their sockets identify the site. -/
theorem same_names (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (alt : Schedule.Steps (RefStep q) h (refInit A t) z)
    (same : ProducerBindingTransport.Same r p n z a b)
    (left : read r p n s u cut owner i j = some ws) (fire : FiniteSourceHistory.step s cut = some u)
    (right : read z a b s' u' cut' owner' i j = some vs) (fire' : FiniteSourceHistory.step s' cut' = some u') :
    GroupedDynamicBinding.Names u ws x y ↔ GroupedDynamicBinding.Names u' vs x y := by
  rw [← read_same pre alt same] at right
  obtain ⟨pair,key,rest⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨c,site,hit⟩ := Option.bind_eq_some_iff.mp rest
  simp [read,key,site] at right
  exact (cell_names hit fire).trans (cell_names right fire').symm

/-- The constraint contributed by this observation to a reference oracle.
    Only finite source history, the native prefix and the proposed patch
    enter the statement. A missing observation contributes no constraint. -/
def Allows (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  ∀ {s u} cut owner, FiniteSourceHistory.Reach (FiniteSourceHistory.initial t) s →
    FiniteSourceHistory.step s cut = some u → LampingPrefixMeaning.Fits (read r p n s u cut owner) d

/-- An equivalent test using the context paths of the isolated Lamping
    fan pair. The proposed indices are free; the source reading never
    receives them. This does not assign levels to an entire S8S10 net. -/
def RoutesAgree (t : Term) (r : RefState) (p n a b : Nat) : Prop :=
  ∀ {s u} cut owner, FiniteSourceHistory.Reach (FiniteSourceHistory.initial t) s →
    FiniteSourceHistory.step s cut = some u → ∀ i j, (read r p n s u cut owner i j).isSome = true →
      (BindingChoice.binding (read r p n s u cut owner) i j ↔ LampingFanRoutes.Crosses a b i j)

theorem routes_iff : RoutesAgree t r p n a b ↔ Allows t r p n (decide (a = b)) := by
  constructor
  · intro agree s u cut owner history fire
    exact LampingFanRoutes.fit_of_routes (agree cut owner history fire)
  · intro allow s u cut owner history fire i j seen
    exact (allow cut owner history fire i j seen).symm.trans (LampingFanRoutes.native_support ..)

end S8S10.PortOrigin.CopiedForkSubdivision
