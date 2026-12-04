import S8S10.NativeFanResidualMatch

namespace S8S10.PortOrigin.NativeFanResidualMatch

open Lamping AG Graph
open NativeFanDynamicResiduals (SiteMap)

variable {B : Type} [FiniteNames B] {g h : ActualNet B} {s : Schema}

private theorem rhs_depth (p : SiteMap s g h) (bal : LevelBalance h.net boundary)
    (v : s.right.N) (q : Port (s.right.net.label v).sort) :
    endpointDepth h.net bal.nodes boundary bal.vertices (rhsEnd p (.inl ⟨v,q⟩)) =
      portDepth (s.right.net.label v).index (s.right.net.label v).sort (bal.nodes (rhsNode p v)) q := by
  cases p with
  | @atSite K W V _ _ _ k site before after =>
    let c := cutFragment site.net (pathPartition s V) site.closed
    have eq := after.depth_image (fun n => bal.nodes (after.nodes n)) boundary
      (fun w => bal.vertices (after.vertices w)) (AG.plugRight c s.right.net (.inl ⟨v,q⟩))
    simpa only [after.nodes.right_inv,after.vertices.right_inv] using eq

private theorem corridor_depth (bal : LevelBalance g.net boundary) (c : TransparentCorridor g.net) :
    endpointDepth g.net bal.nodes boundary bal.vertices (.inl c.first) =
      endpointDepth g.net bal.nodes boundary bal.vertices (.inl c.last) := by
  let d := endpointDepth g.net bal.nodes boundary bal.vertices
  have go (e : AG.Endpoint g.net) (rest : List (AG.Endpoint g.net))
      (along : ∀ x y, (x,y) ∈ (e :: rest).zip rest → d x = d y)
      (last : (e :: rest).getLast? = some (g.net.wire (.inl c.last))) : d e = d (g.net.wire (.inl c.last)) := by
    induction rest generalizing e with
    | nil => exact congrArg d (Option.some.inj last)
    | cons f fs ih => exact (along e f (.head _)).trans (ih f (fun x y mem => along x y (.tail _ mem)) last)
  obtain ⟨rest,es⟩ := List.head?_eq_some_iff.mp c.start
  apply Eq.trans (go (.inl c.first) rest ?_ (es ▸ c.finish)) (bal.wiring _)
  intro x y mem
  obtain ⟨w,b,arrival,leave⟩ := c.transparent x y (by simpa [es] using mem)
  have eq := (bal.wiring x).symm
  rw [arrival] at eq
  exact (show d x = bal.vertices w from eq).trans (by rw [leave]; rfl)

variable {i j : Nat} {lt : i < j}

def frontPrincipal (p : SiteMap (Grid.lam.schema i j lt) g h) (a : Bool) : AG.Endpoint h.net :=
  rhsEnd p (.inl ⟨.inr a,.inl ()⟩)

/-- The native binder/body fan slots are the two active children of one
AG parent and have the same printed index. Their geometric depths in the
actual graph are fixed by the auxiliary wires to a copied lambda. -/
theorem lambda_front_depths (p : SiteMap (Grid.lam.schema i j lt) g h) (bal : LevelBalance h.net boundary) :
    h.net.label (child p (.active false)) = AG.label .fan i ∧
    h.net.label (child p (.active true)) = AG.label .fan i ∧
    endpointDepth h.net bal.nodes boundary bal.vertices (frontPrincipal p false) = (j : Int)+1 ∧
    endpointDepth h.net bal.nodes boundary bal.vertices (frontPrincipal p true) = (j : Int) := by
  have depth (a : Bool) : endpointDepth h.net bal.nodes boundary bal.vertices (frontPrincipal p a) =
      portDepth j (.op .lam) (bal.nodes (child p (.passive false))) (.inr a) := by
    have cross := bal.wiring (crossLeft p false a)
    rw [show h.net.wire (crossLeft p false a) = crossRight p false a from rhs_wire p _] at cross
    simp only [crossRight,crossLeft,rhs_depth,frontPrincipal] at cross ⊢
    exact cross
  exact ⟨child_label p _,child_label p _,depth false,depth true⟩

/-- Transparent traversal preserves geometric depth, so a fan/lambda
rewrite reached from any AG encoding cannot already expose these very
two newly allocated front principals to one another in its immediate RHS. -/
theorem reachable_lambda_fronts {t : Lambda.Term} {g h : ActualNet (AG.Boundary t)}
    (earlier : GraphTrace (ActualNet.initial t) g ss) (p : SiteMap (Grid.lam.schema i j lt) g h) :
    ¬∃ corridor : TransparentCorridor h.net, Sum.inl corridor.first = frontPrincipal p false ∧
      Sum.inl corridor.last = frontPrincipal p true := by
  obtain ⟨bal⟩ := initial_trace_balance t h _ (earlier.trans (.single p.graphStep))
  obtain ⟨_,_,left,right⟩ := lambda_front_depths p bal
  rintro ⟨corridor,a,b⟩
  have eq := corridor_depth bal corridor
  rw [a,b,left,right] at eq
  omega

end S8S10.PortOrigin.NativeFanResidualMatch
