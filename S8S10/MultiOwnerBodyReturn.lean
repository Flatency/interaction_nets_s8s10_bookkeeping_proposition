import S8S10.VariablePortReference

namespace S8S10.PortOrigin.MultiOwnerBodyReturn

open Development (Mark)
open Source (Addr subtermAt)
open FrozenSocketOrigins (Origin reqMarks locate)
open BodyReturnDomain (Focus)
open VariablePortReference (Ports)

/-- The two producer sockets identify which original syntax wire they transport.
    Do not restrict the binder of the variables below that wire. -/
def focus? (t : Term) (g : Net Tag) (pos neg : Origin) : Option Focus := do
  let .front (.node .app ap) 1 q := pos | none
  let .front (.node .lam lh) 1 v := neg | none
  let [app] := ap.marks | none
  let [owner] := lh.marks | none
  guard (app == (⟨owner.origin ++ [.body],owner.copies⟩ : Mark))
  let (a,.app) ← SocketCausality.resolve g (.application app.origin) | none
  let (l,.lam) ← SocketCausality.resolve g (.lambda owner.origin) | none
  guard (g.HasWire (.port a 2) (.port l 2))
  let some (.lam body) := subtermAt t owner.origin | none
  let .app _ _ := body | none
  let row ← reqMarks q
  let col ← reqMarks v
  guard (row.caller == col.caller)
  return ⟨row,col,owner,body⟩

def fromKey (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) : Option Focus := do
  focus? t g (← locate g k.1) (← locate g k.2)

def arm (f : Focus) (request : SourceSocketPins.Request) (b : Bool) : List Mark :=
  (request.uses.get b).flatMap fun use => (BodyReturnPorts.leaves f.body).map fun path =>
    Lineage.inserted use (BodyReturnPorts.leafMark f.owner path)

theorem mem_arm : v ∈ arm f request b ↔
    ∃ use path n, use ∈ request.uses.get b ∧ subtermAt f.body path = some (.var n) ∧
      v = Lineage.inserted use (BodyReturnPorts.leafMark f.owner path) := by
  simp only [arm,List.mem_flatMap,List.mem_map,BodyReturnPorts.mem_leaves]
  constructor
  · rintro ⟨use,hu,path,⟨n,hn⟩,rfl⟩
    exact ⟨use,path,n,hu,hn,rfl⟩
  · rintro ⟨use,path,n,hu,hn,rfl⟩
    exact ⟨use,hu,path,⟨n,hn⟩,rfl⟩

def ports (f : Focus) : Ports :=
  ⟨⟨arm f f.row false,arm f f.row true⟩,⟨arm f f.col false,arm f f.col true⟩⟩

def decode : VariablePortReference.Decoder := fun t g k => (fromKey t g k).map ports

open Development (Marked)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)

def uses (r : SourceSocketPins.Request) := r.uses.first ++ r.uses.second

/-- Certificate for this body-return interpretation. All checks on node marks
    and variable addresses are on the input side of an actual source beta. -/
structure Window (f : Focus) (s u : Marked) where
  cut : Addr
  host : Addr
  usePath : Mark → Addr
  app : Mark
  callerBody : Marked
  arg : Marked
  objectBody : Marked
  step : FiniteSourceHistory.step s cut = some u
  redex : subtree s cut = some (.app app (.lam f.row.caller callerBody) arg)
  caller : f.col.caller = f.row.caller
  object : subtree arg host = some (.lam f.owner objectBody)
  shape : objectBody.erase = f.body
  leaves : ((BodyReturnPorts.leaves f.body).all fun p =>
    markAt objectBody p == some (BodyReturnPorts.leafMark f.owner p)) = true
  boundUses : ((uses f.row ++ uses f.col).all fun m =>
    subtermAt callerBody.erase (usePath m) == some (.var ((usePath m).count .body)) &&
    markAt callerBody (usePath m) == some m) = true

private theorem in_uses (h : m ∈ r.uses.get i) : m ∈ uses r := by
  cases i <;> simp_all [uses,Branches.get]

theorem Window.copied_leaf (w : Window f s u) (ur : m ∈ uses f.row ++ uses f.col)
    (leaf : subtermAt w.objectBody.erase p = some (.var n)) :
    markAt u (w.cut ++ (w.usePath m ++ (w.host ++ .body :: p))) =
      some (Lineage.inserted m (BodyReturnPorts.leafMark f.owner p)) := by
  have use := List.all_eq_true.mp w.boundUses m ur
  simp only [Bool.and_eq_true,beq_iff_eq] at use
  have atLeaf := beq_iff_eq.mp (List.all_eq_true.mp w.leaves p
    ((BodyReturnPorts.mem_leaves ..).mpr ⟨n,w.shape ▸ leaf⟩))
  have oldLeaf : markAt w.arg (w.host ++ .body :: p) = some (BodyReturnPorts.leafMark f.owner p) :=
    (DynamicBinderPorts.under w.object _).trans atLeaf
  have born := RepeatedLocalHistory.subtree_after_step w.step
  simp only [RepeatedLocalHistory.contractumAt,w.redex] at born
  rw [DynamicBinderPorts.under (b := Development.inst w.callerBody w.arg) born,
    Development.mark_after_inst _ _ _ _ m use.1 use.2,oldLeaf]
  rfl

/-- Exact occurrence domain of an arm, read independently from the contractum.
    Every variable leaf at every substituted use is included in both directions. -/
theorem Window.arm_iff (w : Window f s u) (side : r = f.row ∨ r = f.col) :
    x ∈ arm f r i ↔ ∃ m p n, m ∈ r.uses.get i ∧ subtermAt w.objectBody.erase p = some (.var n) ∧
      markAt u (w.cut ++ (w.usePath m ++ (w.host ++ .body :: p))) = some x := by
  have inside {m} (h : m ∈ r.uses.get i) : m ∈ uses f.row ++ uses f.col := by
    rcases side with rfl | rfl
    · exact List.mem_append_left _ (in_uses h)
    · exact List.mem_append_right _ (in_uses h)
  rw [mem_arm]
  constructor
  · rintro ⟨m,p,n,hm,leaf,rfl⟩
    rw [← w.shape] at leaf
    exact ⟨m,p,n,hm,leaf,w.copied_leaf (inside hm) leaf⟩
  · rintro ⟨m,p,n,hm,leaf,atX⟩
    exact ⟨m,p,n,hm,w.shape ▸ leaf,Option.some.inj (atX.symm.trans (w.copied_leaf (inside hm) leaf))⟩

/-- Justification of a domain at one genuine copy event, independent of
    the subsequent finite source history used for reading its still-live marks. -/
def HasWindow (t : Term) (f : Focus) : Prop :=
  ∃ ps s u, FiniteSourceHistory.run (FiniteSourceHistory.initial t) ps = some s ∧ Nonempty (Window f s u)

def reports : SourceReportSchedules.Reports := fun t g k ps cells =>
  (∃ f, fromKey t g k = some f ∧ HasWindow t f) ∧
    VariablePortReference.reports decode t g k ps cells

theorem consistent : SourceReportSchedules.Consistent reports := by
  rintro t g k a b ⟨ps,rows,⟨_,l⟩,la⟩ ⟨qs,more,⟨_,r⟩,rb⟩
  exact VariablePortReference.consistent decode ⟨ps,rows,l,la⟩ ⟨qs,more,r,rb⟩

end S8S10.PortOrigin.MultiOwnerBodyReturn
