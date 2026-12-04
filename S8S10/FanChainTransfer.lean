import S8S10.FanChainTrace
import S8S10.FiniteFanChain

namespace S8S10.PortOrigin.FanChainTransfer

open Development (Mark)
open FanChainTrace (Event Kept Routed Path)
open FiniteFanChain (CopyOp Step Chain follow)

/-- Read one component of the lineage label on a physical socket in a
    specific history. The other input to a native copy may use its own view. -/
structure Socket where
  past : List Frame
  node : Nat
  view : Lineage.Label → Option Mark

def Socket.read (I : Lineage.Input) (k : Socket) : Option Mark :=
  ((Lineage.history I k.past).lookup k.node).bind k.view

def Socket.carrier (view : FanChainTrace.Cell → Lineage.Label → Option Mark) (past : List Frame) (c : FanChainTrace.Cell) :
    Socket := ⟨past, c.id, view c⟩

private theorem lookup_filter (xs : List (Nat × α)) (keep : Nat → Bool) (h : keep n = true) :
    (xs.filter fun p => keep p.1).lookup n = xs.lookup n := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k,v⟩ := a
    by_cases eq : n = k
    · subst k; simp [h]
    · have neq := beq_eq_false_iff_ne.mpr eq
      cases test : keep k <;> simp [test, List.lookup_cons, neq, ih]

/-- A retained fan's label survives even when the same frame allocates
    other cells. Every newborn address lies past all resident node IDs. -/
theorem label_kept (I : Lineage.Input) (past : List Frame) (kept : Kept f c) :
    (Lineage.history I (f :: past)).lookup c.id = (Lineage.history I past).lookup c.id := by
  have retained := lookup_filter (Lineage.history I past)
    (fun n => n != f.positiveId && n != f.negativeId) (by simpa using kept.2)
  change (Lineage.transport (Lineage.history I past) f).lookup c.id = _
  unfold Lineage.transport
  split
  · exact retained
  next rhs _ =>
    have fresh : (Lineage.bornLabels (Lineage.history I past) f rhs).lookup c.id = none := by
      apply List.lookup_eq_none_iff.mpr
      intro _ mem
      obtain ⟨⟨slot,_⟩,_,hit⟩ := List.mem_filterMap.mp mem
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact bne_iff_ne.mpr (f.before.fresh_disjoint kept.1 slot)
    rw [List.lookup_append, fresh]
    exact retained

theorem label_kept_many (I : Lineage.Input) (past later : List Frame)
    (h : ∀ f ∈ later, Kept f c) :
    (Lineage.history I (later ++ past)).lookup c.id = (Lineage.history I past).lookup c.id := by
  induction later with
  | nil => rfl
  | cons f fs ih =>
    exact (label_kept I (fs ++ past) (h f (by simp))).trans
      (ih (fun g hg => h g (by simp [hg])))

theorem Socket.kept (I : Lineage.Input) (view : FanChainTrace.Cell → Lineage.Label → Option Mark)
    (past : List Frame) (kept : Kept f c) :
    (carrier view past c).read I = (carrier view (f :: past) c).read I := by
  simp only [carrier, read, label_kept I past kept]

variable {K : Type u} {read : K → Option Mark} {key : List Frame → FanChainTrace.Cell → K} {op : Event → CopyOp}

/-- Each selected occurrence has its own operation and argument socket.
    Even identical frames at different positions may carry different marks.
    Waiting advances the history key and preserves the observed mark. -/
inductive Links (read : K → Option Mark) (key : List Frame → FanChainTrace.Cell → K) :
    {a b : List Frame} → {x y : FanChainTrace.Cell} → {es : List Event} →
      Path a b x y es → List CopyOp → Prop where
  | nil : Links read key (.nil (past := past) (x := x)) []
  | wait {path : Path a b x y es} (prior : Links read key path ops) (kept : Kept f y)
      (same : read (key b y) = read (key (f :: b) y)) : Links read key (path.wait kept) ops
  | fire {path : Path a b x e.input es} (prior : Links read key path ops) (routed : Routed e)
      (edge : Step read (key b e.input) (key (e.frame :: b) e.output) operation) :
      Links read key (path.fire routed) (ops ++ [operation])

/-- Compose two physically contiguous path fragments at their shared history
    and socket, retaining the order of all observed operands. -/
theorem Links.append {left : Path a b x y es} {right : Path b c y z fs}
    (first : Links read key left xs) (second : Links read key right ys) :
    Links read key (left.append right) (xs ++ ys) := by
  induction second with
  | nil => simpa using first
  | wait _ kept same ih => exact (ih first).wait kept same
  | fire _ routed edge ih => simpa [List.append_assoc] using (ih first).fire routed edge

/-- A rule that inspects the actual pre-frame history may select its
    operand independently on every occurrence. Induction produces the word. -/
theorem Links.ofPath (path : Path a b x y es)
    (wait : ∀ {before f c}, Kept f c → read (key before c) = read (key (f :: before) c))
    (fire : ∀ {before e}, Routed e → ∃ operation,
      Nonempty (Step read (key before e.input) (key (e.frame :: before) e.output) operation)) :
    ∃ ops, Links read key path ops := by
  induction path with
  | nil => exact ⟨[],.nil⟩
  | wait _ kept ih =>
    obtain ⟨ops,h⟩ := ih
    exact ⟨ops,h.wait kept (wait kept)⟩
  | @fire before _ _ _ _ routed ih =>
    obtain ⟨ops,h⟩ := ih
    obtain ⟨operation,⟨edge⟩⟩ := fire (before := before) routed
    exact ⟨ops ++ [operation],h.fire routed edge⟩

theorem Links.length {path : Path a b x y es} (links : Links read key path ops) :
    ops.length = es.length := by
  induction links with
  | nil => rfl
  | wait _ _ _ ih => exact ih
  | fire _ _ _ ih => simp [ih]

theorem Links.chain {path : Path a b x y es} (links : Links read key path ops) :
    Nonempty (Chain read (key a x) (key b y) ops) := by
  induction links with
  | nil => exact ⟨.nil⟩
  | wait _ _ same ih =>
    obtain ⟨prev⟩ := ih
    exact ⟨by simpa using prev.append (.wait same .nil)⟩
  | fire _ _ edge ih =>
    obtain ⟨prev⟩ := ih
    exact ⟨prev.append (.cons edge .nil)⟩

theorem Links.end_read {path : Path a b x y es} (links : Links read key path ops)
    (start : read (key a x) = some seed) : read (key b y) = some (follow seed ops) := by
  obtain ⟨chain⟩ := links.chain
  exact chain.end_read start

theorem Links.aligned {L : Type v} {read' : L → Option Mark} {key' : List Frame → FanChainTrace.Cell → L}
    {path : Path a b x y es} {path' : Path a' b' x' y' es'}
    (left : Links read key path ops) (right : Links read' key' path' ops)
    (start : read (key a x) = some seed) (start' : read' (key' a' x') = some seed) :
    read (key b y) = read' (key' b' y') :=
  (left.end_read start).trans (right.end_read start').symm

/-- When a rule extracts its operation from the frame alone, the word
    can be recovered directly by mapping over the selected physical frames. -/
structure Laws (read : K → Option Mark) (key : List Frame → FanChainTrace.Cell → K)
    (op : Event → CopyOp) {a b x y es} (path : Path a b x y es) : Prop where
  links : Links read key path (es.map op)

theorem Laws.nil : Laws read key op (.nil (past := past) (x := x)) := ⟨.nil⟩

theorem Laws.wait {path : Path a b x y es} (prior : Laws read key op path) (kept : Kept f y)
    (same : read (key b y) = read (key (f :: b) y)) : Laws read key op (path.wait kept) :=
  ⟨.wait prior.links kept same⟩

theorem Laws.fire {path : Path a b x e.input es} (prior : Laws read key op path) (routed : Routed e)
    (edge : Step read (key b e.input) (key (e.frame :: b) e.output) (op e)) :
    Laws read key op (path.fire routed) :=
  ⟨by simpa using prior.links.fire routed edge⟩

/-- Generic rule proofs can be installed along a path by induction. -/
theorem Laws.ofPath (path : Path a b x y es)
    (wait : ∀ {before f c}, Kept f c → read (key before c) = read (key (f :: before) c))
    (fire : ∀ {before e}, Routed e →
      Nonempty (Step read (key before e.input) (key (e.frame :: before) e.output) (op e))) :
    Laws read key op path := by
  induction path with
  | nil => exact .nil
  | wait _ kept ih => exact .wait ih kept (wait kept)
  | fire _ routed ih =>
    obtain ⟨edge⟩ := fire routed
    exact .fire ih routed edge

theorem Links.waitMany {path : Path a b x y es} (links : Links read key path ops)
    (later : List Frame) (kept : ∀ f ∈ later, Kept f y)
    (wait : ∀ {before f}, Kept f y → read (key before y) = read (key (f :: before) y)) :
    Links read key (path.waitMany later kept) ops := by
  induction later with
  | nil => exact links
  | cons f fs ih =>
    have hf := kept f (by simp)
    exact .wait (ih (fun g hg => kept g (by simp [hg]))) hf (wait hf)

theorem Laws.waitMany {path : Path a b x y es} (laws : Laws read key op path)
    (later : List Frame) (kept : ∀ f ∈ later, Kept f y)
    (wait : ∀ {before f}, Kept f y → read (key before y) = read (key (f :: before) y)) :
    Laws read key op (path.waitMany later kept) :=
  ⟨laws.links.waitMany later kept wait⟩

/-- The operations are obtained from the routed events in chronological
    order. The endpoints of each semantic link are the actual history keys. -/
theorem Laws.chain {path : Path a b x y es} (laws : Laws read key op path) :
    Nonempty (Chain read (key a x) (key b y) (es.map op)) := laws.links.chain

theorem Laws.end_read {path : Path a b x y es} (laws : Laws read key op path)
    (start : read (key a x) = some seed) :
    read (key b y) = some (follow seed (es.map op)) := laws.links.end_read start

/-- Different physical frames and allocation addresses may select the
    same ordered source operations. Their actual terminal reads agree. -/
theorem aligned {L : Type v} {read' : L → Option Mark} {key' : List Frame → FanChainTrace.Cell → L}
    {op' : Event → CopyOp} {path : Path a b x y es} {path' : Path a' b' x' y' es'}
    (left : Laws read key op path) (right : Laws read' key' op' path')
    (start : read (key a x) = some seed) (start' : read' (key' a' x') = some seed)
    (ops : es.map op = es'.map op') : read (key b y) = read' (key' b' y') := by
  rw [left.end_read start, right.end_read start', ops]

end S8S10.PortOrigin.FanChainTransfer
