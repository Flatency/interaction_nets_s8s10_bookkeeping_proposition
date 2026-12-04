import S8S10.FanPathSquare

namespace S8S10.PortOrigin.FanPathSuffix

open FanChainTrace (Path Event Selector Kept Routed)

def mapCell (σ : Nat → Nat) (c : FanChainTrace.Cell) : FanChainTrace.Cell :=
  ⟨σ c.id,c.side⟩

/-- Facts used by a physical path in a pair of matched rewrites. Both frames
    record the actual pre-net and extend the respective histories by one. -/
structure FramePair (σ : Nat → Nat) (l t l' t' : RefState) (f g : Frame) : Prop where
  leftPast : l'.past = f :: l.past
  rightPast : t'.past = g :: t.past
  leftBefore : f.before = l.net
  rightBefore : g.before = t.net
  positive : g.positiveId = σ f.positiveId
  negative : g.negativeId = σ f.negativeId
  action : g.action = f.action
  nodes : ∀ {id tag}, (id,tag) ∈ l.net.nodes → (σ id,tag) ∈ t.net.nodes
  fresh : ∀ k, σ (f.before.nextId + k) = g.before.nextId + k
  posNode : (f.positiveId,f.action.positive) ∈ l.net.nodes
  negNode : (f.negativeId,f.action.negative) ∈ l.net.nodes

/-- A finite replay with any extra pre-state invariant supplied by its caller. -/
inductive Mirrored (σ : Nat → Nat) (P : RefState → RefState → Prop) (l₀ t₀ : RefState) :
    RefState → RefState → Prop where
  | nil : Mirrored σ P l₀ t₀ l₀ t₀
  | snoc (prev : Mirrored σ P l₀ t₀ l t) (pair : FramePair σ l t l' t' f g)
      (atPre : P l t) : Mirrored σ P l₀ t₀ l' t'

/-- Align selected suffix events at their actual paired positions. Waiting
    consumes a frame on each side, while selection uses the identical route. -/
inductive Aligned (σ : Nat → Nat) (P : RefState → RefState → Prop) (l₀ t₀ : RefState) :
    RefState → RefState → List Event → List Event → Prop where
  | nil : Aligned σ P l₀ t₀ l₀ t₀ [] []
  | wait (prev : Aligned σ P l₀ t₀ l t xs ys) (pair : FramePair σ l t l' t' f g)
      (atPre : P l t) : Aligned σ P l₀ t₀ l' t' xs ys
  | fire (prev : Aligned σ P l₀ t₀ l t xs ys) (pair : FramePair σ l t l' t' f g)
      (atPre : P l t) (route : Selector) (routed : Routed ⟨f,route⟩) :
      Aligned σ P l₀ t₀ l' t' (xs ++ [⟨f,route⟩]) (ys ++ [⟨g,route⟩])

theorem FramePair.kept (p : FramePair σ l t l' t' f g) (inj : Function.Injective σ)
    (h : Kept f c) : Kept g (mapCell σ c) := by
  refine ⟨?_,?_,?_⟩
  · rw [p.rightBefore]
    exact p.nodes (p.leftBefore ▸ h.1)
  · rw [p.positive]
    exact fun eq => h.2.1 (inj eq)
  · rw [p.negative]
    exact fun eq => h.2.2 (inj eq)

theorem FramePair.routed (p : FramePair σ l t l' t' f g) (h : Routed ⟨f,u⟩) :
    Routed ⟨g,u⟩ := by simpa only [Routed,p.action] using h

theorem FramePair.input (p : FramePair σ l t l' t' f g) (u : Selector) :
    mapCell σ (Event.input ⟨f,u⟩) = Event.input ⟨g,u⟩ := by
  obtain ⟨side,s,k,out⟩ := u
  cases side <;> simp [mapCell,Event.input,p.positive,p.negative]

theorem FramePair.output (p : FramePair σ l t l' t' f g) (u : Selector) :
    mapCell σ (Event.output ⟨f,u⟩) = Event.output ⟨g,u⟩ := by
  simp [mapCell,Event.output,p.fresh]

theorem Mirrored.length_le (m : Mirrored σ P l₀ t₀ l t) : l₀.past.length ≤ l.past.length := by
  induction m with
  | nil => exact Nat.le_refl _
  | snoc _ pair _ ih => rw [pair.leftPast,List.length_cons]; omega

/-- A coupled traversal records the live fan at every cut. Physical waiting
    is certified on both nets, and each selected pair has the same selector. -/
inductive Lifted (σ : Nat → Nat) (P : RefState → RefState → Prop) (l₀ t₀ : RefState)
    (pivot : FanChainTrace.Cell) : RefState → RefState → FanChainTrace.Cell →
      List Event → List Event → Prop where
  | nil : Lifted σ P l₀ t₀ pivot l₀ t₀ pivot [] []
  | wait (prior : Lifted σ P l₀ t₀ pivot l t c xs ys) (pair : FramePair σ l t l' t' f g)
      (atPre : P l t) (kept : Kept f c) (kept' : Kept g (mapCell σ c)) :
      Lifted σ P l₀ t₀ pivot l' t' c xs ys
  | fire (route : Selector) (prior : Lifted σ P l₀ t₀ pivot l t (Event.input ⟨f,route⟩) xs ys)
      (pair : FramePair σ l t l' t' f g) (atPre : P l t) (routed : Routed ⟨f,route⟩) :
      Lifted σ P l₀ t₀ pivot l' t' (Event.output ⟨f,route⟩) (xs ++ [⟨f,route⟩]) (ys ++ [⟨g,route⟩])

theorem Lifted.aligned (paired : Lifted σ P l₀ t₀ pivot l t finish xs ys) :
    Aligned σ P l₀ t₀ l t xs ys := by
  induction paired with
  | nil => exact .nil
  | wait _ pair atPre _ _ ih => exact ih.wait pair atPre
  | fire route _ pair atPre routed ih => exact ih.fire pair atPre route routed

/-- Keep the coupled producer occurrences and socket routes alone. In
    particular, this structural witness requires no source-label comparison. -/
theorem Lifted.forget (paired : Lifted σ P l₀ t₀ pivot l t finish xs ys) :
    Lifted σ (fun _ _ => True) l₀ t₀ pivot l t finish xs ys := by
  induction paired with
  | nil => exact .nil
  | wait _ pair _ kept kept' ih => exact ih.wait pair trivial kept kept'
  | fire route _ pair _ routed ih => exact ih.fire route pair trivial routed

theorem Lifted.rightPath (paired : Lifted σ P l₀ t₀ pivot l t finish xs ys) :
    Path t₀.past t.past (mapCell σ pivot) (mapCell σ finish) ys := by
  induction paired with
  | nil => exact .nil
  | wait _ pair _ _ kept' ih => rw [pair.rightPast]; exact ih.wait kept'
  | fire route _ pair _ routed ih =>
    rw [pair.input] at ih
    rw [pair.rightPast,pair.output]
    exact ih.fire (pair.routed routed)

/-- Recover the common base path while constructing both suffix traversals
    from the supplied path alone. Empty suffixes and arbitrary waits are included. -/
theorem split_lift {σ : Nat → Nat} {older : List Frame} (inj : Function.Injective σ)
    (mir : Mirrored σ P l₀ t₀ l t) (bound : older.length ≤ l₀.past.length)
    (path : Path older l.past start finish es) :
    ∃ pivot front xs ys, Path older l₀.past start pivot front ∧ es = front ++ xs ∧
      Lifted σ P l₀ t₀ pivot l t finish xs ys := by
  induction mir generalizing finish es with
  | nil => exact ⟨finish,es,[],[],path,(List.append_nil _).symm,.nil⟩
  | @snoc l t l' t' f g prev pair atPre ih =>
    rw [pair.leftPast] at path
    rcases FanPathSquare.peelLast (Nat.le_trans bound prev.length_le) path with
      ⟨before,kept⟩ | ⟨earlier,u,before,route,rfl,rfl⟩
    · obtain ⟨pivot,front,xs,ys,base,split,lifted⟩ := ih before
      exact ⟨pivot,front,xs,ys,base,split,lifted.wait pair atPre kept (pair.kept inj kept)⟩
    · obtain ⟨pivot,front,xs,ys,base,split,lifted⟩ := ih before
      exact ⟨pivot,front,_,_,base,by rw [split,List.append_assoc],.fire u lifted pair atPre route⟩

theorem split_transport {σ : Nat → Nat} {older : List Frame} (inj : Function.Injective σ)
    (mir : Mirrored σ P l₀ t₀ l t) (bound : older.length ≤ l₀.past.length)
    (path : Path older l.past start finish es) :
    ∃ pivot front xs ys, Path older l₀.past start pivot front ∧ es = front ++ xs ∧
      Aligned σ P l₀ t₀ l t xs ys ∧
      Path t₀.past t.past (mapCell σ pivot) (mapCell σ finish) ys := by
  obtain ⟨_,_,_,_,base,split,paired⟩ := split_lift inj mir bound path
  exact ⟨_,_,_,_,base,split,paired.aligned,paired.rightPath⟩

/-- At every selected suffix position, both views inspect the same two
    parent labels, action and selector. Each history records its own
    operands at the physical pre-state of that occurrence. -/
theorem Lifted.observations (paired : Lifted σ P l₀ t₀ pivot l t finish xs ys) (I : Lineage.Input)
    (labels : ∀ {l t : RefState}, P l t → ∀ {id tag}, (id,tag) ∈ l.net.nodes →
      (Lineage.history I l.past).lookup id = (Lineage.history I t.past).lookup (σ id)) :
    ∃ rows, FanPathSquare.Observed I l₀.past l.past pivot finish xs rows ∧
      FanPathSquare.Observed I t₀.past t.past (mapCell σ pivot) (mapCell σ finish) ys rows := by
  induction paired with
  | nil => exact ⟨[],.nil,.nil⟩
  | wait _ pair _ kept kept' ih =>
    obtain ⟨_,left,right⟩ := ih
    rw [pair.leftPast,pair.rightPast]
    exact ⟨_,left.wait kept,right.wait kept'⟩
  | @fire l t f xs ys l' t' g u _ pair atPre routed ih =>
    obtain ⟨rows,left,right⟩ := ih
    rw [pair.input] at right
    rw [pair.leftPast,pair.rightPast,pair.output]
    have word : FanPathSquare.sample I t.past ⟨g,u⟩ = FanPathSquare.sample I l.past ⟨f,u⟩ := by
      unfold FanPathSquare.sample
      rw [pair.action,pair.positive,pair.negative,labels atPre pair.posNode,labels atPre pair.negNode]
    have next := right.fire (e := ⟨g,u⟩) (pair.routed routed)
    rw [word] at next
    exact ⟨_,left.fire routed,next⟩

end S8S10.PortOrigin.FanPathSuffix
