import S8S10.FanChainFrames

namespace S8S10.PortOrigin.FanChainTrace

/-- A live fan is tracked by physical ID and polarity. -/
structure Cell where
  id : Nat
  side : Polarity
  deriving DecidableEq, Repr

def fanTag : Polarity → Tag
  | .pos => .dupPos
  | .neg => .dupNeg

/-- The selected parent contributes the residual. The opposite principal's
    zero-based auxiliary socket selects its copy or propagated front. -/
structure Selector where
  parent : Polarity
  socket : Nat
  localId : Nat
  child : Polarity
  deriving DecidableEq, Repr

structure Event where
  frame : Frame
  route : Selector

def Event.input (e : Event) : Cell :=
  ⟨match e.route.parent with
    | .pos => e.frame.positiveId
    | .neg => e.frame.negativeId, e.route.parent⟩

def Event.output (e : Event) : Cell :=
  ⟨e.frame.before.nextId + e.route.localId, e.route.child⟩

/-- Check the consumed fan and the chosen RHS socket, tag, and wire. Native
    boundary pins are the positive auxiliaries followed by the negative ones. -/
def Routed (e : Event) : Prop :=
  let a := e.frame.action
  let (parent, opposite, offset) := match e.route.parent with
    | .pos => (a.positive, a.negative, a.positive.aux.length)
    | .neg => (a.negative, a.positive, 0)
  parent = fanTag e.route.parent ∧ e.route.socket < opposite.aux.length ∧
    ∃ rhs, nativeRhs (a.pairing.getD false) a.positive a.negative = some rhs ∧
      (e.route.localId, fanTag e.route.child) ∈ rhs.nodes ∧
      rhs.HasWire (.port e.route.localId 0) (.pin (offset + e.route.socket))

/-- A wait is invalid at the first consumption even if the allocator later
    reuses the same numerical address. -/
def Kept (f : Frame) (c : Cell) : Prop :=
  (c.id, fanTag c.side) ∈ f.before.nodes ∧ c.id ≠ f.positiveId ∧ c.id ≠ f.negativeId

/-- Histories are newest-first. Selected events are listed in firing order.
    The live output of the previous event must be the input of the next. -/
inductive Path : List Frame → List Frame → Cell → Cell → List Event → Prop where
  | nil : Path past past x x []
  | wait (prev : Path older past x y es) (kept : Kept f y) :
      Path older (f :: past) x y es
  | fire (prev : Path older past x e.input es) (routed : Routed e) :
      Path older (e.frame :: past) x e.output (es ++ [e])

theorem Path.waitMany (path : Path older past x y es) (later : List Frame)
    (kept : ∀ f ∈ later, Kept f y) : Path older (later ++ past) x y es := by
  induction later with
  | nil => exact path
  | cons f fs ih =>
    exact (ih (fun g hg => kept g (by simp [hg]))).wait (kept f (by simp))

theorem Path.append (left : Path older middle x y es) (right : Path middle past y z fs) :
    Path older past x z (es ++ fs) := by
  induction right with
  | nil => simpa using left
  | wait _ kept ih => exact (ih left).wait kept
  | fire _ route ih => simpa [List.append_assoc] using (ih left).fire route

/-- Carry any history-indexed local assertion through every selected firing
    and every intervening frame. The firing case sees its actual prior history. -/
theorem Path.transfer (path : Path older past x y es)
    (P : List Frame → Cell → Prop) (start : P older x)
    (wait : ∀ {before f c}, Kept f c → P before c → P (f :: before) c)
    (fire : ∀ {before e}, Routed e → P before e.input → P (e.frame :: before) e.output) :
    P past y := by
  induction path with
  | nil => exact start
  | wait _ kept ih => exact wait kept (ih start)
  | fire _ route ih => exact fire route (ih start)

theorem Path.extension (path : Path older past x y es) : ∃ fs, past = fs ++ older := by
  induction path with
  | nil => exact ⟨[], rfl⟩
  | wait _ _ ih | fire _ _ ih =>
    obtain ⟨fs,rfl⟩ := ih
    exact ⟨_ :: fs,rfl⟩

/-- Locate a selected event within the tracked interval, including the whole
    history strictly before its occurrence. Older history cannot supply it. -/
theorem Path.locate (path : Path older past x y es) (member : e ∈ es) :
    ∃ later earlier, past = later ++ e.frame :: (earlier ++ older) ∧ Routed e := by
  induction path with
  | nil => simp at member
  | wait _ _ ih =>
    obtain ⟨later,earlier,rfl,routed⟩ := ih member
    exact ⟨_ :: later,earlier,rfl,routed⟩
  | fire prev routed ih =>
    rcases List.mem_append.mp member with m | m
    · obtain ⟨later,earlier,rfl,route⟩ := ih m
      exact ⟨_ :: later,earlier,rfl,route⟩
    · obtain rfl := List.mem_singleton.mp m
      obtain ⟨earlier,rfl⟩ := prev.extension
      exact ⟨[],earlier,rfl,routed⟩

/-- Every selected route of the path is realized by a genuine reference
    firing on the given schedule, after its particular intervening history. -/
theorem Path.realized (path : Path older s.past x y es)
    (pre : Schedule.Steps (RefStep o) k ⟨initial,[]⟩ s) (member : e ∈ es) :
    ∃ later earlier j u, s.past = later ++ e.frame :: (earlier ++ older) ∧ Routed e ∧
      Schedule.Steps (RefStep o) j ⟨initial,[]⟩ ⟨e.frame.before,earlier ++ older⟩ ∧
      RefFire o ⟨e.frame.before,earlier ++ older⟩ e.frame u := by
  obtain ⟨later,earlier,split,route⟩ := path.locate member
  obtain ⟨j,u,reach,fire⟩ := refFire_at_history pre split
  exact ⟨later,earlier,j,u,split,route,reach,fire⟩

end S8S10.PortOrigin.FanChainTrace
