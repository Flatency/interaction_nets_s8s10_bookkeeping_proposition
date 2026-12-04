import S8S10.LineageWaiting

namespace S8S10.PortOrigin.Lineage.Orders

/-- Principal addresses and tags of one already exposed redex. -/
structure Site where
  p : Nat
  n : Nat
  a : Tag
  b : Tag
  deriving DecidableEq, Repr

def Site.IsFan (s : Site) := s.a = .dupPos ∧ s.b = .dupNeg

/-- An enabled native pair whose fan decision, when needed, has source evidence. -/
structure Site.Ready (s : Site) (I : Input) (r : RefState) : Prop where
  active : ActiveAt nativeSignature r.net s.p s.n s.a s.b
  resolved : s.IsFan → ∃ v, answer I r s.p s.n = some v

def Site.frame (s : Site) (I : Input) (r : RefState) :=
  frameOf (oracle I) r s.p s.n s.a s.b

def Site.rhs (s : Site) (I : Input) (r : RefState) : Net Tag :=
  (nativeRhs (oracle I r s.p s.n) s.a s.b).getD default

def Site.after (s : Site) (I : Input) (r : RefState) : RefState :=
  ⟨contract nativeSignature r.net s.p s.n s.a s.b (s.rhs I r), s.frame I r :: r.past⟩

theorem Site.selected {s : Site} (h : s.Ready I r) :
    nativeRhs (oracle I r s.p s.n) s.a s.b = some (s.rhs I r) := by
  have present := nativeRhs_total _ _ h.active.2.2.2.1 h.active.2.2.2.2.1 (oracle I r s.p s.n)
  unfold Site.rhs
  cases v : nativeRhs (oracle I r s.p s.n) s.a s.b with
  | none => simp [v] at present
  | some rhs => rfl

theorem Site.fire {s : Site} (h : s.Ready I r) :
    RefFire (oracle I) r (s.frame I r) (s.after I r) := RefFire.fire h.active (s.selected h)

theorem Site.justified {s : Site} (h : s.Ready I r) : Justified I r (s.after I r) := by
  refine ⟨⟨_, s.fire h⟩, s.frame I r, rfl, ?_⟩
  intro pos neg
  obtain ⟨c, hc⟩ := h.resolved ⟨pos,neg⟩
  change answer I r s.p s.n = some ((answer I r s.p s.n).getD false)
  rw [hc]
  rfl

/-- Two concrete ordered firings. The second preserves its action and its
    entire RHS. A fan additionally preserves its pre-existing source answer. -/
structure Ordered (I : Input) (r : RefState) (x y : Site) : Prop where
  firstFire : RefFire (oracle I) r (x.frame I r) (x.after I r)
  secondReady : y.Ready I (x.after I r)
  secondFire : RefFire (oracle I) (x.after I r) (y.frame I (x.after I r))
    (y.after I (x.after I r))
  firstJustified : Justified I r (x.after I r)
  secondJustified : Justified I (x.after I r) (y.after I (x.after I r))
  sameAction : (y.frame I (x.after I r)).action = (y.frame I r).action
  sameRhs : y.rhs I (x.after I r) = y.rhs I r
  sameAnswer : y.IsFan → answer I (x.after I r) y.p y.n = answer I r y.p y.n

theorem Ordered.trace (h : Ordered I r x y) :
    Schedule.Trace (RefFire (oracle I)) [x.frame I r, y.frame I (x.after I r)]
      r (y.after I (x.after I r)) := .cons h.firstFire (.cons h.secondFire .nil)

theorem Ordered.steps (h : Ordered I r x y) :
    Schedule.Steps (Justified I) 2 r (y.after I (x.after I r)) :=
  .cons h.firstJustified (.cons h.secondJustified .nil)

private theorem action_off (a b : Tag) (off : ¬ (a = .dupPos ∧ b = .dupNeg)) (v w : Bool) :
    actionOf a b v = actionOf a b w := by
  cases a <;> cases b <;> first | rfl | simp_all

private theorem rhs_off (a b : Tag) (off : ¬ (a = .dupPos ∧ b = .dupNeg)) (v w : Bool) :
    nativeRhs v a b = nativeRhs w a b := by
  cases v <;> cases w
  · rfl
  · exact oracle_irrelevant_off_fans a b off
  · exact (oracle_irrelevant_off_fans a b off).symm
  · rfl

/-- The waiting pair keeps its principal wire, its two tags and, for fans,
    the already supported answer. Its second firing uses the same native patch
    and records the same action at the same two addresses. -/
theorem ordered_of_disjoint {x y : Site} (hx : x.Ready I r) (hy : y.Ready I r)
    (apart : DisjointPair x.p x.n y.p y.n) : Ordered I r x y := by
  have wait (fan : y.IsFan) : answer I (x.after I r) y.p y.n = answer I r y.p y.n := by
    obtain ⟨ha,hb⟩ := fan
    exact answer_after_other (I := I) (x.fire hx) y.p y.n
      (ha ▸ hy.active.2.1) (hb ▸ hy.active.2.2.1) apart
  have ready : y.Ready I (x.after I r) := by
    refine ⟨hy.active.after_disjoint apart, fun fan => ?_⟩
    rw [wait fan]
    exact hy.resolved fan
  refine ⟨x.fire hx, ready, y.fire ready, x.justified hx, y.justified ready, ?_, ?_, wait⟩
  · change actionOf y.a y.b (oracle I (x.after I r) y.p y.n) = actionOf y.a y.b _
    by_cases fan : y.IsFan
    · simp only [oracle, wait fan]
    · exact action_off _ _ fan _ _
  · unfold Site.rhs
    by_cases fan : y.IsFan
    · simp only [oracle, wait fan]
    · rw [rhs_off _ _ fan (oracle I (x.after I r) y.p y.n) (oracle I r y.p y.n)]

private theorem reverseApart {x y : Site} (h : DisjointPair x.p x.n y.p y.n) :
    DisjointPair y.p y.n x.p x.n := by
  obtain ⟨pp,pn,np,nn⟩ := h
  exact ⟨pp.symm,np.symm,pn.symm,nn.symm⟩

/-- Both schedules are justified from the same starting observations. The
    concrete endpoints keep their own allocation order and frame history. -/
theorem disjoint_orders {x y : Site} (hx : x.Ready I r) (hy : y.Ready I r)
    (apart : DisjointPair x.p x.n y.p y.n) : Ordered I r x y ∧ Ordered I r y x :=
  ⟨ordered_of_disjoint hx hy apart, ordered_of_disjoint hy hx (reverseApart apart)⟩

/-- In a well-formed graph, different enabled sites automatically satisfy
    the four disjointness conditions required by the exchange. -/
theorem disjoint_of_distinct {x y : Site} (wf : r.net.WellFormed nativeSignature boundary)
    (hx : x.Ready I r) (hy : y.Ready I r) (distinct : x ≠ y) :
    DisjointPair x.p x.n y.p y.n := by
  rcases hx.active.eq_or_disjoint wf hy.active with ⟨hp, hn, ha, hb⟩ | apart
  · exact False.elim (distinct (by cases x; cases y; simp_all))
  · exact apart

theorem distinct_orders {x y : Site} (wf : r.net.WellFormed nativeSignature boundary)
    (hx : x.Ready I r) (hy : y.Ready I r) (distinct : x ≠ y) :
    Ordered I r x y ∧ Ordered I r y x :=
  disjoint_orders hx hy (disjoint_of_distinct wf hx hy distinct)

end S8S10.PortOrigin.Lineage.Orders
