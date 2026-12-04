import S8S10.LampingPortAgreement

namespace S8S10.PortOrigin.LampingContactAgreement

open Lamping AG AG.Readback
open LampingPortAgreement (readLevels Diagonal)
open LampingContactReadings (Table)
open LampingRebasedHistory (resume AtContact)
open LampingPrefixObservation (Stage)
open LampingBindingExperiment (State)
open LampingProjection (encode)

variable {t : Term}

/-- The residual addresses in a port table are scoped to the common reduct
    of the two families selected by the native producers. -/
def AtEndpoint (t : Term) (r : RefState) (p n : Nat) (xs : Table) (u : Term) : Prop :=
  ∃ key pre post st, ProducerBindingTransport.key r p n = some key ∧
    LampingContactAudit.Legal t (pre ++ post) ∧ resume t pre post r.initialNet key = some st ∧
    st.cells r.initialNet key = xs ∧ st.endpoint = some u

private theorem realized (ct : t.Closed) (legal : LampingContactAudit.Legal t (pre ++ post))
    (hit : resume t pre post net key = some st) :
    ∃ u, st.endpoint = some u ∧ ∃ g : ActualNet (Boundary (encode t)),
      GraphReachable (ActualNet.initial (encode t)) g ∧ Matches g.net (.inl ()) (encode u) := by
  obtain ⟨_,_,_,_,_,full,stage⟩ := LampingRebasedHistory.resume_spec hit
  obtain ⟨_,_,_,_,_,_,g,_,_,_,reach,⟨u,endpoint,matching⟩,_,_⟩ :=
    LampingLinearPrefix.stage_graph_endpoint ct legal full stage
  exact ⟨u,endpoint,g,reach,matching⟩

theorem endpoint_exists (ct : t.Closed) :
    AtContact t r p n xs ↔ ∃ u, AtEndpoint t r p n xs u := by
  constructor
  · rintro ⟨key,pre,post,st,named,legal,ran,table⟩
    obtain ⟨u,atU,_⟩ := realized ct legal ran
    exact ⟨u,key,pre,post,st,named,legal,ran,table,atU⟩
  · rintro ⟨u,key,pre,post,st,named,legal,ran,table,_⟩
    exact ⟨key,pre,post,st,named,legal,ran,table⟩

theorem reachable (ct : t.Closed) (seen : AtEndpoint t r p n xs u) :
    ∃ g : ActualNet (Boundary (encode t)), GraphReachable (ActualNet.initial (encode t)) g ∧
      Matches g.net (.inl ()) (encode u) := by
  obtain ⟨_,_,_,_,_,legal,ran,_,atU⟩ := seen
  obtain ⟨_,endAt,h⟩ := realized ct legal ran
  exact Option.some.inj (endAt.symm.trans atU) ▸ h

/-- The same port admissions and the same source words work on *every*
    graph matching the joined reduct, including graphs with different sharing.
    The four sets contain exactly the lexical loops admitted at both ends. -/
theorem all_graphs (seen : AtEndpoint t r p n xs u) :
    ∃ key pre post, ∃ st : Stage, ProducerBindingTransport.key r p n = some key ∧
      LampingContactAudit.Legal t (pre ++ post) ∧ resume t pre post r.initialNet key = some st ∧
      st.cells r.initialNet key = xs ∧ st.endpoint = some u ∧
      ∀ {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
        (g : Graph.Net signature N B W) (root : B), Matches g root (encode u) → ∀ x y v b,
        (∃ ws, xs x y = some ws ∧ (v,b) ∈ ws) ↔
          (∃ es, LampingBindingCursor.LexicalLoop g root v b es) ∧
          LampingRootFanBindings.AdmittedByPorts r.initialNet key st.before st.left st.right
            st.leftTail st.rightTail x y v b := by
  obtain ⟨key,pre,post,st,named,legal,ran,rfl,endAt⟩ := seen
  obtain ⟨_,_,_,_,_,_,stage⟩ := LampingRebasedHistory.resume_spec ran
  obtain ⟨⟨⟨p',l⟩,⟨n',h⟩⟩,ev,rest⟩ := Option.bind_eq_some_iff.mp stage
  obtain ⟨_,_,afterL⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp afterL
  cases e
  refine ⟨key,pre,post,_,named,legal,ran,rfl,endAt,?_⟩
  intro N B W _ _ _ g root matching x y v b
  obtain ⟨a,ra,rest⟩ := Option.bind_eq_some_iff.mp endAt
  obtain ⟨c,rc,rest⟩ := Option.bind_eq_some_iff.mp rest
  have same : a.erase = c.erase := by
    apply Classical.byContradiction
    intro neq
    simp [neq,guard,failure,bind] at rest
  have endEq : a.erase = u := by simpa [same,guard] using rest
  have lexical := LampingBindingCursor.binding_iff (v := v) (owner := b)
    (endEq.symm ▸ matching : Matches g root (encode a.erase))
  exact (LampingJoinedPorts.table_mem_of_runs ev ra rc same.symm).trans (and_congr lexical Iff.rfl)

private def tree (ct : t.Closed) (s : State (encode t)) : OccurrenceData.Tree s.graph.graph.net :=
  letI := s.graph.nodeEquality
  letI := s.graph.wireEquality
  OccurrenceData.readbackTree (s.domain ((LampingProjection.index_scoped t 0).mpr ct))

def readState (ct : t.Closed) (s : State (encode t)) (u : Term) (xs : Table) : Option (Nat × Nat) := do
  guard (s.graph.readback (.inl ()) (s.domain ((LampingProjection.index_scoped t 0).mpr ct)) == encode u)
  readLevels (tree ct s) xs

private theorem exact_read (ct : t.Closed) (s : State (encode t)) :
    readState ct s u xs = some (i,j) ↔
      Matches s.graph.graph.net (.inl ()) (encode u) ∧ readLevels (tree ct s) xs = some (i,j) := by
  obtain ⟨_,tr⟩ := s.reachable
  have closed := (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨dst,_,_,matched⟩ := initial_trace_soundness _ closed _ _ tr
  have eq := s.graph.readback_eq_of_matches _ (s.domain closed) matched
  by_cases same : dst = encode u
  · exact ⟨fun h => ⟨same ▸ matched,by simpa [readState,eq,same,guard] using h⟩,
      fun h => by simpa [readState,eq,same,guard] using h.2⟩
  · have no : ¬ Matches s.graph.graph.net (.inl ()) (encode u) := fun h =>
      same (eq.symm.trans (s.graph.readback_eq_of_matches _ (s.domain closed) h))
    simp [readState,eq,same,guard,no,failure,bind]

def Observed (ct : t.Closed) (r : RefState) (p n : Nat) (xs : Table) (i j : Nat) : Prop :=
  ∃ u, AtEndpoint t r p n xs u ∧ ∃ s, readState ct s u xs = some (i,j)

theorem same_contact (ct : t.Closed) (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep q) h (refInit A t) s) (same : ProducerBindingTransport.Same r p n s a b) :
    Observed ct r p n = Observed ct s a b := by
  obtain ⟨key,first,second⟩ := same
  funext xs i j
  simp only [Observed,AtEndpoint,first,second,RefState.initialNet_of_steps left,RefState.initialNet_of_steps right]

theorem classified_state (ct : t.Closed) (s : State (encode t)) (seen : readState ct s u xs = some (i,j)) :
    i = j ↔ Diagonal xs := by
  letI := s.graph.nodeEquality
  letI := s.graph.wireEquality
  obtain ⟨matching,found⟩ := (exact_read ct s).mp seen
  exact LampingPortAgreement.equal_iff_diagonal (s.domain ((LampingProjection.index_scoped _ 0).mpr ct)) matching found

theorem classified (seen : Observed ct r p n xs i j) : i = j ↔ Diagonal xs := by
  obtain ⟨_,_,s,e⟩ := seen
  exact classified_state ct s e

theorem recorded_wire (seen : Observed ct r p n xs i j) (x : Bool) : ∃ y ws, xs x y = some ws ∧ ws ≠ [] := by
  obtain ⟨_,_,s,e⟩ := seen
  exact LampingPortAgreement.occupied_on_each_arm ((exact_read ct s).mp e).2 x

theorem source_contact {ct : t.Closed} (seen : Observed ct r p n xs i j) : AtContact t r p n xs := by
  obtain ⟨u,atU,_⟩ := seen
  exact (endpoint_exists ct).mpr ⟨u,atU⟩

/-- Test a complete source window and a finite Lamping exposure independently.
    A graph with a different root readback cannot stand in for this window. -/
def probe (t : Term) (ct : t.Closed) (pre post : List Lambda.Path) (net : Net Tag)
    (key : ProducerBindingTransport.Key) (ps : List Source.Addr) : Option (Nat × Nat) := do
  let st ← resume t pre post net key
  let u ← st.endpoint
  match LampingBindingExperiment.run t ct ps with
  | none => none
  | some s => readState ct s u (st.cells net key)

theorem probe_sound (ct : t.Closed) (named : ProducerBindingTransport.key r p n = some key)
    (legal : LampingContactAudit.Legal t (pre ++ post))
    (ok : probe t ct pre post r.initialNet key ps = some (i,j)) : ∃ xs, Observed ct r p n xs i j := by
  obtain ⟨st,hit,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u,atU,tail⟩ := Option.bind_eq_some_iff.mp tail
  split at tail
  · contradiction
  · next s _ => exact ⟨_,u,⟨key,pre,post,st,named,legal,hit,rfl,atU⟩,s,tail⟩

private theorem diagonal_iff_choice (chosen : BindingChoice.select xs = some d) : Diagonal xs ↔ d = true := by
  have preserves := ((BindingChoice.select_eq_some_iff ..).mp chosen).2 d |>.mpr rfl
  have occupied (x y : Bool) : BindingChoice.binding xs x y ↔ ∃ ws, xs x y = some ws ∧ ws ≠ [] := by
    cases cell : xs x y <;> simp [BindingChoice.binding,cell]
  cases d with
  | false =>
    have across := (occupied false true).mp ((preserves false true).mp (by decide))
    obtain ⟨ws,cell,nonempty⟩ := across
    exact ⟨fun diagonal => diagonal false true ws cell nonempty,fun h => by cases h⟩
  | true =>
    refine ⟨fun _ => rfl,fun _ x y ws cell nonempty => ?_⟩
    have allowed := (preserves x y).mpr ((occupied x y).mpr ⟨ws,cell,nonempty⟩)
    simpa [Patch.supports_ann] using allowed

theorem agrees_with_source (seen : Observed ct r p n xs i j) (choice : BindingChoice.select xs = some d) :
    decide (i = j) = d := by
  have iff := (classified seen).trans (diagonal_iff_choice choice)
  cases d <;> simp_all

/-- Transport only the native causal key. The second prefix and both graph
    observations can have different event orders, residual addresses and levels. -/
theorem across_schedules {ct : t.Closed} (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep q) h (refInit A t) s) (same : ProducerBindingTransport.Same r p n s a b)
    (fixed : ∀ xs, AtContact t r p n xs → BindingChoice.select xs = some d)
    (first : Observed ct r p n xs i j) (second : Observed ct s a b ys i' j') :
    decide (i = j) = d ∧ decide (i' = j') = d := by
  rw [← same_contact ct left right same] at second
  exact ⟨agrees_with_source first (fixed _ (source_contact first)),agrees_with_source second (fixed _ (source_contact second))⟩

theorem repeated (path : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (named : ProducerBindingTransport.key r p n = some (LampingContactPrefixes.Repeated.key call))
    (seen : Observed RepeatedCoverageFrontier.closed r p n xs i j) : i = j := by
  exact of_decide_eq_true (agrees_with_source seen (LampingRebasedExamples.Repeated.ann path named (source_contact seen)))

theorem open_crossing (path : Schedule.Steps (RefStep o) k Trace.openStart r) (early : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (seen : Observed OpenPlacementResult.closed r p n xs i j) : i ≠ j := by
  obtain rfl := (LampingRebasedExamples.Open.first path early live).mp (source_contact seen)
  exact of_decide_eq_false (agrees_with_source seen (by decide +kernel : BindingChoice.select LampingContactPrefixes.Open.coords = some false))

theorem repeated_schedules (left : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (right : Schedule.Steps (RefStep q) h RepeatedTrace.initial s)
    (named : ProducerBindingTransport.key r p n = some (LampingContactPrefixes.Repeated.key call))
    (same : ProducerBindingTransport.Same r p n s a b)
    (first : Observed RepeatedCoverageFrontier.closed r p n xs i j)
    (second : Observed RepeatedCoverageFrontier.closed s a b ys i' j') : i = j ∧ i' = j' := by
  rw [← same_contact RepeatedCoverageFrontier.closed left right same] at second
  exact ⟨repeated left named first,repeated left named second⟩

theorem open_schedules (left : Schedule.Steps (RefStep o) k Trace.openStart r)
    (right : Schedule.Steps (RefStep q) h Trace.openStart s)
    (early : Trace.NoEarlierFan r) (live : HistoryOracle.LiveFan r p n)
    (same : ProducerBindingTransport.Same r p n s a b)
    (first : Observed OpenPlacementResult.closed r p n xs i j)
    (second : Observed OpenPlacementResult.closed s a b ys i' j') : i ≠ j ∧ i' ≠ j' := by
  rw [← same_contact OpenPlacementResult.closed left right same] at second
  exact ⟨open_crossing left early live first,open_crossing left early live second⟩

theorem missing_reference (adequate : ReferenceAdequate meaning o obs)
    (seen : Observed LampingReadingObstructions.MissingCrossing.closed LampingReadingObstructions.MissingCrossing.contact
      14 11 xs i j) : decide (i = j) = o LampingReadingObstructions.MissingCrossing.contact 14 11 := by
  rw [LampingReadingObstructions.MissingCrossing.adequate_requires_comm adequate]
  exact agrees_with_source seen (LampingRebasedExamples.MissingCrossing.comm (source_contact seen))

/-- No assignment of native labels can manufacture a second surviving binder
    from a joined term having at most one. This quantifies all graphs and tables. -/
theorem no_second_binder (ct : t.Closed) (s : State (encode t))
    (one : ∀ v b, Source.binderAt u v = some b → b = owner) : readState ct s u xs = none := by
  cases e : readState ct s u xs with
  | none => rfl
  | some pair =>
    obtain ⟨i,j⟩ := pair
    letI := s.graph.nodeEquality
    letI := s.graph.wireEquality
    obtain ⟨matching,found⟩ := (exact_read ct s).mp e
    obtain ⟨v,b,v',b',h,h',different,_⟩ := LampingPortAgreement.distinct_bindings
      (s.domain ((LampingProjection.index_scoped t 0).mpr ct)) matching found
    exact (different ((one _ _ h).trans (one _ _ h').symm)).elim

theorem identity_endpoint (ct : t.Closed) (s : State (encode t)) (xs : Table) :
    readState ct s (.lam (.var 0)) xs = none := by
  apply no_second_binder (owner := [])
  intro v b bound
  obtain ⟨_,_,_,lam,_⟩ := LexicalSubterm.binder_iff.mp bound
  cases b with
  | nil => rfl
  | cons dir tail => cases dir <;> cases tail <;> simp [Source.subtermAt] at lam

-- Exercise both readers at the exact joined term, with independently
-- chosen finite native-source histories and Lamping graph exposures.
#guard probe Source.openSource OpenPlacementResult.closed [] [] Trace.openStart.initialNet
  OpenLampingPinHistories.name LampingBindingExperiment.openSteps == some (0,1)
#guard [false,true].all fun c =>
  probe RepeatedSource.source RepeatedCoverageFrontier.closed [] [[]] LampingContactPrefixes.Repeated.graph
    (LampingContactPrefixes.Repeated.key c) LampingBindingExperiment.repeatedSteps == some (1,1)
#guard [false,true].all fun c =>
  let cut := RepeatedSource.innerAfter c
  [ [[],cut,cut], LampingBindingExperiment.repeatedSteps ++ [cut] ].all fun ps =>
    probe RepeatedSource.source RepeatedCoverageFrontier.closed [] [[],cut.map LampingProjection.direction]
      LampingContactPrefixes.Repeated.graph (LampingContactPrefixes.Repeated.key c) ps == some (1,1)
#guard [false,true].all fun rev =>
  let order := LampingRebasedExamples.MissingCrossing.order rev
  probe LampingReadingObstructions.MissingCrossing.source LampingReadingObstructions.MissingCrossing.closed order []
    LampingReadingObstructions.MissingCrossing.contact.initialNet LampingReadingObstructions.MissingCrossing.pair
    (order.map LampingProjection.address ++ [[]]) == some (2,1)

-- Reducing inside the *other* call changes the joined term, while the same
-- residual addresses still carry two individually unambiguous path selectors.
#guard [false,true].all fun c => Id.run do
  let ct := RepeatedCoverageFrontier.closed
  let g := LampingContactPrefixes.Repeated.graph
  let key := LampingContactPrefixes.Repeated.key c
  let ps := LampingBindingExperiment.repeatedSteps ++ [RepeatedSource.innerAfter (!c)]
  let some st := resume RepeatedSource.source [] [[]] g key | return false
  let some u := st.endpoint | return false
  let some s := LampingBindingExperiment.run RepeatedSource.source ct ps | return false
  return readLevels (tree ct s) (st.cells g key) == some (1,1) && (readState ct s u (st.cells g key)).isNone

end S8S10.PortOrigin.LampingContactAgreement
