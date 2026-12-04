import S8S10.LampingFamilyWindow
import S8S10.RepeatedLampingFamily
import S8S10.OpenLampingFamily
import S8S10.OpenHistoryWire

namespace S8S10.PortOrigin.LampingWindowExamples

open Lamping
open Source (Addr binderAt)
open FiniteSourceHistory (run step initial)
open SourceDisjointHistory (Apart)
open LampingProjection (encode direction FamilyAccess)
open LampingFamilyWindow (Isolated after_root)

section Repeated
open RepeatedSource (source afterOuter)
open RepeatedLocalHistory (underLambda binder occurrence)
open RepeatedLampingFamily (cut PinBinds)

/-- A source scheduler may contract arbitrarily outside the queried call.
    Compare its variable with a binder from an independently exposed native
    call, including the incorrect binder in the other dynamic copy. -/
theorem repeated :
    ∃ before graph, FamilyAccess (encode source) (encode afterOuter.erase)
      (encode RepeatedLampingFamily.developed.erase) [cut false,cut true] before graph ∧
      ∀ i {moves late}, run afterOuter moves = some late → (∀ p ∈ moves, Apart p (underLambda i)) →
        ∃ z, step late (underLambda i) = some z ∧
          ∀ {o k r p n q h s a b m}, Schedule.Steps (RefStep o) k RepeatedTrace.initial r →
            RepeatedRecognition.Exposes r p n i → Schedule.Steps (RefStep q) h RepeatedTrace.initial s →
            RepeatedRecognition.Exposes s a b m → ∀ j l,
              (PinBinds graph s a r n l j ↔
                binderAt z.erase (underLambda i ++ occurrence j) = some (underLambda m ++ binder l)) ∧
              (binderAt z.erase (underLambda i ++ occurrence j) = some (underLambda m ++ binder l) ↔
                m = i ∧ l = j) := by
  let members := [cut false,cut true]
  have family : LampingProjection.familyAt (encode source) [[]] (cut false) = some members := by decide
  have enabled (i : Bool) : (step afterOuter (underLambda i)).isSome = true := by cases i <;> decide
  obtain ⟨before,graph,stage,see⟩ := after_root RepeatedCoverageFrontier.closed (s := afterOuter)
    (by rfl) (enabled false) family
  have endpoint : (Lambda.Marked.mark members (encode afterOuter.erase)).dev.erase =
      encode RepeatedLampingFamily.developed.erase := by decide
  rw [endpoint] at stage
  refine ⟨before,graph,stage,?_⟩
  intro i moves late ran away
  have separate : Isolated members (underLambda i) (underLambda i) := by cases i <;> decide
  obtain ⟨z,fire,binds⟩ := see separate (enabled i) ran away
  refine ⟨z,fire,?_⟩
  intro o k r p n q h s a b m pre pair other peer j l
  have correct := RepeatedLampingFamily.pin_binds_iff stage.after_matches other peer pre pair (l := l) (j := j)
  have sourceSide : PinBinds graph s a r n l j ↔
      binderAt z.erase (underLambda i ++ occurrence j) = some (underLambda m ++ binder l) := by
    simp [PinBinds,(RepeatedLampingFamily.pins other peer l).1,(RepeatedLampingFamily.pins pre pair j).2,
      binds (occurrence j) (underLambda m ++ binder l)]
  exact ⟨sourceSide,sourceSide.symm.trans correct⟩

/-- The event can move when an enclosing call contracts. The native birth
    identifies its source cut in an arbitrary reachable prefix. Compare the
    four sockets there and reject every other absolute binder address. -/
theorem repeated_relocated
    (stage : FamilyAccess (encode source) (encode afterOuter.erase)
      (encode RepeatedLampingFamily.developed.erase) members before graph)
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (pair : RepeatedRecognition.Exposes r p n i)
    (history : run (initial source) moves = some s)
    (located : RepeatedLampingFamily.physicalCutAt s r p n = some site) :
    ∃ z, step s site = some z ∧
      (∀ l j, PinBinds graph r p r n l j ↔
        binderAt z.erase (site ++ occurrence j) = some (site ++ binder l)) ∧
      ∀ j candidate, binderAt z.erase (site ++ occurrence j) = some candidate ↔ candidate = site ++ binder j := by
  have found := (DynamicSourceCut.locate_iff (FiniteSourceHistory.reach_of_run history)).mp
    (by simpa [RepeatedLampingFamily.physicalCutAt,pair.2] using located :
      DynamicSourceCut.locate s (RepeatedRecognition.callKey i) = some site)
  obtain ⟨z,fire⟩ := Option.isSome_iff_exists.mp found.2
  let part := (RepeatedLocalHistory.contractumAt (RepeatedLocalHistory.shape i) []).get
    (by cases i <;> decide)
  have fixed : RepeatedLocalHistory.subtree RepeatedLampingFamily.developed (underLambda i) = some part := by
    cases i <;> rfl
  have localTree : RepeatedLocalHistory.subtree z site = some part := by
    rw [RepeatedLocalHistory.subtree_after_step fire,RepeatedLocalHistory.contractumAt,
      RepeatedLocalHistory.event_shape (FiniteSourceHistory.reach_of_run history) found.1]
    cases i <;> rfl
  have seen : LampingFamilyWindow.BindsIn graph.net (.inl ()) RepeatedLampingFamily.developed (underLambda i) :=
    fun _ _ => LampingProjection.accessBinds_iff _ _ stage.after_matches
  have wires (l j : Bool) : PinBinds graph r p r n l j ↔
      binderAt z.erase (site ++ occurrence j) = some (site ++ binder l) := by
    simpa [PinBinds,(RepeatedLampingFamily.pins pre pair l).1,(RepeatedLampingFamily.pins pre pair j).2] using
      LampingFamilyWindow.rebase _ _ (v := occurrence j) (b := binder l) seen fixed localTree
  refine ⟨z,fire,wires,?_⟩
  intro j candidate
  have actual := (wires j j).mp ((RepeatedLampingFamily.pin_binds_iff stage.after_matches pre pair pre pair).mpr
    ⟨rfl,rfl⟩)
  simp [actual,eq_comm]

/-- A later step may have removed the event. Recover the source state in
    the supplied script where the four physical auxiliaries can be checked. -/
theorem repeated_saved
    (stage : FamilyAccess (encode source) (encode afterOuter.erase)
      (encode RepeatedLampingFamily.developed.erase) members before graph)
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (pair : RepeatedRecognition.Exposes r p n i)
    (saved : RepeatedHistoryMeeting.Seen moves i part) :
    ∃ ps site rest s z, moves = ps ++ site :: rest ∧ run (initial source) ps = some s ∧
      step s site = some z ∧ RepeatedLocalHistory.subtree z site = some part ∧
      (∀ l j, PinBinds graph r p r n l j ↔ binderAt z.erase (site ++ occurrence j) = some (site ++ binder l)) ∧
      ∀ j candidate, binderAt z.erase (site ++ occurrence j) = some candidate ↔ candidate = site ++ binder j := by
  obtain ⟨ps,site,rest,s,z,split,ran,located,fire,tree⟩ := RepeatedLampingFamily.saved_cut pair saved
  obtain ⟨_,other,wires,owners⟩ := repeated_relocated stage pre pair ran located
  cases Option.some.inj (fire.symm.trans other)
  exact ⟨ps,site,rest,s,z,split,ran,fire,tree,wires,owners⟩
end Repeated

section Open
open Source (openSource copyY openOccurrence)
open OpenLampingFamily (afterOuter copies PortWire)

/-- Protect the enclosing y as well as the selected redex in its body.
    For either use of x the late source reads that row's y. Test an arbitrary
    proposed owner, including y from the opposite row. -/
theorem open_crossing :
    ∃ before graph, FamilyAccess (encode openSource) (encode afterOuter.erase)
      (encode Source.developed) [copies false,copies true] before graph ∧
      ∀ i {moves late}, run afterOuter moves = some late → (∀ p ∈ moves, Apart p (copyY i)) →
        ∃ z, step late (copyY i ++ [.body]) = some z ∧
          ∀ {o k r p n}, Schedule.Steps (RefStep o) k Trace.openStart r → Trace.NoEarlierFan r →
            HistoryOracle.LiveFan r p n → ∀ j owner,
              (PortWire graph r p n i j (openOccurrence i j) owner ↔
                binderAt z.erase (openOccurrence i j) = some owner) ∧
              (binderAt z.erase (openOccurrence i j) = some owner ↔ owner = copyY i) := by
  let members := [copies false,copies true]
  have family : LampingProjection.familyAt (encode openSource) [[]] (copies false) = some members := by decide
  have enabled (i : Bool) : (step afterOuter (copyY i ++ [.body])).isSome = true := by cases i <;> decide
  obtain ⟨before,graph,stage,see⟩ := after_root OpenPlacementResult.closed (s := afterOuter)
    (by rfl) (enabled false) family
  have endpoint : (Lambda.Marked.mark members (encode afterOuter.erase)).dev.erase = encode Source.developed := by decide
  rw [endpoint] at stage
  refine ⟨before,graph,stage,?_⟩
  intro i moves late ran away
  have separate : Isolated members (copyY i) (copyY i ++ [.body]) := by cases i <;> decide
  obtain ⟨z,fire,binds⟩ := see separate (enabled i) ran away
  refine ⟨z,fire,?_⟩
  intro o k r p n pre first live j owner
  have wire := OpenLampingFamily.exact_wire stage.after_matches pre first live
    (i := i) (j := j) (v := openOccurrence i j) (b := owner)
  have actual : PortWire graph r p n i j (openOccurrence i j) (copyY i) :=
    (OpenLampingFamily.exact_wire stage.after_matches pre first live).mpr rfl
  obtain ⟨_,_,_,_,access⟩ := actual
  let tail : Addr := [.body,if j then .arg else .fn,.body]
  have split : openOccurrence i j = copyY i ++ tail := by cases i <;> cases j <;> rfl
  rw [split] at access
  have atY := (binds tail (copyY i)).mp access
  rw [← split] at atY
  simpa [atY] using (show (PortWire graph r p n i j (openOccurrence i j) owner ↔ copyY i = owner) ∧
    (copyY i = owner ↔ owner = copyY i) from ⟨by simpa [eq_comm] using wire,eq_comm⟩)

/-- A shell reached by any legal source prefix supplies its current y
    address. This permits inner-first histories and independent source
    prefixes for each row. A proposed owner need not be inside the shell. -/
theorem open_relocated
    (stage : FamilyAccess (encode openSource) (encode afterOuter.erase) (encode Source.developed) members before graph)
    (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (history : run (initial openSource) moves = some s)
    (shell : OpenLocalHistory.shellWindow s i = some w) (j : Bool) :
    (∀ rel, PortWire graph r p n i j (openOccurrence i j) (copyY i ++ rel) ↔
      binderAt s.erase (w.atPath ++ (OpenLocalHistory.expected i j).occurrence) = some (w.atPath ++ rel)) ∧
    ∀ candidate, binderAt s.erase (w.atPath ++ (OpenLocalHistory.expected i j).occurrence) = some candidate ↔
      candidate = w.atPath := by
  have cell := OpenLocalHistory.frame_wires (FiniteSourceHistory.reach_of_run history) shell j
  have bound := OpenLocalHistory.lexical (cell ▸ List.mem_singleton_self _ :
    OpenLocalHistory.expected i j ∈ OpenLocalHistory.localWires w (OpenLocalHistory.positive i) (OpenLocalHistory.negative j))
  have localTree : Source.subtermAt s.erase w.atPath = some w.term.erase := by
    rw [CompiledIdentityWindows.erased_subtree,OpenLocalHistory.shellWindow_subtree shell]; rfl
  have actual : binderAt s.erase (w.atPath ++ (OpenLocalHistory.expected i j).occurrence) = some w.atPath := by
    simpa [OpenLocalHistory.expected] using (LexicalSubterm.under_iff localTree).mpr bound
  constructor
  · intro rel
    rw [OpenLampingFamily.exact_wire stage.after_matches pre first live,actual]
    simp
  · intro candidate
    simp [actual,eq_comm]

/-- Recover a real source prefix for each row, even if no common source
    state in either script has both y shells at once. -/
theorem open_saved
    (stage : FamilyAccess (encode openSource) (encode afterOuter.erase) (encode Source.developed) members before graph)
    (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) (seen : OpenHistoryExtension.RowsSeen moves) :
    ∀ i, ∃ ps rest s w, moves i = ps ++ rest ∧ run (initial openSource) ps = some s ∧
      OpenLocalHistory.shellWindow s i = some w ∧ ∀ j,
        (∀ rel, PortWire graph r p n i j (openOccurrence i j) (copyY i ++ rel) ↔
          binderAt s.erase (w.atPath ++ (OpenLocalHistory.expected i j).occurrence) = some (w.atPath ++ rel)) ∧
        ∀ candidate, binderAt s.erase (w.atPath ++ (OpenLocalHistory.expected i j).occurrence) = some candidate ↔
          candidate = w.atPath := by
  intro i
  obtain ⟨w,win⟩ := Option.isSome_iff_exists.mp (seen i)
  obtain ⟨ps,rest,s,split,ran,shell⟩ := OpenHistoryWire.window_prefix win
  exact ⟨ps,rest,s,w,split,ran,shell,open_relocated stage pre first live ran shell⟩
end Open

end S8S10.PortOrigin.LampingWindowExamples
