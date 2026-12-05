import S8S10.NativeLamMarkerRoot
import S8S10.NativeLamLatestCopiedFrame
import S8S10.NativeLamReadTraceCompose
import S8S10.NativeLamEventSurvival

/-! A real front=true read may temporarily store the copied branch in a
producer's physical auxiliary rather than the request stack. Both retained
binder exits and the eventual copied-binder restoration are exhibited. -/
namespace S8S10.PortOrigin.NativeLamPendingFrontWitness

open NativeLamBalancedFrontWitness
open NativeLamMarkerWitness (bodyPoint f5 s6)
open NativeLamLatestCopiedFrame (Tracked)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove rawRead positions)
open NativeRelationalRead (Point)
open NativeLamReadTrace (Trace)
open NativeLamFanTrace (Events)
open NativeLamFanEvents (Event)
open FanContext (Context push)

def outerFrames (b : Bool) : NativeLamFramePositions.Frames :=
  [(6,26+b.toNat),(10+b.toNat,10+b.toNat)]
abbrev innerFrames := NativeLamMarkerApplication.frames

def outerPending (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[6,10+b.toNat],(.port 17 (b.toNat+1),ctx)⟩
def outerRetained (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[6,10+b.toNat],(.port (14+b.toNat) 0,ctx)⟩
def innerPending (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[18+b.toNat,6,10+b.toNat],(.port 25 (b.toNat+1),ctx)⟩
def innerRetained (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[18+b.toNat,6,10+b.toNat],(.port (22+b.toNat) 0,ctx)⟩

def emptyContext : Context Key := fun _ => []

/-- These physical sites remember b while its request marker has been
consumed. The two fn exits end at retained binders; the two arg exits lead
to the producer-generated restoration auxiliary of the same branch. -/
inductive PendingSite (b : Bool) : Endpoint → Prop where
  | outerFan : PendingSite b (.port 17 (b.toNat+1))
  | outerFn : PendingSite b (.port (14+b.toNat) 0)
  | outerArg : PendingSite b (.port (14+b.toNat) 1)
  | lamBody : PendingSite b (.port (18+b.toNat) 2)
  | innerFan : PendingSite b (.port 25 (b.toNat+1))
  | innerFn : PendingSite b (.port (22+b.toNat) 0)
  | innerArg : PendingSite b (.port (22+b.toNat) 1)

/-- The APP encountered after the first pop is selected by a wire created
by the first APP producer and retained by the subsequent actual firings. -/
theorem outer_application (b : Bool) (ctx : Context Key) :
    move (.port 17 (b.toNat+1)) ctx =
      (.application (.port (14+b.toNat) 0) (.port (14+b.toNat) 1),ctx) := by
  have mate := (NativeLamMarkerProductionWitness.produced_mates b).1
  have label : Readback.label s5.net (14+b.toNat) = some .app := by cases b <;> rfl
  simp only [rawMove,mate,label,Option.map_some]
  rfl

theorem intermediate_lambda (b : Bool) (ctx : Context Key) :
    move (.port (14+b.toNat) 1) ctx = (.abstraction (18+b.toNat),ctx) := by
  have mate := (NativeLamMarkerProductionWitness.produced_mates b).2.1
  have label : Readback.label s5.net (18+b.toNat) = some .lam := by cases b <;> rfl
  simp only [rawMove,mate,label,Option.map_some]
  rfl

theorem inner_application (b : Bool) (ctx : Context Key) :
    move (.port 25 (b.toNat+1)) ctx =
      (.application (.port (22+b.toNat) 0) (.port (22+b.toNat) 1),ctx) := by
  have mate := (NativeLamMarkerProductionWitness.produced_mates b).2.2.2.1
  have label : Readback.label s5.net (22+b.toNat) = some .app := by cases b <;> rfl
  simp only [rawMove,mate,label,Option.map_some]
  rfl

/-- Source-history key inheritance plus generated wires supplies both
restorations. In particular no equality of leaf request heads is a premise. -/
theorem producer_restorations (b : Bool) (ctx : Context Key) :
    move (.port (18+b.toNat) 2) ctx =
      (.follow (.port 21 0),push (some requestKey) b ctx) ∧
    move (.port (22+b.toNat) 1) ctx =
      (.follow (.port 24 0),push (some requestKey) b ctx) :=
  NativeLamMarkerProducedRead.produced_pushes b ctx

/-- The first pending point is reached from the actual public root. -/
theorem root_to_outer_pending (b : Bool) (ctx : Context Key) :
    Trace move (rootPoint ctx) [6,10+b.toNat] (outerPending b ctx) :=
  (NativeLamMarkerWitness.root_to_body b ctx).trans
    (.follow (outer_pop b ctx) .refl)

/-- The second pending point is after one real restoration and its matching
positive pop, while a retained lexical owner has also been entered. -/
theorem outer_to_inner_pending (b : Bool) (ctx : Context Key) :
    Trace move (outerPending b ctx) [18+b.toNat] (innerPending b ctx) :=
  .app_arg (outer_application b ctx)
    (.lam (owners := []) (intermediate_lambda b ctx)
      (.follow (producer_restorations b ctx).1 (.follow (local_pop b ctx) .refl)))

theorem root_to_inner_pending (b : Bool) (ctx : Context Key) :
    Trace move (rootPoint ctx) [18+b.toNat,6,10+b.toNat] (innerPending b ctx) :=
  (root_to_outer_pending b ctx).trans (outer_to_inner_pending b ctx)

/-- The first retained terminal requires no restoration of the copied
frame: the selected query is the surrounding owner 10+b at index one. -/
theorem root_to_outer_retained (b : Bool) (ctx : Context Key) :
    Trace move (rootPoint ctx) [6,10+b.toNat] (outerRetained b ctx) :=
  (root_to_outer_pending b ctx).trans (.app_fn (outer_application b ctx) .refl)

/-- The second retained terminal also needs no restoration: its query is
the immediately enclosing owner 18+b at index zero. -/
theorem root_to_inner_retained (b : Bool) (ctx : Context Key) :
    Trace move (rootPoint ctx) [18+b.toNat,6,10+b.toNat] (innerRetained b ctx) :=
  (root_to_inner_pending b ctx).trans (.app_fn (inner_application b ctx) .refl)

/-- The other child restores b before querying copied binder 6. -/
theorem inner_to_copied (b : Bool) (ctx : Context Key) :
    Trace move (innerPending b ctx) [] (binderPoint b ctx) :=
  .app_arg (inner_application b ctx) (.follow (producer_restorations b ctx).2 .refl)

theorem retained_terminal_reads (b : Bool) (ctx : Context Key) :
    move (outerRetained b ctx).cursor.1 ctx = (.binder (10+b.toNat),ctx) ∧
    rawRead s5.net (labelKey s5) 1 (outerRetained b ctx).env ctx
      (outerRetained b ctx).cursor.1 = some (.var 1) ∧
    move (innerRetained b ctx).cursor.1 ctx = (.binder (18+b.toNat),ctx) ∧
    rawRead s5.net (labelKey s5) 1 (innerRetained b ctx).env ctx
      (innerRetained b ctx).cursor.1 = some (.var 0) := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

def entryWord (b : Bool) : List Event := [.idle,.idle,.idle,.push b,.idle]
def outerWord (b : Bool) : List Event := entryWord b ++ [.pop,.idle]
def innerWord (b : Bool) : List Event := entryWord b ++ [.pop,.idle,.idle,.push b,.pop,.idle]
def copiedWord (b : Bool) : List Event := entryWord b ++ NativeLamMarkerWitness.word b

/-- The actual root prefix enters one retained lambda, pushes request
branch b, and enters the copied lambda before any same-key positive pop. -/
theorem entry_events (b : Bool) (ctx : Context Key) :
    Events s5.net (labelKey s5) (some requestKey)
      (rootPoint ctx) [6,10+b.toNat] (entryWord b) (bodyPoint b ctx) := by
  refine .follow (e := .port 0 0) (ctx := ctx) rfl ?_
  cases b
  · refine .app_fn rfl ?_
    refine .lam (owners := [6]) rfl ?_
    refine .follow rfl ?_
    exact .lam (owners := []) rfl .refl
  · refine .app_arg rfl ?_
    refine .lam (owners := [6]) rfl ?_
    refine .follow rfl ?_
    exact .lam (owners := []) rfl .refl

/-- All three successful variable-leaf classes are explicit actual Events.
There are two outer branches b, hence six root-to-variable paths in total. -/
theorem all_leaf_events (b : Bool) (ctx : Context Key) :
    Events s5.net (labelKey s5) (some requestKey) (rootPoint ctx)
      [6,10+b.toNat] (outerWord b) (outerRetained b ctx) ∧
    Events s5.net (labelKey s5) (some requestKey) (rootPoint ctx)
      [18+b.toNat,6,10+b.toNat] (innerWord b) (innerRetained b ctx) ∧
    Events s5.net (labelKey s5) (some requestKey) (rootPoint ctx)
      [18+b.toNat,6,10+b.toNat] (copiedWord b) (binderPoint b ctx) := by
  refine ⟨?_,?_,(entry_events b ctx).trans (NativeLamMarkerProducedRead.produced_events b ctx)⟩
  · have path := (entry_events b ctx).trans
      (.follow (outer_pop b ctx) (.app_fn (outer_application b ctx) .refl))
    cases b <;> exact path
  · have path := (entry_events b ctx).trans
      (.follow (outer_pop b ctx) (.app_arg (outer_application b ctx)
        (.lam (owners := []) (intermediate_lambda b ctx)
          (.follow (producer_restorations b ctx).1
            (.follow (local_pop b ctx) (.app_fn (inner_application b ctx) .refl))))))
    cases b <;> exact path

/-- The two retained-binder paths leave the request stack at its older
value. Only the copied-binder path restores the entered frame's b marker. -/
theorem all_word_effects (b : Bool) (stack : List Bool) :
    NativeLamFanWord.run (outerWord b) stack = some stack ∧
    NativeLamFanWord.run (innerWord b) stack = some stack ∧
    NativeLamFanWord.run (copiedWord b) stack = some (b::stack) := ⟨rfl,rfl,rfl⟩

/-- Before the first same-key pop the copied frame is correctly tracked. -/
theorem body_tracked (b : Bool) (ctx : Context Key) :
    Tracked f5 (some requestKey) (outerFrames b) (bodyPoint b ctx).cursor.2 :=
  Tracked.copied_cons f5 (some requestKey) [(10+b.toNat,10+b.toNat)] b ctx

/-- Empty incoming request stack makes the temporary mismatch explicit.
The environment still contains exactly one copied frame, but no top bit. -/
theorem outer_untracked (b : Bool) :
    ¬ Tracked f5 (some requestKey) (outerFrames b) emptyContext := by
  intro tracked
  have one : ((outerFrames b).map Prod.fst).count f5.positiveId = 1 := by cases b <;> decide
  obtain ⟨bit,tail,head,_⟩ := tracked.choice_of_count_one one
  change [] = bit :: tail at head
  contradiction

theorem inner_untracked (b : Bool) :
    ¬ Tracked f5 (some requestKey) (innerFrames b) emptyContext := by
  intro tracked
  have one : ((innerFrames b).map Prod.fst).count f5.positiveId = 1 := by cases b <;> decide
  obtain ⟨bit,tail,head,_⟩ := tracked.choice_of_count_one one
  change [] = bit :: tail at head
  contradiction

/-- At the copied terminal the same latest-frame predicate is restored. -/
theorem copied_tracked (b : Bool) (ctx : Context Key) :
    Tracked f5 (some requestKey) (innerFrames b) (binderPoint b ctx).cursor.2 := by
  apply Tracked.kept
  · cases b <;> decide
  · exact Tracked.copied_cons f5 (some requestKey) [(10+b.toNat,10+b.toNat)] b ctx

/-- A concrete reachable pending site falsifies naive everywhere-Tracked,
while old and new complete root reads both still succeed. New success here
is the previously proved producer-derived root theorem, not a consequence
of merely asserting the new PendingSite predicate. -/
theorem successful_pending (b : Bool) :
    Trace move (rootPoint emptyContext) [6,10+b.toNat] (outerPending b emptyContext) ∧
    PendingSite b (outerPending b emptyContext).cursor.1 ∧
    ¬ Tracked f5 (some requestKey) (outerFrames b) (outerPending b emptyContext).cursor.2 ∧
    rawRead s5.net (labelKey s5) 13 [] emptyContext (.pin 0) = some (.app operand operand) ∧
    ∃ fuel, rawRead s6.net (labelKey s6) fuel [] emptyContext (.pin 0) = some (.app operand operand) :=
  ⟨root_to_outer_pending b emptyContext,.outerFan,outer_untracked b,
    root_read emptyContext,NativeLamMarkerRoot.root_transferred emptyContext⟩

end S8S10.PortOrigin.NativeLamPendingFrontWitness
