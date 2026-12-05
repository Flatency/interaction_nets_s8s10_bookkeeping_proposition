import S8S10.NativeLamPendingFrontClosure

/-! Exact event-word prefixes of every actual descendant of the fixed
front=true body. The body starts with b on the selected request stack;
the earlier public-root prefix contains an extra push and is not part of
this body's loan word. No selected terminal or successful new read is assumed. -/
namespace S8S10.PortOrigin.NativeLamPendingFrontWord

open NativeLamBalancedFrontWitness
open NativeLamMarkerWitness (bodyPoint f5)
open NativeLamPendingFrontWitness (outerPending innerPending outerRetained innerRetained)
open NativeLamPendingFrontClosure (Located BodyReach childPoint)
open NativeLamFanEvents (Event eventAt)
open NativeLamFanTrace (Events)
open NativeLamFanWord (run)
open NativeLamNonfrontPath (Child)
open NativeRetainedFanNames (labelKey)
open NativeRelationalRead (Point)
open NativeLamReadTrace (Trace)
open FanContext (Context)

abbrev fullWord (b : Bool) : List Event := NativeLamMarkerWitness.word b

/-- The fixed producer graph has one event history for each of its ten
reachable physical points. The default is irrelevant outside Located. -/
def prefixAt (b : Bool) (e : Endpoint) : List Event :=
  if e = .port 6 2 then [] else
  if e = .port 17 (b.toNat+1) then [.pop] else
  if e = .port (14+b.toNat) 0 ∨ e = .port (14+b.toNat) 1 then [.pop,.idle] else
  if e = .port (18+b.toNat) 2 then [.pop,.idle,.idle] else
  if e = .port 21 0 then [.pop,.idle,.idle,.push b] else
  if e = .port 25 (b.toNat+1) then [.pop,.idle,.idle,.push b,.pop] else
  if e = .port (22+b.toNat) 0 ∨ e = .port (22+b.toNat) 1 then
    [.pop,.idle,.idle,.push b,.pop,.idle] else
  if e = .port 24 0 then fullWord b else []

/-- This is a per-actual-child fact on the already proved complete closure.
Neither the event nor its branch is a premise: eventAt inspects the real net. -/
theorem prefix_child (location : Located b ctx p)
    (layer : move p.cursor.1 p.cursor.2 = (view,next)) (child : Child view out) :
    prefixAt b out = prefixAt b p.cursor.1 ++
      [eventAt s5.net (labelKey s5) (some requestKey) p.cursor.1] := by
  have shape := congrArg Prod.fst layer
  cases location <;> cases b <;> cases shape <;> cases child <;> rfl

/-- Accumulation follows the actual Events constructors. It does not select
an application child in advance or require a terminal binder. -/
theorem word_progress (path : Events s5.net (labelKey s5) (some requestKey)
    p owners word z) (location : Located b ctx p) :
    prefixAt b z.cursor.1 = prefixAt b p.cursor.1 ++ word := by
  revert location
  induction path with
  | refl => intro location; exact (List.append_nil _).symm
  | follow layer _ ih =>
    intro location
    have advance := prefix_child location layer Child.follow
    rw [ih (location.child_closed layer Child.follow)]
    simp only [NativeRelationalRead.reposition]
    rw [advance,List.append_assoc]
    rfl
  | lam layer _ ih =>
    intro location
    have advance := prefix_child location layer Child.lam
    rw [ih (location.child_closed layer Child.lam)]
    simp only [NativeRelationalRead.under]
    rw [advance,List.append_assoc]
    rfl
  | app_fn layer _ ih =>
    intro location
    have advance := prefix_child location layer Child.app_fn
    rw [ih (location.child_closed layer Child.app_fn)]
    simp only [NativeRelationalRead.reposition]
    rw [advance,List.append_assoc]
    rfl
  | app_arg layer _ ih =>
    intro location
    have advance := prefix_child location layer Child.app_arg
    rw [ih (location.child_closed layer Child.app_arg)]
    simp only [NativeRelationalRead.reposition]
    rw [advance,List.append_assoc]
    rfl

/-- Every actual event word from the body is exactly its endpoint's prefix. -/
theorem body_word_exact (path : Events s5.net (labelKey s5) (some requestKey)
    (bodyPoint b ctx) owners word z) : word = prefixAt b z.cursor.1 := by
  have result := word_progress path (Located.readyBody (b := b) (ctx := ctx))
  change prefixAt b z.cursor.1 = [] ++ word at result
  exact result.symm

theorem located_prefix (location : Located b ctx p) :
    List.IsPrefix (prefixAt b p.cursor.1) (fullWord b) := by
  cases location <;> cases b <;>
    dsimp only [bodyPoint,binderPoint,outerPending,innerPending,outerRetained,innerRetained] <;>
    decide +kernel

/-- This quantifies over all actual finite descents, including early stops
and both children of every application. -/
theorem body_word_prefix (path : Events s5.net (labelKey s5) (some requestKey)
    (bodyPoint b ctx) owners word z) : List.IsPrefix word (fullWord b) := by
  rw [body_word_exact path]
  exact located_prefix (NativeLamPendingFrontClosure.reachable_located
    (BodyReach.of_trace path.forget .start))

/-- At every descendant the number of unreturned request loans is zero or
one. Every restoring write is b; idle syntax events do not affect the count. -/
theorem loan_count_bound (path : Events s5.net (labelKey s5) (some requestKey)
    (bodyPoint b ctx) owners word z) :
    word.count (.push b) ≤ word.count .pop ∧
    word.count .pop ≤ word.count (.push b) + 1 := by
  rw [body_word_exact path]
  have location := NativeLamPendingFrontClosure.reachable_located
    (BodyReach.of_trace path.forget .start)
  cases location <;> cases b <;>
    dsimp only [bodyPoint,binderPoint,outerPending,innerPending,outerRetained,innerRetained] <;>
    decide +kernel

/-- Exact stack placement for a body entered with b::tail: it either still
has that marker or has lent precisely the marker, exposing the older tail.
This does not assert restoration on an arbitrary unmarked input stack. -/
theorem loan_stack_placement (path : Events s5.net (labelKey s5) (some requestKey)
    (bodyPoint b ctx) owners word z) (tail : List Bool) :
    run word (b::tail) = some tail ∨ run word (b::tail) = some (b::tail) := by
  rw [body_word_exact path]
  have location := NativeLamPendingFrontClosure.reachable_located
    (BodyReach.of_trace path.forget .start)
  cases location <;> cases b <;> first | exact .inl rfl | exact .inr rfl

/-- Before the second positive pop, the actual first negative restoration
has already occurred; the point is ready with its restored b context. -/
theorem before_second_pop (path : Events s5.net (labelKey s5) (some requestKey)
    (bodyPoint b ctx) owners word
    ⟨[18+b.toNat,6,10+b.toNat],(.port 21 0,FanContext.push (some requestKey) b ctx)⟩) :
    word = [.pop,.idle,.idle,.push b] := by
  have exactWord := body_word_exact path
  cases b <;> exact exactWord

/-- Consequently reaching the second pending auxiliary has the first
matching push before its second pop, on this same actual path. -/
theorem after_second_pop (path : Events s5.net (labelKey s5) (some requestKey)
    (bodyPoint b ctx) owners word (innerPending b ctx)) :
    word = [.pop,.idle,.idle,.push b,.pop] := by
  have exactWord := body_word_exact path
  cases b <;> exact exactWord

/-- Reaching the copied binder forces both physical restoration intervals
and the complete body word; no unmatched loan is left at that terminal. -/
theorem copied_terminal_word (path : Events s5.net (labelKey s5) (some requestKey)
    (bodyPoint b ctx) owners word z)
    (terminal : (move z.cursor.1 z.cursor.2).1 = .binder f5.positiveId) :
    word = fullWord b := by
  have reach := BodyReach.of_trace path.forget (BodyReach.start (b := b) (ctx := ctx))
  obtain rfl := NativeLamPendingFrontClosure.copied_point reach terminal
  have exactWord := body_word_exact path
  cases b <;> exact exactWord

/-- The ordinary Trace interface needs no separate event certificate. -/
theorem trace_loan_bound (path : Trace move (bodyPoint b ctx) owners z) :
    ∃ word, Events s5.net (labelKey s5) (some requestKey) (bodyPoint b ctx) owners word z ∧
      List.IsPrefix word (fullWord b) ∧
      word.count (.push b) ≤ word.count .pop ∧
      word.count .pop ≤ word.count (.push b) + 1 := by
  obtain ⟨word,events⟩ := NativeLamFanTrace.extract (some requestKey) path
  exact ⟨word,events,body_word_prefix events,(loan_count_bound events).1,(loan_count_bound events).2⟩

end S8S10.PortOrigin.NativeLamPendingFrontWord
