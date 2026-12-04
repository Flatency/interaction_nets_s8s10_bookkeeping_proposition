import S8S10.SourceHistoryPrefix
import S8S10.RepeatedScheduledOrigin

namespace S8S10.PortOrigin.RepeatedHistoryExtension

open Source (Addr)
open Development (Marked)
open RepeatedSource (initial siteF siteX)
open RepeatedBinderHistory (Window positive)
open SecondMeetingBinding (Site)
open FiniteSourceHistory (run log)

/-- Each call is queried in its own script, using the first saved shell for that call. -/
def savedWindow (site : Site) (moves : List Addr) (call : Bool) : Option Window :=
  match site with
  | .grid _ => RepeatedBinderHistory.window moves (positive call)
  | .outerIdentity => RepeatedIdentityHistory.window moves (positive call)

theorem window_append {site : Site} (pre : run initial xs = some u) (tail : run u ys = some v)
    (hit : savedWindow site xs i = some w) : savedWindow site (xs ++ ys) i = some w := by
  cases site with
  | grid use =>
    change (log _ initial xs).bind List.head? = some w at hit
    obtain ⟨as,logged,first⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,joined⟩ := FiniteSourceHistory.log_append_of_run pre tail logged
    change (log _ initial (xs ++ ys)).bind List.head? = some w
    rw [joined,Option.bind_some]
    cases as <;> first | contradiction | exact first
  | outerIdentity =>
    change (log _ initial xs).bind _ = some w at hit
    obtain ⟨as,logged,first⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,joined⟩ := FiniteSourceHistory.log_append_of_run pre tail logged
    change (log _ initial (xs ++ ys)).bind _ = some w
    simp [joined,List.findSome?_append,first]

def occurrence : Site → Addr
  | .grid use => (RepeatedBinderHistory.expected false use).occurrence
  | .outerIdentity => [.body]

def varOrigin : Site → Addr
  | .grid use => siteX use
  | .outerIdentity => RepeatedIdentityHistory.inputBody.origin

def binderOrigin : Site → Addr
  | .grid _ => RepeatedBinderHistory.xBinder.origin
  | .outerIdentity => RepeatedIdentityHistory.inputBinder.origin

/-- This finite-source certificate checks the lexical lookup for an individual
    shell, without assuming that this script exposed the other call. -/
private def lexical (s : Marked) : Bool := [false,true].all fun i =>
  (RepeatedBinderHistory.shellWindow s (positive i)).all fun w => [false,true].all fun use =>
    Source.binderAt w.term.erase (occurrence (.grid use)) == some []

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem lexical_initial : FiniteSourceHistory.check lexical 7 initial = true := by decide +kernel

private theorem grid_binder (hw : RepeatedBinderHistory.window moves (positive i) = some w) (use : Bool) :
    Source.binderAt w.term.erase (occurrence (.grid use)) = some [] := by
  obtain ⟨pre,p,_,a,b,_,_,hr,hs,_,_,shell⟩ := RepeatedBinderHistory.window_event hw
  have reached : run initial (pre ++ [p]) = some b := by simp [FiniteSourceHistory.run_append,hr,run,hs]
  have both := FiniteSourceHistory.check_sound lexical_initial (FiniteSourceHistory.reach_of_run reached)
  have mem (x : Bool) : x ∈ [false,true] := by cases x <;> decide
  have one := List.all_eq_true.mp both i (mem i)
  simp only [shell,Option.all_some] at one
  exact beq_iff_eq.mp (List.all_eq_true.mp one use (mem use))

/-- Decode the actual variable and its lexical owner against the input tree. -/
theorem saved_origins {site : Site} (hit : savedWindow site moves i = some w) :
    Source.binderAt w.term.erase (occurrence site) = some [] ∧
    SourceEventOrigins.read initial w.term (occurrence site) = some [siteF i,varOrigin site] ∧
    SourceEventOrigins.read initial w.term [] = some [siteF i,binderOrigin site] := by
  cases site with
  | grid use =>
    exact ⟨grid_binder hit use,RepeatedNewbornCrossing.source_parents hit use⟩
  | outerIdentity =>
    rw [RepeatedIdentityHistory.window_identity hit]
    cases i <;> decide

abbrev Origins := List Addr × List Addr

/-- The candidate binder and the occurrence may come from entirely separate
    histories. Their words are decoded before the comparison takes place. -/
def cell (site : Site) (binderMoves varMoves : List Addr) (i j : Bool) : Option (List Origins) := do
  let a ← savedWindow site binderMoves i
  let b ← savedWindow site varMoves j
  let candidate ← SourceEventOrigins.read initial a.term []
  let owner ← Source.binderAt b.term.erase (occurrence site)
  let origin ← SourceEventOrigins.read initial b.term (occurrence site)
  let actual ← SourceEventOrigins.read initial b.term owner
  return if candidate == actual then [(origin,actual)] else []

def wire (site : Site) (i : Bool) : Origins := ([siteF i,varOrigin site],[siteF i,binderOrigin site])

theorem cell_value {site : Site} (left : savedWindow site xs i = some a)
    (right : savedWindow site ys j = some b) :
    cell site xs ys i j = some (if i == j then [wire site j] else []) := by
  obtain ⟨_,_,target⟩ := saved_origins left
  obtain ⟨lex,occ,owner⟩ := saved_origins right
  simp [cell,left,right,target,lex,occ,owner]
  cases i <;> cases j <;> simp [wire,siteF,RepeatedSource.innerAfter]

theorem wire_iff_same_call {site : Site} (left : savedWindow site xs i = some a)
    (right : savedWindow site ys j = some b) :
    cell site xs ys i j = some [wire site j] ↔ i = j := by
  rw [cell_value left right]
  cases i <;> cases j <;> simp

theorem cell_append {site : Site} (left : savedWindow site xs i = some a)
    (right : savedWindow site ys j = some b)
    (lp : run initial xs = some u) (lt : run u more = some v)
    (rp : run initial ys = some t) (rt : run t extra = some z) :
    cell site (xs ++ more) (ys ++ extra) i j = cell site xs ys i j := by
  rw [cell_value (window_append lp lt left) (window_append rp rt right),cell_value left right]

/-- Only the selected row of each script needs to expose its shell. A row
    that another script failed to expose places no restriction on the table. -/
def RowsSeen (site : Site) (moves : Bool → List Addr) : Prop :=
  ∀ i, ∃ w, savedWindow site (moves i) i = some w

def table (site : Site) (binderMoves varMoves : Bool → List Addr) (i j : Bool) :=
  cell site (binderMoves i) (varMoves j) i j

theorem selects_ann (left : RowsSeen site binderMoves) (right : RowsSeen site varMoves) :
    BindingChoice.select (table site binderMoves varMoves) = some true ∧
    ∀ c, PreservesBinding (BindingChoice.binding (table site binderMoves varMoves)) c ↔ c = true := by
  have cells (i j : Bool) := cell_value (left i).choose_spec (right j).choose_spec
  have diag := RepeatedEarlyMeetings.diagonal (q := table site binderMoves varMoves)
    (w := fun _ j => wire site j) cells
  exact ⟨(BindingChoice.select_eq_some_iff ..).mpr diag,diag.2⟩

theorem rows_append {mid last : Bool → Marked} {extra : Bool → List Addr}
    (seen : RowsSeen site moves) (pre : ∀ i, run initial (moves i) = some (mid i))
    (tail : ∀ i, run (mid i) (extra i) = some (last i)) : RowsSeen site (fun i => moves i ++ extra i) :=
  fun i => ⟨_,window_append (pre i) (tail i) (seen i).choose_spec⟩

/-- A legal extension may consume the shell on its own row. The first
    substitution result still supplies exactly the same window at both sites. -/
theorem consumed_left (site : Site) : ∃ w,
    savedWindow site [[]] false = some w ∧
    savedWindow site RepeatedBinderHistory.defaultMoves false = some w ∧
    (run initial RepeatedBinderHistory.defaultMoves).bind (fun t => match site with
      | .grid _ => RepeatedBinderHistory.shellWindow t (positive false)
      | .outerIdentity => RepeatedIdentityHistory.shellWindow t (positive false)) = none := by
  cases site with
  | grid _ => exact ⟨_,rfl,rfl,RepeatedBinderHistory.default_consumes.1⟩
  | outerIdentity => exact ⟨_,rfl,rfl,RepeatedIdentityHistory.past_consumption⟩

def consumeRow (i : Bool) : List Addr := [[],RepeatedSource.innerAfter i,RepeatedSource.innerAfter i]

/-- Both row endpoints have lost their own shell, and the two scripts end
    in different marked terms. Each saved window still supplies its row. -/
theorem independent_consumption (site : Site) :
    run initial (consumeRow false) ≠ run initial (consumeRow true) ∧
    (∀ i, ∃ t w, run initial (consumeRow i) = some t ∧ savedWindow site (consumeRow i) i = some w ∧
      (match site with
       | .grid _ => RepeatedBinderHistory.shellWindow t (positive i)
       | .outerIdentity => RepeatedIdentityHistory.shellWindow t (positive i)) = none) ∧
    BindingChoice.select (table site consumeRow consumeRow) = some true := by
  have seen : RowsSeen site consumeRow := by
    intro i
    cases site <;> cases i <;> exact ⟨_,rfl⟩
  refine ⟨by decide,?_,(selects_ann seen seen).1⟩
  intro i
  cases site <;> cases i <;> exact ⟨_,_,rfl,rfl,rfl⟩

/-- The physical event determines only the site. Source histories for both
    sides of all four cells may be chosen after that scheduling decision. -/
theorem scheduled (alt : Bool)
    (delay : Schedule.Trace (Fire FrontCopyMachine.machine) cs (graphOf (FirstCommSeed.raw alt)) q)
    (before : FirstCommPhysicalPrefixes.NoMeeting cs) (event : Fire FrontCopyMachine.machine q c u)
    (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ g fs f site, graphOf g = q ∧ cs = fs.map GroupedReferenceProjection.charge ∧
      c = GroupedReferenceProjection.charge f ∧
      RepeatedScheduledOrigin.locate (RepeatedNextMeeting.afterDelay alt g fs) f.positiveId f.negativeId =
        some site ∧ c.commit.bind Action.pairing = some true ∧
      ∀ binderMoves varMoves, RowsSeen site binderMoves → RowsSeen site varMoves →
        BindingChoice.select (table site binderMoves varMoves) = c.commit.bind Action.pairing ∧
        ∀ i j, table site binderMoves varMoves i j = some [wire site j] ↔ i = j := by
  obtain ⟨g,fs,f,site,here,paid,cost,loc,ann,_⟩ :=
    RepeatedScheduledOrigin.next alt delay before event fan
  refine ⟨g,fs,f,site,here,paid,cost,loc,ann,?_⟩
  intro binderMoves varMoves left right
  exact ⟨(selects_ann left right).1.trans ann.symm,fun i j =>
    wire_iff_same_call (left i).choose_spec (right j).choose_spec⟩

end S8S10.PortOrigin.RepeatedHistoryExtension
