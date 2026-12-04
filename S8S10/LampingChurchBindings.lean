import S8S10.LampingChurchForks
import S8S10.LampingBinderCut

namespace S8S10.PortOrigin.LampingChurchBindings

open Lamping
open TwoCommReadbackExample (source eager closed frames)
open LampingChurchForks (contacts sample crossing proposal located)
open LampingBinderCut (Exposure expose admissible)
open FiniteSourceHistory (initial step)
open ProducerBindingTransport (Same)
open SourceHistoryJoin (Contact)
open LampingProjection (encode)
open Schedule (Steps)
open CompilerForkPath (arm)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private abbrev seed := refInit eager source

private def present (c : Contact) := expose source c.state c.positive c.negative

private theorem before (c : Contact) (hc : c ∈ contacts) :
    ∃ k, Steps (RefStep ResidualRequestAlignment.compareRequests) k seed c.state :=
  TraceSourceJoin.reached .nil (ResidualRequestReadback.native_frames closed TwoCommReadbackExample.physical_frames) c hc

private theorem absent (child : Bool) : present (crossing child) = none := by
  apply Option.isNone_iff_eq_none.mp
  cases child <;> decide +kernel

private theorem returned : ∀ c ∈ contacts.drop 2, (present c).isSome := by
  apply List.all_eq_true.mp
  decide +kernel

def exposure (tail : c ∈ contacts.drop 2) := (present c).get (returned c tail)

private theorem found (tail : c ∈ contacts.drop 2) : present c = some (exposure tail) :=
  (Option.some_get _).symm

private def profile (e : Exposure) := [false,true].map fun i => [false,true].map fun j =>
  (e.ports.rows source e.next i j).map List.length

/-- Counts of actual variable/owner pairs, in physical contact order. -/
theorem profiles : ((contacts.drop 2).map fun c => (present c).map fun e => (e.ports.positive,profile e)) =
    [some (.binder,[[some 1,some 0],[some 0,some 1]]),
     some (.subtree,[[some 2,some 0],[some 0,some 2]]),
     some (.subtree,[[some 4,some 0],[some 0,some 4]]),
     some (.subtree,[[some 3,some 0],[some 0,some 3]])] := by decide +kernel

private theorem atRoot (tail : c ∈ contacts.drop 2) : (exposure tail).cut = [] := by
  have all : (contacts.drop 2).all (fun c => (present c).any (fun e => e.cut == [])) := by decide +kernel
  simpa [found tail] using List.all_eq_true.mp all c tail

private theorem select (tail : c ∈ contacts.drop 2) :
    BindingChoice.select ((exposure tail).ports.rows source (exposure tail).next) = some true := by
  have all : (contacts.drop 2).all (fun c => (present c).any fun e =>
      BindingChoice.select (e.ports.rows source e.next) == some true) := by decide +kernel
  simpa [found tail] using List.all_eq_true.mp all c tail

theorem first_two (child : Bool) (pre : Steps (RefStep o) k seed r) (live : HistoryOracle.LiveFan r p n)
    (same : Same (crossing child).state (crossing child).positive (crossing child).negative r p n) :
    admissible closed r p n d ↔ d = false := by
  obtain ⟨_,reach⟩ := before (crossing child) (List.getElem_mem ..)
  have off := (LampingBinderCut.same_exposure reach pre same).symm.trans (absent child)
  simp [admissible,off,LampingChurchForks.crossing_iff child pre live same]

theorem last_four (tail : c ∈ contacts.drop 2) (pre : Steps (RefStep o) k seed r)
    (live : HistoryOracle.LiveFan r p n) (same : Same c.state c.positive c.negative r p n) :
    expose source r p n = some (exposure tail) ∧ (admissible closed r p n d ↔ d = true) := by
  obtain ⟨_,reach⟩ := before c (List.mem_of_mem_drop tail)
  have hit := (LampingBinderCut.same_exposure reach pre same).symm.trans (found tail)
  refine ⟨hit,?_,?_⟩
  · rintro ⟨_,all⟩
    exact LampingPrefixMeaning.unique_of_select (select tail) (all _ hit)
  · rintro rfl
    refine ⟨LampingChurchForks.last_four tail pre live same true,?_⟩
    intro e obs
    cases Option.some.inj (hit.symm.trans obs)
    exact LampingPrefixMeaning.fits_of_select (select tail)

private def yOwner (inner : Bool) : Source.Addr :=
  (if inner then [.body,.arg,.fn] else [.body,.fn]) ++ [.body]

private def yUse (inner : Bool) : Source.Addr := yOwner inner ++ [.body,.arg,.arg,.arg]

private theorem third : sample 2 ∈ contacts.drop 2 :=
  List.mem_drop_iff_getElem.mpr ⟨0,by decide +kernel,rfl⟩

/-- On the binder-facing contact, swap just the proposed owner of the
    same y occurrence. The other copy of the very same lambda is rejected. -/
theorem copied_y (pre : Steps (RefStep o) k seed r)
    (same : Same (sample 2).state (sample 2).positive (sample 2).negative r p n) :
    ∃ e, expose source r p n = some e ∧ e.ports.positive = .binder ∧
      ∀ i j, e.ports.rows source e.next i j = some (if i = j then [(yUse j,yOwner i)] else []) ∧
        (Source.binderAt e.next.erase (yUse j) = some (yOwner i) ↔ i = j) := by
  obtain ⟨_,reach⟩ := before _ (List.mem_of_mem_drop third)
  refine ⟨exposure third,(LampingBinderCut.same_exposure reach pre same).symm.trans (found third),?_,?_⟩
  · decide +kernel
  · decide +kernel

/-- A single actual Lamping trace checks both group crossings and all
    variables and candidate owners at the four later native contacts.
    The endpoint is the first beta successor, long before normal form. -/
theorem common_graph :
    ∃ (g : AG.ActualNet (AG.Boundary (encode source))) (fs : List AG.Schema),
      AG.GraphTrace (AG.ActualNet.initial (encode source)) g fs ∧
      (∀ child i j k v w q, let m := proposal child
        v ∈ arm m.outer.origin i → w ∈ arm m.outer.origin k → q ∈ arm m.inner.origin j →
          ((∃ es, LampingBindingCursor.LexicalLoop g.net (.inl ())
            (LampingGroupedForks.leafAt [] m v q) (LampingGroupedForks.ownerAt [] m w) es) ↔ v = w)) ∧
      ∀ c (tail : c ∈ contacts.drop 2) i j v b, let e := exposure tail
        (∃ ws, e.ports.rows source e.next i j = some ws ∧ (v,b) ∈ ws) ↔
          e.ports.admits source e.next i j v b ∧ ∃ es, LampingBindingCursor.LexicalLoop g.net (.inl ()) v b es := by
  let u := (step (initial source) []).get (by decide +kernel)
  have fire : step (initial source) [] = some u := (Option.some_get _).symm
  obtain ⟨g,fs,_,trace,matching⟩ := LampingProjection.realize_first closed fire
  refine ⟨g,fs,trace,LampingChurchForks.crossing_loops fire matching,?_⟩
  intro c tail i j v b
  have turn := LampingBinderCut.source_step (found tail)
  rw [atRoot tail,fire] at turn
  exact LampingBinderCut.rows_iff _ ((Option.some.inj turn) ▸ matching)

end S8S10.PortOrigin.LampingChurchBindings
