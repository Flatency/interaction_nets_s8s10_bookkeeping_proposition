import S8S10.ActualPortReports
import S8S10.LampingExactFamilyReplay

namespace S8S10.PortOrigin.FamilyWindowCuts

open Lamping
open AG (LabelledGraphProjection)
open Lambda (Path ParallelHistory)
open Lambda.Labelled (LTerm)
open LampingReferenceFactor (GraphFor)
open LampingPortContinuation (Point script)
open LampingExactFamilyReplay (blocks)
open PortHistoryGraphWindows (Visits Reading)
open PortHistory (History Plan Window Table)
open LampingProjection (encode address AccessBinds)
open FiniteSourceHistory (run initial)

abbrev paths (rounds : List (List Path)) := rounds.flatten.map address

theorem paths_blocks (x : ParallelHistory a b) : paths (blocks x) = script x := by
  induction x with
  | nil => rfl
  | cons first rest ih =>
    simpa only [paths,blocks,List.flatten_cons,List.map_append,script,ParallelHistory.derivation,Lambda.Derivation.append] using
      congrArg ((first.paths.map address) ++ ·) ih

/-- Cut the particular graph projection at a source parallel-step boundary.
    No graph vertex name or presumed intermediate observation is supplied. -/
theorem split {B : Type} [Graph.FiniteNames B] {g z : AG.ActualNet B} {root : B}
    {a b : LTerm} {x : ParallelHistory a.erase b.erase} (proj : LabelledGraphProjection g z root ss a b x)
    (cut : blocks x = before ++ after_) :
    ∃ (m : AG.ActualNet B) (left right : List AG.Schema) (c : LTerm)
      (y : ParallelHistory a.erase c.erase) (w : ParallelHistory c.erase b.erase),
      ss = left ++ right ∧ x = y.append w ∧ blocks y = before ∧ blocks w = after_ ∧
      LabelledGraphProjection g m root left a c y ∧ LabelledGraphProjection m z root right c b w := by
  induction proj generalizing before after_ with
  | iso iso =>
    change [] = before ++ after_ at cut
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp cut.symm
    exact ⟨_,[],[],_,.nil _,.nil _,rfl,rfl,rfl,rfl,.iso (.refl _),.iso iso⟩
  | @cons g m z root tag tags a mid b first rest ev tail ih =>
    cases before with
    | nil => exact ⟨_,[],_,a,.nil _,_,rfl,rfl,rfl,cut,.iso (.refl _),.cons ev tail⟩
    | cons h hs =>
      cases ev with
      | auxiliary step aux =>
        obtain ⟨G,l,r,c,y,w,sh,words,yl,wr,old,new_⟩ := ih cut
        exact ⟨G,_::l,r,c,y,w,by simp [sh],words,yl,wr,.cons (.auxiliary step aux) old,new_⟩
      | beta kept site left right complete labels erased =>
        obtain ⟨head,tailCut⟩ := List.cons.inj cut
        obtain ⟨G,l,r,c,y,w,sh,words,yl,wr,old,new_⟩ := ih tailCut
        refine ⟨G,_::l,r,c,_,w,?_,?_,?_,wr,.cons (.beta kept site left right complete labels erased) old,new_⟩
        · simp [sh]
        · rw [words]; rfl
        · exact List.cons.injEq _ _ _ _ |>.mpr ⟨head,yl⟩

/-- Each observation cuts the requested source history between complete
    rounds; multiple windows may be observed at the same cut. -/
inductive Boundaries {t : Term} : {q : Plan} → {ps : List Source.Addr} → {s : Development.Marked} →
    History t q ps s → List (List Path) → Prop where
  | first (w : Window) {xs s rounds} (leg : run (initial t) xs = some s) (which : paths rounds = xs) :
      Boundaries (.start w leg) rounds
  | next {q ps s h rs} (past : @Boundaries t q ps s h rs) (side : Bool) (w : Window) {ds u rounds}
      (leg : run s ds = some u) (which : paths rounds = ds) :
      Boundaries (h.cross side w leg) (rs ++ rounds)

theorem Boundaries.total (h : @Boundaries t q ps s witnesses rs) : paths rs = ps := by
  induction h with
  | first _ _ eq => exact eq
  | next _ _ _ _ eq ih => simp only [paths,List.flatten_append,List.map_append] at *; rw [ih,eq]

abbrev trim (rs : List (List Path)) := rs.filter (fun xs => !xs.isEmpty)

theorem trim_paths (rs : List (List Path)) : paths (trim rs) = paths rs := by
  induction rs with
  | nil => rfl
  | cons head tail ih => cases head <;> simpa [trim,paths] using ih

theorem Boundaries.trimmed (h : @Boundaries t q ps s witnesses rs) : Boundaries witnesses (trim rs) := by
  induction h with
  | first w leg eq => exact .first w leg ((trim_paths _).trans eq)
  | next head side w leg eq ih =>
    simpa only [trim,List.filter_append] using Boundaries.next ih side w leg ((trim_paths _).trans eq)

theorem from_reading (rd : @Reading t q g v a x ps s h tab) : Boundaries h (blocks x) := by
  induction rd with
  | @first g ss a x s w pre p => exact .first w p.marked (paths_blocks x)
  | @next q g z ds a x ps s h prev v u b y old side w tail_ event leg encoded ih =>
    rw [LampingExactFamilyReplay.blocks_append]
    exact .next ih side w leg (paths_blocks y)

/-- Realize the original marked history itself, including every one of its
    earlier observations, along this single graph projection. -/
theorem at_cuts {t : Term} {g : GraphFor t} {a : LTerm}
    {x : ParallelHistory (LampingPortContinuation.start t).erase a.erase}
    (p : LabelledGraphProjection (LampingReferenceFactor.initial t) g (.inl ()) ss (LampingPortContinuation.start t) a x)
    {h : History t q ps s} (cuts : Boundaries h (blocks x)) :
    ∃ (v : Visits t q g) (tab : Table), Reading v a x h tab := by
  generalize eq : blocks x = rs at cuts
  induction cuts generalizing ss g a with
  | first w leg which =>
    have index := (paths_blocks x).symm.trans ((congrArg paths eq).trans which)
    cases index
    obtain ⟨s',replay,er⟩ := LampingProjection.replay_history (s := initial t) x.derivation.valid
      (by simp [LampingPortContinuation.start,FiniteSourceHistory.initial_erase,Lambda.Labelled.erase_initLabels])
    have coinc := Option.some.inj (replay.symm.trans leg)
    cases coinc
    exact ⟨_,_,.first w p.graph_trace ⟨p,leg,er⟩⟩
  | next past side w leg which ih =>
    obtain ⟨G,l,r,c,y,z,_,rfl,left,right,front,tail_⟩ := split p eq
    obtain ⟨v,tab,reached⟩ := ih front left
    have idx := (paths_blocks z).symm.trans ((congrArg paths right).trans which)
    cases idx
    obtain ⟨u',go,er⟩ := LampingProjection.replay_history z.derivation.valid reached.point.2.erased
    have coinc := Option.some.inj (go.symm.trans leg)
    cases coinc
    exact ⟨_,_,.next reached side w tail_.graph_trace tail_ leg er⟩

/-- Prescribe the source windows first. Their marked trees and chosen
    beta addresses are unchanged by constructing this one actual graph run. -/
theorem complete (ct : t.Closed) (req : ParallelHistory (encode t) last) (families : Lambda.CompleteDerivation req)
    {h : History t q ps s} (cuts : Boundaries h (blocks req)) :
    ∃ (g : GraphFor t) (v : Visits t q g) (a : LTerm) (x : ParallelHistory (LampingPortContinuation.start t).erase a.erase) (tab : Table),
      Reading v a x h tab ∧ script x = ps ∧ tab = h.read (PortHistory.sourceRead t) := by
  have same := (paths_blocks req).symm.trans cuts.total
  obtain ⟨g,ss,a,x,p,_,stages⟩ := LampingExactFamilyReplay.point_blocks ct req families (same.symm ▸ h.legal)
  obtain ⟨v,tab,rd⟩ := at_cuts p.projected (stages.symm ▸ cuts)
  exact ⟨g,v,a,x,tab,rd,rd.point.1.symm,rd.exact ct⟩

/-- Expose the intermediate and final graph for a pair of observations
    separated by whole rounds. The two source segments are given literally. -/
theorem two_points (ct : t.Closed) (req : ParallelHistory (encode t) last) (families : Lambda.CompleteDerivation req)
    (cuts : blocks req = rs ++ ts) (first : run (initial t) (paths rs) = some s) (next : run s (paths ts) = some u) :
    ∃ (M G : GraphFor t) (ss ds : List AG.Schema) (a b : LTerm)
      (x : ParallelHistory (LampingPortContinuation.start t).erase a.erase) (y : ParallelHistory a.erase b.erase),
      Point t M ss a x s ∧ LabelledGraphProjection M G (.inl ()) ds a b y ∧
      Point t G (ss ++ ds) b (x.append y) u ∧ script x = paths rs ∧ script y = paths ts := by
  have idx := (paths_blocks req).symm.trans (congrArg paths cuts)
  have full : run (initial t) (script req) = some u := by
    have joined : paths (rs ++ ts) = paths rs ++ paths ts := by simp only [paths,List.flatten_append,List.map_append]
    rw [idx,joined,FiniteSourceHistory.run_append,first]
    exact next
  obtain ⟨G,ss,b,raw,p,_,actual⟩ := LampingExactFamilyReplay.point_blocks ct req families full
  obtain ⟨M,l,r,a,x,y,sch,rfl,xb,yb,front,tail_⟩ := split p.projected (actual.trans cuts)
  have xi := (paths_blocks x).symm.trans (congrArg paths xb)
  have yi := (paths_blocks y).symm.trans (congrArg paths yb)
  obtain ⟨s',go,er⟩ := LampingProjection.replay_history (s := initial t) x.derivation.valid
    (by simp [LampingPortContinuation.start,FiniteSourceHistory.initial_erase,Lambda.Labelled.erase_initLabels])
  have old : run (initial t) (script x) = some s := xi.symm ▸ first
  cases Option.some.inj (go.symm.trans old)
  exact ⟨M,G,l,r,a,b,x,y,⟨front,old,er⟩,tail_,sch ▸ p,xi,yi⟩

end S8S10.PortOrigin.FamilyWindowCuts

