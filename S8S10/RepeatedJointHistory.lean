import S8S10.RepeatedHistoryExtension
import S8S10.SourceHistoryCompatibility

namespace S8S10.PortOrigin.RepeatedJointHistory

open Development (Marked)
open Source (Addr)
open RepeatedBinderHistory (Window positive)
open RepeatedSource (initial afterOuter sharedInnerCut)
open SecondMeetingBinding (Site)
open FiniteSourceHistory (run step Reach)
open RepeatedHistoryExtension (savedWindow RowsSeen table)

private def shell : Site → Marked → Bool → Option Window
  | .grid _, t, i => RepeatedBinderHistory.shellWindow t (positive i)
  | .outerIdentity, t, i => RepeatedIdentityHistory.shellWindow t (positive i)

private theorem saved_event {site : Site} (hit : savedWindow site xs i = some w) :
    ∃ pre p post s t final, xs = pre ++ p :: post ∧ run initial pre = some s ∧
      step s p = some t ∧ run initial xs = some final ∧ shell site t i = some w := by
  cases site with
  | grid use =>
    obtain ⟨pre,p,post,s,t,v,a,b,c,d,_,e⟩ := RepeatedBinderHistory.window_event hit
    exact ⟨pre,p,post,s,t,v,a,b,c,d,e⟩
  | outerIdentity =>
    obtain ⟨pre,p,post,s,t,v,a,b,c,d,_,e⟩ := RepeatedIdentityHistory.window_event hit
    exact ⟨pre,p,post,s,t,v,a,b,c,d,e⟩

private def early := (step initial sharedInnerCut).get (by decide)

/-- Reducing the shared inner application first removes both first-generation
    shells. Verify this only on the subtree of reductions below that step. -/
private def absent (s : Marked) : Bool := [false,true].all fun i =>
  (shell (.grid false) s i).isNone && (shell .outerIdentity s i).isNone

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem early_absent : FiniteSourceHistory.check absent 6 early = true := by decide +kernel

private theorem starts_outer {site : Site} (pre : run initial (p :: ps) = some t)
    (found : shell site t i = some w) : p = [] := by
  obtain ⟨u,edge,rest⟩ := Option.bind_eq_some_iff.mp pre
  have choices : FiniteSourceHistory.redexAddresses initial = [[],sharedInnerCut] := by decide
  have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,edge⟩
  rw [choices] at mem
  rcases List.mem_cons.mp mem with first | second
  · exact first
  · have same := List.mem_singleton.mp second
    subst p
    have firstEdge : step initial sharedInnerCut = some early := rfl
    cases edge.symm.trans firstEdge
    have ok := FiniteSourceHistory.check_sound early_absent (FiniteSourceHistory.reach_of_run rest)
    have bit : i ∈ [false,true] := by cases i <;> decide
    obtain ⟨grid,identity⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i bit)
    cases site with
    | grid use =>
      change RepeatedBinderHistory.shellWindow t (positive i) = some w at found
      change (RepeatedBinderHistory.shellWindow t (positive i)).isNone = true at grid
      simp [found] at grid
    | outerIdentity => simp [found] at identity

/-- Every exposing script starts with the root contraction. Its remaining
    reductions can be replayed from the actual result of that contraction. -/
theorem exposing_prefix {site : Site} (hit : savedWindow site xs i = some w) :
    ∃ tail final, xs = [] :: tail ∧ run afterOuter tail = some final := by
  obtain ⟨pre,p,post,s,t,final,eq,before,edge,total,found⟩ := saved_event hit
  have seen : run initial (pre ++ [p]) = some t := by
    simp [FiniteSourceHistory.run_append,before,run,edge]
  have rootEdge : step initial [] = some afterOuter := rfl
  cases pre with
  | nil =>
    have root := starts_outer seen found
    subst p
    exact ⟨post,final,eq,by simpa only [eq,List.nil_append,run,rootEdge,Option.bind_some] using total⟩
  | cons a as =>
    have root := starts_outer seen found
    subst a
    exact ⟨as ++ p :: post,final,eq,by simpa only [eq,List.cons_append,run,rootEdge,Option.bind_some] using total⟩

def rootMoves : List Addr := [[]]

theorem root_run : run initial rootMoves = some afterOuter := rfl

theorem root_seen (site : Site) (i : Bool) : ∃ w, savedWindow site rootMoves i = some w := by
  cases site <;> cases i <;> exact ⟨_,rfl⟩

/-- Exact characterization for each individual row, including the absolute
    address of the saved lambda and every mark in its subtree. -/
theorem saved_iff {site : Site} :
    savedWindow site xs i = some w ↔
      savedWindow site rootMoves i = some w ∧
      ∃ tail final, xs = rootMoves ++ tail ∧ run afterOuter tail = some final := by
  constructor
  · intro hit
    obtain ⟨tail,final,eq,legal⟩ := exposing_prefix hit
    obtain ⟨v,base⟩ := root_seen site i
    have stable := RepeatedHistoryExtension.window_append root_run legal base
    rw [eq] at hit
    have same : v = w := Option.some.inj (stable.symm.trans hit)
    exact ⟨same ▸ base,tail,final,eq,legal⟩
  · rintro ⟨base,tail,final,rfl,legal⟩
    exact RepeatedHistoryExtension.window_append root_run legal base

/-- Both independently chosen families of rows occur verbatim on one legal
    source prefix. The rest of each input script may have a different endpoint. -/
theorem joint_windows {site : Site} (b : RowsSeen site binders) (v : RowsSeen site vars) :
    run initial rootMoves = some afterOuter ∧
    ∀ i, savedWindow site rootMoves i = savedWindow site (binders i) i ∧
      savedWindow site rootMoves i = savedWindow site (vars i) i := by
  refine ⟨root_run,fun i => ?_⟩
  obtain ⟨x,bx⟩ := b i
  obtain ⟨y,vy⟩ := v i
  exact ⟨(saved_iff.mp bx).1.trans bx.symm,(saved_iff.mp vy).1.trans vy.symm⟩

/-- Use the same retained events as the two concrete whole-script observers. -/
def emit : Site → SourceHistorySearch.Emit Window
  | .grid _, i => RepeatedBinderHistory.emit (positive i)
  | .outerIdentity, i => fun s p t => (RepeatedIdentityHistory.outerResult s p t).bind
      (RepeatedIdentityHistory.shellWindow · (positive i))

theorem report_eq (site : Site) (xs : List Addr) (i : Bool) :
    SourceHistoryCompatibility.report (emit site) (fun _ w => w) initial xs i =
      savedWindow site xs i := by
  cases site with
  | grid use =>
    unfold SourceHistoryCompatibility.report FiniteSourceHistory.firstEvent
    change _ = (FiniteSourceHistory.log (emit (.grid use) i) initial xs).bind List.head?
    cases FiniteSourceHistory.log (emit (.grid use) i) initial xs <;> simp
  | outerIdentity =>
    unfold SourceHistoryCompatibility.report
    simp only [emit,FiniteSourceHistory.firstEvent_project]
    change _ = (FiniteSourceHistory.log RepeatedIdentityHistory.outerResult initial xs).bind _
    cases FiniteSourceHistory.log RepeatedIdentityHistory.outerResult initial xs <;> simp

/-- With full windows as targets, a depth-one search returns exactly the
    outer contraction whenever each proposed row was actually exposed. -/
theorem merge_root_iff {site : Site} :
    SourceHistoryCompatibility.merge (emit site) (fun _ w => w) initial scripts 1 = some rootMoves ↔
      RowsSeen site scripts := by
  constructor
  · intro found i
    obtain ⟨w,hit,_⟩ := (SourceHistoryCompatibility.merge_sound found).2 i
    exact ⟨w,(report_eq ..).symm.trans hit⟩
  · intro seen
    have ok := (SourceHistoryCompatibility.merge_iff
      (emit := emit site) (view := fun _ w => w) (scripts := scripts) (s := initial)
      (fuel := 1)).mpr ⟨rootMoves,by decide,fun i => by
        obtain ⟨w,hit⟩ := seen i
        exact ⟨w,(report_eq ..).trans hit,(report_eq ..).trans (saved_iff.mp hit).1⟩⟩
    obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨bound,joint⟩ := SourceHistoryCompatibility.merge_sound found
    obtain ⟨w,_,row⟩ := joint false
    obtain ⟨tail,_,rfl,_⟩ := exposing_prefix ((report_eq ..).symm.trans row)
    have empty : tail = [] := by simpa using bound
    simpa [empty,rootMoves] using found

private def wirePaths : (site : Site) → site.Wire → Addr × Addr
  | .grid _, w => (w.occurrence,w.binder)
  | .outerIdentity, w => (w.occurrence,w.binder)

/-- Decode the physical probe's two paths inside its saved substitution
    result. The variable must resolve to the binder reported by that wire. -/
def decode (site : Site) (i : Bool) (w : site.Wire) : Option RepeatedHistoryExtension.Origins := do
  let win ← savedWindow site rootMoves i
  let (v,b) := wirePaths site w
  let owner ← Source.binderAt win.term.erase v
  guard (owner == b)
  return (← SourceEventOrigins.read initial win.term v, ← SourceEventOrigins.read initial win.term owner)

private theorem decode_expected (site : Site) (i : Bool) :
    decode site i (site.expected i) = some (RepeatedHistoryExtension.wire site i) := by
  obtain ⟨w,hit⟩ := root_seen site i
  obtain ⟨bound,occ,owner⟩ := RepeatedHistoryExtension.saved_origins hit
  have paths : wirePaths site (site.expected i) = (RepeatedHistoryExtension.occurrence site,[]) := by
    cases site <;> rfl
  simp [decode,hit,paths,bound,guard,occ,owner,RepeatedHistoryExtension.wire]

open GroupedReferenceProjection (charge)
open RepeatedNextMeeting (afterDelay)
open Schedule (Trace)
open FirstCommPhysicalPrefixes (NoMeeting)

/-- At the first scheduled contact after either COMM and a quiet delay, the
    physical four-cell probe on the common prefix decodes to the exact
    independent-row table. Every public observer replays each quiet suffix to
    one endpoint with the physical finite-fuel and retained-root readbacks. -/
theorem scheduled (alt : Bool)
    (delay : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FirstCommSeed.raw alt)) q)
    (quiet : NoMeeting cs) (event : Fire FrontCopyMachine.machine q c u)
    (fan : (c.commit.bind Action.pairing).isSome = true) :
    ∃ g fs f, ∃ site : Site, let r := afterDelay alt g fs
      graphOf g = q ∧ cs = fs.map charge ∧ c = charge f ∧
      RepeatedScheduledOrigin.locate r f.positiveId f.negativeId = some site ∧
      c.commit.bind Action.pairing = some true ∧
      (∀ binders vars, RowsSeen site binders → RowsSeen site vars →
        BindingChoice.select (table site binders vars) = c.commit.bind Action.pairing ∧
        ∀ i j, ((site.probe rootMoves r f.positiveId f.negativeId i j).bind
          (List.mapM (decode site i))) = table site binders vars i j) ∧
      ∀ {ds v}, Trace (Fire FrontCopyMachine.machine) ds u v → NoMeeting ds →
        ∃ hs endpoint, ds = hs.map charge ∧
          (∀ observers rem, Trace (RefFire (PublicPrefixReplay.reference observers rem))
            ((FirstCommSeed.state alt).past.reverse ++ (fs ++ f :: hs)) RepeatedTrace.initial endpoint) ∧
          (∀ k, FirstCommReadback.atFuel endpoint k = GroupedKeyedObservation.atFuel v k) ∧
          ∀ t, RetainedRoot.physical v t ↔
            (IntervalRoot.reference FirstCommReadback.keyAt).denotes endpoint t := by
  obtain ⟨g,fs,f,site,here,paid,cost,origin,ann,cells,_,suffix⟩ :=
    RepeatedNewbornObservation.public_interval alt delay quiet event fan
  refine ⟨g,fs,f,site,here,paid,cost,(RepeatedScheduledOrigin.locate_iff site).mpr origin,ann,?_,suffix⟩
  intro binders vars left right
  refine ⟨(RepeatedHistoryExtension.selects_ann left right).1.trans ann.symm,?_⟩
  have exposed : site.Seen rootMoves := by
    cases site <;> intro i <;> cases i <;> rfl
  intro i j
  rw [cells _ exposed]
  unfold table
  rw [RepeatedHistoryExtension.cell_value (left i).choose_spec (right j).choose_spec]
  cases i <;> cases j <;> simp [List.mapM,List.mapM.loop,decode_expected]

end S8S10.PortOrigin.RepeatedJointHistory
