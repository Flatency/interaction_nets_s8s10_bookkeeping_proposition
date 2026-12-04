import S8S10.VisibleTerminalReference
import S8S10.LampingFiniteSuites

namespace S8S10.PortOrigin.FiniteVisibleReference

open Schedule (Steps Terminal Trace)
open FiniteReferenceSites (Site Assignment oracle)
open FiniteBooleanConstraints (Batches Satisfies table)
open LampingProjection (LampingResult)
open SourceTableSemantics (Reader)
open VisibleTerminalReference (Reading Mode Halt NormalHalts Separates Frozen)
open LampingReferenceTraces (AnyFire Accepts)
open TraceSourceJoin (contacts)
open SourceHistoryJoin (Contact)

def site (c : Contact) : Site := (c.state,c.positive,c.negative)

private theorem transfer {cs : List Contact} (eq : ∀ q ∈ cs.map site, f q = g q)
    (ok : Accepts (oracle f) cs) : Accepts (oracle g) cs :=
  fun c mem => (eq (site c) (List.mem_map_of_mem mem)).symm.trans (ok c mem)

/-- The positive test requests only a bounded native halt. The normal
    result and the terminal observer are recovered separately. -/
def Within (t : Term) (bound : Nat) (f : Assignment) : Prop :=
  ∃ k r, k ≤ bound ∧ Steps (RefStep (oracle f)) k (refInit allLAPP t) r ∧
    NoActivePair nativeSignature r.net

inductive Test (view : RefState → V) : Type where
  | live {A t fs r p n} (ct : t.Closed) (raw : Trace AnyFire fs (refInit A t) r)
      (active : HistoryOracle.LiveFan r p n)
  | normal (h : Halt)
  | distinguish (h j : Halt) (same : view h.last = view j.last) {v w : Term}
      (left : LampingResult h.term v) (right : LampingResult j.term w) (different : v ≠ w)
  | frozen {t v : Term} (ct : t.Closed) (result : LampingResult t v)

def holds (mode : Mode) (R : Reader) (fuel : Term → Nat) : Test view → Assignment → Prop
  | .live (t := t) (fs := fs) (r := r) (p := p) (n := n) .., f =>
      Accepts (oracle f) (contacts [] fs) → mode.allows R t r p n (f (r,p,n))
  | .normal h, f => h.accepted (oracle f) → ∃ v, LampingResult h.term v
  | .distinguish h j .., f => ¬ (h.accepted (oracle f) ∧ j.accepted (oracle f))
  | .frozen (t := t) .., f => Within t (fuel t) f

def support (fuel : Term → Nat) : Test view → List Site
  | .live (fs := fs) (r := r) (p := p) (n := n) .. => (r,p,n) :: (contacts [] fs).map site
  | .normal h => (contacts [] h.frames).map site
  | .distinguish h j .. => (contacts [] h.frames).map site ++ (contacts [] j.frames).map site
  | .frozen (t := t) .. => FiniteReferenceSites.sites (fuel t) (refInit allLAPP t)

theorem supported (test : Test view) (eq : ∀ q ∈ support fuel test, f q = g q)
    (yes : holds mode R fuel test f) : holds mode R fuel test g := by
  cases test with
  | live ct raw active =>
    exact fun acc => eq _ (.head _) ▸ yes (transfer (fun q h => (eq q (.tail _ h)).symm) acc)
  | normal h => exact fun acc => yes (transfer (fun q e => (eq q e).symm) acc)
  | distinguish h j same l r d =>
    exact fun ⟨left,right⟩ => yes ⟨transfer (fun q e => (eq q (List.mem_append_left _ e)).symm) left,
      transfer (fun q e => (eq q (List.mem_append_right _ e)).symm) right⟩
  | frozen ct result =>
    obtain ⟨k,r,le,tr,stop⟩ := yes
    exact ⟨k,r,le,FiniteReferenceSites.transport tr le eq,stop⟩

theorem all_iff (view : RefState → V) (mode : Mode) (R : Reader) (fuel : Term → Nat) (f : Assignment) :
    (∀ c : Test view, holds mode R fuel c f) ↔ mode.policy R (oracle f) ∧ NormalHalts (oracle f) ∧
      Separates view (oracle f) ∧ ∀ {t v}, t.Closed → LampingResult t v → Within t (fuel t) f := by
  constructor
  · intro all
    refine ⟨mode.policy_iff.mpr ?_,fun h => all (.normal h),?_,fun ct nf => all (.frozen ct nf)⟩
    · intro A t k r p n ct pre live
      obtain ⟨fs,path,_⟩ := pre.labels
      have raw := LampingReferenceTraces.forget path
      exact all (.live ct raw live) ((LampingReferenceTraces.replay_iff raw).mp path)
    · intro h j ha ja eq v w left right
      exact Classical.byContradiction fun d => all (.distinguish h j eq left right d) ⟨ha,ja⟩
  · rintro ⟨law,normal,sep,frozen⟩ test
    cases test with
    | live ct raw live => exact fun accept => mode.policy_iff.mp law ct ((LampingReferenceTraces.replay_iff raw).mpr accept).steps live
    | normal h => exact normal h
    | distinguish h j eq left right d => exact fun ⟨ha,ja⟩ => d (sep h j ha ja eq left right)
    | frozen ct nf => exact frozen ct nf

private theorem bounded_iff (f : Assignment) : Frozen (oracle f) ↔
    ∃ fuel : Term → Nat, ∀ {t v}, t.Closed → LampingResult t v → Within t (fuel t) f := by
  classical
  constructor
  · intro halts
    have each (t : Term) : ∃ n, ∀ v, t.Closed → LampingResult t v → Within t n f := by
      by_cases has : t.Closed ∧ ∃ v, LampingResult t v
      · obtain ⟨ct,v,nf⟩ := has
        obtain ⟨k,r,path,stop⟩ := halts ct nf
        exact ⟨k,fun _ _ _ => ⟨k,r,Nat.le_refl _,path,(ref_terminal_iff _ _).mp stop⟩⟩
      · exact ⟨0,fun v ct res => (has ⟨ct,v,res⟩).elim⟩
    exact ⟨fun t => (each t).choose,fun {t v} => (each t).choose_spec v⟩
  · rintro ⟨fuel,all⟩ t v ct nf
    obtain ⟨k,r,_,pre,stop⟩ := all ct nf
    exact ⟨k,r,pre,(ref_terminal_iff _ _).mpr stop⟩

/-- One finite list of keys answered ANN; every other key defaults to COMM.
    The observer does not appear in these tests. -/
def Suites (mode : Mode) (R : Reader) (key : Site → K) (view : RefState → V) : Prop :=
  ∃ fuel : Term → Nat, ∀ suite : List (Test view), ∃ yes : List K,
    Satisfies (holds mode R fuel) suite (fun s => table yes (key s))

private abbrev Image (key : Site → K) := {x : K // ∃ s, key s = x}

private def imageKey (key : Site → K) (s : Site) : Image key := ⟨key s,s,rfl⟩

private def batches {K : Type} (key : Site → K) : Batches (Image key) where
  atDepth n := (FiniteReferenceSites.batches.atDepth n).map (imageKey key)
  covers
    | ⟨_,s,rfl⟩ => by
      obtain ⟨n,all⟩ := FiniteReferenceSites.batches.covers s
      exact ⟨n,fun m le => List.mem_map_of_mem (f := imageKey key) (all m le)⟩

theorem compact_iff (key : Site → K) (view : RefState → V) (mode : Mode) (R : Reader) :
    (∃ choose : K → Bool, let o := oracle (fun s => choose (key s))
      mode.policy R o ∧ NormalHalts o ∧ Separates view o ∧ Frozen o) ↔ Suites mode R key view := by
  classical
  constructor
  · rintro ⟨choose,law,normal,sep,terminates⟩
    let f : Assignment := fun s => choose (key s)
    obtain ⟨fuel,bound⟩ := (bounded_iff f).mp terminates
    have all := (all_iff view mode R fuel f).mpr ⟨law,normal,sep,bound⟩
    refine ⟨fuel,?_⟩
    intro suite
    let keys := (suite.flatMap (support fuel)).map key
    refine ⟨keys.filter choose,fun c mem => supported (f := f) c (fun s hs => ?_) (all c)⟩
    have inside : key s ∈ keys := List.mem_map_of_mem (f := key) (List.mem_flatMap.mpr ⟨c,mem,hs⟩)
    simp [table,List.mem_filter,inside,f]
  · rintro ⟨fuel,finite⟩
    let test (c : Test view) (f : Image key → Bool) := holds mode R fuel c (fun s => f (imageKey key s))
    have sup (c : Test view) : ∃ xs : List (Image key), ∀ (f g : Image key → Bool),
        (∀ s ∈ xs, f s = g s) → test c f → test c g :=
      ⟨(support fuel c).map (imageKey key),fun _ _ eq => supported c (fun s mem => eq _ (List.mem_map_of_mem mem))⟩
    have every (suite : List (Test view)) : ∃ f, Satisfies test suite f := by
      obtain ⟨yes,h⟩ := finite suite
      exact ⟨fun x => table yes x.val,h⟩
    obtain ⟨f,h⟩ := (FiniteBooleanConstraints.compact (batches key) test sup).mpr every
    let choose (x : K) := if hx : ∃ s, key s = x then f ⟨x,hx⟩ else false
    have eq : (fun s => choose (key s)) = fun s => f (imageKey key s) := by
      funext s
      exact dif_pos (show ∃ a, key a = key s from ⟨s,rfl⟩)
    refine ⟨choose,?_⟩
    dsimp only
    rw [eq]
    obtain ⟨law,normal,sep,done_⟩ := (all_iff view mode R fuel _).mp h
    exact ⟨law,normal,sep,(bounded_iff _).mpr ⟨fuel,done_⟩⟩

/-- Simultaneous existence of a source-supported reference and a functional
    terminal interpretation. Neither is fixed by the reader's author. -/
theorem reference_iff (key : Site → K) (view : RefState → V) (mode : Mode) (R : Reader) :
    (∃ (choose : K → Bool) (read : Reading V), let o := oracle (fun s => choose (key s))
      mode.policy R o ∧ LampingReferenceTraces.TerminalSound o (read.observe view) ∧
        LampingReferenceTraces.Complete (read.observe view) o) ↔ Suites mode R key view := by
  rw [← compact_iff]
  constructor
  · rintro ⟨choose,read,law,root,halt⟩
    exact ⟨choose,law,(VisibleTerminalReference.outcomes_iff ..).mp ⟨read,root,halt⟩⟩
  · rintro ⟨choose,law,ok⟩
    obtain ⟨read,root,halting⟩ := (VisibleTerminalReference.outcomes_iff ..).mpr ok
    exact ⟨choose,read,law,root,halting⟩

theorem public_exact_iff (key : Site → K) (view : RefState → V) (R : Reader) :
    (∃ (choose : K → Bool) (read : Reading V), let o := oracle (fun s => choose (key s))
      ReachableSourceReference.Represents R ReachableSourceReference.closedInputs o ∧
      ReferenceAdequate (SourceTableReference.paired R) o (read.observe view)) ↔ Suites .exact R key view := by
  rw [← compact_iff]
  constructor
  · rintro ⟨choose,read,rep,base⟩
    exact ⟨choose,rep,(VisibleTerminalReference.public_exact rep view).mp ⟨read,base⟩⟩
  · rintro ⟨choose,rep,ok⟩
    obtain ⟨read,base⟩ := (VisibleTerminalReference.public_exact rep view).mpr ok
    exact ⟨choose,read,rep,base⟩

/-- For producer-dependent policies, one actual halt at any placement
    forces all maximal schedules there to stop at the same structural cost.
    Terminal results use only the chosen visible representation. -/
def AllHalting (o : Oracle) (obs : ReferenceObservation) : Prop :=
  ∀ {A t k z}, t.Closed → Steps (RefStep o) k (refInit A t) z → Terminal (RefStep o) z →
    ∃ v, LampingResult t v ∧ ∀ {out}, Schedule.MaximalRun (RefStep o) (refInit A t) out →
      ∃ r, out = some (k,r) ∧ ∀ w, obs.denotes r w ↔ w = v

theorem producer_iff (view : RefState → V) (mode : Mode) (R : Reader) :
    (∃ (choose : ProducerPolicySchedules.Policy) (read : Reading V),
      let o := ProducerPolicySchedules.oracle choose
      mode.policy R o ∧ LampingReferenceTraces.TerminalSound o (read.observe view) ∧
        LampingReferenceTraces.Complete (read.observe view) o ∧
        AllHalting o (read.observe view) ∧ LampingFiniteSuites.AllFrozen choose (read.observe view)) ↔
      Suites mode R LampingFiniteSuites.producers view := by
  rw [← reference_iff]
  constructor
  · rintro ⟨choose,read,law,sound,complete,_,_⟩
    exact ⟨fun (p,n) => choose p n, read,law,sound,complete⟩
  · rintro ⟨f,read,law,sound,complete⟩
    let choose : ProducerPolicySchedules.Policy := fun p n => f (p,n)
    let o := ProducerPolicySchedules.oracle choose
    let obs := read.observe view
    -- The existing maximal-run theorem only needs terminal soundness here.
    -- Supply that part of adequacy with the very same reference decisions.
    have base : ReferenceAdequate (fun r p n => o r p n = true) o obs := by
      apply (LampingProjection.referenceAdequate_iff_lamping ..).mpr
      exact ⟨fun _ _ _ => Iff.rfl,sound,fun ct nf => LampingReferenceTraces.returning_iff.mp (complete ct nf)⟩
    have strong : AllHalting o obs := fun ct pre stop => LampingFiniteSuites.maximal_read ct choose base pre stop
    refine ⟨choose,read,law,sound,complete,strong,?_⟩
    intro t v ct nf
    obtain ⟨k,z,pre,stop,_⟩ := LampingReferenceTraces.returning_iff.mp (complete ct nf)
    obtain ⟨w,other,all⟩ := strong ct pre stop
    cases ((LampingProjection.lampingResult_iff ct).mp other).unique ((LampingProjection.lampingResult_iff ct).mp nf)
    exact ⟨k,all⟩

/-- Keeping additional metadata in either declared interface can preserve
    a mathematical reference. This theorem gives no free physical storage
    or scheduling refinement to a machine implementing that interface. -/
theorem refine_views {coarseKey : Site → K} {fineKey : Site → K'} {coarse : RefState → V} {fine : RefState → W}
    (forgetKey : K' → K) (keys : ∀ s, forgetKey (fineKey s) = coarseKey s)
    (forgetView : W → V) (views : ∀ r, forgetView (fine r) = coarse r) :
    Suites mode R coarseKey coarse → Suites mode R fineKey fine := by
  rw [← compact_iff,← compact_iff]
  rintro ⟨choose,law,normal,separates,halt⟩
  refine ⟨choose ∘ forgetKey,?_⟩
  have eq : (fun s => (choose ∘ forgetKey) (fineKey s)) = fun s => choose (coarseKey s) :=
    funext fun s => congrArg choose (keys s)
  dsimp only
  rw [eq]
  exact ⟨law,normal,fun h j ha ja e => separates h j ha ja ((views _).symm.trans ((congrArg forgetView e).trans (views _))),halt⟩

end S8S10.PortOrigin.FiniteVisibleReference
