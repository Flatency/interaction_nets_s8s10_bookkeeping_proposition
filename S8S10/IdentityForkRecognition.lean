import S8S10.SourcePlacementRecovery
import S8S10.FixedReference
import S8S10.SourceDisjointHistory
import S8S10.PortOriginRelation

namespace S8S10.PortOrigin.IdentityForkRecognition

open Source (Addr)
open Compiler.CompiledForks (Origin rootLookup)

/-- Follow the two live principals backwards as long as they were residents.
    At their allocation, inspect the producing interaction and output slots. -/
def producer (p n : Nat) : List Frame → Option (Frame × List Frame)
  | [] => none
  | f :: older =>
    if p < f.before.nextId then
      if DisjointPair f.positiveId f.negativeId p n then producer p n older else none
    else if f.action.positive = .lam ∧ f.action.negative = .dupNeg ∧
        p = f.before.nextId + 2 ∧ n = f.before.nextId + 3 then some (f,older) else none

private theorem factor (found : producer p n past = some (birth,older)) :
    ∃ newer, past = newer ++ birth :: older ∧
      (∀ e ∈ newer, DisjointPair e.positiveId e.negativeId p n) ∧
      birth.action.positive = .lam ∧ birth.action.negative = .dupNeg ∧
      p = birth.before.nextId + 2 ∧ n = birth.before.nextId + 3 := by
  induction past with
  | nil => contradiction
  | cons f past ih =>
    simp only [producer] at found
    split at found
    · split at found
      · obtain ⟨ns,eq,away,more⟩ := ih found
        exact ⟨f :: ns,by simp [eq],fun e mem => (List.mem_cons.mp mem).elim (fun h => h ▸ by assumption) (away _),more⟩
      · contradiction
    · split at found
      · cases found
        exact ⟨[],rfl,by simp,by assumption⟩
      · contradiction

private def originalParents (past : List Frame) (f : Frame) : Bool :=
  past.all fun e => decide (DisjointPair e.positiveId e.negativeId f.positiveId f.negativeId)

private def selfWire (f : Frame) : Bool :=
  f.before.wires.contains (.port f.positiveId 1,.port f.positiveId 2) ||
  f.before.wires.contains (.port f.positiveId 2,.port f.positiveId 1)

/-- Recover the copying redex from the compiled input and the producing
    frame. The use partition is read from the compiler's own binder tree. -/
def locate (r : RefState) (p n : Nat) : Option (Addr × Origin) := do
  let (f,older) ← producer p n r.past
  let t ← r.source?
  let d ← SourcePlacementRecovery.fork? r f.negativeId
  let object ← (syntaxLocations r.initialNet [] (.port 0 0) t).lookup (.lambda f.positiveId)
  let cut := object.dropLast
  if originalParents older f && selfWire f &&
      decide (object = cut ++ [.arg] ∧ d.owner = cut ++ [.fn] ∧
        Source.subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0)))) then
    some (cut,d)
  else none

theorem split_at {E : S → L → S → Prop} {start finish : S} (xs : List L)
    (path : Schedule.Trace E (xs ++ l :: ys) start finish) :
    ∃ r u, Schedule.Trace E xs start r ∧ E r l u ∧ Schedule.Trace E ys u finish := by
  induction xs generalizing start with
  | nil => cases path with | cons edge tail => exact ⟨_,_,.nil,edge,tail⟩
  | cons x xs ih =>
    cases path with
    | cons head rest =>
      obtain ⟨r,u,pre,edge,tail⟩ := ih rest
      exact ⟨r,u,.cons head pre,edge,tail⟩

/-- A hit decomposes the *supplied* native run. Neither a history of the
    local bookkeeping machine nor equality of its two labels is an input. -/
theorem located (closed : t.Closed) (path : Schedule.Steps (RefStep o) k (refInit A t) r)
    (found : locate r p n = some (cut,d)) :
    ∃ pre f delay s u, Schedule.Trace (RefFire o) pre (refInit A t) s ∧ RefFire o s f u ∧
      Schedule.Trace (RefFire o) delay u r ∧
      f.action.positive = .lam ∧ f.action.negative = .dupNeg ∧
      p = f.before.nextId + 2 ∧ n = f.before.nextId + 3 ∧
      (∀ e ∈ delay, DisjointPair e.positiveId e.negativeId p n) ∧
      (∀ e ∈ pre, DisjointPair e.positiveId e.negativeId f.positiveId f.negativeId) ∧
      f.before.HasWire (.port f.positiveId 1) (.port f.positiveId 2) ∧
      (syntaxLocations (compileRoot A t) [] (.port 0 0) t).lookup (.lambda f.positiveId) = some (cut ++ [.arg]) ∧
      rootLookup A t f.negativeId = some d ∧ d.owner = cut ++ [.fn] ∧
      Source.subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0))) := by
  unfold locate at found
  obtain ⟨⟨f,older⟩,produced,rest⟩ := Option.bind_eq_some_iff.mp found
  simp only [RefState.source_of_steps closed path,SourcePlacementRecovery.fork_of_steps closed path,
    RefState.initialNet_of_steps path] at rest
  obtain ⟨_,src,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases src
  obtain ⟨origin,fork,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨object,obj,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · cases rest
    rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨old,self⟩,atArg,owner,redex⟩ := ok
    obtain ⟨later,hist,away,lam,dup,pp,nn⟩ := factor produced
    obtain ⟨fs,run,_⟩ := path.labels
    have reverse : r.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace run
    have chronological := congrArg List.reverse (reverse.symm.trans hist)
    simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at chronological
    rw [chronological] at run
    obtain ⟨s,u,start,edge,tail⟩ := split_at _ run
    exact ⟨_,_,_,_,_,start,edge,tail,lam,dup,pp,nn,fun e he => away e (List.mem_reverse.mp he),
      fun e he => of_decide_eq_true (List.all_eq_true.mp old e (List.mem_reverse.mp he)),
      by simpa [selfWire,Net.HasWire] using self,by rwa [← atArg],fork,owner,redex⟩
  · contradiction

private theorem producer_waits (delay : Schedule.Trace (RefFire o) fs r u)
    (away : ∀ e ∈ fs, DisjointPair e.positiveId e.negativeId p n) (live : (p,Tag.dupPos) ∈ r.net.nodes) :
    producer p n u.past = producer p n r.past := by
  induction delay with
  | nil => rfl
  | @cons s f mid fs v edge tail ih =>
    have apart := away _ (List.mem_cons_self ..)
    cases edge with
    | fire active rule =>
      rw [ih (fun e mem => away _ (.tail _ mem)) (contract_retains_node live apart.1 apart.2.1)]
      simp only [producer,if_pos (s.net.lt_nextId_of_mem live),frameOf]
      exact if_pos apart

/-- Once exposed, the same pair keeps its source coordinates through every
    disjoint delay, even if the scheduler fires unrelated fan/fan pairs. -/
theorem waits (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (delay : Schedule.Trace (RefFire o) fs r u) (live : (p,Tag.dupPos) ∈ r.net.nodes)
    (away : ∀ e ∈ fs, DisjointPair e.positiveId e.negativeId p n) :
    locate u p n = locate r p n := by
  obtain ⟨xs,beg,_⟩ := pre.labels
  have reach := (beg.append delay).steps
  simp only [locate,producer_waits delay away live,RefState.source_of_steps closed reach,
    RefState.source_of_steps closed pre,RefState.initialNet_of_steps reach,RefState.initialNet_of_steps pre,
    SourcePlacementRecovery.fork_of_steps closed pre,SourcePlacementRecovery.fork_of_steps closed reach]

/-- Conversely, an actual spread of these two original cells is registered
    at birth, using their source locations and the real native output ports. -/
theorem at_birth (closed : t.Closed) (pre : Schedule.Trace (RefFire o) fs (refInit A t) s)
    (spread : RefFire o s f u) (lam : f.action.positive = .lam) (dup : f.action.negative = .dupNeg)
    (parents : ∀ e ∈ fs, DisjointPair e.positiveId e.negativeId f.positiveId f.negativeId)
    (wire : f.before.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (object : (syntaxLocations (compileRoot A t) [] (.port 0 0) t).lookup (.lambda f.positiveId) = some (cut ++ [.arg]))
    (fork : rootLookup A t f.negativeId = some d) (owner : d.owner = cut ++ [.fn])
    (redex : Source.subtermAt t cut = some (.app (.lam d.body) (.lam (.var 0)))) :
    locate u (f.before.nextId+2) (f.before.nextId+3) = some (cut,d) := by
  have preHist : s.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace pre
  have hist : u.past = f :: s.past := by cases spread; rfl
  have born : producer (f.before.nextId+2) (f.before.nextId+3) u.past = some (f,s.past) := by
    simp [hist,producer,lam,dup,show ¬ f.before.nextId+2 < f.before.nextId by omega]
  have clean : originalParents s.past f = true := by
    simp only [originalParents,preHist,List.all_eq_true,decide_eq_true_eq,List.mem_reverse]
    exact parents
  have self : selfWire f = true := by simpa [Net.HasWire,selfWire] using wire
  have reached := pre.steps.snoc ⟨f,spread⟩
  simp [locate,born,RefState.source_of_steps closed reached,SourcePlacementRecovery.fork_of_steps closed reached,
    RefState.initialNet_of_steps reached,object,fork,clean,self,owner,redex]

end S8S10.PortOrigin.IdentityForkRecognition
