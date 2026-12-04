import S8S10.LastCopyDecision

namespace S8S10.PortOrigin.LastBranchDecision

open Source (Addr)
open Schedule (Trace Terminal)
open FrontCopyFanHistory (compareRequests)

/-- The most recent copying branch, with the initial bit set to false. -/
structure Request where
  cut : Addr
  recent : Bool
  deriving DecidableEq, Repr

def born (outer inner : Request) : Nat → Option Request
  | 0 => some {inner with recent := false}
  | 1 => some {inner with recent := true}
  | 2 | 3 => some outer
  | _ => none

def advance (prior : Nat → Option Request) (f : Frame) (id : Nat) : Option Request :=
  if id < f.before.nextId then
    if id = f.positiveId ∨ id = f.negativeId then none else prior id
  else match f.action.pairing with
    | some true => none
    | some false => do born (← prior f.positiveId) (← prior f.negativeId) (id - f.before.nextId)
    | none =>
      if f.action.positive = .dupPos then prior f.positiveId
      else if f.action.negative = .dupNeg then prior f.negativeId else none

def history (input : Nat → Option SourceForkRequests.Request) : List Frame → Nat → Option Request
  | [] => fun id => (input id).map fun q => ⟨q.cut,false⟩
  | f :: past => advance (history input past) f

def input (r : RefState) (i : Nat) :=
  (SourcePlacementRecovery.fork? r i).bind SourceForkRequests.fromOrigin

def atFan (r : RefState) := history (input r) r.past

def decision (p n : Option Request) : Bool :=
  match p,n with
  | some x,some y => x == y
  | _,_ => false

def oracle : Oracle := fun r p n => decision (atFan r p) (atFan r n)

open ResidualRequests (Descriptor)
open GroupedRequestOrigins (History)

/-- A static decoder need only distinguish every left use group in this
    compilation from every right use group. The machine never calls it. -/
def Decodes (read : List Addr → Bool) (q : SourceForkRequests.Request) : Prop :=
  read q.left = false ∧ read q.right = true

private def recent (read : List Addr → Bool) : History → Bool
  | .source _ => false
  | .copy _ uses _ => read uses

private def project (read : List Addr → Bool) (d : Descriptor) : Request :=
  ⟨d.base.cut,recent read d.owner⟩

private inductive Aligned (read : List Addr → Bool) : Option Descriptor → Option Request → Prop
  | absent : Aligned read none none
  | present (d : Descriptor) (ok : Decodes read d.base) : Aligned read (some d) (some (project read d))

private theorem aligned_birth (read : List Addr → Bool) (p n : Descriptor)
    (hp : Decodes read p.base) (hn : Decodes read n.base) (slot : Nat) :
    Aligned read (FrontCopyFanHistory.born p n slot) (born (project read p) (project read n) slot) := by
  cases slot with
  | zero =>
    simpa [FrontCopyFanHistory.born,FrontCopyFanHistory.copied,born,project,recent,
      Descriptor.group,Branches.get,hp.1] using
      Aligned.present (FrontCopyFanHistory.copied p n false) hn
  | succ slot =>
    cases slot with
    | zero =>
      simpa [FrontCopyFanHistory.born,FrontCopyFanHistory.copied,born,project,recent,
        Descriptor.group,Branches.get,hp.2] using
        Aligned.present (FrontCopyFanHistory.copied p n true) hn
    | succ slot =>
      cases slot with
      | zero => exact Aligned.present p.asFront hp
      | succ slot =>
        cases slot with
        | zero => exact Aligned.present p.asFront hp
        | succ => exact .absent

variable {read : List Addr → Bool}

private theorem aligned_front (h : Aligned read d q) : Aligned read (d.map Descriptor.asFront) q := by
  cases h with
  | absent => exact .absent
  | present d ok => exact Aligned.present d.asFront ok

private theorem aligned_grid (hp : Aligned read pd p) (hn : Aligned read nd n) (slot : Nat) :
    Aligned read (do FrontCopyFanHistory.born (← pd) (← nd) slot) (do born (← p) (← n) slot) := by
  cases hp with
  | absent => exact .absent
  | present d ok =>
    cases hn with
    | absent => exact .absent
    | present e good => exact aligned_birth read d e ok good _

private theorem aligned_advance (h : ∀ i, Aligned read (old i) (small i)) (f : Frame) (id : Nat) :
    Aligned read (FrontCopyFanHistory.advance old f id) (advance small f id) := by
  unfold FrontCopyFanHistory.advance advance
  split
  · split
    · exact .absent
    · exact h _
  · cases f.action.pairing with
    | none =>
      dsimp only
      split
      · exact aligned_front (h _)
      · split
        · exact aligned_front (h _)
        · exact .absent
    | some b =>
      cases b with
      | true => exact .absent
      | false => exact aligned_grid (h f.positiveId) (h f.negativeId) _

private theorem aligned_history (valid : ∀ i q, base i = some q → Decodes read q)
    (fs : List Frame) (id : Nat) :
    Aligned read (FrontCopyFanHistory.history base fs id) (history base fs id) := by
  induction fs generalizing id with
  | nil =>
    cases hit : base id with
    | none => simpa [FrontCopyFanHistory.history,history,hit] using (Aligned.absent (read := read))
    | some q =>
      simpa [FrontCopyFanHistory.history,history,hit,project,recent,Descriptor.initial] using
        Aligned.present (Descriptor.initial q) (valid id q hit)
  | cons f fs ih => exact aligned_advance ih f id

/-- Full-key ANN is preserved whenever the static fork groups of the
    input admit a common left/right decoder, throughout arbitrary histories. -/
theorem keeps_ann (read : List Addr → Bool) (valid : ∀ i q, input r i = some q → Decodes read q)
    (ann : compareRequests r p n = true) : oracle r p n = true := by
  have coe {d q} (h : Aligned read d q) : q = d.map (project read) := by cases h <;> rfl
  have eq (i) : atFan r i = (FrontCopyFanHistory.requestAt r i).map (project read) :=
    coe (aligned_history valid r.past i)
  unfold compareRequests FrontCopyFanHistory.keyAt at ann
  rw [oracle,eq,eq]
  cases hp : FrontCopyFanHistory.requestAt r p <;> cases hn : FrontCopyFanHistory.requestAt r n <;>
    simp [hp,hn] at ann
  simp [decision,project,ann.1,ann.2]

open Compiler.BinderUsePartition (Tree layout)
open Compiler.CompiledForks (Origin rootLookup)

private inductive Arm (key : α → Addr) : Tree α → Bool → List Addr → Prop
  | left : Arm key (.fork idx l r) false (l.uses.map key)
  | right : Arm key (.fork idx l r) true (r.uses.map key)
  | inLeft : Arm key l b xs → Arm key (.fork idx l r) b xs
  | inRight : Arm key r b xs → Arm key (.fork idx l r) b xs

private theorem arms_of_find (key : α → Addr) {t : Tree α}
    (hit : t.find i = some (l,r)) :
    Arm key t false (l.uses.map key) ∧ Arm key t true (r.uses.map key) := by
  induction t with
  | erase => cases hit
  | leaf => cases hit
  | fork n a b ha hb =>
    by_cases eq : n = i
    · simp only [Tree.find,if_pos eq,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨.left,.right⟩
    · simp only [Tree.find,if_neg eq] at hit
      cases found : a.find i with
      | none =>
        obtain ⟨x,y⟩ := hb (by simpa [found] using hit)
        exact ⟨.inRight x,.inRight y⟩
      | some u =>
        obtain rfl : u = (l,r) := by simpa [found] using hit
        obtain ⟨x,y⟩ := ha found
        exact ⟨.inLeft x,.inLeft y⟩

private theorem arm_facts (arm : Arm key t b xs) (bal : t.Balanced) :
    0 < xs.length ∧ xs.length < t.uses.length ∧ xs ⊆ t.uses.map key := by
  induction arm with
  | left | right =>
    have l := bal.1
    have r := bal.2.1
    simp only [Tree.uses,List.length_map,List.length_append,List.map_append]
    exact ⟨by omega,by omega,by simp⟩
  | inLeft _ ih =>
    obtain ⟨pos,lt,sub⟩ := ih bal.2.2.2.1
    simp only [Tree.uses,List.length_append,List.map_append]
    exact ⟨pos,by omega,fun x hx => List.mem_append_left _ (sub hx)⟩
  | inRight _ ih =>
    obtain ⟨pos,lt,sub⟩ := ih bal.2.2.2.2
    simp only [Tree.uses,List.length_append,List.map_append]
    exact ⟨pos,by omega,fun x hx => List.mem_append_right _ (sub hx)⟩

/-- In a fixed binder tree, a nonempty branch group determines its side.
    Its first use selects the subtree, and its length identifies the root arm. -/
private def treeSide (key : α → Addr) : Tree α → Addr → Nat → Bool
  | .fork _ l r,x,k =>
    if x ∈ l.uses.map key then
      if k = l.uses.length then false else treeSide key l x k
    else
      if k = r.uses.length then true else treeSide key r x k
  | _,_,_ => false

private theorem treeSide_eq (arm : Arm key t b xs) (bal : t.Balanced)
    (distinct : (t.uses.map key).Nodup) (hx : x ∈ xs) :
    treeSide key t x xs.length = b := by
  induction arm with
  | left => simp [treeSide,hx]
  | right =>
    rw [Tree.uses,List.map_append,List.nodup_append] at distinct
    have away := fun h => distinct.2.2 _ h _ hx rfl
    rw [treeSide,if_neg away,List.length_map,if_pos rfl]
  | inLeft arm ih =>
    rw [Tree.uses,List.map_append,List.nodup_append] at distinct
    obtain ⟨_,lt,sub⟩ := arm_facts arm bal.2.2.2.1
    simpa only [treeSide,if_pos (sub hx),if_neg (Nat.ne_of_lt lt)] using ih bal.2.2.2.1 distinct.1 hx
  | inRight arm ih =>
    rw [Tree.uses,List.map_append,List.nodup_append] at distinct
    obtain ⟨_,lt,sub⟩ := arm_facts arm bal.2.2.2.2
    have away := fun h => distinct.2.2 _ h _ (sub hx) rfl
    simpa only [treeSide,if_neg away,if_neg (Nat.ne_of_lt lt)] using ih bal.2.2.2.2 distinct.2.1 hx

private theorem layout_separate (b : Term) (A path sink s start)
    (one : (layout start (Compiler.useLocations A path sink s 0 b)).find i = some (l,r))
    (two : (layout start (Compiler.useLocations A path sink s 0 b)).find j = some (l',r')) :
    l.uses.map Prod.fst ≠ r'.uses.map Prod.fst := by
  obtain ⟨leaves,bal,_⟩ := Compiler.BinderUsePartition.layout_spec start (Compiler.useLocations A path sink s 0 b)
  have distinct := Compiler.location_paths_nodup b A path sink s 0
  rw [← leaves] at distinct
  have left := (arms_of_find Prod.fst one).1
  have right := (arms_of_find Prod.fst two).2
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (arm_facts left bal).1
  intro eq
  have f := treeSide_eq left bal distinct hx
  have g := treeSide_eq right bal distinct (eq ▸ hx)
  rw [eq,g] at f
  contradiction

/-- Equal owner addresses put both searches in the same binder layout. -/
private theorem lookup_separate (t : Term)
    (first : Compiler.CompiledForks.lookup A i path sink s t = some d)
    (second : Compiler.CompiledForks.lookup A j path sink s t = some e)
    (owner : d.owner = e.owner) :
    d.left.uses.map Prod.fst ≠ e.right.uses.map Prod.fst := by
  induction t generalizing d e path sink s with
  | var => contradiction
  | lam b ih =>
    simp only [Compiler.CompiledForks.lookup] at first second
    split at first <;> split at second
    · obtain ⟨⟨_,_⟩,h,rfl⟩ := Option.map_eq_some_iff.mp first
      obtain ⟨⟨_,_⟩,k,rfl⟩ := Option.map_eq_some_iff.mp second
      exact layout_separate b _ _ _ _ _ h k
    · obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp first
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp second
      cases owner
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp first
      obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp second
      cases owner
    · obtain ⟨one,h,rfl⟩ := Option.map_eq_some_iff.mp first
      obtain ⟨two,k,rfl⟩ := Option.map_eq_some_iff.mp second
      exact ih (d := one) (e := two) h k (List.cons.inj owner).2
  | app f a hf ha =>
    simp only [Compiler.CompiledForks.lookup] at first second
    cases mode : A path <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at first second <;>
      split at first <;> split at second <;>
      obtain ⟨one,h,rfl⟩ := Option.map_eq_some_iff.mp first <;>
      obtain ⟨two,k,rfl⟩ := Option.map_eq_some_iff.mp second <;>
      first | exact hf (d := one) (e := two) h k (List.cons.inj owner).2 |
        exact ha (d := one) (e := two) h k (List.cons.inj owner).2 | cases owner

/-- Across all forks in one compilation, an entire left use group can
    never be a right use group, even at an interior fork of the same binder. -/
theorem static_separation {A : Placement} {t : Term}
    (first : SourceForkRequests.lookup A t i = some p) (second : SourceForkRequests.lookup A t j = some n) :
    p.left ≠ n.right := by
  intro eq
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (SourceForkRequests.truth first).nonemptyLeft
  have own := (SourceForkRequests.truth first).lexical x (List.mem_append_left _ hx)
  have own' := (SourceForkRequests.truth second).lexical x (List.mem_append_right _ (eq ▸ hx))
  obtain ⟨d,h,_,po,pl,_,_⟩ := SourceForkRequests.lookup_spec first
  obtain ⟨e,k,_,no,_,nr,_⟩ := SourceForkRequests.lookup_spec second
  have same : d.owner = e.owner := po.symm.trans ((Option.some.inj (own.symm.trans own')).trans no)
  have sep := lookup_separate t h k same
  apply sep
  rw [pl,nr] at eq
  let relative (use : Addr) := use.drop (d.owner.length + 1)
  have undo (u : Addr) : relative (d.owner ++ .body :: u) = u := by simp [relative,List.drop_append]
  simpa only [SourceForkRequests.absolute,←same,List.map_map,Function.comp_def,undo] using congrArg (List.map relative) eq

/-- Positive full-key decisions survive the branch-bit compression at
    every reachable state of every closed input, under any native schedule. -/
theorem keeps_ann_reachable (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (ann : compareRequests r p n = true) : oracle r p n = true := by
  classical
  let read (xs : List Addr) := decide (∃ j q, SourceForkRequests.lookup A t j = some q ∧ q.right = xs)
  apply keeps_ann read _ ann
  intro i q hit
  rw [input,SourcePlacementRecovery.fork_of_steps closed pre] at hit
  change SourceForkRequests.lookup A t i = some q at hit
  constructor
  · apply decide_eq_false
    rintro ⟨j,u,got,eq⟩
    exact static_separation hit got eq.symm
  · exact decide_eq_true ⟨i,q,hit,rfl⟩

abbrev source : Term := .app (.lam (.app (.var 0) (.lam (.var 1)))) ReferenceExamples.dupTerm
abbrev initial := refInit allLAPP source
def endpoint := Nat.repeat (ReferenceDriver.tick compareRequests) 31 initial
def frames := endpoint.past.reverse

theorem full_trace : Trace (RefFire compareRequests) frames initial endpoint := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 31 initial
  obtain ⟨fs,tr,_⟩ := pre.labels
  have eq : frames = fs := by
    simpa only [initial,refInit,List.append_nil,List.reverse_reverse] using
      congrArg List.reverse (FixedReference.past_of_trace tr)
  exact eq ▸ tr

set_option maxRecDepth 100000 in
theorem frames_length : frames.length = 31 := by decide +kernel

set_option maxRecDepth 100000 in
theorem terminal : Terminal (RefStep oracle) endpoint :=
  (ReferenceCertificate.stopped_iff ..).mp (by decide +kernel)

private def lookup : SourcePrefixReplay.Lookup := fun r p n => some (oracle r p n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replay : Trace (RefFire oracle) frames initial endpoint := by
  apply (SourcePrefixReplay.accepts_iff (q := lookup) full_trace).mp _ oracle
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strict_trace : Trace (SourceReadMachine.Fires source) frames initial endpoint := by
  have closed : source.Closed := by simp [ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  apply (SourceReadMachine.trace_iff closed (.nil (s := initial))).mpr
  exact ⟨full_trace,1,by decide +kernel⟩

set_option maxRecDepth 100000 in
/-- The fourth contact is the first error of the syntax-position bit. -/
theorem contacts : (TraceSourceJoin.contacts [] frames).map (fun c =>
    (c.positive,c.negative,c.answer,LastCopyDecision.oracle c.state c.positive c.negative,
      oracle c.state c.positive c.negative)) =
    [(16,9,false,false,false),(27,20,true,true,true),(26,21,true,true,true),
     (32,25,false,true,false),(46,39,true,true,true),(45,40,true,true,true)] := by decide +kernel

end S8S10.PortOrigin.LastBranchDecision
