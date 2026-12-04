import S8S10.EagerBodySources
import S8S10.SourceSuffixWords

namespace S8S10.PortOrigin.CheckpointAncestorComposition

open Development (Mark Marked)
open Source (Addr)
open FiniteSourceHistory (Reach run initial)
open RepeatedSource (markAt)
open SourceMarkWords (code words)
open CheckpointCopyWords (fromWord)
open EagerBodySources (parents)

private theorem join (early : Reach s u) (late : Reach u v) : Reach s v := by
  induction early with
  | refl => exact late
  | cons h _ ih => exact .cons h (ih late)

private theorem word_inj {a b : Mark} (h : code a = code b) : a = b := by
  obtain ⟨p,xs⟩ := a
  obtain ⟨q,ys⟩ := b
  obtain ⟨rfl,e⟩ := List.append_inj' h (by simp)
  cases List.singleton_inj.mp e
  rfl

/-- The recovered ancestor occurs at the checkpoint. Its complete copy word
    is a suffix of the observed mark's word. -/
theorem ancestor_exists (before : Reach (initial t) s) (later : Reach s v)
    (atM : markAt v p = some m) :
    ∃ q a, markAt s q = some a ∧ fromWord s m = some a ∧ code a <:+ code m := by
  obtain ⟨parts,sites,nonempty,joined,_,named,read⟩ := SourceMarkWords.total before later atM
  cases last : sites.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp last
    subst sites
    have e : [] = parts := by simpa [SourceMarkWords.wordsAt] using read
    exact (nonempty e.symm).elim
  | some q =>
    obtain ⟨front,e⟩ := List.getLast?_eq_some_iff.mp last
    rw [e,SourceMarkWords.wordsAt,List.mapM_append] at read
    obtain ⟨heads,_,finalRead⟩ := Option.bind_eq_some_iff.mp read
    cases atQ : markAt s q with
    | none => simp [List.mapM_cons,atQ] at finalRead
    | some a =>
      have eq : heads ++ [code a] = parts := by simpa [List.mapM_cons,atQ] using finalRead
      refine ⟨q,a,atQ,by simp [fromWord,named,last,atQ],?_⟩
      rw [← joined,← eq]
      simp

/-- An actual endpoint has exactly one suffix word occurring at the chosen
    checkpoint, and this identifies the entire ancestor mark. -/
theorem ancestor_iff (before : Reach (initial t) s) (later : Reach s v)
    (atM : markAt v p = some m) :
    fromWord s m = some a ↔ code a ∈ words s ∧ code a <:+ code m := by
  obtain ⟨q,b,atQ,found,suf⟩ := ancestor_exists before later atM
  have here := SourceMarkWords.word_mem atQ
  constructor
  · intro h
    obtain rfl := Option.some.inj (found.symm.trans h)
    exact ⟨here,suf⟩
  · rintro ⟨mem,tail⟩
    have separated := SourceSuffixWords.reachable before
    have eq : code b = code a :=
      (List.suffix_or_suffix_of_suffix suf tail).elim
        (separated here mem) (fun h => (separated mem here h).symm)
    exact found.trans (congrArg some (word_inj eq))

/-- Inserting an intermediate checkpoint preserves the exact ancestor of
    any node in a finite source history. -/
theorem through (before : Reach (initial t) s) (early : Reach s u) (late : Reach u v)
    (atM : markAt v p = some m) :
    (fromWord u m).bind (fromWord s) = fromWord s m := by
  obtain ⟨q,b,atB,mid,sufB⟩ := ancestor_exists (join before early) late atM
  obtain ⟨r,a,atA,old,sufA⟩ := ancestor_exists before early atB
  have direct := (ancestor_iff before (join early late) atM).mpr
    ⟨SourceMarkWords.word_mem atA,sufA.trans sufB⟩
  simp [mid,old,direct]

/-- Each endpoint can be tracked independently even when they no longer
    form a lexical wire at an intermediate checkpoint. -/
theorem parents_through (before : Reach (initial t) s) (early : Reach s u) (late : Reach u v)
    (atX : markAt v p = some x) (atB : markAt v q = some b) :
    (parents u (x,b)).bind (parents s) = parents s (x,b) := by
  obtain ⟨_,_,_,hx,_⟩ := ancestor_exists (join before early) late atX
  obtain ⟨_,_,_,hb,_⟩ := ancestor_exists (join before early) late atB
  have xeq := through before early late atX
  have beq := through before early late atB
  simp [hx] at xeq
  simp [hb] at beq
  simp [parents,hx,hb,xeq,beq]

/-- Apply composition to a genuine current variable and its lexical binder. -/
theorem wire_through (before : Reach (initial t) s) (early : Reach s u) (late : Reach u v)
    (wire : VariablePortReference.owner v x = some b) :
    (parents u (x,b)).bind (parents s) = parents s (x,b) := by
  obtain ⟨_,ran⟩ := (join (join before early) late).exists_run
  obtain ⟨_,_,atX,atB,_⟩ := (VariablePortReference.owner_iff ran).mp wire
  exact parents_through before early late atX atB

/-- Replaying the last suffix from its checkpoint and then reading the
    earlier word gives the same mark as replaying the full suffix. The
    equation also covers addresses missing from the final snapshot. -/
theorem replay_through (setup : run (initial t) pre = some s)
    (early : run s first = some u) (late : run u second = some v) (p : Addr) :
    (CheckpointPortDescendants.ancestor u second p).bind (fromWord s) =
      CheckpointPortDescendants.ancestor s (first ++ second) p := by
  have startU : run (initial t) (pre ++ first) = some u := by simp [FiniteSourceHistory.run_append,setup,early]
  have finish : run s (first ++ second) = some v := by simp [FiniteSourceHistory.run_append,early,late]
  rw [← CheckpointCopyWords.at_position startU late,← CheckpointCopyWords.at_position setup finish]
  cases atM : markAt v p with
  | none => rfl
  | some m =>
    exact through (FiniteSourceHistory.reach_of_run setup)
      (FiniteSourceHistory.reach_of_run early) (FiniteSourceHistory.reach_of_run late) atM

/-- Intermediate source snapshots in chronological order. Adjacent snapshots
    may be separated by an arbitrary finite sequence of beta steps. -/
inductive Chain : Marked → List Marked → Marked → Prop
  | done (last : Reach s v) : Chain s [] v
  | cons (first : Reach s u) (rest : Chain u us v) : Chain s (u :: us) v

theorem Chain.reach (h : Chain s us v) : Reach s v := by
  induction h with
  | done last => exact last
  | cons first _ ih => exact join first ih

/-- Read a mark, or a pair of marks, backwards through the checkpoints. -/
def retrace (read : Marked → α → Option α) (s : Marked) : List Marked → α → Option α
  | [], a => read s a
  | u :: us, a => (retrace read u us a).bind (read s)

/-- Retaining or dropping every intermediate checkpoint gives the same
    complete ancestor mark. -/
theorem chain_mark (before : Reach (initial t) s) (history : Chain s us v)
    (atM : markAt v p = some m) :
    retrace fromWord s us m = fromWord s m := by
  induction history with
  | done => rfl
  | cons first rest ih =>
    rw [retrace,ih (join before first) atM]
    exact through before first rest.reach atM

theorem chain_parents (before : Reach (initial t) s) (history : Chain s us v)
    (atX : markAt v p = some x) (atB : markAt v q = some b) :
    retrace parents s us (x,b) = parents s (x,b) := by
  induction history with
  | done => rfl
  | cons first rest ih =>
    rw [retrace,ih (join before first) atX atB]
    exact parents_through before first rest.reach atX atB

theorem chain_wire (before : Reach (initial t) s) (history : Chain s us v)
    (wire : VariablePortReference.owner v x = some b) :
    retrace parents s us (x,b) = parents s (x,b) := by
  obtain ⟨_,ran⟩ := (join before history.reach).exists_run
  obtain ⟨_,_,atX,atB,_⟩ := (VariablePortReference.owner_iff ran).mp wire
  exact chain_parents before history atX atB

end S8S10.PortOrigin.CheckpointAncestorComposition



