import S8S10.CheckpointCopySites
import S8S10.SourceMarkSubstitution

namespace S8S10.PortOrigin.CheckpointCopyWords

open Development (Mark Marked)
open Source (Addr)
open FiniteSourceHistory (run initial)
open RepeatedSource (markAt)
open SourceMarkWords (code words origins address? decode)
open SourceMarkSubstitution (expand lift)
open CompiledForkBeta (stamp)

private def env (s : Marked) (q : Addr) := (markAt s q).getD ⟨q,[]⟩

private theorem root (f : Addr → Mark) (p : Addr) (s : Marked)
    (hs : ∀ q m, markAt s q = some m → f (p ++ q) = m) {m} (h : markAt s [] = some m) :
    expand f ⟨p,[]⟩ = m := by simpa [expand] using hs [] m h

private theorem restore_at (s : Marked) (p : Addr) (f : Addr → Mark)
    (hs : ∀ q m, markAt s q = some m → f (p ++ q) = m) : lift f (stamp p s.erase) = s := by
  induction s generalizing p with
  | var => exact congrArg (Marked.var · _) (root f p _ hs rfl)
  | lam m b ih =>
    change Marked.lam _ _ = _
    exact congr (congrArg Marked.lam (root f p _ hs rfl)) (ih (p ++ [.body]) (fun q n h => by
      simpa using hs (.body :: q) n h))
  | app m a b ih ij =>
    change Marked.app _ _ _ = _
    exact congr (congr (congrArg Marked.app (root f p _ hs rfl)) (ih (p ++ [.fn]) (fun q n h => by
      simpa using hs (.fn :: q) n h))) (ij (p ++ [.arg]) (fun q n h => by simpa using hs (.arg :: q) n h))

private theorem restore (s : Marked) : lift (env s) (initial s.erase) = s := by
  have st := CompiledForkBeta.initial_subtree s.erase []
  have named : initial s.erase = stamp [] s.erase := by simpa [RepeatedLocalHistory.subtree,Source.subtermAt] using st
  rw [named]
  exact restore_at s [] _ (fun q m h => by simp [env,h])

private theorem lookup_term {s : Marked} (read : markAt s p = some m) : ∃ v, Source.subtermAt s.erase p = some v := by
  induction p generalizing s with
  | nil => cases s <;> exact ⟨_,rfl⟩
  | cons d p ih => cases s <;> cases d <;> first | cases read | exact ih read

private theorem lookup_mark (s : Marked) (h : Source.subtermAt s.erase p = some v) : ∃ m, markAt s p = some m := by
  induction p generalizing s with
  | nil => cases s <;> exact ⟨_,rfl⟩
  | cons d p ih => cases s <;> cases d <;> first | cases h | exact ih _ h

private theorem letters (go : run (initial s.erase) xs = some image) (atY : markAt image p = some y)
    (hq : q ∈ code y) : ∃ m, markAt s q = some m := by
  obtain ⟨parts,_,mem,e⟩ := SourceMarkWords.factors (FiniteSourceHistory.reach_of_run go) (SourceMarkWords.word_mem atY)
  obtain ⟨word,part,letter⟩ := List.mem_flatten.mp (e.symm ▸ hq)
  obtain ⟨a,b,atB,rfl⟩ := SourceMarkWords.exists_read_of_mem (mem _ part)
  obtain ⟨v,located⟩ := lookup_term atB
  rw [FiniteSourceHistory.initial_erase] at located
  cases Option.some.inj (atB.symm.trans (SourceVariableHistory.at_source located))
  have same : q = a := by simpa [code] using letter
  exact same.symm ▸ lookup_mark s located

/-- The complete sequence of checkpoint positions can be recovered from the
    endpoint's actual mark. Each atom of the relatively stamped execution is
    interpreted as the entire earlier copy word, including its own history. -/
theorem coordinates (start : run (initial t) pre = some s) (ran : run s xs = some u)
    (go : run (initial s.erase) xs = some image) (cur : markAt u p = some m) :
    ∃ y, markAt image p = some y ∧ origins s (code m) = some (code y) := by
  have replay := SourceMarkSubstitution.run_eq (env s) (initial s.erase) xs
  rw [restore,ran,go] at replay
  rw [Option.some.inj replay,SourceMarkSubstitution.at_path] at cur
  obtain ⟨y,atY,rfl⟩ := Option.map_eq_some_iff.mp cur
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run start) (SourceMarkWords.initial_free _)
  let wordAt := fun a => code (env s a)
  have valid (a) (h : a ∈ code y) : markAt s a = some (env s a) := by
    obtain ⟨b,atB⟩ := letters go atY h
    simp [env,atB]
  have allowed : ∀ w ∈ (code y).map wordAt, w ∈ words s := by
    rintro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact SourceMarkWords.word_mem (valid _ ha)
  have nested : ((code y).map wordAt).flatten = code (expand (env s) y) := by
    rw [SourceMarkSubstitution.word]; rfl
  have dec := SourceMarkWords.decode_flatten free allowed
  rw [nested] at dec
  have scan (ps : List Addr) (hs : ∀ a ∈ ps, markAt s a = some (env s a)) :
      (ps.map wordAt).mapM (address? s) = some ps := by
    induction ps with
    | nil => rfl
    | cons a ps ih =>
      have here : address? s (wordAt a) = some a := SourceMarkWords.address_of_read free (hs _ (.head _))
      simp [List.mapM_cons,here,ih (fun q h => hs _ (.tail _ h))]
  exact ⟨y,atY,by simp [origins,dec,scan _ valid]⟩

def fromWord (s : Marked) (m : Mark) := do
  let ps ← origins s (code m)
  markAt s (← ps.getLast?)

/-- On any reachable node this proof-side lookup needs just the earlier
    snapshot and the current copy word. The finite suffix need not be replayed. -/
theorem same_ancestor (start : run (initial t) pre = some s) (ran : run s xs = some u)
    (cur : markAt u p = some m) : fromWord s m = CheckpointPortDescendants.ancestor s xs p := by
  obtain ⟨image,go,_⟩ := CheckpointPortDescendants.replay ran
  obtain ⟨y,atY,e⟩ := coordinates start ran go cur
  unfold fromWord
  rw [e]
  simp [code,CheckpointPortDescendants.ancestor,go,LampingResidualOrigins.parent,
    LampingResidualOrigins.originAt,atY]
  cases markAt s y.origin <;> rfl

theorem at_position (start : run (initial t) pre = some s) (ran : run s xs = some u) (p : Addr) :
    (markAt u p).bind (fromWord s) = CheckpointPortDescendants.ancestor s xs p := by
  cases cur : markAt u p with
  | some m => exact same_ancestor start ran cur
  | none =>
    obtain ⟨image,go,_⟩ := CheckpointPortDescendants.replay ran
    have lift_ := SourceMarkSubstitution.run_eq (env s) (initial s.erase) xs
    rw [restore,ran,go] at lift_
    rw [Option.some.inj lift_,SourceMarkSubstitution.at_path] at cur
    cases h : markAt image p with
    | none => simp [CheckpointPortDescendants.ancestor,go,LampingResidualOrigins.parent,LampingResidualOrigins.originAt,h]
    | some y => simp [h] at cur

def inputs (s u : Marked) (c : Addr) : Option RepeatedRecognition.CopyKey := do
  return ⟨← (markAt u (c ++ [.arg])).bind (fromWord s),← (markAt u (c ++ [.fn])).bind (fromWord s)⟩

def cutsFromWords (s u : Marked) (key : RepeatedRecognition.CopyKey) :=
  (FiniteSourceHistory.redexAddresses (initial u.erase)).filter (fun c => inputs s u c == some key)

/-- No suffix is input to the word-based candidate search. It returns
    exactly the same list on any finite legal suffix reaching this marking. -/
theorem cuts_eq (start : run (initial t) pre = some s) (ran : run s xs = some u) :
    CheckpointCopySites.cuts s xs key = some (cutsFromWords s u key) := by
  obtain ⟨image,go,eq⟩ := CheckpointPortDescendants.replay ran
  have atC (c : Addr) : inputs s u c = CheckpointCopySites.operands s image c := by
    simp only [inputs,at_position start ran,CheckpointPortDescendants.ancestor,go,CheckpointCopySites.operands,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases LampingResidualOrigins.parent s image (c ++ [.arg]) <;>
      cases LampingResidualOrigins.parent s image (c ++ [.fn]) <;> rfl
  simp [CheckpointCopySites.cuts,cutsFromWords,go,eq,atC]

end S8S10.PortOrigin.CheckpointCopyWords
