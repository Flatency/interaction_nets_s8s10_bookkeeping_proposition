import S8S10.LampingPrefixObservation

namespace S8S10.PortOrigin.LampingPrefixSearch

open Lamping
open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (run step initial redexAddresses)
open LampingProjection (direction address)
open LampingProducerPorts (movingBinder binderEvent)
open LampingJoinedPorts (events)
open SourceMarkWords (Word code words decode)

def requests (g : Net Tag) (key : ProducerBindingTransport.Key) : Option (List Word) := do
  let left ← movingBinder g key.1
  match ← DynamicBinderPorts.decode g key.2 with
  | .fork _ => return [code left]
  | .moving q => return [code left,code q.owner]
  | _ => none

private theorem binder_word (hit : binderEvent s m = some (p,u)) : code m ∈ words s := by
  obtain ⟨x,read,eq⟩ := Option.map_eq_some_iff.mp (LampingProducerPorts.binderEvent_source hit).1
  exact eq ▸ SourceMarkWords.word_mem read

theorem event_words (hit : events g s key = some pair) :
    ∃ needed, requests g key = some needed ∧ ∀ w ∈ needed, w ∈ words s := by
  obtain ⟨⟨p,u⟩,pos,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨m,name,owner⟩ := Option.bind_eq_some_iff.mp pos
  obtain ⟨label,shape,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases label with
  | fork f => exact ⟨[code m],by simp [requests,name,shape],by simpa using binder_word owner⟩
  | moving req =>
    obtain ⟨⟨q,z⟩,other,_⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨[code m,code req.owner],by simp [requests,name,shape],by simp [binder_word owner,binder_word other]⟩
  | _ => contradiction

private def viable (s : Marked) (needed : List Word) := needed.all fun w => (SourceMarkWords.decode s w).isSome

private theorem viable_of_later (free : SourceMarkWords.Free (words s)) (later : FiniteSourceHistory.Reach s u)
    (present : ∀ w ∈ needed, w ∈ words u) : viable s needed = true := by
  apply List.all_eq_true.mpr
  intro w mem
  obtain ⟨parts,_,allowed,eq⟩ := SourceMarkWords.factors later (present _ mem)
  exact Option.isSome_iff_exists.mpr ⟨parts,eq ▸ SourceMarkWords.decode_flatten free allowed⟩

/-- Stop a branch as soon as a producer's word cannot be assembled from
    any future substitution. Exhausting fuel at a viable nonterminal
    state fails the certificate. -/
def audit (needed : List Word) (accept : List Lambda.Path → Marked → Bool) :
    Nat → List Lambda.Path → Marked → Bool
  | 0, prior, s => !viable s needed || (accept prior s && (redexAddresses s).isEmpty)
  | k+1, prior, s => !viable s needed || (accept prior s && (redexAddresses s).all fun p =>
      (step s p).any fun u => audit needed accept k (prior ++ [p.map direction]) u)

private theorem audit_sound (checked : audit needed accept fuel prior s = true)
    (free : SourceMarkWords.Free (words s)) (ran : run s moves = some u) (present : ∀ w ∈ needed, w ∈ words u) :
    accept (prior ++ moves.map (List.map direction)) u = true := by
  induction fuel generalizing s moves prior with
  | zero =>
    simp only [audit,viable_of_later free (FiniteSourceHistory.reach_of_run ran) present,Bool.not_true,
      Bool.false_or,Bool.and_eq_true,List.isEmpty_iff] at checked
    cases moves with
    | nil => cases ran; simpa using checked.1
    | cons p ps =>
      obtain ⟨_,head,_⟩ := Option.bind_eq_some_iff.mp ran
      have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,head⟩
      simp [checked.2] at mem
  | succ k ih =>
    simp only [audit,viable_of_later free (FiniteSourceHistory.reach_of_run ran) present,Bool.not_true,
      Bool.false_or,Bool.and_eq_true,List.all_eq_true] at checked
    cases moves with
    | nil => cases ran; simpa using checked.1
    | cons p ps =>
      obtain ⟨v,head,rest⟩ := Option.bind_eq_some_iff.mp ran
      have sub := checked.2 p (FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,head⟩)
      simp only [head,Option.any_some] at sub
      simpa using ih sub (SourceMarkWords.preserves (.cons head (.refl _)) free) rest

theorem roundtrip (p : Lambda.Path) : (address p).map direction = p := by
  induction p with
  | nil => rfl
  | cons s ss ih => cases s <;> exact congrArg (_ :: ·) ih

theorem from_state {start : Marked} (owners : requests g key = some needed) (free : SourceMarkWords.Free (words start))
    (checked : audit needed accept fuel [] start = true)
    (ran : run start (ps.map address) = some s) (hit : events g s key = some pair) :
    accept ps s = true := by
  obtain ⟨req,found,mem⟩ := event_words hit
  cases Option.some.inj (owners.symm.trans found)
  simpa [List.map_map,Function.comp_def,roundtrip] using audit_sound checked free ran mem

theorem all_prefixes (owners : requests g key = some needed)
    (checked : audit needed accept fuel [] (initial t) = true)
    (ran : run (initial t) (ps.map address) = some s) (hit : events g s key = some pair) :
    accept ps s = true := from_state owners (SourceMarkWords.initial_free t) checked ran hit

/-- With no pruning words a successful audit covers every finite source run. -/
theorem all_runs (checked : audit [] accept fuel [] (initial t) = true)
    (ran : run (initial t) (ps.map address) = some s) : accept ps s = true := by
  simpa [List.map_map,Function.comp_def,roundtrip] using
    audit_sound checked (SourceMarkWords.initial_free t) ran (by simp)

end S8S10.PortOrigin.LampingPrefixSearch
