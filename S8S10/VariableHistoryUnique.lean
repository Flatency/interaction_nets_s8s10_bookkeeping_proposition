import S8S10.VariableHistorySeed
import S8S10.VariableHistoryWindows

namespace S8S10.PortOrigin.VariableHistoryUnique

open Source (Addr)
open Development (Mark Marked)
open SourceMarkWords (code words)
open VariableHistorySearch (State Valid walk advance vars births)
open VariableCopyBirth (Var From)
open SourceVariableHistory (History Realized)
open FiniteSourceHistory (step initial)

private theorem code_inj {x y : Mark} (eq : code x = code y) : x = y := by
  obtain ⟨p,a⟩ := x
  obtain ⟨q,b⟩ := y
  change a ++ [p] = b ++ [q] at eq
  obtain ⟨rfl,last⟩ := List.append_inj' eq (by simp)
  cases List.singleton_inj.mp last; rfl

private theorem inserted (m y : Mark) : code (Lineage.inserted m y) = code m ++ code y := by
  simp [code,Lineage.inserted,List.append_assoc]

private theorem use_mem (b : From s c m y) : code m ∈ words s := by
  obtain ⟨_,_,_,_,p,_,_,red,_,read,_,_⟩ := b
  exact SourceMarkWords.word_mem ((DynamicBinderPorts.under red (.fn :: .body :: p)).trans read)

private theorem born_disjoint (v : Valid t xs q) (ct : t.Closed) (old : h ∈ q.histories x)
    (b : From q.term c m y) : Lineage.inserted m y ≠ x := by
  obtain ⟨real,atX⟩ := v.sound _ _ old
  obtain ⟨_,_,bound⟩ := real.sound ct
  rw [atX] at bound
  obtain ⟨_,_,atVar,_,_⟩ := (VariablePortReference.owner_iff v.ran).mp bound
  have safe := SurvivingMarkedWires.safe_here (SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run v.ran)
    (SourceMarkWords.initial_free t)) (SourceMarkWords.word_mem atVar)
  exact fun eq => safe _ (use_mem b) _ (by simp [code]) ((inserted m y).symm.trans (congrArg code eq))

/-- The source snapshot before the beta has prefix-free node names.
    It fixes where the use's word ends and the original variable begins. -/
private theorem factor (v : Valid t xs q) (one : From q.term c m y) (two : From q.term c n z)
    (equal : Lineage.inserted m y = Lineage.inserted n z) : m = n ∧ y = z := by
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run v.ran) (SourceMarkWords.initial_free t)
  have eq := (inserted m y).symm.trans ((congrArg code equal).trans (inserted n z))
  have left : code m <+: code n ++ code z := eq ▸ List.prefix_append _ _
  have right := List.prefix_append (code n) (code z)
  have same : code m = code n := (List.prefix_or_prefix_of_prefix left right).elim
    (SourceMarkWords.comparable_eq free (use_mem one) (use_mem two))
    (fun h => (SourceMarkWords.comparable_eq free (use_mem two) (use_mem one) h).symm)
  exact ⟨code_inj same,code_inj (List.append_cancel_left (same ▸ eq))⟩

private theorem at_step (mem : h ∈ (advance q c s).histories x) :
    h ∈ q.histories x ∨ ∃ m y old, From q.term c m y ∧ Lineage.inserted m y = x ∧ old ∈ q.histories y ∧ h = .copy m old := by
  rcases List.mem_append.mp mem with kept | born
  · split at kept <;> first | exact .inl kept | cases kept
  · obtain ⟨⟨m,y⟩,source,born⟩ := List.mem_flatMap.mp born
    dsimp only at born
    split at born
    next eq =>
      obtain ⟨o,prior,rfl⟩ := List.mem_map.mp born
      exact .inr ⟨m,y,o,VariableHistorySearch.mem_births.mp source,eq,prior,rfl⟩
    next => cases born

def Unambiguous (q : State) := ∀ x h l, h ∈ q.histories x → l ∈ q.histories x → h = l

private theorem more (ct : t.Closed) (v : Valid t xs q) (unique : Unambiguous q) :
    Unambiguous (advance q c s) := by
  intro x a b ha hb
  rcases at_step ha with old | ⟨m,y,h,made,eq,mem,rfl⟩
  · rcases at_step hb with prior | ⟨n,z,l,birth,eq,_,_⟩
    · exact unique _ _ _ old prior
    · exact False.elim (born_disjoint v ct old birth eq)
  · rcases at_step hb with prior | ⟨n,z,l,birth,same,prev,rfl⟩
    · exact False.elim (born_disjoint v ct prior made eq)
    · obtain ⟨rfl,rfl⟩ := factor v made birth (eq.trans same.symm)
      exact congrArg (History.copy _) (unique _ _ _ mem prev)

private theorem start_unique (t : Term) : Unambiguous (VariableHistorySearch.start t) := by
  intro x h l one two
  change h ∈ (if _ then _ else []) at one
  change l ∈ (if _ then _ else []) at two
  split at one <;> simp_all

theorem unambiguous (ct : t.Closed) (go : walk (VariableHistorySearch.start t) xs = some u) : Unambiguous u := by
  have loop {ps ys : List Addr} {v} (valid : Valid t ps v) (cert : Unambiguous v) (rest : walk v ys = some u) : Unambiguous u := by
    induction ys generalizing ps v with
    | nil => exact (Option.some.inj rest) ▸ cert
    | cons c cs ih =>
      obtain ⟨s,fire,next⟩ := Option.bind_eq_some_iff.mp rest
      exact ih (VariableHistorySearch.at_next valid fire) (more ct valid cert) next
  exact loop (VariableHistorySearch.at_start t) (start_unique t) go

private theorem snoc (go : walk q xs = some v) (fire : step v.term c = some s) :
    walk q (xs ++ [c]) = some (advance v c s) := by
  induction xs generalizing q with
  | nil => cases Option.some.inj go; simp [walk,fire]
  | cons d ds ih =>
    obtain ⟨w,first,rest⟩ := Option.bind_eq_some_iff.mp go
    simpa [walk,first] using ih rest

theorem enumerated (r : Realized t xs s h) :
    ∃ v, walk (VariableHistorySearch.start t) xs = some v ∧ v.term = s ∧ h ∈ v.histories h.variable := by
  induction r with
  | source leaf => exact ⟨_,rfl,rfl,by simp [VariableHistorySearch.start,History.variable,leaf]⟩
  | keep prior fire still ih =>
    obtain ⟨v,go,rfl,mem⟩ := ih
    exact ⟨_,snoc go fire,rfl,List.mem_append_left _ (by simpa [VariableHistorySearch.mem_vars.mpr still] using mem)⟩
  | copy prior fire birth ih =>
    obtain ⟨v,go,rfl,mem⟩ := ih
    refine ⟨_,snoc go fire,rfl,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,VariableHistorySearch.mem_births.mpr birth,?_⟩)⟩
    simp [History.variable,mem]

/-- There is exactly one nested variable-copy history in a fixed legal
    script for a surviving mark. Histories are not equated across scripts. -/
theorem unique (ct : t.Closed) (a : Realized t xs s h) (b : Realized t xs s l)
    (eq : h.variable = l.variable) : h = l := by
  obtain ⟨v,go,_,one⟩ := enumerated a
  obtain ⟨w,alt,_,two⟩ := enumerated b
  cases Option.some.inj (alt.symm.trans go)
  exact unambiguous ct go _ _ _ one (eq ▸ two)

end S8S10.PortOrigin.VariableHistoryUnique
