import S8S10.LampingPortLevels

namespace S8S10.PortOrigin.LampingPortAgreement

open Lamping AG AG.Readback
open LampingPortLevels
open LampingBindingExperiment (FanTurn)
open LampingContactReadings (Table)
open LampingProjection (encode)
open Source (Addr)

private def firstAt (k : Nat) (path : Word) := path.find? (fun turn => level turn == k)

private def separatesFirst (paths : Bool → List Word) (k : Nat) : Bool :=
  [false,true].all fun arm => !(paths arm).isEmpty && (paths arm).all fun w =>
    decide (firstAt k w = some (.write k arm))

private theorem separatesFirst_iff : separatesFirst paths k = true ↔
    ∀ arm, paths arm ≠ [] ∧ ∀ w ∈ paths arm, firstAt k w = some (.write k arm) := by
  unfold separatesFirst
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq]
  exact ⟨fun h b => h b (by cases b <;> simp),fun h b _ => h b⟩

private def identifyFirst (paths : Bool → List Word) := identifyUsing paths (separatesFirst paths)

private theorem identifyFirst_iff : identifyFirst paths = some k ↔
    separatesFirst paths k = true ∧ ∀ n, separatesFirst paths n = true → n = k := by
  apply identifyUsing_iff
  intro n h
  obtain ⟨seen,read⟩ := separatesFirst_iff.mp h false
  exact ⟨seen,fun w m => List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some (read w m),rfl⟩⟩

private theorem first_of_single (h : w.filter (fun turn => level turn == k) = [.write k b]) :
    firstAt k w = some (.write k b) := by rw [firstAt,← List.head?_filter,h]; rfl

private theorem extend_first {p q : Word} (initialPart : p <+: q) (h : firstAt k p = some t) :
    firstAt k q = some t := by
  obtain ⟨tail,rfl⟩ := initialPart
  simp [firstAt,List.find?_append,show p.find? _ = some t from h]

private theorem strict_first (h : separates paths k = true) : separatesFirst paths k = true :=
  separatesFirst_iff.mpr fun b => ⟨(separated h b).1,fun w m => first_of_single ((separated h b).2 w m)⟩

variable {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
variable {g : Graph.Net signature N B W} {root : B}

/-- The binder selector is the strict single turn from the original reader.
    On the variable side identify the unique level whose *first* turn records
    the native arm on every sample. Later turns cannot hide a preceding write. -/
def readLevels (tree : OccurrenceData.Tree g) (xs : Table) : Option (Nat × Nat) := do
  let rows ← rowsAt tree xs
  return (← identify (positives rows), ← identifyFirst (negatives rows))

/-- Whenever the single-turn and the first-turn readers both resolve a pair,
    they report exactly the same two indices on that graph. -/
theorem agrees_with_strict {tree : OccurrenceData.Tree g}
    (strict : inferLevels tree xs = some (a,b)) (found : readLevels tree xs = some (i,j)) :
    (a,b) = (i,j) := by
  obtain ⟨rs,h,tail⟩ := Option.bind_eq_some_iff.mp strict
  obtain ⟨_,pos,rest⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,neg,e⟩ := Option.bind_eq_some_iff.mp rest
  cases e
  obtain ⟨rs',h',tail⟩ := Option.bind_eq_some_iff.mp found
  cases Option.some.inj (h.symm.trans h')
  obtain ⟨_,pos',rest⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,neg',e⟩ := Option.bind_eq_some_iff.mp rest
  cases e
  exact Prod.ext (Option.some.inj (pos.symm.trans pos'))
    ((identifyFirst_iff.mp neg').2 _ (strict_first (identify_iff.mp neg).1))

/-- Only actual listed bindings count. Both sides must independently have
    discriminating paths before the absence of a crossing yields an equality. -/
def Diagonal (xs : Table) : Prop :=
  ∀ x y ws, xs x y = some ws → ws ≠ [] → x = y

theorem occupied_on_each_arm {tree : OccurrenceData.Tree g} (found : readLevels tree xs = some (i,j)) (x : Bool) :
    ∃ y ws, xs x y = some ws ∧ ws ≠ [] := by
  obtain ⟨rs,ran,tail⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,pos,_⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,mem⟩ := List.exists_mem_of_ne_nil _ ((separated (identify_iff.mp pos).1 x).1)
  obtain ⟨⟨a,y,p,q⟩,row,word⟩ := List.mem_filterMap.mp mem
  dsimp only at word
  split at word
  · next eq =>
      cases beq_iff_eq.mp eq
      obtain ⟨ws,_,_,cell,wire,_⟩ := (row_iff ran).mp row
      exact ⟨y,ws,cell,List.ne_nil_of_mem wire⟩
  · contradiction

private theorem pos_member {rows : List (Bool × Bool × Word × Word)}
    (h : (x,y,p,q) ∈ rows) : p ∈ positives rows x := List.mem_filterMap.mpr ⟨_,h,by simp⟩

private theorem neg_member {rows : List (Bool × Bool × Word × Word)}
    (h : (x,y,p,q) ∈ rows) : q ∈ negatives rows y := List.mem_filterMap.mpr ⟨_,h,by simp⟩

/-- This equivalence uses the lexical prefix theorem on every actual wire.
    It does not require the variable and binder fan words to be identical. -/
theorem equal_iff_diagonal [DecidableEq N] [DecidableEq B] [DecidableEq W]
    (domain : ReadbackDomain g root) (matching : Matches g root (encode t))
    (found : readLevels (OccurrenceData.readbackTree domain) xs = some (i,j)) :
    i = j ↔ Diagonal xs := by
  obtain ⟨rows,ran,tail⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,pos,rest⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,neg,e⟩ := Option.bind_eq_some_iff.mp rest
  cases e
  have left := separated (identify_iff.mp pos).1
  have right := separatesFirst_iff.mp (identifyFirst_iff.mp neg).1
  have initialPart : ∀ x y p q, (x,y,p,q) ∈ rows → firstAt i q = some (.write i x) := by
    intro x y p q row
    obtain ⟨_,_,_,_,_,bound⟩ := (row_iff ran).mp row
    exact extend_first (binding_prefix domain matching bound) (first_of_single ((left x).2 p (pos_member row)))
  constructor
  · rintro rfl x y ws cell nonempty
    obtain ⟨⟨v,b⟩,wire⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨p,q,path⟩ := rowsAt_reads ran cell wire
    have row := (row_iff ran).mpr ⟨ws,v,b,cell,wire,path⟩
    exact (FanTurn.write.inj (Option.some.inj ((initialPart _ _ _ _ row).symm.trans ((right y).2 q (neg_member row))))).2
  · intro diagonal
    apply (identifyFirst_iff.mp neg).2
    apply separatesFirst_iff.mpr
    intro y
    refine ⟨(right y).1,?_⟩
    intro q present
    obtain ⟨⟨x,y',p,q'⟩,row,h⟩ := List.mem_filterMap.mp present
    dsimp only at h
    split at h
    · next same =>
        cases beq_iff_eq.mp same
        cases Option.some.inj h
        obtain ⟨ws,v,b,cell,wire,_⟩ := (row_iff ran).mp row
        exact diagonal x y ws cell (List.ne_nil_of_mem wire) ▸ initialPart _ _ _ _ row
    · contradiction

/-- A successful graph reading distinguishes two dynamic lambda occurrences
    and hence two occurrences of bound variables in the common reduct. Even
    duplicating an entry across cells cannot make a one-binder term pass. -/
theorem distinct_bindings [DecidableEq N] [DecidableEq B] [DecidableEq W]
    (domain : ReadbackDomain g root) (matching : Matches g root (encode t))
    (found : readLevels (OccurrenceData.readbackTree domain) xs = some (i,j)) :
    ∃ v₀ b₀ v₁ b₁, Source.binderAt t v₀ = some b₀ ∧ Source.binderAt t v₁ = some b₁ ∧
      b₀ ≠ b₁ ∧ v₀ ≠ v₁ := by
  obtain ⟨rs,ran,tail⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,pos,rest⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have sampleArm (x : Bool) : ∃ v b, ∃ parent : RootAccess g root, Source.binderAt t v = some b ∧
      accessWord g parent.val = b.map LampingProjection.direction ∧
      firstAt i (LampingBindingExperiment.turns g parent.val) = some (.write i x) := by
    obtain ⟨both,atEach⟩ := separated (identify_iff.mp pos).1 x
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ both
    obtain ⟨⟨a,c,p,q⟩,row,lookup⟩ := List.mem_filterMap.mp hw
    dsimp only at lookup
    split at lookup
    · next arm =>
        cases beq_iff_eq.mp arm
        cases Option.some.inj lookup
        obtain ⟨_,v,b,_,_,path⟩ := (row_iff ran).mp row
        obtain ⟨binding,parent,_,word,_,hp,_⟩ := (atBinding_iff domain matching).mp path
        exact ⟨v,b,parent,(LampingBindingCursor.binding_iff matching).mpr binding,word,
          hp ▸ first_of_single (atEach _ hw)⟩
    · contradiction
  obtain ⟨v,b,parent,h,pw,left⟩ := sampleArm false
  obtain ⟨v',b',other,h',pw',right⟩ := sampleArm true
  have different : b ≠ b' := by
    rintro rfl
    cases matching.accessWord_injective (pw.trans pw'.symm)
    simp_all
  exact ⟨v,b,v',b',h,h',different,fun eq => different (Option.some.inj ((eq ▸ h).symm.trans h'))⟩

end S8S10.PortOrigin.LampingPortAgreement
