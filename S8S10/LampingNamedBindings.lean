import S8S10.LampingOccurrenceNames
import S8S10.LampingReferencePaths

namespace S8S10.PortOrigin.LampingNamedBindings

open Lamping Lambda.Labelled
open Source (Addr binderAt subtermAt)
open LampingProjection (encode)
open LampingOccurrenceNames (atPath locate named roundtrip distinguishes)
open LampingContactReadings (Table)
open LampingReferencePaths (SourceView)

abbrev EdgeName := LampingOccurrenceNames.Name

/-- Follow the variable's edge word to its occurrence, look up its lexical
    owner in the reduct, and read that owner's edge word. -/
def owner (u : Term) (lab : LTerm) (v : EdgeName) : Option EdgeName := do
  let p ← locate lab v
  let b ← binderAt u p
  atPath lab b

theorem owner_iff (hist : History ps (initLabels (encode t)) lab)
    (variableName : atPath lab v = some a) (binderName : atPath lab b = some c) :
    owner u lab a = some c ↔ binderAt u v = some b := by
  cases h : binderAt u v with
  | none => simp [owner,(roundtrip hist).mp variableName,h]
  | some b' =>
    simp [owner,(roundtrip hist).mp variableName,h]
    exact ⟨fun read => distinguishes hist read binderName,fun eq => eq ▸ binderName⟩

def namePair (lab : LTerm) (e : Addr × Addr) : Option (EdgeName × EdgeName) := do
  return (← atPath lab e.1, ← atPath lab e.2)

theorem bound_named (hist : History ps (initLabels (encode t)) lab) (endAt : lab.erase = encode u)
    (bound : binderAt u v = some b) :
    ∃ a c, namePair lab (v,b) = some (a,c) ∧ owner u lab a = some c := by
  obtain ⟨body,q,split,lam,leaf⟩ := LexicalSubterm.binder_iff.mp bound
  have use : subtermAt u v = some (.var (q.count .body)) := by
    rw [split,LampingProjection.descend lam]
    exact leaf
  obtain ⟨a,va⟩ := named hist endAt use
  obtain ⟨c,bc⟩ := named hist endAt lam
  exact ⟨a,c,by simp [namePair,va,bc],(owner_iff hist va bc).mpr bound⟩

theorem owner_loop {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    {g : Graph.Net AG.signature N B W} {root : B} (matching : AG.Matches g root (encode u))
    (hist : History ps (initLabels (encode t)) lab) (va : atPath lab v = some a) (bc : atPath lab b = some c) :
    owner u lab a = some c ↔ ∃ es, LampingBindingCursor.LexicalLoop g root v b es :=
  (owner_iff hist va bc).trans (LampingBindingCursor.binding_iff matching)

theorem row_bound {t : Term} (ct : t.Closed) (view : SourceView t r p n xs u)
    (cell : xs x y = some ws) (mem : (v,b) ∈ ws) : binderAt u v = some b := by
  obtain ⟨g,_,matching⟩ := LampingReferencePaths.reachable ct view
  apply (LampingBindingCursor.binding_iff matching).mpr
  rcases view with pr | ⟨key,_,_,st,_,_,_,table,endAt⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,all⟩ := LampingContactAgreement.all_graphs pr
    exact ((all g.net (.inl ()) matching x y v b).mp ⟨ws,cell,mem⟩).1
  · exact ((LampingForkEndpoint.all_graphs (net := r.initialNet) (key := key) endAt matching).mp
      ⟨ws,table ▸ cell,mem⟩).1

/-- Traverse the whole cell. A missing word makes the conversion fail rather
    than silently dropping an edge. -/
def namedTable (lab : LTerm) (xs : Table) : LampingPrefixObservation.Cells (EdgeName × EdgeName) :=
  fun x y => (xs x y).bind fun ws => ws.mapM (namePair lab)

/-- Decode the two words independently, including for a proposed mismatched pair. -/
def decodePair (lab : LTerm) (w : EdgeName × EdgeName) : Option (Addr × Addr) := do
  return (← locate lab w.1, ← locate lab w.2)

private theorem map_cell (f : α → Option β) (g : β → Option α) (valid : β → Prop) (ws : List α)
    (total : ∀ e ∈ ws, ∃ w, f e = some w ∧ g w = some e ∧ valid w) :
    ∃ ns, ws.mapM f = some ns ∧ ns.mapM g = some ws ∧ ns.length = ws.length ∧ ∀ w ∈ ns, valid w := by
  induction ws with
  | nil => exact ⟨[],rfl,rfl,rfl,by simp⟩
  | cons e es ih =>
    obtain ⟨w,first,back,ok⟩ := total e (.head _)
    obtain ⟨ns,rest,rev,len,all⟩ := ih (fun k h => total k (.tail _ h))
    exact ⟨w :: ns,by simp [List.mapM_cons,first,rest],by simp [List.mapM_cons,back,rev],
      by simp [len],by simpa using And.intro ok all⟩

theorem cells {t : Term} (ct : t.Closed) (view : SourceView t r p n xs u)
    (hist : History ps (initLabels (encode t)) lab) (endAt : lab.erase = encode u)
    (cell : xs x y = some ws) :
    ∃ ns, namedTable lab xs x y = some ns ∧ ns.mapM (decodePair lab) = some ws ∧
      ns.length = ws.length ∧ ∀ w ∈ ns, owner u lab w.1 = some w.2 := by
  obtain ⟨ns,converted,back⟩ := map_cell (namePair lab) (decodePair lab)
    (fun w => owner u lab w.1 = some w.2) ws (by
      rintro ⟨v,b⟩ mem
      obtain ⟨a,c,read,ok⟩ := bound_named hist endAt (row_bound ct view cell mem)
      have parts : atPath lab v = some a ∧ atPath lab b = some c := by
        cases hv : atPath lab v <;> cases hb : atPath lab b <;> simp_all [namePair]
      exact ⟨(a,c),read,by simp [decodePair,(roundtrip hist).mp parts.1,(roundtrip hist).mp parts.2],ok⟩)
  exact ⟨ns,by simp [namedTable,cell,converted],back⟩

theorem choice {t : Term} (ct : t.Closed) (view : SourceView t r p n xs u)
    (hist : History ps (initLabels (encode t)) lab) (endAt : lab.erase = encode u) :
    BindingChoice.select (namedTable lab xs) = BindingChoice.select xs := by
  have flags (x y : Bool) : ((namedTable lab xs x y).isSome = (xs x y).isSome) ∧
      (BindingChoice.binding (namedTable lab xs) x y ↔ BindingChoice.binding xs x y) := by
    cases h : xs x y with
    | none => simp [BindingChoice.binding,namedTable,h]
    | some ws =>
      obtain ⟨ns,read,_,len,_⟩ := cells ct view hist endAt h
      cases ws <;> cases ns <;> simp_all [BindingChoice.binding]
  have eq : BindingChoice.binding (namedTable lab xs) = BindingChoice.binding xs :=
    funext fun x => funext fun y => propext (flags x y).2
  have each (d : Bool) : BindingChoice.select (namedTable lab xs) = some d ↔ BindingChoice.select xs = some d := by
    simp only [BindingChoice.select_eq_some_iff,fun x y => (flags x y).1,eq]
  cases h : BindingChoice.select xs with
  | some d => exact (each d).mpr h
  | none =>
    cases left : BindingChoice.select (namedTable lab xs) with
    | none => rfl
    | some d => cases h.symm.trans ((each d).mp left)

/-- Project the actual reachable graph witnessing the contact. Its labelled
    source history can be recovered even when the input diverges. -/
private theorem projected {src : Lambda.Term} (lab₀ : LTerm) (start : lab₀.erase = src)
    (closed : Lambda.Closed src) {g : AG.ActualNet (AG.Boundary src)}
    (trace : AG.GraphTrace (AG.ActualNet.initial src) g schemas) (matching : AG.Matches g.net (.inl ()) dst) :
    ∃ ps lab, History ps lab₀ lab ∧ lab.erase = dst := by
  subst src
  obtain ⟨lab,hist,_,labels,_,other⟩ := AG.initial_labelled_trace_projection lab₀ closed _ _ trace
  classical
  have domain := LampingBindingCursor.trace_domain closed trace
  exact ⟨_,lab,labels,(AG.Readback.readback_eq_of_matches domain other).symm.trans
    (AG.Readback.readback_eq_of_matches domain matching)⟩

theorem source_view {t : Term} (ct : t.Closed) (view : SourceView t r p n xs u) :
    ∃ ps lab, History ps (initLabels (encode t)) lab ∧ lab.erase = encode u ∧
      BindingChoice.select (namedTable lab xs) = BindingChoice.select xs := by
  obtain ⟨g,⟨_,trace⟩,matching⟩ := LampingReferencePaths.reachable ct view
  obtain ⟨ps,lab,h,e⟩ := projected _ (erase_initLabels _) ((LampingProjection.index_scoped _ 0).mpr ct) trace matching
  exact ⟨ps,lab,h,e,choice ct view h e⟩

def onlyDiagonal (words : LampingPrefixObservation.Cells α) : Prop :=
  ∀ x y ws, words x y = some ws → ws ≠ [] → x = y

private theorem diagonal_iff {t : Term} (ct : t.Closed) (view : SourceView t r p n xs u)
    (hist : History ps (initLabels (encode t)) lab) (endAt : lab.erase = encode u) :
    onlyDiagonal (namedTable lab xs) ↔ LampingPortAgreement.Diagonal xs := by
  constructor
  · intro diagonal x y ws cell occupied
    obtain ⟨ns,found,_,len,_⟩ := cells ct view hist endAt cell
    apply diagonal x y ns found
    rintro rfl
    exact occupied (List.length_eq_zero_iff.mp len.symm)
  · intro diagonal x y ns found occupied
    cases cell : xs x y with
    | none => simp [namedTable,cell] at found
    | some ws =>
      obtain ⟨ns',read,_,len,_⟩ := cells ct view hist endAt cell
      cases Option.some.inj (read.symm.trans found)
      apply diagonal x y ws cell
      rintro rfl
      exact occupied (List.length_eq_zero_iff.mp len)

/-- Equivalent form of the existing public path constraint. The level
    reading must still succeed. Once witnessed, only the positions of
    genuinely bound source words are needed to test the candidate answer. -/
theorem permits_iff {t : Term} (ct : t.Closed) :
    LampingReferencePaths.Permits ct r p n d ↔
      ∀ u xs, SourceView t r p n xs u →
        (∃ s i j, LampingContactAgreement.readState ct s u xs = some (i,j)) →
        ∀ ps lab, History ps (initLabels (encode t)) lab → lab.erase = encode u →
          (d = true ↔ onlyDiagonal (namedTable lab xs)) := by
  constructor
  · rintro valid u xs view ⟨s,i,j,read⟩ ps lab hist endAt
    rw [← valid xs i j ⟨u,view,s,read⟩,decide_eq_true_eq]
    exact (LampingContactAgreement.classified_state ct s read).trans (diagonal_iff ct view hist endAt).symm
  · rintro valid xs i j ⟨u,view,s,read⟩
    obtain ⟨ps,lab,h,e,_⟩ := source_view ct view
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (LampingContactAgreement.classified_state ct s read).trans
      ((diagonal_iff ct view h e).symm.trans (valid u xs view ⟨s,i,j,read⟩ ps lab h e).symm)

end S8S10.PortOrigin.LampingNamedBindings
