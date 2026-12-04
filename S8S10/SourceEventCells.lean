import S8S10.CopiedSourceBinder
import S8S10.BindingChoice

namespace S8S10.PortOrigin.SourceEventCells

open Source (Addr binderAt subtermAt)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open Development (Marked Mark)

/-- The lists identify variable copies and candidate binder copies at the four
    auxiliary ports. Read de Bruijn binding in the whole resulting source term. -/
def probe (after_ : Marked) (cut owner inside : Addr) (uses binders : Bool → List Addr)
    (i j : Bool) : Option (List Addr) :=
  some ((uses i).filter fun v => (binders j).any fun w =>
    binderAt after_.erase ((cut ++ (v ++ owner)) ++ .body :: inside) == some (cut ++ (w ++ owner)))

private theorem marked_at {s : Marked} (h : subtermAt s.erase p = some part) :
    ∃ m, markAt s p = some m := by
  induction p generalizing s with
  | nil => cases s <;> exact ⟨_,rfl⟩
  | cons d p ih => cases s <;> cases d <;> first | exact ih h | cases h

private theorem append_at (t : Term) (p q : Addr) :
    subtermAt t (p ++ q) = (subtermAt t p).bind (fun u => subtermAt u q) := by
  induction p generalizing t with
  | nil => simp [subtermAt]
  | cons d p ih => cases t <;> cases d <;> first | exact ih _ | rfl

theorem inside_actual (redex : subtermAt src cut = some (.app fn actual))
    (lam : subtermAt src ((cut ++ [.arg]) ++ owner) = some (.lam body)) :
    subtermAt actual owner = some (.lam body) := by
  rw [List.append_assoc,append_at,redex] at lam
  exact lam

/-- Compare the actual lexical owner in the whole successor with the owner
    in the proposed copy, for two syntactically valid use positions. -/
theorem lexical (fire : FiniteSourceHistory.step s cut = some u)
    (redex : subtree s cut = some (.app appMark (.lam lamMark b) a))
    (owned : CopiedSourceBinder.Owns a.erase owner inside)
    (left : subtermAt b.erase v = some (.var (v.count .body)))
    (right : subtermAt b.erase w = some (.var (w.count .body))) :
    binderAt u.erase ((cut ++ (v ++ owner)) ++ .body :: inside) = some (cut ++ (w ++ owner)) ↔ v = w := by
  obtain ⟨body,lam,leaf⟩ := owned
  obtain ⟨binderMark,atLam⟩ := marked_at lam
  have varAt : subtermAt a.erase (owner ++ .body :: inside) = some (.var (inside.count .body)) := by
    rw [append_at,lam]
    exact leaf
  obtain ⟨varMark,atVar⟩ := marked_at varAt
  obtain ⟨_,atV⟩ := marked_at left
  obtain ⟨_,atW⟩ := marked_at right
  exact (CopiedSourceBinder.event fire redex ⟨body,lam,leaf⟩ left right atV atW atVar atLam).1

/-- Each cell is the intersection of the two sets of actual uses, in row
    order. A cell may have several witnesses. All four are computed from
    the same beta event, without a pairing bit or a normal-form assumption. -/
theorem intersection (fire : FiniteSourceHistory.step s cut = some u)
    (redex : subtree s cut = some (.app appMark (.lam lamMark b) a))
    (owned : CopiedSourceBinder.Owns a.erase owner inside)
    (rows : ∀ i, ∀ v ∈ uses i, subtermAt b.erase v = some (.var (v.count .body)))
    (cols : ∀ j, ∀ w ∈ binders j, subtermAt b.erase w = some (.var (w.count .body))) (i j : Bool) :
    probe u cut owner inside uses binders i j = some ((uses i).filter (binders j).contains) := by
  apply congrArg some
  apply List.filter_congr
  intro v hv
  have use := rows i v hv
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨w,hw,h⟩
    have eq := (lexical fire redex owned use (cols j w hw)).mp (beq_iff_eq.mp h)
    exact eq ▸ hw
  · intro h
    refine ⟨v,h,beq_iff_eq.mpr ?_⟩
    exact (lexical fire redex owned use use).mpr rfl

/-- For an observed event, ANN requires overlap exactly on the diagonal.
    COMM requires overlap in all four cells. Other overlap patterns need
    not admit either patch. -/
theorem choice (fire : FiniteSourceHistory.step s cut = some u)
    (redex : subtree s cut = some (.app appMark (.lam lamMark b) a))
    (owned : CopiedSourceBinder.Owns a.erase owner inside)
    (rows : ∀ i, ∀ v ∈ uses i, subtermAt b.erase v = some (.var (v.count .body)))
    (cols : ∀ j, ∀ w ∈ binders j, subtermAt b.erase w = some (.var (w.count .body))) (d : Bool) :
    BindingChoice.select (probe u cut owner inside uses binders) = some d ↔
      ∀ i j, (∃ v ∈ uses i, v ∈ binders j) ↔ (d = false ∨ i = j) := by
  let q := probe u cut owner inside uses binders
  have occupied (i j) : BindingChoice.binding q i j ↔ ∃ v ∈ uses i, v ∈ binders j := by
    rw [BindingChoice.binding,show q i j = _ from intersection fire redex owned rows cols i j]
    simp only [Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,
      List.mem_filter,List.contains_iff_mem]
  have support (i j : Bool) : Patch.supports d i j = true ↔ d = false ∨ i = j := by
    cases d <;> simp [Patch.supports_ann,Patch.supports_comm]
  constructor
  · intro hit i j
    have fits := ((BindingChoice.select_eq_some_iff q d).mp hit).2 d
    exact (occupied i j).symm.trans (((fits.mpr rfl) i j).symm.trans (support i j))
  · intro hits
    exact BindingChoice.select_by_occupancy d (fun _ _ => rfl)
      (fun i j => (occupied i j).trans ((hits i j).trans (support i j).symm))

def pairs (rows cols : List Addr) := rows.flatMap fun v => cols.map (Prod.mk v)

@[simp] theorem mem_pairs : (v,p) ∈ pairs rows cols ↔ v ∈ rows ∧ p ∈ cols := by
  simp [pairs]

/-- The row selects a dynamic copy. The column selects an occurrence
    *inside* that copy. Each pair is tested in the whole successor term. -/
def nestedProbe (after_ : Marked) (cut owner : Addr) (copies occurrences : Bool → List Addr)
    (i j : Bool) : Option (List (Addr × Addr)) :=
  some ((pairs (copies i) (occurrences j)).filter fun (v,inside) =>
    binderAt after_.erase ((cut ++ (v ++ owner)) ++ .body :: inside) == some (cut ++ (v ++ owner)))

theorem rectangle (fire : FiniteSourceHistory.step s cut = some u)
    (redex : subtree s cut = some (.app appMark (.lam lamMark b) a))
    (rows : ∀ i, ∀ v ∈ copies i, subtermAt b.erase v = some (.var (v.count .body)))
    (cols : ∀ j, ∀ p ∈ occurrences j, CopiedSourceBinder.Owns a.erase owner p)
    (i j : Bool) :
    nestedProbe u cut owner copies occurrences i j = some (pairs (copies i) (occurrences j)) := by
  apply congrArg some
  apply List.filter_eq_self.mpr
  rintro ⟨v,p⟩ h
  obtain ⟨hv,hp⟩ := mem_pairs.mp h
  exact beq_iff_eq.mpr ((lexical fire redex (cols j p hp) (rows i v hv) (rows i v hv)).mpr rfl)

end S8S10.PortOrigin.SourceEventCells
