import S8S10.DynamicBinderPorts

namespace S8S10.PortOrigin.DynamicBinderContact

open Development (Marked Mark)
open Source (Addr subtermAt binderAt)
open DynamicBinderPorts (Fork Window expose under findUse found_use)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open FiniteSourceHistory (Reach initial step)
open SourceMarkWords (address? code)

structure Contact (s : Marked) (target : Mark) (rows cols : Fork) where
  cut : Addr
  owner : Addr
  window : Window s cut owner target rows cols

private def atPair (s : Marked) (target : Mark) (rows cols : Fork) (cut owner : Addr) :
    Option (Contact s target rows cols) :=
  (expose s cut owner target rows cols).map (fun w => ⟨cut,owner,w⟩)

/-- Use the full dynamic lambda marks to recover both locations in the
    current source snapshot. The final exposure checks their syntax. -/
def discover (s : Marked) (target : Mark) (rows cols : Fork) : Option (Contact s target rows cols) := do
  let fn ← address? s (code rows.owner)
  let obj ← address? s (code cols.owner)
  let cut := fn.dropLast
  let owner := obj.drop (cut.length + 1)
  atPair s target rows cols cut owner

private theorem expose_window (w : Window s cut owner m rows cols) :
    expose s cut owner m rows cols = some w := by
  cases w with
  | mk b a inner am redex binder anchor =>
    subst m
    unfold expose
    repeat' split <;> grind

theorem recover (legal : Reach (initial t) s) (w : Window s cut owner m rows cols) :
    discover s m rows cols = some ⟨cut,owner,w⟩ := by
  have free := SourceMarkWords.preserves legal (SourceMarkWords.initial_free t)
  have fn : markAt s (cut ++ [.fn]) = some rows.owner := under w.redex [.fn]
  have obj : markAt s (cut ++ .arg :: owner) = some cols.owner :=
    (under w.redex (.arg :: owner)).trans (by simpa using under w.binder [])
  have parent : (cut ++ [Branch.fn]).dropLast = cut := by rw [List.dropLast_append_cons]; simp
  have rel : (cut ++ .arg :: owner).drop (cut.length+1) = owner := by rw [List.drop_append]; simp
  unfold discover
  rw [SourceMarkWords.address_of_read free fn,SourceMarkWords.address_of_read free obj]
  change atPair s m rows cols _ _ = _
  rw [parent,rel]
  simp [atPair,expose_window w]

theorem distinct_binders (legal : Reach (initial t) s) (w : Window s cut owner m rows cols) :
    rows.owner ≠ cols.owner := by
  intro same
  have fn : markAt s (cut ++ [.fn]) = some rows.owner := under w.redex [.fn]
  have obj : markAt s (cut ++ .arg :: owner) = some cols.owner :=
    (under w.redex (.arg :: owner)).trans (by simpa using under w.binder [])
  have collision := SourceMarkWords.path_eq_of_prefix (SourceMarkWords.preserves legal (SourceMarkWords.initial_free t))
    fn obj (same ▸ List.prefix_refl _)
  simp at collision

def Bound (part : Marked) (m : Mark) (p : Addr) : Prop :=
  markAt part p = some m ∧ subtermAt part.erase p = some (.var (p.count .body))

def Full (w : Window s cut owner m rows cols) : Prop :=
  (∀ i, ∃ p, Bound w.body (rows.uses.get i) p) ∧ (∀ j, ∃ q, Bound w.inner (cols.uses.get j) q)

private theorem find_iff (legal : Reach (initial t) s) (sub : subtree s base = some part) :
    findUse part m = some p ↔ Bound part m p := by
  refine ⟨found_use,fun ⟨mark,lex⟩ => ?_⟩
  obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨p,SourceMarkWords.address_mem mark,by simp [mark,lex]⟩ : (findUse part m).isSome)
  have same := SourceMarkWords.path_eq_of_prefix (SourceMarkWords.preserves legal (SourceMarkWords.initial_free t))
    ((under sub q).trans (found_use hit).1) ((under sub p).trans mark) (List.prefix_refl _)
  exact (List.append_cancel_left same) ▸ hit

theorem find_row (legal : Reach (initial t) s) (w : Window s cut owner m rows cols) :
    findUse w.body x = some p ↔ Bound w.body x p := by
  apply find_iff legal (base := cut ++ [.fn,.body])
  rw [CompiledIdentityWindows.subtree_append,w.redex]
  simp [subtree]

theorem find_col (legal : Reach (initial t) s) (w : Window s cut owner m rows cols) :
    findUse w.inner x = some p ↔ Bound w.inner x p := by
  apply find_iff legal (base := cut ++ (.arg :: (owner ++ [.body])))
  rw [CompiledIdentityWindows.subtree_append,w.redex]
  change subtree w.arg (owner ++ [.body]) = some w.inner
  rw [CompiledIdentityWindows.subtree_append,w.binder]
  simp [subtree]

/-- Read the variable and its lexical owner from the actual successor;
    the variable-to-lambda edge is resolved by its de Bruijn index. -/
def wire (c : Contact s m rows cols) (u : Marked) (i j : Bool) : Option (Mark × Mark) := do
  let v ← findUse c.window.body (rows.uses.get i)
  let x ← findUse c.window.inner (cols.uses.get j)
  let p := c.cut ++ (v ++ (c.owner ++ .body :: x))
  let b ← binderAt u.erase p
  return (← markAt u p,← markAt u b)

def ports (m : Mark) (rows cols : Fork) (i j : Bool) :=
  (Lineage.inserted (rows.uses.get i) (cols.uses.get j),Lineage.inserted (rows.uses.get i) m)

theorem wire_iff (legal : Reach (initial t) s) (c : Contact s m rows cols)
    (fire : step s c.cut = some u) :
    wire c u i j = some pair ↔ pair = ports m rows cols i j ∧
      (∃ v, Bound c.window.body (rows.uses.get i) v) ∧ (∃ x, Bound c.window.inner (cols.uses.get j) x) := by
  have result {v x} (a : findUse c.window.body (rows.uses.get i) = some v)
      (b : findUse c.window.inner (cols.uses.get j) = some x) : wire c u i j = some (ports m rows cols i j) := by
    have owner := (c.window.bound fire a b).1
    simp only [List.append_assoc] at owner
    obtain ⟨var,lam⟩ := c.window.marks fire a b
    simp [wire,a,b,owner,var,lam,ports]
  constructor
  · intro hit
    obtain ⟨v,a,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨x,b,_⟩ := Option.bind_eq_some_iff.mp more
    exact ⟨Option.some.inj (hit.symm.trans (result a b)),⟨v,found_use a⟩,⟨x,found_use b⟩⟩
  · rintro ⟨rfl,⟨v,a⟩,⟨x,b⟩⟩
    exact result ((find_row legal c.window).mpr a) ((find_col legal c.window).mpr b)

structure Description where
  target : Mark
  rows : Fork
  cols : Fork
  deriving DecidableEq, Repr

def Description.cell (d : Description) (s : Marked) (i j : Bool) := do
  let c ← discover s d.target d.rows d.cols
  let u ← step s c.cut
  return [← wire c u i j]

def Description.Exposed (d : Description) (s : Marked) : Prop :=
  ∃ c : Contact s d.target d.rows d.cols, Full c.window

theorem cells {d : Description} (legal : Reach (initial t) s) (visible : d.Exposed s) :
    ∀ i j, d.cell s i j = some [ports d.target d.rows d.cols i j] := by
  obtain ⟨c,h⟩ := visible
  obtain ⟨u,fire⟩ := CompiledForkBeta.step_here c.window.redex
  have found := recover legal c.window
  intro i j
  have read := (wire_iff legal c fire).mpr ⟨rfl,h.1 i,h.2 j⟩
  simp [Description.cell,found,fire,read]

/-- Exact domain of the executable partial selector. The right-hand side
    asks for two lexical uses of each binder in the same source redex. -/
theorem answer_iff (legal : Reach (initial t) s) (d : Description) :
    BindingChoice.select (d.cell s) = some bit ↔ d.Exposed s ∧ bit = false := by
  have pick (h : d.Exposed s) := BindingChoice.select_by_occupancy (q := d.cell s) false
    (fun i j => by simp [cells legal h]) (fun i j => by simp [BindingChoice.binding,cells legal h,Patch.supports_comm])
  refine ⟨fun ans => ?_,fun ⟨vis,eq⟩ => eq ▸ pick vis⟩
  have total := ((BindingChoice.select_eq_some_iff ..).mp ans).1
  cases found : discover s d.target d.rows d.cols with
  | none => simp [Description.cell,found] at total
  | some c =>
    obtain ⟨u,fire⟩ := CompiledForkBeta.step_here c.window.redex
    have arms (i j : Bool) : (∃ p, Bound c.window.body (d.rows.uses.get i) p) ∧
        (∃ q, Bound c.window.inner (d.cols.uses.get j) q) := by
      have h := total i j
      obtain ⟨ws,hw⟩ := Option.isSome_iff_exists.mp h
      simp only [Description.cell,found] at hw
      change (step s c.cut >>= _) = some ws at hw
      rw [fire] at hw
      change (wire c u i j >>= _) = some ws at hw
      obtain ⟨z,hz,_⟩ := Option.bind_eq_some_iff.mp hw
      exact ((wire_iff legal c fire).mp hz).2
    have full : d.Exposed s := ⟨c,fun i => (arms i false).1,fun j => (arms false j).2⟩
    exact ⟨full,Option.some.inj (ans.symm.trans (pick full))⟩

end S8S10.PortOrigin.DynamicBinderContact
