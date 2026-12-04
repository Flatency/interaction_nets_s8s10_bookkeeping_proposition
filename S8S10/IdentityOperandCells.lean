import S8S10.IdentityOperandMarks
import S8S10.FanJointWitness

namespace S8S10.PortOrigin.IdentityOperandCells

open Source (Addr binderAt)
open RepeatedSource (markAt)
open Development (Mark Marked)
open FanJointWitness (Cells)
open IdentityOperandMarks (applied encode lift)
open FiniteSourceHistory (initial run)

abbrev Candidates := Bool → Bool → List Addr
abbrev BindingMarks := Mark × Mark

/-- The candidate supplies a variable address. Only the term's lexical lookup
    determines its binder. Free variables and addresses without a variable fail. -/
def wire (s : Marked) (v : Addr) : Option BindingMarks := do
  let b ← binderAt s.erase v
  return (← markAt s v, ← markAt s b)

theorem wire_iff : wire s v = some z ↔ ∃ b, binderAt s.erase v = some b ∧
    markAt s v = some z.1 ∧ markAt s b = some z.2 := by
  constructor
  · intro hit
    obtain ⟨b,bound,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨vm,vg,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨bm,bg,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨b,bound,vg,bg⟩
  · rintro ⟨b,bound,vg,bg⟩
    simp [wire,bound,vg,bg]

theorem wire_total : (wire s v).isSome = (binderAt s.erase v).isSome := by
  cases bound : binderAt s.erase v with
  | none => simp [wire,bound]
  | some b =>
    obtain ⟨h,k⟩ := LexicalWireMarks.total s bound
    obtain ⟨vm,vg⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨bm,bg⟩ := Option.isSome_iff_exists.mp k
    simp [wire,bound,vg,bg]

def cell (s : Marked) (vs : List Addr) := vs.mapM (wire s)

def read (s : Marked) (ps : Candidates) : Cells := fun i j => cell s (ps i j)

/-- A bad source script gives no report. In a successful report each cell
    independently records failure or the ordered list of all its bindings. -/
def report (t : Term) (xs : List Addr) (ps : Candidates) : Option Cells :=
  (run (initial t) xs).map (read · ps)

def choice (t : Term) (xs : List Addr) (ps : Candidates) : Option Bool :=
  (report t xs ps).bind BindingChoice.select

def mapPair (f : Mark → Mark) (w : BindingMarks) : BindingMarks := (f w.1,f w.2)
def mapCells (f : Mark → Mark) (rows : Cells) : Cells := fun i j => (rows i j).map (List.map (mapPair f))

theorem mapCells_decode (rows : Cells) : mapCells IdentityOperandMarks.decode (mapCells encode rows) = rows := by
  funext i j
  cases h : rows i j with
  | none => simp [mapCells,h]
  | some ws =>
    have undo (w : BindingMarks) : mapPair IdentityOperandMarks.decode (mapPair encode w) = w := by
      simp [mapPair,IdentityOperandMarks.decode_encode]
    simp [mapCells,h,List.map_map,Function.comp_def,undo]

theorem wire_lift (s : Marked) (v : Addr) : wire (lift s) v = (wire s v).map (mapPair encode) := by
  simp only [wire,IdentityOperandMarks.erase,IdentityOperandMarks.at_path]
  cases h : binderAt s.erase v with
  | none => rfl
  | some b => simp only [Option.bind_eq_bind,Option.bind_some]; cases markAt s v <;> cases markAt s b <;> rfl

theorem cell_lift (s : Marked) (vs : List Addr) :
    cell (lift s) vs = (cell s vs).map (List.map (mapPair encode)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    unfold cell at *
    simp only [List.mapM_cons,wire_lift,ih]
    cases wire s v <;> cases List.mapM (wire s) vs <;> rfl

theorem read_lift (s : Marked) (ps : Candidates) : read (lift s) ps = mapCells encode (read s ps) :=
  funext fun i => funext fun j => cell_lift s (ps i j)

/-- The selector observes successful cells and nonemptiness; it does not
    compare the spelling of the marks. All outcomes, including none, agree. -/
theorem select_mapCells (f : Mark → Mark) (rows : Cells) :
    BindingChoice.select (mapCells f rows) = BindingChoice.select rows := by
  have support : BindingChoice.binding (mapCells f rows) = BindingChoice.binding rows := by
    funext i j
    cases h : rows i j with
    | none => simp [mapCells,BindingChoice.binding,h]
    | some ws => cases ws <;> simp [mapCells,BindingChoice.binding,h]
  apply Option.ext
  intro bit
  rw [BindingChoice.select_eq_some_iff,BindingChoice.select_eq_some_iff,support]
  simp [mapCells]

theorem report_wrapped (t : Term) (xs : List Addr) (ps : Candidates) :
    report (applied t) ([] :: xs) ps = (report t xs ps).map (mapCells encode) := by
  simp only [report,IdentityOperandMarks.wrapped_run]
  cases run (initial t) xs <;> simp [read_lift]

theorem report_iff (t : Term) (xs : List Addr) (ps : Candidates) (rows : Cells) :
    report (applied t) ([] :: xs) ps = some (mapCells encode rows) ↔ report t xs ps = some rows := by
  have inj : Function.Injective (mapCells encode) := fun x y h =>
    (mapCells_decode x).symm.trans ((congrArg (mapCells IdentityOperandMarks.decode) h).trans (mapCells_decode y))
  rw [report_wrapped]
  cases report t xs ps <;> simp [inj.eq_iff]

theorem choice_wrapped (t : Term) (xs : List Addr) (ps : Candidates) :
    choice (applied t) ([] :: xs) ps = choice t xs ps := by
  simp only [choice,report_wrapped]
  cases report t xs ps <;> simp [select_mapCells]

end S8S10.PortOrigin.IdentityOperandCells
