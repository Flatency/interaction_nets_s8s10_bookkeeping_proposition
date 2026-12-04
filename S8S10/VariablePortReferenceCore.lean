import S8S10.SourceReportSchedulesCore
import S8S10.SourceSnapshotOrigins

namespace S8S10.PortOrigin.VariablePortReference

open Source (Addr binderAt)
open Development (Mark Marked)
open RepeatedSource (markAt)
open SourceMarkWords (address? code)
open FiniteSourceHistory (initial run)
open FanJointWitness (Cells)

/-- For a socket transporting a term, each arm identifies the variable
    occurrences it carries. Bindings are supplied by the source snapshot. -/
structure Ports where
  positive : Branches (List Mark)
  negative : Branches (List Mark)

def Ports.contains (p : Ports) (i j : Bool) (x : Mark) : Prop :=
  x ∈ p.positive.get i ∧ x ∈ p.negative.get j

def Ports.all (p : Ports) :=
  p.positive.first ++ p.positive.second ++ p.negative.first ++ p.negative.second

theorem Ports.mem_all_positive (p : Ports) (h : x ∈ p.positive.get i) : x ∈ p.all := by
  cases i <;> simp_all [Ports.all,Branches.get]

def owner (s : Marked) (x : Mark) : Option Mark := do
  let v ← address? s (code x)
  let b ← binderAt s.erase v
  markAt s b

def Covers (p : Ports) (s : Marked) := ∀ x ∈ p.all, (owner s x).isSome = true

def Ports.cell (p : Ports) (s : Marked) (i j : Bool) : List (Mark × Mark) :=
  (p.positive.get i).filterMap fun x =>
    if x ∈ p.negative.get j then (owner s x).map (x,·) else none

def observe (p : Ports) (s : Marked) : Cells := fun i j => some (p.cell s i j)

def observe? (p : Ports) (s : Marked) : Option Cells := do
  guard (p.all.all fun x => (owner s x).isSome)
  return observe p s

theorem observed (h : observe? p s = some rows) : Covers p s ∧ rows = observe p s := by
  unfold observe? at h
  cases ok : p.all.all (fun x => (owner s x).isSome) with
  | false => simp only [ok, Bool.false_eq_true, guard, ↓reduceIte] at h; contradiction
  | true => exact ⟨List.all_eq_true.mp ok,(by simpa [ok,guard] using h.symm)⟩

theorem mem_cell {p : Ports} : (x,b) ∈ p.cell s i j ↔ p.contains i j x ∧ owner s x = some b := by
  unfold Ports.cell Ports.contains
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨y,row,h⟩
    split at h <;> try contradiction
    rename_i col
    obtain ⟨a,bound,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact ⟨⟨row,col⟩,bound⟩
  · rintro ⟨⟨row,col⟩,bound⟩
    exact ⟨x,row,by simp [col,bound]⟩

theorem occupied (coverage : Covers p s) :
    BindingChoice.binding (observe p s) i j ↔ ∃ x, p.contains i j x := by
  change ((! (p.cell s i j).isEmpty) = true) ↔ _
  rw [Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨⟨x,b⟩,h⟩
    exact ⟨x,(mem_cell.mp h).1⟩
  · rintro ⟨x,h⟩
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (coverage _ (p.mem_all_positive h.1))
    exact ⟨(x,b),mem_cell.mpr ⟨h,hb⟩⟩

/-- For two complete observations of these arms, full wire agreement is
    equivalent to agreement on the lexical owner of each shared occurrence.
    The generic consistency theorem below only needs equality of support. -/
theorem wires_agree_iff {p : Ports} (cs : Covers p s) :
    (∀ i j x b, (x,b) ∈ p.cell s i j ↔ (x,b) ∈ p.cell z i j) ↔
      ∀ i j x, p.contains i j x → owner s x = owner z x := by
  constructor
  · intro h i j x common
    obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (cs x (p.mem_all_positive common.1))
    exact hit.trans ((mem_cell.mp ((h i j x b).mp (mem_cell.mpr ⟨common,hit⟩))).2.symm)
  · intro h i j x b
    rw [mem_cell,mem_cell]
    exact and_congr_right fun common => by rw [h i j x common]

abbrev Decoder := Term → Net Tag → ProducerBindingTransport.Key → Option Ports

def reports (ports : Decoder) : SourceReportSchedules.Reports := fun t g k xs out =>
  ∃ p s, ports t g k = some p ∧ run (initial t) xs = some s ∧ observe? p s = some out

theorem consistent (ports : Decoder) : SourceReportSchedules.Consistent (reports ports) := by
  rintro t g k a b ⟨_,l,⟨p,s,lp,_,lo⟩,ls⟩ ⟨_,r,⟨q,z,rp,_,ro⟩,rs⟩
  cases Option.some.inj (lp.symm.trans rp)
  obtain ⟨c,rfl⟩ := observed lo
  obtain ⟨d,rfl⟩ := observed ro
  have same : BindingChoice.binding (observe p s) = BindingChoice.binding (observe p z) :=
    funext fun i => funext fun j => propext ((occupied c).trans (occupied d).symm)
  exact ((BindingChoice.select_eq_some_iff ..).mp rs).2 a |>.mp (same ▸ (((BindingChoice.select_eq_some_iff ..).mp ls).2 a).mpr rfl)

private theorem lookup_sound (h : address? s (code x) = some v) : markAt s v = some x := by
  have ok := List.find?_some (p := fun p => (markAt s p).map code == some (code x)) h
  obtain ⟨y,atY,eq⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp ok)
  cases x with | mk origin copies =>
    cases y with | mk other past =>
      simp [code] at eq
      have split_ := congrArg List.reverse eq
      simp at split_
      obtain ⟨rfl,rfl⟩ := split_
      exact atY

theorem owner_iff (ran : run (initial t) xs = some s) :
    owner s x = some b ↔ ∃ v a, markAt s v = some x ∧ markAt s a = some b ∧ binderAt s.erase v = some a := by
  constructor
  · intro h
    obtain ⟨v,leaf,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,lex,bind⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨v,a,lookup_sound leaf,bind,lex⟩
  · rintro ⟨v,a,leaf,bind,lex⟩
    have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
    simp [owner,SourceMarkWords.address_of_read free leaf,lex,bind]

end S8S10.PortOrigin.VariablePortReference
