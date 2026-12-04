import S8S10.PrefixResultCertificate
import S8S10.FanJointWitness

namespace S8S10.PortOrigin.TraceBindingTables

open Source (Addr)
open SourceHistoryJoin (Contact)
open FiniteSourceHistory (initial run reach_of_run)
open FanJointWitness (Cells cells)
open TraceSourceJoin (contacts)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace)

/-- Store a complete four-port table found at a prefix of a legal script.
    The recorded fan decision is not consulted by this predicate. -/
def Saved (c : Contact) (t : Term) (xs : List Addr) (table : Cells) : Prop :=
  (∃ u, run (initial t) xs = some u) ∧ ∃ front back s, xs = front ++ back ∧
    run (initial t) front = some s ∧ cells c.state c.positive c.negative s = table ∧
    ∀ i j, (table i j).isSome = true

theorem unique (left : Saved c t xs a) (right : Saved c t ys b) : a = b := by
  obtain ⟨_,_,_,s,_,path,rfl,all⟩ := left
  obtain ⟨_,_,_,u,_,other,rfl,full⟩ := right
  funext i j
  obtain ⟨ws,x⟩ := Option.isSome_iff_exists.mp (all i j)
  obtain ⟨vs,y⟩ := Option.isSome_iff_exists.mp (full i j)
  rw [x,y,FanJointWitness.cell_agrees (reach_of_run path) (reach_of_run other) x y]

theorem seen_iff (src : c.state.source? = some t) : c.seen xs ↔
    ∃ table, Saved c t xs table ∧ BindingChoice.select table = some c.answer := by
  rw [SourceHistoryJoin.Contact.seen,FanBindingPrefix.observe_iff src]
  constructor
  · rintro ⟨whole,front,back,eq,wit⟩
    obtain ⟨s,path,_⟩ := (FanBindingSearch.witness_iff src).mp wit
    have hit := FanJointWitness.select_cells.trans ((FanBindingPrefix.probe_iff src path).mpr wit)
    exact ⟨_,⟨whole,front,back,s,eq,path,rfl,((BindingChoice.select_eq_some_iff ..).mp hit).1⟩,hit⟩
  · rintro ⟨_,⟨whole,front,back,s,eq,path,rfl,_⟩,hit⟩
    exact ⟨whole,front,back,eq,(FanBindingPrefix.probe_iff src path).mp (FanJointWitness.select_cells.symm.trans hit)⟩

/-- Recover a table from the source, then test which choices preserve it.
    A witness for any other expansion of this contact must give the same
    ordered list of occurrence/binder marks in every cell. -/
def Identifies (c : Contact) (t : Term) (xs : List Addr) (table : Cells) : Prop :=
  Saved c t xs table ∧ (∀ ys other, Saved c t ys other → other = table) ∧
    ∀ bit, PreservesBinding (BindingChoice.binding table) bit ↔ bit = c.answer

theorem identifies_iff (src : c.state.source? = some t) : (∃ table, Identifies c t xs table) ↔ c.seen xs := by
  rw [seen_iff src]
  constructor
  · rintro ⟨table,h,_,choice⟩
    have ⟨_,_,_,_,_,_,_,full⟩ := h
    exact ⟨table,h,(BindingChoice.select_eq_some_iff ..).mpr ⟨full,choice⟩⟩
  · rintro ⟨table,saved,choice⟩
    exact ⟨table,saved,fun _ _ other => unique other saved,((BindingChoice.select_eq_some_iff ..).mp choice).2⟩

/-- For the dynamic/frozen search arm of the public semantics, every finite
    replay admits common unmarked endpoints and uniquely identified four-port
    tables. Earlier successful source lookups keep their existing semantics. -/
theorem replay_iff (sound : SourceWindowExtension.Sound q) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (tr : Trace (RefFire compareRequests) fs r z) :
    (∀ rem, Trace (RefFire (SourceWindowExtension.reference q v rem)) fs r z) ↔
      ∃ w, t.Reduces w ∧ ∀ c ∈ contacts r.past fs,
        SourceWindowExtension.base q v c.state c.positive c.negative = some c.answer ∨
        (SourceWindowExtension.base q v c.state c.positive c.negative = none ∧ ∃ xs u table,
          run (initial t) xs = some u ∧ u.erase = w ∧ Identifies c t xs table) := by
  rw [TraceSourceJoin.replay_iff sound ct pre tr]
  constructor
  · rintro ⟨w,beta,covered⟩
    refine ⟨w,beta,fun c mem => ?_⟩
    rcases covered c mem with old | ⟨miss,xs,u,path,erase,seen⟩
    · exact Or.inl old
    · obtain ⟨table,h⟩ := (identifies_iff (TraceSourceJoin.source_at ct pre tr c mem)).mpr seen
      exact Or.inr ⟨miss,xs,u,table,path,erase,h⟩
  · rintro ⟨w,beta,covered⟩
    refine ⟨w,beta,fun c mem => ?_⟩
    rcases covered c mem with old | ⟨miss,xs,u,table,path,erase,h⟩
    · exact Or.inl old
    · exact Or.inr ⟨miss,xs,u,path,erase,(identifies_iff (TraceSourceJoin.source_at ct pre tr c mem)).mp ⟨table,h⟩⟩

end S8S10.PortOrigin.TraceBindingTables
