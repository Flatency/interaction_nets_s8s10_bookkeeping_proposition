import S8S10.FanResidualReplay
import S8S10.FanExchangeGraph
import S8S10.FanPathSquare
import S8S10.FanNativeLayout

namespace S8S10.PortOrigin.FanResidualReplay

open Lineage (Input history)
open Lineage.Orders (Site)
open FanExchangeGraph (swap Correspond Four contract_member)
open FanPathSquare (SquareCell)

theorem Enabled.kind (h : Enabled I r s) : s.a = .dupPos ∨ s.a = .lam :=
  h.rule.imp And.left id

theorem Enabled.four (h : Enabled I r s) : Four (s.rhs I r) :=
  FanExchangeGraph.four_of_native h.kind h.patch

theorem Enabled.next (h : Enabled I r s) : (s.after I r).net.nextId = r.net.nextId + 4 :=
  FanExchangeGraph.next_after h.four

theorem square_names (hx : Enabled I r x) (hy : Enabled I r y)
    (v : SquareCell.Valid name I r x y) :
    nameCell (swap r.net.nextId) (name.left I r x y) = name.right I r x y := by
  cases name with
  | old c =>
    have eq := FanExchangeGraph.swap_old (r.net.lt_nextId_of_mem v.1)
    cases c; simp_all [nameCell,SquareCell.left,SquareCell.right]
  | bornX sel =>
    change (⟨swap r.net.nextId (r.net.nextId+sel.localId),sel.child⟩ : FanChainTrace.Cell) =
      ⟨(y.after I r).net.nextId+sel.localId,sel.child⟩
    rw [FanExchangeGraph.swap_first (hx.four.bounded _ _ v),hy.next]
  | bornY sel =>
    change (⟨swap r.net.nextId ((x.after I r).net.nextId+sel.localId),sel.child⟩ : FanChainTrace.Cell) =
      ⟨r.net.nextId+sel.localId,sel.child⟩
    rw [hx.next,FanExchangeGraph.swap_second (hy.four.bounded _ _ v)]

theorem square_labels (hx : Enabled I r x) (hy : Enabled I r y)
    (xy : Lineage.Orders.Ordered I r x y)
    (agree : Lineage.Square.OriginsAgree I r x y) :
    LabelsMatch I (swap r.net.nextId) (y.after I (x.after I r)) (x.after I (y.after I r)) := by
  intro i t member
  rcases contract_member.mp member with ⟨prev,yp,yn⟩ | ⟨j,jt,he⟩
  · rcases contract_member.mp prev with ⟨old,xp,xn⟩ | ⟨j,jt,he⟩
    · rw [FanExchangeGraph.swap_old (r.net.lt_nextId_of_mem old)]
      exact agree.old _ _ old xp xn yp yn
    · change i = r.net.nextId+j at he
      subst i
      rw [FanExchangeGraph.swap_first (hx.four.bounded _ _ jt),← hy.next]
      exact agree.bornX _ _ jt
  · change i = (x.after I r).net.nextId+j at he
    subst i
    change (j,t) ∈ (y.rhs I (x.after I r)).nodes at jt
    rw [xy.sameRhs] at jt
    rw [hx.next,FanExchangeGraph.swap_second (hy.four.bounded _ _ jt),← hx.next]
    exact agree.bornY _ _ jt

/-- Unique physical tags suffice for converting a resident correspondence to
    equality of the tag-checked public auxiliary-port observation. -/
def TagUnique (g : Net Tag) := ∀ {n a b}, (n,a) ∈ g.nodes → (n,b) ∈ g.nodes → a = b

theorem regular_unique (reg : FanNativeWires.Regular g) : TagUnique g :=
  fun a b => reg.tag_eq a b

theorem lookup_of_unique {ns : List (Nat × Tag)}
    (h : ∀ {j t u}, (j,t) ∈ ns → (j,u) ∈ ns → t = u) (mem : (i,tag) ∈ ns) :
    ns.lookup i = some tag := by
  induction ns with
  | nil => contradiction
  | cons hd tail ih =>
    obtain ⟨j,t⟩ := hd
    by_cases eq : i = j
    · subst j
      rw [List.lookup_cons_self,h (List.mem_cons_self ..) mem]
    · have skip := beq_eq_false_iff_ne.mpr eq
      rw [List.lookup_cons,skip]
      exact ih (fun a b => h (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b))
        ((List.mem_cons.mp mem).resolve_left (by rintro ⟨⟩; contradiction))

theorem actual_ports (rel : Correspond base r.net t.net) (left : TagUnique r.net) (right : TagUnique t.net)
    (labels : LabelsMatch I (swap base) r t) (resident : (n,tag) ∈ r.net.nodes) (j : Bool) :
    Lineage.atPort I ⟨r⟩ n j = Lineage.atPort I ⟨t⟩ (swap base n) j := by
  simp only [Lineage.atPort,labels resident,lookup_of_unique left resident,
    lookup_of_unique right ((rel.node ..).mp resident)]

private theorem absent_label (sup : Lineage.Supported I r)
    (absent : ¬ ∃ tag, (n,tag) ∈ r.net.nodes) : (history I r.past).lookup n = none := by
  apply List.lookup_eq_none_iff.mpr
  rintro ⟨i,lab⟩ h
  have ne : n ≠ i := fun eq => absent (eq ▸ sup i lab h)
  simpa using ne

/-- The public observer can also return none. Support accounts for this case
    even at an address where no cell is resident. -/
theorem all_ports (rel : Correspond base r.net t.net) (left : TagUnique r.net) (right : TagUnique t.net)
    (labels : LabelsMatch I (swap base) r t) (sr : Lineage.Supported I r) (st : Lineage.Supported I t)
    (n : Nat) : (history I r.past).lookup n = (history I t.past).lookup (swap base n) ∧
      ∀ j, Lineage.atPort I ⟨r⟩ n j = Lineage.atPort I ⟨t⟩ (swap base n) j := by
  by_cases resident : ∃ tag, (n,tag) ∈ r.net.nodes
  · obtain ⟨tag,mem⟩ := resident
    exact ⟨labels mem,actual_ports rel left right labels mem⟩
  · have absent : ¬ ∃ tag, (swap base n,tag) ∈ t.net.nodes :=
      fun ⟨tag,mem⟩ => resident ⟨tag,(rel.node ..).mpr mem⟩
    simp [Lineage.atPort,absent_label sr resident,absent_label st absent]

end S8S10.PortOrigin.FanResidualReplay
