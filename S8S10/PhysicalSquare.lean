import S8S10.ResidualAllocation
import S8S10.ContractWellFormed

namespace S8S10.PhysicalSquare

open ResidualAllocation (PairPatch)

/-- Only connectivity of the two explicitly prescribed double contractions
    remains at issue. Both redexes must be initially present and disjoint. -/
def Commutes (sig : Signature α) (boundary : List Polarity) : Prop :=
  ∀ (g : Net α) (p q : PairPatch α), g.WellFormed sig boundary →
    p.Enabled sig g → q.Enabled sig g → DisjointPair p.pos p.neg q.pos q.neg →
    p.Typed sig → q.Typed sig →
    graphOf (q.fire sig (p.fire sig g)) = graphOf (p.fire sig (q.fire sig g))

/-- Lift both arms to the same well-formed representative. Identical sites
    use the deterministic table; disjoint sites retain both rules and their
    charges, even across a change of representation between physical steps. -/
theorem charged {B : Implementation R M} (commutes : Commutes (cellSignature R M) [.neg])
    {s x y : Live B} (left : LiveFire B s cx x) (right : LiveFire B s cy y) :
    (x = y ∧ cx = cy) ∨ ∃ z, LiveFire B x cy z ∧ LiveFire B y cx z := by
  obtain ⟨g,rep,wf⟩ := s.has_wellFormed
  obtain ⟨gx,hx,ex⟩ := RepresentativeLift.lift_step (.of_wellFormed wf)
    (show Fire B.toMachine (graphOf g) cx x.val from rep.symm ▸ left)
  obtain ⟨gy,hy,ey⟩ := RepresentativeLift.lift_step (.of_wellFormed wf)
    (show Fire B.toMachine (graphOf g) cy y.val from rep.symm ▸ right)
  cases hx with
  | @fire i j a b patch ab chooseAB =>
    cases hy with
    | @fire k l c d other cd chooseCD =>
      rcases ab.eq_or_disjoint wf cd with ⟨rfl,rfl,rfl,rfl⟩ | apart
      · obtain rfl := Option.some.inj (chooseAB.symm.trans chooseCD)
        exact .inl ⟨Subtype.ext (ex.symm.trans ey),rfl⟩
      · let p : PairPatch (Cell R M) := ⟨i,j,a,b,patch.rhs⟩
        let q : PairPatch (Cell R M) := ⟨k,l,c,d,other.rhs⟩
        let sig := cellSignature R M
        have eq := commutes g p q wf ab cd apart (B.typed _ _ _ chooseAB) (B.typed _ _ _ chooseCD)
        have fromX : Fire B.toMachine (graphOf (p.fire sig g)) _
            (graphOf (q.fire sig (p.fire sig g))) := .fire (cd.after_disjoint apart) chooseCD
        have rev : DisjointPair k l i j := ⟨apart.1.symm,apart.2.2.1.symm,apart.2.1.symm,apart.2.2.2.symm⟩
        have fromY : Fire B.toMachine (graphOf (q.fire sig g)) _
            (graphOf (p.fire sig (q.fire sig g))) := .fire (ab.after_disjoint rev) chooseAB
        obtain ⟨z,target,next⟩ := live_admits (s := x) (ex ▸ fromX)
        exact .inr ⟨z,next,show Fire B.toMachine y.val _ z.val by rw [target,eq,← ey]; exact fromY⟩

theorem diamond {B : Implementation R M} (commutes : Commutes (cellSignature R M) [.neg]) :
    Schedule.Diamond (RunStep B) := by
  rintro s x y ⟨a,left⟩ ⟨b,right⟩
  rcases charged commutes left right with ⟨same,_⟩ | ⟨z,xz,yz⟩
  · exact .inl same
  · exact .inr ⟨z,⟨b,xz⟩,⟨a,yz⟩⟩

end S8S10.PhysicalSquare
