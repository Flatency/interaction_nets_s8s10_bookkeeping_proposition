import S8S10.SeparatedResidualSpec
import S8S10.GroupedResidualOrigins

namespace S8S10.PortOrigin.ResidualSingleUseAgreement

open Development (Mark Marked)
open GroupedResidualPins (Pins)
open SeparatedResidualSpec (Apart WireAt wire_iff)
open GroupedResidualSource (cells lambdaBody)
open GroupedResidualOrigins (Triple)
open FiniteSourceHistory (initial run)
open BindingChoice (binding)
open GroupedResidualReports (raw interpretation)
open Source (Addr)

/-- Both row binders have an actual use in some loaded column. The
    column containing that use is existential and may be found separately
    in each snapshot. No ANN/COMM choice is part of exposure. -/
def Seen (s : Marked) (p : Pins) := ∀ i, ∃ j, WireAt s p i j

def project (p : Pins) (w : FanJointWitness.Cells) (i j : Bool) : Option (List Triple) :=
  (w i j).map fun ws => (ws.map fun (v,b) => (v.origin,b,p.negative.get j)).eraseDups

def expected (p : Pins) (use : Bool → Addr) (i j : Bool) : Option (List Triple) :=
  some (if i = j then [(use i,p.positive.get i,p.negative.get j)] else [])

private theorem diagonal (apart : Apart p) (ran : run (initial t) ps = some s) (seen : Seen s p) (i : Bool) :
    WireAt s p i i := by
  obtain ⟨j,found⟩ := seen i
  have eq : i = j := Classical.byContradiction (fun ne => apart i j ne (GroupedResidualSource.comparable ran (wire_iff.mpr found)))
  subst j
  exact found

private theorem defined (apart : Apart p) (ran : run (initial t) ps = some s) (seen : Seen s p) (i j : Bool) :
    ∃ ws, cells s p.positive.get p.negative.get i j = some ws := by
  obtain ⟨_,_,_,_,_,positive,_,_⟩ := diagonal apart ran seen i
  obtain ⟨_,_,_,_,_,_,negative,_⟩ := diagonal apart ran seen j
  simp [cells,positive,negative]

/-- The original-use restriction concerns only the initial source term.
    It does not restrict the order or number of its beta steps. -/
theorem table (ct : t.Closed) (apart : Apart p) (once : ∀ i, Source.usesOf t (p.positive.get i).origin = [use i])
    (ran : run (initial t) ps = some s) (seen : Seen s p) :
    project p (cells s p.positive.get p.negative.get) = expected p use := by
  funext i j
  obtain ⟨ws,found⟩ := defined apart ran seen i j
  have fixed : ∀ z ∈ ws, (z.1.origin,z.2,p.negative.get j) = (use i,p.positive.get i,p.negative.get j) := by
    rintro ⟨v,b⟩ inside
    obtain ⟨rfl,bind,_⟩ := GroupedResidualSource.member found |>.mp inside
    have belongs := ((UniqueSourceUse.uses t (p.positive.get i).origin).2 v.origin).mpr (FirstForkUnused.original ct ran bind)
    exact congrArg (fun a => (a,p.positive.get i,p.negative.get j)) (List.mem_singleton.mp ((once i) ▸ belongs))
  change (cells s p.positive.get p.negative.get i j).map _ = _
  rw [found]
  apply congrArg some
  change (ws.map fun z => (z.1.origin,z.2,p.negative.get j)).eraseDups =
    (if i = j then [(use i,p.positive.get i,p.negative.get j)] else [])
  rw [GroupedResidualOrigins.collapse (l := ws) (z := (use i,p.positive.get i,p.negative.get j))
    (f := fun z : Mark × Mark => (z.1.origin,z.2,p.negative.get j)) fixed]
  by_cases eq : i = j
  · subst j
    have yes := wire_iff.mpr (diagonal apart ran seen i)
    have ne : ws.isEmpty = false := by simpa [binding,found] using yes
    simp [ne]
  · have no : ¬ binding (cells s p.positive.get p.negative.get) i j := fun yes => apart i j eq (GroupedResidualSource.comparable ran yes)
    have nil : ws.isEmpty = true := by simpa [binding,found] using no
    simp [eq,nil]

/-- Both scripts locate their own four sockets. They can observe the
    rows at different stages, and can give the variable distinct copy words. -/
theorem across {use : Bool → Addr} (ct : t.Closed) (apart : Apart p) (once : ∀ i, Source.usesOf t (p.positive.get i).origin = [use i])
    (l : run (initial t) ps = some s) (r : run (initial t) qs = some u) (ls : Seen s p) (rs : Seen u p) :
    project p (cells s p.positive.get p.negative.get) = project p (cells u p.positive.get p.negative.get) :=
  (table ct apart once l ls).trans (table ct apart once r rs).symm

/-- Exposure alone suffices to keep the actual ordered raw table on this
    very script in the confirmed reference, even before comparing histories. -/
theorem admits (ct : t.Closed) (found : GroupedResidualPins.decode g k = some p)
    (apart : Apart p) (ran : run (initial t) ps = some s) (seen : Seen s p) :
    interpretation t g k ps (cells s p.positive.get p.negative.get) := by
  refine ⟨Or.inr ⟨p,s,found,ran,rfl,fun i j => Option.isSome_iff_exists.mpr (defined apart ran seen i j)⟩,?_⟩
  intro ys w hit i j yes
  have eq : i = j := Classical.byContradiction fun ne => SeparatedResidualSpec.no_off ct found apart ⟨ys,w,hit,i,j,ne,yes⟩
  subst j
  exact wire_iff.mpr (diagonal apart ran seen i)

end S8S10.PortOrigin.ResidualSingleUseAgreement
