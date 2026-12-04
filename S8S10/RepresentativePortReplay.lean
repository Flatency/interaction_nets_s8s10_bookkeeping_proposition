import S8S10.CopyScopeFamilyReplay

namespace S8S10.PortOrigin.RepresentativePortReplay

open Lamping
open CopyScopeHistory (Pins Window developed)
open LampingProjection (encode address AccessBinds)
open LampingProducerPorts (Replay)
open FiniteSourceHistory (initial run step)
open Source (Addr)
open Development (Marked)

def FamilyScript (t : S8S10.Term) (script : List Addr) : Prop :=
  ∃ v, ∃ h : Lambda.ParallelHistory (encode t) (encode v),
    Lambda.CompleteDerivation h ∧ h.derivation.paths.map address = script

def graphCells (w : Window p s cut) (g : AG.ActualNet (AG.Boundary (encode t))) (i j : Bool) : Prop :=
  ∃ b ∈ p.binders.get i, ∃ m x, (m,x) ∈ p.variables.get j ∧
    AccessBinds g.net (.inl ()) (w.varAt m x) (w.ownerAt b)

/-- One actual family replay witnesses the complete binding relation for
    these ports, including every absent wire, in every admitted source
    exposure. The other exposures need not be complete family scripts. -/
def GraphWitness (t : S8S10.Term) (p : Pins) (script : List Addr) : Prop :=
  ∃ v, ∃ h : Lambda.ParallelHistory (encode t) (encode v),
    Lambda.CompleteDerivation h ∧ h.derivation.paths.map address = script ∧ (∃ g, Replay h g) ∧
    ∃ (pre : List Addr) (s u : Marked) (cut : Addr) (w : Window p s cut),
      run (initial t) pre = some s ∧ step s cut = some u ∧ script = pre ++ [cut] ∧ u.erase = v ∧
      ∀ g, Replay h g →
        (∀ i j b m x, b ∈ p.binders.get i → (m,x) ∈ p.variables.get j →
          (AccessBinds g.net (.inl ()) (w.varAt m x) (w.ownerAt b) ↔ m = b)) ∧
        ∀ ys out, developed p t ys out →
          BindingChoice.binding out = graphCells (t := t) w g

theorem of_one_script {t : S8S10.Term} (ct : t.Closed) (family : FamilyScript t xs)
    (one : developed p t xs rows) : GraphWitness t p xs := by
  obtain ⟨v,h,whole,seq⟩ := family
  obtain ⟨actual,pre,s,u,cut,w,ran,fire,seq',end_,_,wires⟩ := CopyScopeFamilyReplay.ports ct h whole seq one
  refine ⟨v,h,whole,seq,actual,pre,s,u,cut,w,ran,fire,seq',end_,fun g replay => ⟨wires g replay,?_⟩⟩
  intro ys out read
  rw [CopyScopeHistory.value read]
  funext i j
  apply propext
  rw [p.binding_iff]
  constructor
  · rintro ⟨m,b,x,var⟩
    exact ⟨m,b,m,x,var,(wires g replay i j m m x b var).mpr rfl⟩
  · rintro ⟨b,row,m,x,var,edge⟩
    cases (wires g replay i j b m x row var).mp edge
    exact ⟨b,row,x,var⟩

end S8S10.PortOrigin.RepresentativePortReplay
