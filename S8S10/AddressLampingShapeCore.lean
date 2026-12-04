import S8S10.AddressReadbackCore

/-! Actual AG indexed access observations, independent of terminal policies. -/
namespace S8S10.PortOrigin.AddressLampingPaths
open Lamping
variable {B : Type} [Graph.FiniteNames B] {g : AG.ActualNet B} {root : B}

/-- This queries a context-labelled root access, including its binding suffix
    when the endpoint is a variable. No Lamping node is matched to a native ID. -/
def Shape (g : AG.ActualNet B) (root : B) (p : Lambda.Path) (s : AG.AccessShape) : Prop :=
  ∃ access : AG.RootAccess g.net root, AG.accessWord g.net access.val = p ∧ AG.Observes g.net access.val s

theorem shape_iff (m : AG.Matches g.net root t) :
    Shape g root p s ↔ (Lambda.subtermAt t p).map AG.syntaxShape = some s := by
  constructor
  · rintro ⟨path,word,seen⟩
    obtain ⟨_,corr,_⟩ := m
    obtain ⟨pos,node,atPos,obs⟩ := corr path
    rw [← word,pos,atPos]
    exact congrArg some (AG.Observes.unique g.net obs seen)
  · intro eq
    obtain ⟨node,found,rfl⟩ := Option.map_eq_some_iff.mp eq
    let pos : Lambda.Position t := ⟨p,Option.isSome_iff_exists.mpr ⟨_,found⟩⟩
    obtain ⟨path,word,v,atPos,seen⟩ := AG.Matches.observation g.net m pos
    exact ⟨path,word,Option.some.inj (atPos.symm.trans found) ▸ seen⟩

end S8S10.PortOrigin.AddressLampingPaths
