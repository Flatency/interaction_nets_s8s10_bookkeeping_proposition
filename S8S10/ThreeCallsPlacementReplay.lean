import S8S10.ThreeCallsFrozenFamilies
import S8S10.BodyReturnPorts
import S8S10.FamilyScriptSearch

namespace S8S10.PortOrigin.ThreeCallsAllPlacements

open ThreeCallsIncidence (term identity closed)
open Source (Addr)
open Schedule (Trace Terminal Unlabelled MaximalRun)
open SourceTableSemantics (Fires)
open BodyReturnPorts (pins)
open LampingProjection (encode)
open RepresentativePortReplay (GraphWitness)

abbrev lexical := FamilyWitnessErasure.source pins
abbrev witnessed := FamilyWitnessReference.reader pins

/-- Search the outer substitution and three calls of D. The search has
    no graph, physical scheduling history, or fan decisions as input. -/
def generatedTests : List FamilyScriptSearch.Test :=
  let src := encode term
  let keep := fun (mid : Lamping.Lambda.Term) (prior : List Lamping.Lambda.Path) p =>
    prior.isEmpty || (Lamping.Lambda.subtermAt mid p).any (fun | .app (.lam (.app (.var 0) (.var 0))) _ => true | _ => false)
  FamilyScriptSearch.checked term (FamilyScriptSearch.enumerate keep src src [] [] 4).eraseDups

/-- The 27 source witnesses computed by the search, normalized once
    for the kernel checks. These contain only lambda addresses. -/
def tests : List FamilyScriptSearch.Test :=
  let root : Addr := []
  let f : Addr := [.fn]
  let a : Addr := [.arg]
  let ff : Addr := [.fn,.fn]
  let fa : Addr := [.fn,.arg]
  let af : Addr := [.arg,.fn]
  let aa : Addr := [.arg,.arg]
  [([],root),
   ([root],root),
   ([root,root,a],f),
   ([root,root,f],a),
   ([root,root,f,a,fa,af,aa],ff),
   ([root,root,f,a,ff,af,aa],fa),
   ([root,root,f,a,ff,fa,aa],af),
   ([root,root,f,a,ff,fa,af],aa),
   ([root,root,aa],fa),
   ([root,root,fa],aa),
   ([root,root,fa,aa,a],f),
   ([root,root,fa,aa,f],a),
   ([root],a),
   ([root,a],root),
   ([root,a,root,fa,af,aa],ff),
   ([root,a,root,ff,af,aa],fa),
   ([root,a,root,ff,fa,aa],af),
   ([root,a,root,ff,fa,af],aa),
   ([root,a,aa],af),
   ([root,a,af],aa),
   ([root,a,af,aa],root),
   ([root],aa),
   ([root,aa],root),
   ([root,aa,root,a],f),
   ([root,aa,root,f],a),
   ([root,aa],a),
   ([root,aa,a],root)]

private theorem cached : tests = generatedTests := by decide +kernel

private theorem scripts : ∀ x ∈ tests, RepresentativePortReplay.FamilyScript term (x.1 ++ [x.2]) := by
  rw [cached]
  exact fun _ mem => FamilyScriptSearch.checked_sound mem

def run (s : RefState) := CopyScopeReplay.run (FamilyWitnessReference.answer pins term tests) 80 s

theorem path (A : Placement) : Trace (Fires witnessed term) (run (refInit A term)).1
    (refInit A term) (run (refInit A term)).2 :=
  CopyScopeReplay.trace (fun h => FamilyWitnessReference.justified closed scripts h) _ _

def accepted (s : RefState) : Bool :=
  let z := (run s).2
  ReferenceCertificate.stopped z.net && Readback.graphRoot? (graphOf z.net) == some identity


end S8S10.PortOrigin.ThreeCallsAllPlacements
