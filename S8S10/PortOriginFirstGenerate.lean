import S8S10.PortOriginFirstCore

/-! Reproduce the explicit bounded certificates from the original executable
checker. From the repository root, after building PortOriginFirstCore:

    lake env lean --run S8S10/PortOriginFirstGenerate.lean --check
    lake env lean --run S8S10/PortOriginFirstGenerate.lean --write

Generation is not a proof: generated leaves use `decide +kernel`, and every
internal node separately proves its complete move list, absence of fans, and
liveness. The original PortOriginFirst target must still be built afterwards.
The history counts in comments only choose a split; no theorem trusts them.
-/
namespace S8S10.PortOrigin.First.Generate

private structure Output where
  states : List String := []
  a : List String := []
  b : List String := []
  c : List String := []
  d : List String := []

private def suffix (p : List Nat) := String.join (p.map toString)
private def name (p : List Nat) := "certificate_" ++ suffix p
private def state (p : List Nat) := if p.isEmpty then "Trace.openStart" else "branch_" ++ suffix p
private def move (m : Trace.Move) := s!"⟨{m.i}, {m.j}, {reprStr m.a}, {reprStr m.b}⟩"

private def addProof (p : List Nat) (proof : String) (o : Output) : Output :=
  if p.take 2 == [0,0] then { o with a := o.a ++ [proof] }
  else if p.take 2 == [0,1] || p == [0] then { o with b := o.b ++ [proof] }
  else if p.take 2 == [1,0] then { o with c := o.c ++ [proof] }
  else { o with d := o.d ++ [proof] }

private partial def generate (out : IO.Ref Output) (budget : Nat) (p : List Nat)
    (r : RefState) : IO Unit := do
  let count := (firstDepths budget r).length
  let declaration := s!"theorem {name p} : check openGoal {budget} {state p} = true := by"
  if count ≤ 8 then
    out.modify (addProof p (s!"/-- Kernel check of the subtree with prefix {p}; {count} first-meeting histories. -/\n" ++ declaration ++ "\n  decide +kernel"))
  else
    if budget == 0 then throw (IO.userError "exhausted split budget")
    let ms := moves r.net
    for (m,k) in ms.zipIdx do
      if k ≥ 10 then throw (IO.userError "prefix naming requires single-digit indices")
      let line := s!"def {state (p++[k])} : RefState := ({move m} : Trace.Move).fire {state p}"
      out.modify fun o => { o with states := o.states ++ [line] }
      generate out (budget-1) (p++[k]) (m.fire r)
    let exprs := ms.zipIdx.map fun (_,k) => s!"check openGoal {budget-1} {state (p++[k])}"
    let conjunction := exprs.foldr (fun e rest => s!"({e} && {rest})") "true"
    let thms := ms.zipIdx.map fun (_,k) => name (p++[k])
    let proof := declaration ++
      s!"\n  apply check_of_moves (ms := [{String.intercalate ", " (ms.map move)}])" ++
      "\n  · decide +kernel\n  · decide +kernel\n  · rfl" ++
      s!"\n  · change {conjunction} = true" ++
      s!"\n    simp only [{String.intercalate ", " thms}, Bool.and_self]"
    out.modify (addProof p proof)

private def sources (o : Output) : List (String × String) := Id.run do
  let states := "import S8S10.PortOriginFirstCore\n\nnamespace S8S10.PortOrigin.First.Certificate\n\n/- Concrete prefixes used only to split kernel reductions. Each successor is\n   an ordinary Move.fire; the proof modules separately check all available moves. -/\n\n" ++
    String.intercalate "\n" o.states ++ "\n\nend S8S10.PortOrigin.First.Certificate\n"
  let mut files := [("S8S10/PortOriginFirstStates.lean", states)]
  let mut prior := "States"
  for (part, proofs) in [("A",o.a),("B",o.b),("C",o.c),("D",o.d)] do
    let contents := s!"import S8S10.PortOriginFirst{prior}\n\n" ++
      "/- The import chain deliberately serializes these bounded kernel checks under\n   ordinary `lake build`, avoiding simultaneous memory-heavy certificates. -/\nnamespace S8S10.PortOrigin.First.Certificate\n\nset_option maxRecDepth 50000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\n" ++
      String.intercalate "\n\n" proofs ++ "\n\nend S8S10.PortOrigin.First.Certificate\n"
    files := files ++ [(s!"S8S10/PortOriginFirstPart{part}.lean", contents)]
    prior := "Part" ++ part
  return files

/-- Generate source text only; the kernel checks remain in the generated files. -/
def run (args : List String) : IO Unit := do
  unless args == ["--check"] || args == ["--write"] do
    throw (IO.userError "expected --check or --write (run from repository root)")
  let out ← IO.mkRef ({} : Output)
  generate out 11 [] Trace.openStart
  let result ← out.get
  for (path, contents) in sources result do
    if args == ["--write"] then
      IO.FS.writeFile path contents
      IO.println s!"wrote {path}"
    else
      let actual ← IO.FS.readFile path
      unless actual == contents do throw (IO.userError s!"generated source differs: {path}")
      IO.println s!"matches {path}"
  IO.println s!"{result.states.length} concrete prefixes; {result.a.length + result.b.length + result.c.length + result.d.length} subtree theorems"

end S8S10.PortOrigin.First.Generate

def main (args : List String) : IO Unit := S8S10.PortOrigin.First.Generate.run args
