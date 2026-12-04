import S8S10.OpenFrontPortsCore

/-! Reuse the already explicit full-move-list splitting skeleton from
PortOriginFirstPartA-D with the different OpenFrontPorts checking predicate.
No PortOriginFirst theorem is used as proof of an OpenFrontPorts leaf: every
leaf is checked afresh by the kernel, and every internal node independently
checks all available moves. Shared concrete prefix states have the same origin.

From the repository root:
  lake env lean --run S8S10/OpenFrontPortsGenerate.lean --check
  lake env lean --run S8S10/OpenFrontPortsGenerate.lean --write
Then build S8S10.OpenFrontPorts and S8S10.OpenFrontPortsAudit.
-/
namespace S8S10.PortOrigin.OpenFrontPorts.Generate

private def occurrences (source needle : String) : Nat :=
  (source.splitOn needle).length - 1

private def requireCount (part needle : String) (expected : Nat) (source : String) : IO Unit := do
  let actual := occurrences source needle
  unless actual == expected do
    throw (IO.userError s!"part {part}: expected {expected} occurrences of '{needle}', found {actual}")

private def replaceChecked (part needle replacement : String) (expected : Nat)
    (source : String) : IO String := do
  requireCount part needle expected source
  return source.replace needle replacement

private def generate (part prior : String) (theorems goals splits : Nat)
    (source : String) : IO String := do
  -- These small shape counts describe the existing splitting skeleton, not its
  -- proofs. Any source drift must be reviewed before new output can be written.
  requireCount part "theorem certificate_" theorems source
  let imports := if part == "A" then
    "import S8S10.OpenFrontPortsCore\nimport S8S10.PortOriginFirstStates\n"
    else s!"import S8S10.OpenFrontPorts{prior}\n"
  let mut contents ← replaceChecked part s!"import S8S10.PortOriginFirst{prior}\n" imports 1 source
  for (needle, replacement, count) in [
      ("namespace S8S10.PortOrigin.First.Certificate", "namespace S8S10.PortOrigin.OpenFrontPorts.Certificate", 1),
      ("end S8S10.PortOrigin.First.Certificate", "end S8S10.PortOrigin.OpenFrontPorts.Certificate", 1),
      ("maxRecDepth 50000", "maxRecDepth 30000", 1),
      ("check openGoal ", "First.check check ", goals),
      ("apply check_of_moves ", "apply First.check_of_moves ", splits),
      (" branch_", " First.Certificate.branch_", goals - if part == "D" then 1 else 0)] do
    contents ← replaceChecked part needle replacement count contents
  requireCount part "First.check check " goals contents
  for stale in ["openGoal", "S8S10.PortOrigin.First.Certificate", "maxRecDepth 50000",
      "import S8S10.PortOriginFirstPart"] do
    requireCount part stale 0 contents
  requireCount part "check_of_moves" 0 (contents.replace "First.check_of_moves" "")
  requireCount part "branch_" 0 (contents.replace "First.Certificate.branch_" "")
  return contents

def run (args : List String) : IO Unit := do
  unless args == ["--check"] || args == ["--write"] do
    throw (IO.userError "expected --check or --write (run from repository root)")
  -- Validate every part before writing any output, including when a later part
  -- has drifted. A failed generation must not leave partially updated sources.
  let mut files : List (String × String) := []
  for (part, prior, theorems, goals, splits) in [
      ("A", "States", 130, 259, 48), ("B", "PartA", 50, 100, 18),
      ("C", "PartB", 11, 21, 4), ("D", "PartC", 51, 103, 19)] do
    let source ← IO.FS.readFile s!"S8S10/PortOriginFirstPart{part}.lean"
    let contents ← generate part prior theorems goals splits source
    files := files ++ [(s!"S8S10/OpenFrontPortsPart{part}.lean", contents)]
  for (path, contents) in files do
    if args == ["--write"] then
      IO.FS.writeFile path contents
      IO.println s!"wrote {path}"
    else
      let actual ← IO.FS.readFile path
      unless actual == contents do throw (IO.userError s!"generated source differs: {path}")
      IO.println s!"matches {path}"

end S8S10.PortOrigin.OpenFrontPorts.Generate

def main (args : List String) : IO Unit := S8S10.PortOrigin.OpenFrontPorts.Generate.run args
