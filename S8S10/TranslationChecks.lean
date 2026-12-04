import S8S10.Translation

namespace S8S10.TranslationChecks
open S8S10

private def idTerm : Term := .lam (.var 0)
private def doubled : Term := .lam (.app (.var 0) (.var 0))
private def captures : Term := .lam (.app (.lam (.lam (.var 1))) (.var 0))

-- The frozen compiler emits an actual fan and the NF request.
example : ((frozenRoot doubled).nodes.map Prod.snd).count .dupNeg = 1 := by decide +kernel
example : ((frozenRoot doubled).nodes.map Prod.snd).count .nfrcNeg = 1 := by decide +kernel
example : ((frozenRoot doubled).nodes.map Prod.snd).count .app = 0 := by decide +kernel
example : ((frozenRoot (.lam idTerm)).nodes.map Prod.snd).count .eraNeg = 1 := by decide +kernel
example : ((frozenRoot idTerm).nodes.map Prod.snd).count .dupNeg = 0 := by decide +kernel

-- A beta step strictly below a lambda retains a reference to its outer binder.
example : Term.nextBeta captures = some (.lam (.lam (.var 1))) := by decide +kernel
example : Term.normal (.lam (.lam (.var 1))) = true := by decide +kernel
example : Term.normal captures = false := by decide +kernel
example : Term.nextBeta (.app idTerm idTerm) = some idTerm := by decide +kernel

private def mixed : Net Tag :=
  compileRoot (fun p => p == [.body,.fn]) (.lam (.app (.app (.var 0) (.var 0)) (.var 0)))

-- Path choice changes exactly the inner operator; binder uses split as 1 + 2.
example : mixed.nodes = [(0,.nfrcNeg),(1,.lam),(2,.lapp),(3,.app),(4,.dupNeg),(5,.dupNeg)] := by decide
example : mixed.wires.contains (.port 2 2,.port 3 2) = true := by decide
example : mixed.wires.contains (.port 4 1,.port 3 0) = true := by decide
example : mixed.wires.contains (.port 5 1,.port 3 1) = true := by decide
example : mixed.wires.contains (.port 5 2,.port 2 1) = true := by decide
example : mixed.WellFormed nativeSignature [.neg] := by decide
example : (frozenRoot (.lam idTerm)).WellFormed nativeSignature [.neg] := by decide
example : (rootFragment allLAPP (.lam (.var 1))).2 = [(0,.port 1 2)] := by decide
example : Term.normalizeFor 1 captures = some (.lam (.lam (.var 1))) := by decide
example : Term.normalizeFor 0 captures = none := by decide

end S8S10.TranslationChecks
