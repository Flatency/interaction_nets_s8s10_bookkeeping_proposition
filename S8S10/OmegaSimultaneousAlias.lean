import S8S10.StaticDecisionTraces

namespace S8S10.PortOrigin.OmegaSimultaneousAlias

open ReferenceExamples (omega)
open Schedule (Trace)
open FrontCopyFanHistory (compareRequests)
open OmegaPrefixReplay (conservative)
open StaticDecisionTraces (Key staticPair Extends)
open SourceDecisionView (Inputs Site Collision)
open SourceBindingAgreement (Read)

private theorem closed : omega.Closed := by
  simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
private abbrev seed := refInit allLAPP omega
private def spread : Trace.Move := ⟨25,34,.lam,.dupNeg⟩
def frontier := NativeCoverageTree.next compareRequests (conservative 15) spread
def frames := (conservative 15).past.reverse ++
  [frameOf compareRequests (conservative 15) spread.i spread.j spread.a spread.b]

theorem strict_prefix : Trace (SourceReadMachine.Fires omega) frames seed frontier := by
  have prefixRun := (SourceReadMachine.trace_iff closed (.nil (s := seed))).mpr
    ⟨OmegaPrefixReplay.conservative_path,1,by decide +kernel⟩
  have copy := NativeCoverageTree.next_fire (o := compareRequests)
    (show spread ∈ First.moves (conservative 15).net by decide +kernel)
  exact prefixRun.append (.cons (SourceReadMachine.of_justified copy (by intro b bit; cases bit)) .nil)

theorem length : frames.length = 16 := by decide +kernel

/-- Sites are picked by their physical principals. A patch is never part
    of a move. The two waiting operands occupy distinct pairs. -/
inductive Pair | binderCopy | functionUse | argumentUse deriving DecidableEq

def Pair.move : Pair → Trace.Move
  | .binderCopy => ⟨40,35,.dupPos,.dupNeg⟩
  | .functionUse => ⟨36,31,.dupPos,.dupNeg⟩
  | .argumentUse => ⟨37,30,.dupPos,.dupNeg⟩

def Pair.sourceDepth : Pair → Nat | .binderCopy => 2 | _ => 1
def Pair.ann : Pair → Bool | .binderCopy => false | _ => true

def key : Key := some ([.arg],[.arg,.body,.arg])

set_option maxRecDepth 100000 in
theorem static_keys (c : Pair) : staticPair frontier c.move.i c.move.j = (key,key) := by
  cases c <;> decide +kernel

private theorem enabled (c : Pair) : c.move ∈ First.moves frontier.net := by
  cases c <;> decide +kernel

theorem live (c : Pair) : HistoryOracle.LiveFan frontier c.move.i c.move.j := by
  cases c <;> exact (First.mem_moves ..).mp (enabled _)

set_option maxRecDepth 100000 in
/-- Develop the actual marked source at its root and read the four
    cells. The query uses the two generating sockets of this waiting pair. -/
theorem window (c : Pair) : ∃ rows,
    Read omega frontier c.move.i c.move.j (List.replicate c.sourceDepth []) rows ∧
      BindingChoice.select rows = some c.ann := by
  have src : frontier.source? = some omega := by decide +kernel
  apply (SourceBindingAgreement.read_iff src).mpr
  apply Or.inl
  cases c <;> simp only [Pair.ann,FanBindingSearch.Witness] <;> decide +kernel

/-- For every finite source script exposing this pair, the full table of
    binder marks and the choice agree with the concrete witness. -/
theorem every_window (c : Pair) :
    ∃ rows, Read omega frontier c.move.i c.move.j (List.replicate c.sourceDepth []) rows ∧
      ∀ {ys other}, Read omega frontier c.move.i c.move.j ys other →
        SourceBindingAgreement.binderTable other = SourceBindingAgreement.binderTable rows ∧
        ∀ d, PreservesBinding (BindingChoice.binding other) d ↔ d = c.ann := by
  obtain ⟨rows,read,sel⟩ := window c
  refine ⟨rows,read,fun {ys other} hit => ?_⟩
  have eq := SourceBindingAgreement.agreement rfl (live c) (live c) rfl rfl hit read
  have pick := SourceBindingAgreement.same_choice rfl (live c) (live c) rfl rfl hit read
  exact ⟨funext fun i => funext (eq i),((BindingChoice.select_eq_some_iff ..).mp (pick.trans sel)).2⟩

private theorem reached : Trace (RefFire compareRequests) frames seed frontier :=
  ((SourceReadMachine.trace_iff closed (.nil (s := seed))).mp strict_prefix).1

/-- The one- and two-step scripts are shortest for this source reader.
    Count actual source contractions, independently of the native depth. -/
theorem budget (c : Pair) (n : Nat) :
    (∃ xs rows, xs.length ≤ n ∧ Read omega frontier c.move.i c.move.j xs rows) ↔ c.sourceDepth ≤ n := by
  constructor
  · rintro ⟨xs,rows,bound,why⟩
    obtain ⟨base,read,bit⟩ := window c
    have choice := (SourceBindingAgreement.same_choice rfl (live c) (live c) rfl rfl why read).trans bit
    apply Classical.byContradiction
    intro short
    have prev : xs.length ≤ c.sourceDepth - 1 := by omega
    have yes := (SourceReadMachine.bounded_iff closed reached.steps).mpr ⟨xs,rows,prev,why,choice⟩
    have absent : SingleIdentityScheduleAudit.lookup (c.sourceDepth - 1) frontier c.move.i c.move.j = none := by
      set_option maxRecDepth 100000 in
      cases c <;> decide +kernel
    rw [absent] at yes
    contradiction
  · intro enough
    obtain ⟨rows,read,_⟩ := window c
    exact ⟨List.replicate c.sourceDepth [],rows,by simpa using enough,read⟩

/-- An arbitrary delay can fire the other two fans. As long as it leaves
    this pair waiting, the very same scripts and ordered four-cell tables
    are available at its residual. -/
theorem delay (c : Pair) (path : Trace (RefFire o) fs frontier u)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (c.move.i,c.move.j)) :
    HistoryOracle.LiveFan u c.move.i c.move.j ∧ ∀ xs rows,
      Read omega u c.move.i c.move.j xs rows ↔ Read omega frontier c.move.i c.move.j xs rows := by
  have initialLive := live c
  obtain ⟨active,_,away,_⟩ := PropagatedSocket.delay path skip
    (reference_compiled_wellFormed closed reached.steps) initialLive
  have pos := SocketCausality.retained path initialLive.2.1
    (fun f hf => ⟨(away f hf).1,(away f hf).2.1⟩)
  have neg := SocketCausality.retained path initialLive.2.2.1
    (fun f hf => ⟨(away f hf).2.2.1,(away f hf).2.2.2⟩)
  exact ⟨active,fun _ _ => SourceBindingAgreement.read_congr (RefState.initialNet_steps path.steps)
    active initialLive pos neg⟩

theorem may_fire (c : Pair) : ∃ f u, SourceReadMachine.Fires omega frontier f u ∧
    f.positiveId = c.move.i ∧ f.negativeId = c.move.j ∧ f.action.pairing = some c.ann := by
  obtain ⟨rows,read,sel⟩ := window c
  have fire := NativeCoverageTree.next_fire (o := fun _ _ _ => c.ann) (enabled c)
  have choice : (frameOf (fun _ _ _ => c.ann) frontier c.move.i c.move.j c.move.a c.move.b).action.pairing =
      some c.ann := by cases c <;> rfl
  refine ⟨_,_,SourceReadMachine.of_justified fire ?_,rfl,rfl,choice⟩
  intro b bit
  cases Option.some.inj (choice.symm.trans bit)
  exact ⟨_,rows,read,sel⟩

variable {R : SourceTableSemantics.Reader} {P : Inputs}

private def site (inc : Extends R) (admits : P allLAPP omega) (c : Pair) : Site R P :=
  ⟨allLAPP,omega,admits,frames,frontier,c.move.i,c.move.j,
    SourceTableSemantics.mono_trace (P := Read) inc strict_prefix,live c⟩

private theorem allows (inc : Extends R) (admits : P allLAPP omega) (c : Pair) :
    (site inc admits c).allows c.ann := by
  obtain ⟨rows,why,sel⟩ := window c
  exact ⟨_,rows,inc why,sel⟩

def simultaneous (inc : Extends R) (admits : P allLAPP omega) :
    Collision R P (fun r p n => (r,staticPair r p n)) :=
  let c : Collision R P staticPair :=
    ⟨site inc admits .functionUse,site inc admits .binderCopy,
      (static_keys .functionUse).trans (static_keys .binderCopy).symm,
      allows inc admits .functionUse,allows inc admits .binderCopy⟩
  c.withState rfl

/-- Even a common parameter computed from the entire current net and its
    schedule history cannot distinguish these two requests. -/
theorem no_shared_state_rule (choose : RefState → Key × Key → Bool) :
    ¬ ∀ c : Pair, choose frontier (staticPair frontier c.move.i c.move.j) = c.ann := by
  intro fits
  have comm := fits .binderCopy
  have ann := fits .functionUse
  rw [static_keys] at comm ann
  exact Bool.noConfusion (comm.symm.trans ann)

end S8S10.PortOrigin.OmegaSimultaneousAlias
