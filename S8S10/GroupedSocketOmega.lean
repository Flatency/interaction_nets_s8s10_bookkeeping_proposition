import S8S10.GroupedSocketExamples
import S8S10.GroupedWindowRetention
import S8S10.OmegaDynamicSource
import S8S10.SourceHistoryContext

namespace S8S10.PortOrigin.GroupedSocketOmega

open Source (Addr)
open Development (Mark Marked)
open ReferenceExamples (omega)
open GroupedSocketExamples (rectangle)
open FiniteSourceHistory (initial step run)
open GroupedLambdaSockets (At fromKey locate reports cells)
open RepeatedLocalHistory (subtree)
open LambdaSocketRows (Row Answer marks)

def left : Addr := [.body,.fn,.arg]
def right : Addr := [.body,.arg]
def source := Term.lam (.app (.app (.var 0) rectangle) omega)
def place : Placement := fun p => p == left || p == (left ++ Source.innerRedex)
def start := refInit place source
def moves : List Trace.Move := [⟨5,4,.lam,.app⟩,⟨14,13,.lam,.app⟩,⟨12,10,.lam,.dupNeg⟩,⟨17,16,.lam,.dupNeg⟩]
def meet_ := Trace.runScript start moves
theorem no_nf (v : Term) : ¬ source.NormalFormOf v := SourceHistoryContext.no_normal_form_under_binder rectangle v
theorem closed : source.Closed := by
  have weakened : Term.Scoped 1 rectangle := by
    change Term.Scoped 1 (Term.app (.lam GroupedSocketExamples.body3) (.lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 1)))))
    simp [Term.Scoped,GroupedSocketExamples.body3]
  simp [source,Term.Closed,Term.Scoped,weakened,omega,ReferenceExamples.dupTerm]

theorem reached (o : Oracle) : Schedule.Steps (RefStep o) 4 start meet_ :=
  Trace.script_reachable o start moves (by decide +kernel)
theorem active : HistoryOracle.LiveFan meet_ 28 33 := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire; decide +kernel

def key := (ProducerBindingTransport.key meet_ 28 33).get (by decide +kernel)
def tickets := (fromKey start.net key).get (by decide +kernel)
def pre : List Addr := [left ++ Source.innerRedex,left]
def before_ := (run (initial source) pre).get (by decide +kernel)
theorem ran : run (initial source) pre = some before_ := (Option.some_get _).symm

def part := (subtree before_ left).get (by decide +kernel)
def rows (i : Bool) := (locate source before_ tickets i).get (by cases i <;> decide +kernel)
def a (i : Bool) := (GroupedLambdaSockets.read (rows i) before_).get (by cases i <;> decide +kernel)
theorem saved : reports At source start.net key pre (cells a) := by
  refine ⟨tickets,a,before_,(Option.some_get _).symm,ran,fun i => ?_,rfl⟩
  exact ⟨pre,[],before_,rows i,by simp,ran,(Option.some_get _).symm,(Option.some_get _).symm⟩

theorem counts (i j : Bool) : ((cells a) i j).map List.length = some (if i then 2 else 1) := by
  cases i <;> cases j <;> decide +kernel

theorem selects : BindingChoice.select (cells a) = some false := by decide +kernel

def omegaCall : OmegaDynamicSource.Call :=
  ⟨⟨right,[]⟩,OmegaDynamicSource.original (right ++ [.fn]),OmegaDynamicSource.original (right ++ [.arg])⟩
def loop : Nat → OmegaDynamicSource.Call
  | 0 => omegaCall
  | n+1 => (loop n).next

def withRight (r : Marked) : Marked := match before_ with
  | .lam b (.app m f _) => .lam b (.app m f r)
  | x => x
def state (n : Nat) := withRight (loop n).term

private theorem tick (n : Nat) : step (state n) right = some (state (n+1)) := by
  change step (.lam _ (.app _ _ (loop n).term)) [.body,.arg] = _
  rw [FiniteSourceHistory.step_body,FiniteSourceHistory.step_arg,OmegaDynamicSource.beta]; rfl

def script (n : Nat) := pre ++ List.replicate n right
theorem legal (n : Nat) : run (initial source) (script n) = some (state n) := by
  induction n with
  | zero => exact ran
  | succ n ih =>
    have eq : script (n+1) = script n ++ [right] := by simp [script,List.replicate_succ',List.append_assoc]
    rw [eq,CompiledIdentityBinding.after_script ih,tick]

/-- The same complete table is available on arbitrarily long legal scripts.
    Re-reading all saved leaves at the late state gives exactly the same
    answers, including the raw copy words and list order. -/
theorem every_delay (n : Nat) :
    reports At source start.net key (script n) (cells a) ∧
    ∀ i, GroupedLambdaSockets.read (rows i) (state n) = some (a i) := by
  refine ⟨GroupedWindowRetention.append saved (legal n),fun i => ?_⟩
  have local_ : GroupedWindowRetention.localRows part (rows i) = true := by cases i <;> decide +kernel
  have fixed : subtree (state n) left = some part := by rfl
  have eq := GroupedWindowRetention.keep ran (legal n) (p := left) (q := left)
    (show subtree before_ left = some part from (Option.some_get _).symm) fixed local_
  exact eq.symm.trans (Option.some_get _).symm

end S8S10.PortOrigin.GroupedSocketOmega
