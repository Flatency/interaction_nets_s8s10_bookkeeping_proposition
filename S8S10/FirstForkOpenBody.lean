import S8S10.FirstForkNative
import S8S10.SourceHistoryContext

namespace S8S10.PortOrigin.FirstForkOpenBody

open Source (Addr)
open ReferenceExamples (omega)
open SocketCausality (resolve)
def body := Term.app (.var 0) (.var 0)
def payload := Term.lam (.app (.var 1) (.var 2))
def left := Term.app (.lam body) (.lam payload)
def source := Term.lam (.app (.app (.var 0) left) omega)
def cut : Addr := [.body,.fn,.arg]
def fn_ : Addr := cut ++ [.fn]
def arg_ := FirstForkBinding.object cut []
def divider := fn_ ++ [.body,.arg]
def net := compileRoot (fun _ => false) source
def key := GroupedSocketBirth.pair (.input (.lambda arg_)) (.input (.fork fn_ divider))

theorem closed : source.Closed := by
  simp [source,left,payload,body,Term.Closed,Term.Scoped,omega,ReferenceExamples.dupTerm]

theorem no_nf (nf : Term) : ¬ source.NormalFormOf nf := SourceHistoryContext.no_normal_form_under_binder left nf

/-- The argument is open in k. Its binder y has a use beneath another lambda.
    The other operand diverges. Node numbers here only verify the two input names. -/
theorem ann :
    (∃ w, GroupedLambdaSockets.reports GroupedSocketLamping.Graph source net key [cut] w) ∧
    (∀ w, GroupedLambdaSockets.reports GroupedSocketLamping.Graph source net key [cut] w →
      BindingChoice.select w = some true) := by
  exact FirstForkNative.compiled (fun _ => false) closed (cut := cut) (body := body)
    (actual := .lam payload) (inner := []) (payload := payload) (inside := [.body,.fn]) rfl rfl rfl
    (id := 7) (lamId := 8) (divider := divider) (by decide +kernel) (by decide +kernel)

end S8S10.PortOrigin.FirstForkOpenBody
