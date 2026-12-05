import S8S10.NativeLamDynamicCheck
import S8S10.NativeLamNonfrontKeys
import S8S10.CompilerSyntaxRead

/-! For a non-front request, compiler syntax of the selected body
implies the dynamic old lambda-copy check. Binder corridors may include
negative fans, but their keys cannot overwrite the selected request. -/
namespace S8S10.PortOrigin.NativeLamSyntaxCheck
open Compiler (SyntaxAt BinderReadPath)
open NativeLamDynamicCheck (Check)
open NativeLamDynamicFrames (Choice)
open NativeBalancedFanRead (rawMove action)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (fork)
open FanNativeWires (Regular)

private theorem binder_mate_nonprincipal (reg : Regular g)
    (path : BinderReadPath g e (.port owner 1)) (wire : g.HasWire e (.port peer 0)) : False := by
  cases path with
  | direct found => cases unique_mate reg.unique wire found
  | via found aux fan rest =>
    have slot := (Endpoint.port.inj (unique_mate reg.unique wire found)).2
    rcases aux with first|second
    · rw [first] at slot; cases slot
    · rw [second] at slot; cases slot

private theorem at_wire (reg : Regular r.net)
    (wire : r.net.HasWire e (.port v slot)) (node : (v,tag) ∈ r.net.nodes) :
    rawMove r.net (labelKey r) e ctx = action (some (tag,labelKey r v tag)) v slot ctx := by
  simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg node,Option.map_some]

private theorem binder_check (reg : Regular r.net)
    (live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .dupNeg)
    (target : record r f.negativeId .dupNeg = some tree) (decoded : fork tree = some (q,false))
    (owner : (v,.lam) ∈ r.net.nodes) (path : BinderReadPath r.net e (.port v 1))
    (prefer : Choice f frames b)
    (head : (ctx (labelKey r f.negativeId .dupNeg)).head? = some b) :
    Check r f fuel frames (e,ctx) := by
  have go {e end_} (walk : BinderReadPath r.net e end_) (fin : end_ = .port v 1) :
      ∀ {fuel ctx}, (ctx (labelKey r f.negativeId .dupNeg)).head? = some b →
        Check r f fuel frames (e,ctx) := by
    induction walk with
    | direct near =>
      intro fuel ctx head
      cases fuel with
      | zero => trivial
      | succ k =>
        have wire : r.net.HasWire _ (.port v 1) := fin ▸ near
        have read : rawMove r.net (labelKey r) _ ctx = (.binder v,ctx) := at_wire reg wire owner
        by_cases copied : v = f.positiveId
        · cases stack : ctx (labelKey r f.negativeId .dupNeg) with
          | nil => rw [stack] at head; cases head
          | cons x tail =>
            rw [stack] at head
            obtain rfl := Option.some.inj head
            simpa only [Check,read,if_pos copied,stack] using prefer
        · simp only [Check,read,if_neg copied]
    | @via sink src id slot wire aux fan tail ih =>
      intro fuel ctx head
      cases fuel with
      | zero => trivial
      | succ k =>
        have away : id ≠ f.negativeId := by
          intro eq
          subst id
          exact binder_mate_nonprincipal reg (fin ▸ tail) live.2.2.2.2.2.symm
        have rq := NativeLamNonfrontKeys.request_labelKey target decoded
        have different : labelKey r id .dupNeg ≠ labelKey r f.negativeId .dupNeg := by
          rw [rq]
          exact NativeLamNonfrontKeys.other_labelKey_ne target decoded away
        have same (c : Bool) :
            ((FanContext.push (labelKey r id .dupNeg) c ctx) (labelKey r f.negativeId .dupNeg)).head? = some b := by
          simpa [FanContext.push,Ne.symm different] using head
        rcases aux with rfl|rfl
        · have step : rawMove r.net (labelKey r) sink ctx =
              (.follow (.port id 0),FanContext.push (labelKey r id .dupNeg) false ctx) :=
            at_wire reg wire fan
          simpa only [Check,step] using ih fin (fuel := k) (same false)
        · have step : rawMove r.net (labelKey r) sink ctx =
              (.follow (.port id 0),FanContext.push (labelKey r id .dupNeg) true ctx) :=
            at_wire reg wire fan
          simpa only [Check,step] using ih fin (fuel := k) (same true)
  exact go path rfl head

/-- A selected syntactic body with the actual incoming branch bit keeps
that bit at every inspected copied-binder use. Old copied-owner visits
may repeat; each new frame agrees on the same branch. -/
theorem syntax_check (reg : Regular r.net)
    (live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .dupNeg)
    (target : record r f.negativeId .dupNeg = some tree) (decoded : fork tree = some (q,false))
    (syntaxBody : SyntaxAt r.net env e t)
    (prefer : Choice f frames b)
    (head : (ctx (labelKey r f.negativeId .dupNeg)).head? = some b) :
    Check r f fuel frames (e,ctx) := by
  induction syntaxBody generalizing fuel frames with
  | var _ _ node path => exact binder_check reg live target decoded node path prefer head
  | @lam endpoint env value v node wire _ ih =>
    cases fuel with
    | zero => trivial
    | succ k =>
      have read : rawMove r.net (labelKey r) endpoint ctx = (.abstraction v,ctx) := at_wire reg wire node
      by_cases copied : v = f.positiveId
      · subst v
        cases stack : ctx (labelKey r f.negativeId .dupNeg) with
        | nil => rw [stack] at head; cases head
        | cons x tail =>
          rw [stack] at head
          obtain rfl := Option.some.inj head
          simpa only [Check,read,if_pos rfl,stack] using ih (fuel := k) (Choice.cons_copied prefer)
      · simpa only [Check,read,if_neg copied] using ih (fuel := k) (Choice.cons_kept prefer copied)
  | @app endpoint env fterm aterm v node wire _ _ left right =>
    cases fuel with
    | zero => trivial
    | succ k =>
      have read : rawMove r.net (labelKey r) endpoint ctx =
          (.application (.port v 0) (.port v 1),ctx) := at_wire reg wire node
      simpa only [Check,read] using And.intro (left (fuel := k) prefer) (right (fuel := k) prefer)
  | @lapp endpoint env fterm aterm v node wire _ _ left right =>
    cases fuel with
    | zero => trivial
    | succ k =>
      have read : rawMove r.net (labelKey r) endpoint ctx =
          (.application (.port v 2) (.port v 1),ctx) := at_wire reg wire node
      simpa only [Check,read] using And.intro (left (fuel := k) prefer) (right (fuel := k) prefer)

end S8S10.PortOrigin.NativeLamSyntaxCheck
