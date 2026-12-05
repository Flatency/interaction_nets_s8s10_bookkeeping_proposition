import S8S10.RepeatedSecondPublicAnn

namespace S8S10.PortOrigin.RepeatedFinalAnnShapes
open RepeatedSource (source siteF siteX innerAfter)
open GroupedRequestOrigins (History Request)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def offset (b : Bool) : Nat := if b then 26 else 18
def positiveId (b : Bool) : Nat := if b then 65 else 58
def negativeId (b : Bool) : Nat := if b then 66 else 59
def state (b : Bool) := RepeatedSuffixCandidate.run RepeatedSuffixCandidate.start
  (RepeatedSuffixCandidate.moves.take (offset b))
abbrev graph := RepeatedSuffixCandidate.start.initialNet

theorem actual_initial (b : Bool) : (state b).initialNet = graph := by cases b <;> rfl

def key (b : Bool) := (ProducerBindingTransport.key (state b) (positiveId b) (negativeId b)).get
  (by cases b <;> decide +kernel)
theorem named (b : Bool) : ProducerBindingTransport.key (state b) (positiveId b) (negativeId b) = some (key b) :=
  (Option.some_get _).symm

def object (b : Bool) : History := .copy (.source [.fn]) [siteF (!b)]
  (.source [.arg,.body,.arg])
def moving (b : Bool) : Request :=
  ⟨.copy (.source [.fn]) [siteF (!b)] (.source [.arg,.body,.fn]),
    siteX true,⟨[siteX false],[siteX true]⟩⟩
def sockets (b : Bool) : GroupedLambdaSockets.Sockets :=
  let axis := Branches.mk ((moving b).through false (object b)).marks
    ((moving b).through true (object b)).marks
  ⟨axis,axis⟩

theorem positive_origin (b : Bool) : FrozenSocketOrigins.locate graph (key b).1 =
    some (.front (.node .lam (object b)) 0 (moving b)) := by cases b <;> rfl
theorem negative_origin (b : Bool) : FrozenSocketOrigins.locate graph (key b).2 =
    some (.front (.node .lam (object b)) 1 (moving b)) := by cases b <;> rfl
theorem decoded (b : Bool) : GroupedLambdaSockets.fromKey graph (key b) = some (sockets b) := by
  cases b <;> rfl

theorem lexical (b side : Bool) (use : Source.Addr) (mem : use ∈ (moving b).uses.get side) :
    Source.binderAt source use = some [.arg,.body,.fn] := by
  cases side <;> obtain rfl := List.mem_singleton.mp mem <;> decide +kernel
theorem separated (b : Bool) : ∀ use ∈ (moving b).uses.first, use ∉ (moving b).uses.second := by
  intro use mem; obtain rfl := List.mem_singleton.mp mem
  change ¬ siteX false ∈ [siteX true]
  decide +kernel

theorem no_return (b : Bool) : MultiOwnerBodyReturn.fromKey source graph (key b) = none := by cases b <;> rfl
theorem no_identity (b : Bool) : IdentityCallerWindow.decode source graph (key b) = none := by cases b <;> rfl
theorem no_native (b : Bool) : NativeBinderSocketRead.decode source graph (key b) = none := by cases b <;> rfl
theorem no_birth (b : Bool) : BinderSocketBirth.decode source graph (key b) = none := by cases b <;> rfl
theorem no_copy (b : Bool) : DynamicCopySockets.pin graph (key b).1 false = none := by cases b <;> rfl
theorem no_window (b : Bool) : LampingBinderCut.window graph (key b) = none := by cases b <;> rfl
theorem no_input (b : Bool) : InputGraphSocketBindings.exposure source graph (key b) = none := by cases b <;> rfl
theorem no_residual (b : Bool) : GroupedResidualPins.decode graph (key b) = none := by cases b <;> rfl
theorem no_eager (b : Bool) : EagerBodyPins.decode graph (key b) = none := by cases b <;> rfl
theorem history_decoded (b : Bool) : PortHistoryDecoder.decode graph (key b) =
    some (.start (.body (sockets b))) := by cases b <;> rfl

/-- Contract the outer source call, the selected callee application, and its
inner duplicating beta; leave both identity copies present. -/
def script (b : Bool) : List Source.Addr := [[],innerAfter (!b),innerAfter (!b)]
def snapshot (b : Bool) := (FiniteSourceHistory.run (FiniteSourceHistory.initial source) (script b)).get
  (by cases b <;> decide +kernel)
theorem source_snapshot (b : Bool) :
    FiniteSourceHistory.run (FiniteSourceHistory.initial source) (script b) = some (snapshot b) :=
  (Option.some_get _).symm
def rows (b : Bool) := SparseGroupedSource.observe source (snapshot b) (sockets b)
theorem diagonal_report (b : Bool) :
    SparseGroupedSource.reports source graph (key b) (script b) (rows b) ∧
      BindingChoice.select (rows b) = some true := by
  refine ⟨⟨sockets b,snapshot b,decoded b,source_snapshot b,rfl,?_⟩,?_⟩
  · intro i j; cases b <;> cases i <;> cases j <;> decide +kernel
  · cases b <;> decide +kernel
end S8S10.PortOrigin.RepeatedFinalAnnShapes
