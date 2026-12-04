import S8S10.ThreeUseResidualBindings
import S8S10.LambdaSiblingDecision
import S8S10.IdentityForkSourceTable

namespace S8S10.PortOrigin.DeepForkExample

def placement : Placement := fun _ => true

def body : Term :=
  let x := Term.var 0
  .app (.app (.app (.app x x) x) x) x

def source : Term := .app (.lam body) (.lam (.var 0))

theorem closed : source.Closed := by simp [source,body,Term.Closed,Term.Scoped]

def initial := refInit placement source

private def prefixMoves : List Trace.Move :=
  [⟨2,1,.lam,.app⟩,⟨11,7,.lam,.dupNeg⟩,⟨13,9,.lam,.dupNeg⟩,⟨17,10,.lam,.dupNeg⟩]

def firstMeeting := Trace.runScript initial prefixMoves

/-- Follow the two surviving fronts to their spread, look up its compiler fork,
    and read the lexical bindings in the five-copy root beta contractum. -/
def table (r : RefState) (p n : Nat) (i j : Bool) : Option (List SourceWindowBinding.Wire) := do
  let (spread,_) ← ThreeUseResidualBindings.pairBirth p n r.past
  let d ← Compiler.CompiledForks.rootLookup placement source spread.negativeId
  IdentityForkSourceTable.defaultTable r [] d i j

def answer (r : RefState) (p n : Nat) := BindingChoice.select (table r p n)

def oracle (r : RefState) (p n : Nat) : Bool := (answer r p n).getD false

def fireFan (bit : Bool) (r : RefState) (p n : Nat) : RefState :=
  ⟨contract nativeSignature r.net p n .dupPos .dupNeg ((nativeRhs bit .dupPos .dupNeg).getD default),
   frameOf (fun _ _ _ => bit) r p n .dupPos .dupNeg :: r.past⟩

def secondMeeting := fireFan (oracle firstMeeting 14 15) firstMeeting 14 15
def meeting := fireFan (oracle secondMeeting 18 19) secondMeeting 18 19

private instance (g : Net Tag) (p n : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g p n a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

theorem first_reached (o : Oracle) : Schedule.Steps (RefStep o) 4 initial firstMeeting :=
  Trace.script_reachable o initial prefixMoves (by decide +kernel)

theorem first_active : ActiveAt nativeSignature firstMeeting.net 14 15 .dupPos .dupNeg := by decide +kernel
theorem first_answer : answer firstMeeting 14 15 = some true := by decide +kernel
theorem second_active : ActiveAt nativeSignature secondMeeting.net 18 19 .dupPos .dupNeg := by decide +kernel
theorem second_answer : answer secondMeeting 18 19 = some true := by decide +kernel
theorem active : ActiveAt nativeSignature meeting.net 22 23 .dupPos .dupNeg := by decide +kernel
theorem deep_answer : answer meeting 22 23 = some true := by decide +kernel

/-- Diagonal cells retain every lexical binding in compiler order. Reading
    the right child twice refines the original three-use arm down to singletons. -/
theorem wire_counts (i j : Bool) :
    (table firstMeeting 14 15 i j).map List.length = some (if i == j then (if i then 3 else 2) else 0) ∧
    (table secondMeeting 18 19 i j).map List.length = some (if i == j then (if i then 2 else 1) else 0) ∧
    (table meeting 22 23 i j).map List.length = some (if i == j then 1 else 0) := by
  cases i <;> cases j <;> decide +kernel

theorem fan_step (o : Oracle) (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) :
    RefStep o r (fireFan (o r p n) r p n) := by
  have patch : nativeRhs (o r p n) .dupPos .dupNeg =
      some ((nativeRhs (o r p n) .dupPos .dupNeg).getD default) := by cases o r p n <;> rfl
  exact ⟨_,RefFire.fire (oracle := o) live patch⟩

/-- The first two ANN bits are obtained before their respective contractions.
    Any oracle agreeing at just those active sites replays all six steps. -/
theorem reached_for (o : Oracle) (first : o firstMeeting 14 15 = true)
    (second : o secondMeeting 18 19 = true) :
    Schedule.Steps (RefStep o) 6 initial meeting := by
  have h₁ := fan_step o first_active
  have h₂ := fan_step o second_active
  rw [first] at h₁
  rw [second] at h₂
  have edge₁ : RefStep o firstMeeting secondMeeting := by
    simpa only [secondMeeting,oracle,first_answer,Option.getD_some] using h₁
  have edge₂ : RefStep o secondMeeting meeting := by
    simpa only [meeting,oracle,second_answer,Option.getD_some] using h₂
  exact ((first_reached o).snoc edge₁).snoc edge₂

theorem reached : Schedule.Steps (RefStep oracle) 6 initial meeting :=
  reached_for oracle (by simp [oracle,first_answer]) (by simp [oracle,second_answer])

/-- The deepest sibling decision also follows from its actual third spread
    and survival through the two older ANN firings. No identity descriptor
    is supplied for either front. -/
theorem sibling_decision : FrontCopyFanHistory.compareRequests meeting 22 23 = true := by
  let moves : List Trace.Move :=
    [⟨2,1,.lam,.app⟩,⟨11,7,.lam,.dupNeg⟩,⟨13,9,.lam,.dupNeg⟩]
  let r := Trace.runScript initial moves
  have pre := Trace.script_reachable oracle initial moves (by decide +kernel)
  let f := frameOf oracle r 17 10 .lam .dupNeg
  have spread : RefFire oracle r f firstMeeting := by
    apply RefFire.fire (rhs := (nativeRhs false .lam .dupNeg).getD default)
    · decide +kernel
    · cases oracle r 17 10 <;> rfl
  let g := frameOf oracle firstMeeting 14 15 .dupPos .dupNeg
  let h := frameOf oracle secondMeeting 18 19 .dupPos .dupNeg
  have fire₁ : RefFire oracle firstMeeting g secondMeeting := by
    apply RefFire.fire (rhs := (nativeRhs (oracle firstMeeting 14 15) .dupPos .dupNeg).getD default) first_active
    cases oracle firstMeeting 14 15 <;> rfl
  have fire₂ : RefFire oracle secondMeeting h meeting := by
    apply RefFire.fire (rhs := (nativeRhs (oracle secondMeeting 18 19) .dupPos .dupNeg).getD default) second_active
    cases oracle secondMeeting 18 19 <;> rfl
  have tail : Schedule.Trace (RefFire oracle) [g,h] firstMeeting meeting := .cons fire₁ (.cons fire₂ .nil)
  apply LambdaSiblingDecision.ann closed pre spread rfl rfl tail
  intro frame mem
  rcases List.mem_cons.mp mem with rfl | mem
  · decide +kernel
  obtain rfl := List.mem_singleton.mp mem
  decide +kernel

theorem chronological :
    meeting.past.reverse.map (fun f => (f.positiveId,f.negativeId,f.before.nextId,f.action.pairing)) =
      [(2,1,12,none),(11,7,12,none),(13,9,16,none),(17,10,20,none),
       (14,15,24,some true),(18,19,24,some true)] := by decide +kernel

/-- Read the principal of each compiler fork on the initial net. Both copied
    lambdas follow the second output of their parent fork. The native RHS
    wires the second lambda copy (relative ID 1) to that output (pin 3). -/
theorem ancestry :
    (syntaxLocations initial.net [] (.port 0 0) source).lookup (.lambda 11) = some [.arg] ∧
    Readback.mate initial.net (.port 7 0) = some (.port 2 1) ∧
    Readback.mate initial.net (.port 9 0) = some (.port 7 2) ∧
    Readback.mate initial.net (.port 10 0) = some (.port 9 2) ∧
    (nativeRhs false .lam .dupNeg).bind (fun rhs => rhs.nodes.lookup 1) = some .lam ∧
    (nativeRhs false .lam .dupNeg).bind (fun rhs => Readback.mate rhs (.port 1 0)) = some (.pin 3) ∧
    (ThreeUseResidualBindings.pairBirth 22 23 meeting.past).map
      (fun (f,older) => (f.positiveId,f.negativeId,f.before.nextId,older.length)) = some (17,10,20,3) := by
  decide +kernel

/-- At each of the first two meetings the next pair is still disconnected.
    A COMM on precisely those principals would leave the next pair disconnected. -/
theorem exposure :
    ¬ ActiveAt nativeSignature firstMeeting.net 18 19 .dupPos .dupNeg ∧
    ¬ ActiveAt nativeSignature (fireFan false firstMeeting 14 15).net 18 19 .dupPos .dupNeg ∧
    ¬ ActiveAt nativeSignature secondMeeting.net 22 23 .dupPos .dupNeg ∧
    ¬ ActiveAt nativeSignature (fireFan false secondMeeting 18 19).net 22 23 .dupPos .dupNeg := by
  decide +kernel

end S8S10.PortOrigin.DeepForkExample
