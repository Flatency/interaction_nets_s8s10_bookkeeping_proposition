import S8S10.BodyPlacementGap
import S8S10.SparseBindingEvidence

namespace S8S10.PortOrigin.GateOperandSource

open Source (Addr binderAt)
open Development (Mark Marked)
open GroupedLambdaSockets (Shell Sockets accepts shells)
open FiniteSourceHistory (initial run addresses)
open RepeatedLocalHistory (subtree)
open SourceReportSchedules (Reports Selects)
open BindingChoice (binding select)
open ProducerBindingTransport (Key)

abbrev Wire := Mark × Mark

/-- Find every matching application occurrence in the current term. The stored
    subtree is its current operand, which may have been supplied by substitution. -/
def applications (t : Term) (s : Marked) (ticket : Mark) : List Shell :=
  (addresses s).filterMap fun p => do
    let .app m _ arg ← subtree s p | none
    guard (accepts t ticket m)
    return (p,m,arg)

theorem application_iff : (p,m,arg) ∈ applications t s ticket ↔
    (∃ f, subtree s p = some (.app m f arg)) ∧ accepts t ticket m = true := by
  constructor
  · intro mem
    obtain ⟨q,_,hit⟩ := List.mem_filterMap.mp mem
    cases sub : subtree s q with
    | none => simp [sub] at hit
    | some obj => cases obj with
      | var | lam => simp [sub] at hit
      | app n f a =>
        by_cases ok : accepts t ticket n = true
        · simp [sub,ok,guard] at hit
          obtain ⟨rfl,rfl,rfl⟩ := hit
          exact ⟨⟨f,sub⟩,ok⟩
        · simp [sub,ok,guard,bind,Option.bind] at hit
  · rintro ⟨⟨f,sub⟩,ok⟩
    have atM : RepeatedSource.markAt s p = some m := by
      simpa using (DynamicBinderPorts.under sub []).trans (show RepeatedSource.markAt (.app m f arg) [] = some m from rfl)
    exact List.mem_filterMap.mpr ⟨p,SourceMarkWords.address_mem atM,by simp [sub,ok,guard]⟩

def between (s : Marked) (lam app : Shell) : List Wire :=
  (LambdaSocketRows.leaves (app.1 ++ [.arg]) app.2.2).filterMap fun (v,x) =>
    if binderAt s.erase v == some lam.1 then some (x,lam.2.1) else none

/-- Positive wires remain evidence even if another ticket in either arm is missing. -/
def wires (t : Term) (s : Marked) (k : Sockets) (i j : Bool) : List Wire :=
  (SparseGroupedSource.candidates t s (k.positive.get i)).flatMap fun p =>
    ((k.negative.get j).flatMap (applications t s)).flatMap (between s p)

theorem mem_between {p a : Shell} : (x,b) ∈ between s p a ↔ b = p.2.1 ∧
    ∃ v, (v,x) ∈ LambdaSocketRows.leaves (a.1 ++ [.arg]) a.2.2 ∧ binderAt s.erase v = some p.1 := by
  constructor
  · intro mem
    obtain ⟨⟨v,z⟩,atV,edge⟩ := List.mem_filterMap.mp mem
    dsimp only at edge
    split at edge <;> try contradiction
    cases edge
    exact ⟨rfl,v,atV,beq_iff_eq.mp (by assumption)⟩
  · rintro ⟨rfl,v,atV,bound⟩
    exact List.mem_filterMap.mpr ⟨(v,x),atV,by simp [bound]⟩

/-- A cell retains exactly lexical edges from variables inside a matched
    operand to a matched lambda. No test compares the two producer requests. -/
theorem mem_wires : (x,b) ∈ wires t s k i j ↔
    ∃ pt ∈ k.positive.get i, ∃ nt ∈ k.negative.get j,
      ∃ p ∈ shells t s pt [], ∃ a ∈ applications t s nt,
        b = p.2.1 ∧ ∃ v, (v,x) ∈ LambdaSocketRows.leaves (a.1 ++ [.arg]) a.2.2 ∧
          binderAt s.erase v = some p.1 := by
  simp only [wires,SparseGroupedSource.candidates,List.mem_flatMap,mem_between]
  constructor
  · rintro ⟨p,⟨pt,hp,ps⟩,a,⟨nt,hn,ats⟩,rest⟩
    exact ⟨pt,hp,nt,hn,p,ps,a,ats,rest⟩
  · rintro ⟨pt,hp,nt,hn,p,ps,a,ats,rest⟩
    exact ⟨p,⟨pt,hp,ps⟩,a,⟨nt,hn,ats⟩,rest⟩

def appExposed (t : Term) (s : Marked) (ts : List Mark) : Bool :=
  !ts.isEmpty && ts.all fun n => !(applications t s n).isEmpty

def observe (t : Term) (s : Marked) (k : Sockets) : FanJointWitness.Cells := fun i j =>
  if SparseGroupedSource.exposed t s (k.positive.get i) && appExposed t s (k.negative.get j)
  then some (wires t s k i j) else none

theorem observe_some : observe t s k i j = some ws ↔ SparseGroupedSource.exposed t s (k.positive.get i) = true ∧
    appExposed t s (k.negative.get j) = true ∧ ws = wires t s k i j := by
  cases pos : SparseGroupedSource.exposed t s (k.positive.get i) <;> cases neg : appExposed t s (k.negative.get j) <;>
    simp [observe,pos,neg,eq_comm]

def HasEndpoints (t : Term) (s : Marked) (k : Sockets) (i j : Bool) : Prop :=
  k.positive.get i ≠ [] ∧ (∀ pt ∈ k.positive.get i, ∃ p, p ∈ shells t s pt []) ∧
  k.negative.get j ≠ [] ∧ (∀ nt ∈ k.negative.get j, ∃ a, a ∈ applications t s nt)

theorem hasEndpoints_iff : HasEndpoints t s k i j ↔
    SparseGroupedSource.exposed t s (k.positive.get i) = true ∧ appExposed t s (k.negative.get j) = true := by
  have h {α : Type} (xs : List α) : (∃ x, x ∈ xs) ↔ xs ≠ [] := by cases xs <;> simp
  simp [HasEndpoints,SparseGroupedSource.exposed,appExposed,List.all_eq_true,h,and_assoc]

theorem unobserved_iff : observe t s k i j = none ↔ ¬ HasEndpoints t s k i j := by
  rw [hasEndpoints_iff]
  cases p : SparseGroupedSource.exposed t s (k.positive.get i) <;> cases a : appExposed t s (k.negative.get j) <;>
    simp [observe,p,a]

theorem empty_iff : observe t s k i j = some [] ↔ HasEndpoints t s k i j ∧ ∀ z, z ∉ wires t s k i j := by
  rw [observe_some,hasEndpoints_iff]
  have empty (xs : List Wire) : [] = xs ↔ ∀ z, z ∉ xs := by
    cases xs with
    | nil => simp
    | cons z zs => exact ⟨fun h => List.noConfusion h,fun absent => (absent z List.mem_cons_self).elim⟩
  simp only [empty,and_assoc]

abbrev Decoder := Net Tag → Key → Option Sockets

/-- Record the endpoint-tested table of one legal history, and also allow an
    individual positive observation from any partly exposed group. A single
    cell can challenge an ANN decision but cannot select a patch by itself. -/
def reports (decode : Decoder) : Reports := fun t g k ps w =>
  ∃ u s, decode g k = some u ∧ run (initial t) ps = some s ∧
    (w = observe t s u ∨ ∃ i j, (wires t s u i j).isEmpty = false ∧ w = SparseBindingEvidence.single i j (wires t s u i j))

variable {decode : Decoder}

theorem no_decode (off : decode g k = none) : ¬ reports decode t g k ps w := by
  rintro ⟨_,_,hit,_⟩
  simp [off] at hit

/-- Every selected patch comes from one jointly exposed snapshot, even though
    the reporter also exposes individual wires and partly observed tables. -/
theorem raw_selects_iff : Selects (reports decode) t g k b ↔ ∃ u ps s,
    decode g k = some u ∧ run (initial t) ps = some s ∧ select (observe t s u) = some b := by
  constructor
  · rintro ⟨ps,w,⟨u,s,id_,ran,rfl | ⟨i,j,_,rfl⟩⟩,picked⟩
    · exact ⟨u,ps,s,id_,ran,picked⟩
    · have total := ((BindingChoice.select_eq_some_iff _ _).mp picked).1 (!i) j
      cases i <;> simp [SparseBindingEvidence.single] at total
  · rintro ⟨u,ps,s,id_,ran,picked⟩
    exact ⟨ps,_,⟨u,s,id_,ran,Or.inl rfl⟩,picked⟩

/-- A positive observation from any script suffices to challenge the matching
    diagonal rule. Other endpoint groups need not exist on this script. -/
theorem off_iff (dec : decode g k = some u) : PositiveReportSupport.OffDiagonal (reports decode) t g k ↔
    ∃ ps s, run (initial t) ps = some s ∧ ∃ i j, i ≠ j ∧ ∃ z, z ∈ wires t s u i j := by
  constructor
  · rintro ⟨ps,_,⟨v,s,id_,ran,h⟩,i,j,ne,hit⟩
    cases Option.some.inj (id_.symm.trans dec)
    refine ⟨ps,s,ran,i,j,ne,?_⟩
    rcases h with rfl | ⟨r,c,_,rfl⟩
    · obtain ⟨ws,read,nonempty⟩ := (Option.any_eq_true ..).mp hit
      rw [(observe_some.mp read).2.2] at nonempty
      exact List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using nonempty)
    · obtain ⟨rfl,rfl,atW⟩ := SparseBindingEvidence.single_binding.mp hit
      exact atW
  · rintro ⟨ps,s,ran,i,j,ne,z,mem⟩
    exact ⟨ps,_,⟨u,s,dec,ran,Or.inr ⟨i,j,List.isEmpty_eq_false_iff_exists_mem.mpr ⟨z,mem⟩,rfl⟩⟩,
      i,j,ne,SparseBindingEvidence.single_binding.mpr ⟨rfl,rfl,z,mem⟩⟩

open GroupedSelfLive (src)
open GroupedResidualPins (outerUse innerUse)

def row (i : Bool) : Mark := ⟨[.arg],[outerUse i]⟩
def column (j : Bool) : Mark := ⟨BodyPlacementGap.gate,[innerUse j]⟩
def tickets : Sockets := ⟨⟨[row false],[row true]⟩,⟨[column false],[column true]⟩⟩
abbrev script := SparseGroupedSource.script
abbrev snapshot := SparseGroupedSource.snapshot
abbrev table := observe src snapshot tickets

def operandVar (i j : Bool) : Mark := ⟨BodyPlacementGap.gate ++ [.arg],[outerUse i,innerUse j]⟩
def gateMark (i j : Bool) : Mark := ⟨BodyPlacementGap.gate,[outerUse i,innerUse j]⟩

set_option maxRecDepth 100000

abbrev rowPath := GroupedResidualSource.rowPath
def appPath (i j : Bool) := GroupedResidualSource.colPath j i
def operandPath (i j : Bool) := appPath i j ++ [.arg]

/-- Each column has two actual gate shells, one in each outer lambda.
    Both the shell and its operand carry the outer and inner substitution marks. -/
theorem column_shells (j : Bool) : applications src snapshot (column j) =
    [(appPath false j,gateMark false j,.var (operandVar false j) 0),
     (appPath true j,gateMark true j,.var (operandVar true j) 0)] := by
  cases j <;> decide +kernel

theorem row_shells (i : Bool) : (shells src snapshot (row i) []).map (fun sh => (sh.1,sh.2.1)) =
    [(rowPath i,row i)] := by cases i <;> decide +kernel

theorem bound (i j : Bool) : RepeatedSource.markAt snapshot (operandPath i j) = some (operandVar i j) ∧
    RepeatedSource.markAt snapshot (rowPath i) = some (row i) ∧
    binderAt snapshot.erase (operandPath i j) = some (rowPath i) := by
  cases i <;> cases j <;> decide +kernel

theorem exact_cells (i j : Bool) : table i j = some [(operandVar i j,row i)] := by
  cases i <;> cases j <;> decide +kernel

theorem selected : select table = some false := by decide +kernel

/-- Before the copying substitutions neither physical arm's source tickets
    has a matching occurrence. No cell can report a negative answer. -/
theorem initial_unknown (i j : Bool) : shells src (initial src) (row i) [] = [] ∧
    applications src (initial src) (column j) = [] ∧ observe src (initial src) tickets i j = none := by
  cases i <;> cases j <;> decide +kernel

/-- Contract both copies in just the selected column. Its application
    endpoint is gone. Both real bindings of the other column survive. -/
def openColumn (j : Bool) := [GroupedSelfLive.cut false j,GroupedSelfLive.cut true j]
def afterColumn (j : Bool) := (run snapshot (openColumn j)).get (by cases j <;> decide +kernel)
theorem column_run (j : Bool) : run (initial src) (script ++ openColumn j) = some (afterColumn j) := by
  rw [FiniteSourceHistory.run_append,SparseGroupedSource.ran]
  exact (Option.some_get _).symm

theorem partial_cells (j i c : Bool) : observe src (afterColumn j) tickets i c =
    (if c = j then none else some [(operandVar i c,row i)]) := by
  cases j <;> cases i <;> cases c <;> decide +kernel

theorem no_partial_choice (j : Bool) : select (observe src (afterColumn j) tickets) = none := by
  cases j <;> decide +kernel

theorem lost_column (j : Bool) : applications src (afterColumn j) (column j) = [] := by
  cases j <;> decide +kernel

/-- The same partially exposed group still carries a genuine positive wire.
    A missing companion ticket prevents the group from reporting an empty cell. -/
def bothColumns : Sockets := {tickets with negative := ⟨[column false,column true],[column true,column false]⟩}

theorem partial_group (j i c : Bool) : observe src (afterColumn j) bothColumns i c = none ∧
    wires src (afterColumn j) bothColumns i c = [(operandVar i (!j),row i)] := by
  cases j <;> cases i <;> cases c <;> decide +kernel

theorem raw_comm_of_decode (id_ : decode g k = some tickets) : Selects (reports decode) src g k false :=
  raw_selects_iff.mpr ⟨tickets,script,snapshot,id_,SparseGroupedSource.ran,selected⟩

theorem comm_of_decode (id_ : decode g k = some tickets) :
    Selects (PositiveReportSupport.confirmed (reports decode)) src g k false :=
  PositiveReportSupport.comm_iff.mpr (raw_comm_of_decode id_)

section Substitution

/-- In λx.((λy.x y) x), the operand `y` is replaced by a different original
    occurrence of `x`. Looking only at the lexical owner in the input would
    lose this edge in the surviving application. -/
def substitutionInput : Term := .lam (.app (.lam (.app (.var 1) (.var 0))) (.var 0))
def subLambda : Mark := ⟨[],[]⟩
def subApp : Mark := ⟨[.body,.fn,.body],[]⟩
def subOperand : Mark := ⟨[.body,.arg],[[.body,.fn,.body,.arg]]⟩
def subTickets : Sockets := ⟨⟨[subLambda],[subLambda]⟩,⟨[subApp],[subApp]⟩⟩
def subState := (run (initial substitutionInput) [[.body]]).get (by decide +kernel)

theorem substituted_operand :
    run (initial substitutionInput) [[.body]] = some subState ∧
    observe substitutionInput (initial substitutionInput) subTickets false false = some [] ∧
    subtree subState [.body,.arg] = some (.var subOperand 0) ∧
    observe substitutionInput subState subTickets false false = some [(subOperand,subLambda)] := by decide +kernel

end Substitution

end S8S10.PortOrigin.GateOperandSource
