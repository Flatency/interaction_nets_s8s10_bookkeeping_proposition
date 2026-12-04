import S8S10.GroupedResidualReports

namespace S8S10.PortOrigin.GroupedResidualOrigins

open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (initial run)
open GroupedResidualSource (outerUse innerUse rowTicket colTicket rowPath colPath gateUse variableOrigin
  cells captured lambdaBody)
open GroupedSelfLive (src script)
open BindingChoice (binding)

/-- Open the one original gate before either of the duplicating steps. -/
def earlyScript : List Addr := [Source.innerRedex ++ [.arg],Source.innerRedex,[]]
def earlyState := (run (initial src) earlyScript).get (by decide +kernel)
theorem early_ran : run (initial src) earlyScript = some earlyState := (Option.some_get _).symm

def earlyCaptured (b j : Bool) : Mark := ⟨variableOrigin,[outerUse j,innerUse b,gateUse]⟩

theorem early_full (b i j : Bool) : cells earlyState rowTicket (colTicket b) i j =
    some (if i = j then [(earlyCaptured b j,rowTicket j)] else []) := by
  cases b <;> cases i <;> cases j <;> decide +kernel

theorem early_locations (b j : Bool) :
    lambdaBody earlyState (colTicket b j) = some (colPath b j,.var (earlyCaptured b j) 1) ∧
    (lambdaBody earlyState (rowTicket j)).map Prod.fst = some (rowPath j) ∧
    Source.binderAt earlyState.erase (colPath b j ++ [.body]) = some (rowPath j) := by
  cases b <;> cases j <;> decide +kernel

/-- An intermediate order opens the two inner copies separately, before
    the outer duplicator. The resulting variable has four copy addresses. -/
def middleScript : List Addr := [Source.innerRedex,Source.innerRedex ++ [.fn],Source.innerRedex ++ [.arg],[]]
def middleState := (run (initial src) middleScript).get (by decide +kernel)
theorem middle_ran : run (initial src) middleScript = some middleState := (Option.some_get _).symm

def middleCaptured (b j : Bool) : Mark := ⟨variableOrigin,[outerUse j,innerUse b,gateUse,innerUse b]⟩
theorem middle_full (b i j : Bool) : cells middleState rowTicket (colTicket b) i j =
    some (if i = j then [(middleCaptured b j,rowTicket j)] else []) := by
  cases b <;> cases i <;> cases j <;> decide +kernel

theorem three_lengths (b j : Bool) : (earlyCaptured b j).copies.length = 3 ∧
    (middleCaptured b j).copies.length = 4 ∧ (captured b j).copies.length = 5 := by decide +revert

theorem different (b : Bool) : cells earlyState rowTicket (colTicket b) ≠ GroupedResidualReports.completeTable b := by
  intro same
  have diag := congrFun (congrFun same false) false
  simp only [GroupedResidualReports.completeTable,early_full,GroupedResidualSource.full,if_true,
    Option.some.injEq,List.cons.injEq,Prod.mk.injEq,and_true] at diag
  have len := congrArg (fun m : Mark => m.copies.length) diag
  exact (by decide : (3 : Nat) ≠ 5) len

/-- This statement holds on every legal source prefix, including ones
    with incomplete or unconfirmed observations. The initial row binder
    has exactly one lexical use, so tracing the actual owner back to the
    input fixes the variable's origin without fixing its copy word. -/
theorem entry (ran : run (initial src) ps = some s)
    (seen : cells s rowTicket (colTicket b) i j = some ws) (mem : (v,a) ∈ ws) :
    i = j ∧ v.origin = variableOrigin ∧ a = rowTicket j ∧
      ∃ q body, lambdaBody s (colTicket b j) = some (q,body) ∧ VariableCopyBirth.Var body v := by
  obtain ⟨rfl,edge,shell⟩ := (GroupedResidualSource.member seen).mp mem
  have yes : binding (cells s rowTicket (colTicket b)) i j :=
    (Option.any_eq_true ..).mpr ⟨ws,seen,by simpa using List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,mem⟩⟩
  have eq : i = j := Classical.byContradiction fun ne => GroupedResidualSource.off b ran ne yes
  subst i
  have lex := FirstForkUnused.original GroupedSelfLive.closed ran edge
  have belongs := ((UniqueSourceUse.uses src (rowTicket j).origin).2 v.origin).mpr lex
  have only : Source.usesOf src (rowTicket j).origin = [variableOrigin] := rfl
  exact ⟨rfl,List.mem_singleton.mp (only ▸ belongs),rfl,shell⟩

abbrev Triple := Addr × Mark × Mark

/-- Keep the original variable, the complete dynamic binder, and the
    complete dynamic column lambda. Only the variable's trail is dropped. -/
def normalized (b : Bool) (w : FanJointWitness.Cells) (i j : Bool) : Option (List Triple) :=
  (w i j).map fun ws => (ws.map fun (v,a) => (v.origin,a,colTicket b j)).eraseDups

theorem collapse {l : List α} {f : α → Triple} (all_ : ∀ y ∈ l, f y = z) :
    (l.map f).eraseDups = if l.isEmpty then [] else [z] := by
  have tail (xs : List α) (h : ∀ y ∈ xs, f y = z) :
      List.eraseDupsBy.loop (fun a b : Triple => a == b) (xs.map f) [z] = [z] := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp [List.eraseDupsBy.loop,h _ (.head _),ih (fun v hv => h _ (.tail y hv))]
  cases l with
  | nil => rfl
  | cons x xs =>
    simpa [List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop,all_ _ (.head _)] using
      tail xs (fun v hv => all_ v (.tail _ hv))

theorem normalized_cell (ran : run (initial src) ps = some s)
    (seen : cells s rowTicket (colTicket b) i j = some ws) :
    normalized b (cells s rowTicket (colTicket b)) i j =
      some (if ws.isEmpty then [] else [(variableOrigin,rowTicket j,colTicket b j)]) := by
  unfold normalized
  rw [seen,Option.map_some]
  apply congrArg some
  apply collapse
  rintro ⟨v,a⟩ mem
  obtain ⟨_,orig,bind,_⟩ := entry ran seen mem
  simp [orig,bind]

end S8S10.PortOrigin.GroupedResidualOrigins
