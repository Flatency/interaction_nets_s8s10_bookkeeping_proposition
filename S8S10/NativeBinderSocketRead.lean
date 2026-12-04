import S8S10.IntervalSocketResiduals

namespace S8S10.PortOrigin.NativeBinderSocketRead

open Source (Addr)
open Development (Mark Marked)
open GroupedRequestOrigins (History Request)
open FrozenSocketOrigins (Origin locate)
open ProducerBindingTransport (Key)
open FiniteSourceHistory (initial run)
open VariableHistorySearch (Valid State)

structure Arms where
  binders : Branches (List Mark)
  variables : Branches (List Mark)
  /-- A splitter auxiliary covers only the uses on that branch. -/
  restrictTo : Option (List Addr)

private def axis (f : Bool → List Mark) : Branches (List Mark) := ⟨f false,f true⟩

private def copied (q : Request) (h : History) := axis fun i => (q.through i h).marks

def positive : Origin → Option (Branches (List Mark) × Option (List Addr))
  | .front (.node .lam h) 0 q => some (copied q h,none)
  | .front (.splitter f) j q => do
    guard (j < 2)
    return (copied q f.owner,some (f.uses.get (j == 1)))
  | _ => none

def negative (t : Term) : Origin → Option (Branches (List Mark))
  | .object (.splitter f) => some (axis fun j => f.owner.marks.flatMap fun b =>
      (f.uses.get j).map fun p => ⟨p,b.copies⟩)
  | .front (.node .lapp h) j q => do
    guard (j < 2)
    let child : Branch := if j == 0 then .arg else .fn
    let arm := fun i => ((q.through i h).marks.map fun x => (⟨x.origin ++ [child],x.copies⟩ : Mark))
    guard ((arm false ++ arm true).all fun v => (Source.subtermAt t v.origin).any (fun | .var _ => true | _ => false))
    return axis arm
  | _ => none

def decode (t : Term) (g : Net Tag) (k : Key) : Option Arms := do
  let (bs,scope) ← positive (← locate g k.1)
  return ⟨bs,← negative t (← locate g k.2),scope⟩

def Arms.accepts (a : Arms) (x : Mark) := a.restrictTo.all fun uses => uses.contains x.origin

def Arms.cells (a : Arms) (owner : Mark → Option Mark) : FanJointWitness.Cells := fun i j =>
  some ((a.binders.get i).flatMap fun b => (a.variables.get j).filterMap fun x =>
    if a.accepts x && owner x == some b then some (x,b) else none)

private def isLam (s : Marked) (m : Mark) := ((SourceMarkWords.address? s (SourceMarkWords.code m)).bind
  (Source.subtermAt s.erase)).any (fun | .lam _ => true | _ => false)

/-- All candidate binders must actually be lambdas in the snapshot and
    every proposed variable must have a lexical owner, including those
    excluded by the positive splitter. Empty observations cannot stand in
    for an absent dynamic occurrence. -/
def available (a : Arms) (s : Marked) (owner : Mark → Option Mark) :=
  (a.binders.first ++ a.binders.second).all (isLam s) &&
  (a.variables.first ++ a.variables.second).all fun v => (owner v).isSome

theorem available_present (ready : available a s (VariablePortReference.owner s) = true)
    (lb : b ∈ a.binders.first ++ a.binders.second) (rv : v ∈ a.variables.first ++ a.variables.second) :
    (SourceMarkWords.address? s (SourceMarkWords.code b)).isSome ∧ (SourceMarkWords.address? s (SourceMarkWords.code v)).isSome := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ready
  have bound := List.all_eq_true.mp l b lb
  have variable_ := List.all_eq_true.mp r v rv
  constructor
  · cases eq : SourceMarkWords.address? s (SourceMarkWords.code b) <;> simp_all [isLam]
  · cases eq : SourceMarkWords.address? s (SourceMarkWords.code v) <;> simp_all [VariablePortReference.owner]

def observe (a : Arms) (s : Marked) (owner : Mark → Option Mark) : Option FanJointWitness.Cells :=
  if available a s owner then some (a.cells owner) else none

theorem fixed {a : Arms} (obs : observe a s owner = some w)
    (stable : ∀ x ∈ a.variables.first ++ a.variables.second, ∀ b, owner x = some b → model x = some b) :
    w = a.cells model := by
  unfold observe at obs
  split at obs <;> try contradiction
  rename_i ready
  have h := (Bool.and_eq_true_iff.mp ready).2
  cases Option.some.inj obs
  funext i j
  have eq (v : Mark) (mem : v ∈ a.variables.get j) : owner v = model v := by
    have inside : v ∈ a.variables.first ++ a.variables.second := by
      cases j <;> simp_all [Branches.get]
    obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h v inside)
    exact hit.trans (stable v inside b hit).symm
  unfold Arms.cells
  apply congrArg some
  apply congrArg (List.flatMap · (a.binders.get i))
  funext b
  generalize a.variables.get j = vs at eq ⊢
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,eq x (.head _)]
    rw [ih (fun y mem => eq y (.tail _ mem))]

def source : SourceReportSchedules.Reports := fun t g k xs w =>
  ∃ a s, decode t g k = some a ∧ run (initial t) xs = some s ∧ observe a s (VariablePortReference.owner s) = some w

def computed : SourceReportSchedules.Reports := fun t g k xs w =>
  ∃ (ct : t.Closed) (a : Arms) (st : State), decode t g k = some a ∧ Valid t xs st ∧
    observe a st.term (VariableHistorySeed.answer (InputGraphBindingLookup.input t ct) st) = some w

private theorem lookup (ct : t.Closed) (v : Valid t xs st) :
    VariableHistorySeed.answer (InputGraphBindingLookup.input t ct) st = VariablePortReference.owner st.term :=
  funext (InputGraphBindingLookup.dynamic ct v)

theorem reports_iff (ct : t.Closed) : computed t g k xs w ↔ source t g k xs w := by
  constructor
  · rintro ⟨_,a,st,hit,valid,obs⟩
    exact ⟨a,st.term,hit,valid.ran,by simpa only [lookup ct valid] using obs⟩
  · rintro ⟨a,s,hit,ran,obs⟩
    obtain ⟨st,_,eq,valid⟩ := VariableHistorySearch.replay ran
    subst s
    exact ⟨ct,a,st,hit,valid,by simpa only [lookup ct valid] using obs⟩

end S8S10.PortOrigin.NativeBinderSocketRead
