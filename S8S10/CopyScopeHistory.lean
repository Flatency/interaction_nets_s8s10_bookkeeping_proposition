import S8S10.RecursiveCopyScope

namespace S8S10.PortOrigin.CopyScopeHistory

open Development (Mark Marked)
open Source (Addr subtermAt binderAt)
open FiniteSourceHistory (initial run step)
open RepeatedSource (markAt)
open LampingProjection (encode AccessBinds)
open SubdividedSourcePorts (Scope)

/-- Each positive auxiliary names uses at which the binder is copied.
    Each negative auxiliary names uses and variable occurrences. Marks
    include the older history when an original occurrence is called twice. -/
structure Pins where
  funBinder : Mark
  argBinder : Mark
  binders : Branches (List Mark)
  variables : Branches (List (Mark × Mark))

def Pins.probes (p : Pins) (i j : Bool) :=
  (p.binders.get i).flatMap fun b => (p.variables.get j).map (b,·)

private theorem mem_probes {p : Pins} : (b,(v,x)) ∈ p.probes i j ↔ b ∈ p.binders.get i ∧ (v,x) ∈ p.variables.get j := by
  simp [Pins.probes]

/-- Only input syntax, original marks and their local positions are
    inspected. The cut, binder in the argument, body uses and variable
    positions may all have moved in the supplied development. -/
structure Window (p : Pins) (s : Marked) (cut : Addr) where
  app : Mark
  body : Marked
  arg : Marked
  owner : Addr
  useAt : Mark → Addr
  inside : Mark → Addr
  redex : RepeatedLocalHistory.subtree s cut = some (.app app (.lam p.funBinder body) arg)
  binder : markAt arg owner = some p.argBinder
  rows : ∀ i m, m ∈ p.binders.get i →
    subtermAt body.erase (useAt m) = some (.var ((useAt m).count .body)) ∧ markAt body (useAt m) = some m
  cols : ∀ j m x, (m,x) ∈ p.variables.get j →
    subtermAt body.erase (useAt m) = some (.var ((useAt m).count .body)) ∧ markAt body (useAt m) = some m ∧
    CopiedSourceBinder.Owns arg.erase owner (inside x) ∧ markAt arg (owner ++ .body :: inside x) = some x

def Window.ownerAt (w : Window p s cut) (m : Mark) := cut ++ (w.useAt m ++ w.owner)
def Window.varAt (w : Window p s cut) (m x : Mark) := w.ownerAt m ++ .body :: w.inside x

def Window.sample (w : Window p s cut) (u : Marked) (probe : Mark × Mark × Mark) : Option (Mark × Mark) := do
  let (b,v,x) := probe
  let atVar := w.varAt v x
  let candidate := w.ownerAt b
  guard (binderAt u.erase atVar = some candidate)
  LampingSourceTableReader.markedPair u (atVar,candidate)

def Pins.result (p : Pins) (probe : Mark × Mark × Mark) : Option (Mark × Mark) :=
  let (b,v,x) := probe
  if v = b then some (Lineage.inserted v x,Lineage.inserted b p.argBinder) else none

def Window.observe (w : Window p s cut) (u : Marked) : FanJointWitness.Cells :=
  fun i j => some ((p.probes i j).filterMap (w.sample u))

def Pins.cells (p : Pins) : FanJointWitness.Cells := fun i j => some ((p.probes i j).filterMap p.result)

/-- A root occurrence and its static source address may recur in several
    calls. Intersection is on the full use mark from the finite history. -/
def Pins.overlap (p : Pins) (i j : Bool) :=
  ∃ m ∈ p.binders.get i, ∃ x, (m,x) ∈ p.variables.get j

theorem Pins.binding_iff (p : Pins) (i j : Bool) :
    BindingChoice.binding p.cells i j ↔ p.overlap i j := by
  change ((!((p.probes i j).filterMap p.result).isEmpty) = true) ↔ _
  rw [Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨val,hit⟩
    obtain ⟨⟨b,v,x⟩,mem,wire⟩ := List.mem_filterMap.mp hit
    obtain ⟨row,col⟩ := mem_probes.mp mem
    by_cases same : v = b
    · exact ⟨b,row,x,same ▸ col⟩
    · simp [result,same] at wire
  · rintro ⟨m,row,x,col⟩
    exact ⟨(Lineage.inserted m x,Lineage.inserted m p.argBinder),
      List.mem_filterMap.mpr ⟨(m,m,x),mem_probes.mpr ⟨row,col⟩,by simp [result]⟩⟩

theorem Window.wire (w : Window p s cut) (fire : step s cut = some u)
    (row : b ∈ p.binders.get i) (col : (v,x) ∈ p.variables.get j) :
    (binderAt u.erase (w.varAt v x) = some (w.ownerAt b) ↔ v = b) ∧
      markAt u (w.varAt v x) = some (Lineage.inserted v x) ∧
      markAt u (w.ownerAt b) = some (Lineage.inserted b p.argBinder) := by
  obtain ⟨bterm,bmark⟩ := w.rows _ _ row
  obtain ⟨vterm,vmark,owned,leaf⟩ := w.cols _ _ _ col
  obtain ⟨lex,var_,bind⟩ := CopiedSourceBinder.event fire w.redex owned vterm bterm vmark bmark leaf w.binder
  refine ⟨lex.trans ⟨fun eq => Option.some.inj ((eq ▸ vmark).symm.trans bmark),congrArg w.useAt⟩,?_,bind⟩
  simpa [varAt,ownerAt,List.append_assoc] using var_

theorem Window.graph_wire {t : Term} (w : Window p s cut) (fire : step s cut = some u)
    {g : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode t))}
    (matched : Lamping.AG.Matches g.net (.inl ()) (encode u.erase))
    (row : b ∈ p.binders.get i) (col : (v,x) ∈ p.variables.get j) :
    AccessBinds g.net (.inl ()) (w.varAt v x) (w.ownerAt b) ↔ v = b :=
  (LampingProjection.accessBinds_iff _ _ matched).trans (w.wire fire row col).1

private theorem filter_eq {xs : List α} {f h : α → Option β}
    (agree : ∀ q ∈ xs, f q = h q) : xs.filterMap f = xs.filterMap h := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons,agree a (.head _),ih (fun x mem => agree x (.tail _ mem))]

theorem Window.observe_eq (w : Window p s cut) (fire : step s cut = some u) : w.observe u = p.cells := by
  funext i j
  apply congrArg some
  apply filter_eq
  rintro ⟨b,v,x⟩ hit
  obtain ⟨row,col⟩ := mem_probes.mp hit
  obtain ⟨lex,var_,bind⟩ := w.wire fire row col
  by_cases same : v = b
  · subst v
    simp [sample,Pins.result,guard,lex.mpr rfl,LampingSourceTableReader.markedPair,var_,bind]
  · simp [sample,Pins.result,guard,mt lex.mp same,same]

/-- Construct a window from proposed local positions by testing the marked
    input before contraction. No successor term or selected bit is available. -/
def inspect (p : Pins) (s : Marked) (cut owner : Addr) (useAt inside : Mark → Addr) : Option (Window p s cut) :=
  match red : RepeatedLocalHistory.subtree s cut with
  | some (.app ap (.lam lam b) a) => do
    if h : lam = p.funBinder then
      if bind : markAt a owner = some p.argBinder then
        match atLam : subtermAt a.erase owner with
        | some (.lam inner) =>
          if row : ∀ i : Bool, ∀ m ∈ p.binders.get i,
            subtermAt b.erase (useAt m) = some (.var ((useAt m).count .body)) ∧ markAt b (useAt m) = some m then
            if col : ∀ j : Bool, ∀ vx ∈ p.variables.get j,
              subtermAt b.erase (useAt vx.1) = some (.var ((useAt vx.1).count .body)) ∧ markAt b (useAt vx.1) = some vx.1 ∧
              subtermAt inner (inside vx.2) = some (.var ((inside vx.2).count .body)) ∧
                markAt a (owner ++ .body :: inside vx.2) = some vx.2 then
              some ⟨ap,b,a,owner,useAt,inside,h ▸ red,bind,row,fun j v x mem => by
                obtain ⟨t,m,l,m'⟩ := col j (v,x) mem
                exact ⟨t,m,⟨_,atLam,l⟩,m'⟩⟩
            else none
          else none
        | _ => none
      else none
    else none
  | _ => none

def developed (p : Pins) (t : Term) (xs : List Addr) (out : FanJointWitness.Cells) : Prop :=
  ∃ (pre : List Addr) (s : Marked) (cut : Addr) (u : Marked) (w : Window p s cut), run (initial t) pre = some s ∧
    step s cut = some u ∧ xs = pre ++ [cut] ∧ out = w.observe u

theorem of_window (w : Window p s cut) (legal : run (initial t) pre = some s) :
    developed p t (pre ++ [cut]) p.cells := by
  obtain ⟨u,fire⟩ := CompiledForkBeta.step_here w.redex
  exact ⟨pre,s,cut,u,w,legal,fire,rfl,(w.observe_eq fire).symm⟩

theorem value (a : developed p t xs out) : out = p.cells := by
  obtain ⟨_,_,_,_,w,_,fire,_,rfl⟩ := a
  exact w.observe_eq fire

theorem developed_unique (a : developed p t xs out) (b : developed p t ys other) : out = other := by
  exact (value a).trans (value b).symm

theorem choice_iff (read : developed p t xs out) :
    BindingChoice.select out = some d ↔ ∀ b, PreservesBinding p.overlap b ↔ b = d := by
  rw [value read,BindingChoice.select_eq_some_iff]
  have equal : BindingChoice.binding p.cells = p.overlap := funext fun i => funext fun j => propext (p.binding_iff i j)
  rw [equal]
  exact ⟨And.right,fun h => ⟨fun _ _ => rfl,h⟩⟩

def mark (a : Addr) : Mark := ⟨a,[]⟩

def pins (w : Scope) : Pins :=
  let rows (i : Bool) := (w.rows.get i).map mark
  let cols (j : Bool) := (SourceEventCells.pairs w.inherited (w.columns.get j)).map (fun (m,x) => (mark m,mark x))
  ⟨mark (w.cut ++ [.fn]),mark w.object,⟨rows false,rows true⟩,⟨cols false,cols true⟩⟩

/-- The submitted source script is part of the report. The decoder commits
    neither to a particular script nor to a particular value of the patch. -/
def reports : SourceReportSchedules.Reports := fun t g k xs out =>
  ∃ d w, RecursiveCopyScope.locate t g k.1 k.2 = some (d,w) ∧ developed (pins w) t xs out

abbrev reader := SourceReportSchedules.reader reports

theorem same (l : reports t g k xs out) (h : reports t g k ys other) : out = other := by
  obtain ⟨_,_,id_,a⟩ := l
  obtain ⟨_,_,id',b⟩ := h
  cases Option.some.inj (id_.symm.trans id')
  exact developed_unique a b

theorem consistent : SourceReportSchedules.Consistent reports := by
  rintro _ _ _ _ _ ⟨_,_,l,sel⟩ ⟨_,_,h,pick⟩
  cases same l h
  exact Option.some.inj (sel.symm.trans pick)

theorem finite : SourceFiniteAgreement.Law reader := SourceReportSchedules.law consistent

end S8S10.PortOrigin.CopyScopeHistory
