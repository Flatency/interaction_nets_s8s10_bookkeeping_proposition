import S8S10.CaptureBodyReturn
namespace S8S10.PortOrigin.AmbientCaptureReturn
open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (initial run Reach step)
open CaptureBodyReturn (payload cut other domain cells xWire)
open VariablePortReference (owner observe?)
open SurvivingMarkedWires (Wire)
def input (right : Term) : Term := .lam (.app (.app (.var 0) payload) right)
private def mark (p : Addr) : Mark := ⟨p,[]⟩
def wrap (l r : Marked) := Marked.lam (mark [])
  (SourceHistoryContext.wrap (mark [.body]) (mark [.body,.fn]) (mark [.body,.fn,.fn]) 0 l r)
def before := CompiledForkBeta.stamp cut payload
def after := (step before []).get (by decide +kernel)

theorem seeded (m : Term) : initial (input m) = wrap before (CompiledForkBeta.stamp other m) := by
  have h := CompiledForkBeta.initial_subtree (input m) []
  change some (initial (input m)) = some (CompiledForkBeta.stamp [] (input m)) at h
  exact Option.some.inj h

private theorem edits (h : step (wrap l r) p = some u) :
    (∃ q v, step l q = some v ∧ u = wrap v r) ∨ (∃ q v, step r q = some v ∧ u = wrap l v) := by
  cases p with
  | nil => cases h
  | cons d p =>
    cases d with
    | fn | arg => cases h
    | body =>
      rw [wrap,FiniteSourceHistory.step_body,Option.map_eq_some_iff] at h
      obtain ⟨z,edit,rfl⟩ := h
      rcases SourceHistoryContext.split_step edit with ⟨q,v,_,hit,rfl⟩ | ⟨q,v,_,hit,rfl⟩
      · exact .inl ⟨q,v,hit,rfl⟩
      · exact .inr ⟨q,v,hit,rfl⟩

private theorem first_left (h : step before q = some v) : v = after := by
  have hits : FiniteSourceHistory.redexAddresses before = [[]] := by decide +kernel
  have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,h⟩
  rw [hits,List.mem_singleton] at mem
  subst q
  exact Option.some.inj (h.symm.trans (Option.some_get _).symm)

private def useMark := mark (cut ++ [.fn,.body,.fn])
private def useAddr : Addr := cut ++ [.fn,.body,.fn]
private theorem unopened (ran : run (initial t) ps = some (wrap before r)) :
    observe? domain (wrap before r) = none := by
  cases hit : observe? domain (wrap before r) with
  | none => rfl
  | some rows =>
    obtain ⟨b,bind⟩ := Option.isSome_iff_exists.mp
      ((VariablePortReference.observed hit).1 (xWire false).1 (by decide +kernel))
    obtain ⟨_,_,leaf,_,_⟩ := (VariablePortReference.owner_iff ran).mp bind
    have atUse : RepeatedSource.markAt (wrap before r) useAddr = some useMark := rfl
    have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
    have bad := SourceMarkWords.comparable_eq free (SourceMarkWords.word_mem atUse) (SourceMarkWords.word_mem leaf)
      (show SourceMarkWords.code useMark <+: SourceMarkWords.code (xWire false).1 from ⟨[_],rfl⟩)
    exact False.elim ((by decide +kernel : SourceMarkWords.code useMark ≠ SourceMarkWords.code (xWire false).1) bad)

private def edges (env : SurvivingMarkedWires.Env) : Marked → List (Mark × Mark)
  | .var m k => ((env k).map (m,·)).toList
  | .lam m s => edges (SurvivingMarkedWires.extend m env) s
  | .app _ f a => edges env f ++ edges env a

private theorem mem_edges : (x,b) ∈ edges env s ↔ SurvivingMarkedWires.Wire env s x b := by
  induction s generalizing env with
  | var m k => cases h : env k <;> simp [edges,h,SurvivingMarkedWires.Wire,eq_comm]
  | lam m s ih => exact ih
  | app m f a hf ha => simp [edges,SurvivingMarkedWires.Wire,hf,ha]

private theorem opened (ran : run (initial t) ps = some (wrap after r)) :
    observe? domain (wrap after r) = some cells := by
  let localEdges := edges (SurvivingMarkedWires.extend (mark []) (fun _ => none)) after
  have all_ : (domain.all.all fun x => (owner CaptureBodyReturn.snapshot x).any fun b => (x,b) ∈ localEdges) = true :=
    by decide +kernel
  have same (x) (h : x ∈ domain.all) : owner (wrap after r) x = owner CaptureBodyReturn.snapshot x := by
    have value := List.all_eq_true.mp all_ x h
    cases ref : owner CaptureBodyReturn.snapshot x with
    | none => simp [ref] at value
    | some b =>
      have localWire := mem_edges.mp (by simpa [ref] using value : (x,b) ∈ localEdges)
      exact (SurvivingMarkedWires.wire_iff_owner ran).mp (.inl (.inr localWire))
  rw [SurvivingMarkedWires.observe_congr same]
  have ok : (domain.all.all fun x => (owner CaptureBodyReturn.snapshot x).isSome) = true := by decide +kernel
  simp [observe?,ok,guard,cells]

private theorem first_rows (path : FirstPortReport.First domain s xs u)
    (ran : run (initial t) ps = some s) (pending_ : s = wrap before r)
    (seen : observe? domain u = some rows) : rows = cells := by
  induction path generalizing ps r with
  | here => rw [pending_] at ran seen; rw [unopened ran] at seen; contradiction
  | @later s q z tail u missing fire rest ih =>
    subst s
    have next : run (initial t) (ps ++ [q]) = some z := by
      simp [FiniteSourceHistory.run_append,ran,run,fire]
    rcases edits fire with ⟨_,v,hit,rfl⟩ | ⟨_,v,_,rfl⟩
    · cases first_left hit
      have first := opened next
      have back := SurvivingMarkedWires.report_back next (SurvivingMarkedWires.protected_of_report next first)
        (FiniteSourceHistory.reach_of_run rest.runs) seen
      exact Option.some.inj (back.symm.trans first)
    · exact ih next rfl seen

/-- No restriction on the size, scope or termination of the other operand.
    It can reduce arbitrarily often before the first report, and any beta
    in the whole source can be chosen afterwards. -/
theorem all_histories (m : Term) (ran : run (initial (input m)) xs = some u)
    (seen : observe? domain u = some rows) : rows = cells := by
  obtain ⟨_,_,_,_,path,_,first⟩ := FirstPortReport.split (ps := []) rfl ran seen
  exact first_rows path (ps := []) rfl (seeded m) first

/-- An independent looping operand can postpone the first exposure arbitrarily. -/
def looping := input ReferenceExamples.omega

theorem no_nf (v : Term) : ¬ looping.NormalFormOf v :=
  SourceHistoryContext.no_normal_form_under_binder payload v

private theorem spin (shape : r.erase = ReferenceExamples.omega) :
    ∃ v, step r [] = some v ∧ v.erase = ReferenceExamples.omega := by
  let o := initial ReferenceExamples.omega
  let next := (step o []).get (by decide +kernel)
  have fires : step o [] = some next := (Option.some_get _).symm
  have one : run o [[]] = some next := by simp [run,fires]
  obtain ⟨v,copy,erase⟩ := SourceHistoryContext.replay_same_addresses
    ((FiniteSourceHistory.initial_erase _).trans shape.symm) one
  obtain ⟨z,take,last⟩ := Option.bind_eq_some_iff.mp copy
  cases Option.some.inj last
  exact ⟨_,take,erase.symm.trans rfl⟩

private theorem first_delayed (n : Nat) (start : run (initial looping) ps = some (wrap before r))
    (shape : r.erase = ReferenceExamples.omega) :
    ∃ u, FirstPortReport.First domain (wrap before r) (List.replicate n other ++ [cut]) u ∧
      observe? domain u = some cells := by
  have missing := unopened start
  induction n generalizing r ps with
  | zero =>
    have fire : step (wrap before r) cut = some (wrap after r) := rfl
    have reached : run (initial looping) (ps ++ [cut]) = some (wrap after r) := by
      simp [FiniteSourceHistory.run_append,start,run,fire]
    have result := opened reached
    exact ⟨_,.later missing fire (.here (by rw [result]; rfl)),result⟩
  | succ n ih =>
    obtain ⟨v,fire,again⟩ := spin shape
    have next : step (wrap before r) other = some (wrap before v) := by
      simp only [wrap,other,SourceHistoryContext.wrap,FiniteSourceHistory.step_body,FiniteSourceHistory.step_arg,fire,Option.map_some]
    have reached : run (initial looping) (ps ++ [other]) = some (wrap before v) := by
      simp [FiniteSourceHistory.run_append,start,run,next]
    obtain ⟨u,tail,result⟩ := ih reached again (unopened reached)
    exact ⟨u,(List.replicate_succ (a := other) (n := n)) ▸ FirstPortReport.First.later missing next tail,result⟩

theorem arbitrarily_late (n : Nat) :
    ∃ u, FirstPortReport.First domain (initial looping) (List.replicate n other ++ [cut]) u ∧
      observe? domain u = some cells := by
  rw [looping,seeded]
  exact first_delayed n (ps := []) (by rw [run,looping,seeded]) rfl

def window (r : Marked) : MultiOwnerBodyReturn.Window CaptureBodyReturn.focus (wrap before r) (wrap after r) where
  cut := cut
  host := []
  app := CaptureBodyReturn.window.app
  usePath := CaptureBodyReturn.window.usePath
  callerBody := CaptureBodyReturn.window.callerBody
  arg := CaptureBodyReturn.window.arg
  objectBody := CaptureBodyReturn.window.objectBody
  step := by rfl
  redex := by rfl
  caller := CaptureBodyReturn.window.caller
  object := CaptureBodyReturn.window.object
  shape := CaptureBodyReturn.window.shape
  leaves := CaptureBodyReturn.window.leaves
  boundUses := CaptureBodyReturn.window.boundUses

end S8S10.PortOrigin.AmbientCaptureReturn
