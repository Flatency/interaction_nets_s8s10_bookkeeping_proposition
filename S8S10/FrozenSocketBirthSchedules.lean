import S8S10.BinderSocketBirthReplay
import S8S10.BinderBirthRectangle
import S8S10.FrozenBinderSchedules

namespace S8S10.PortOrigin.FrozenSocketBirthSchedules

open Development (Mark)
open TwoCommReadbackExample (source closed numeral)
open FrozenBinderWitness (g fs sites count event rows arms originalOwner needed)
open BinderSocketBirth (combined)
open SourceReportSchedules (reader)
open FiniteSourceHistory (initial run step)
open Source (Addr)
open TerminalReportTables (Certificate)
open Schedule (Unlabelled Steps MaximalRun)
open ProducerBindingTransport (key)
open LampingFrozenAdmission (seed)
open FanJointWitness (Cells)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

private abbrev name := FrozenBinderWitness.id

private def test (i : Fin 18) (pre : List Addr) (cut : Addr) : Option Cells := do
  let s ← run (initial source) pre
  let u ← step s cut
  (NativeBinderSocketRead.observe (arms i) u (VariablePortReference.owner u)) <|> (do
    let p ← BinderSocketBirth.decode source g (name i)
    BinderSocketBirth.probe p s cut)

private theorem test_ok (h : test i pre cut = some w) : combined source g (name i) (pre ++ [cut]) w := by
  obtain ⟨s,ran,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,fire,read⟩ := Option.bind_eq_some_iff.mp rest
  cases seen : NativeBinderSocketRead.observe (arms i) u (VariablePortReference.owner u) with
  | some a =>
    have eq : a = w := by simpa [seen] using read
    refine Or.inl ((NativeBinderSocketRead.reports_iff closed).mpr
      ⟨_,_,FrozenBinderWitness.decoded_eq i,?_,eq ▸ seen⟩)
    simp [FiniteSourceHistory.run_append,ran,run,fire]
  | none =>
    rw [seen] at read
    obtain ⟨p,dec,probe⟩ := Option.bind_eq_some_iff.mp read
    exact Or.inr ((BinderSocketBirth.computed_iff closed).mpr (BinderSocketBirth.witness dec ran probe))

private def tries : List (List Addr × Addr) := [([],[]),([[]],[.body])]
private def exampleAt (i : Fin 18) := tries.findSome? fun (pre,cut) =>
  (test i pre cut).map fun w => (pre ++ [cut],w)

private theorem checked : ∀ i : Fin 18, (exampleAt i).any (fun z => BinderSocketReports.equal z.2 (rows i)) := by decide +kernel

theorem witnessed (i : Fin 18) : ∃ xs, combined source g (name i) xs (rows i) := by
  cases eq : exampleAt i with
  | none => have h := checked i; simp [eq] at h
  | some pair =>
    have h := checked i
    rw [eq] at h
    have same := BinderSocketReports.equal_iff.mp h
    obtain ⟨⟨pre,cut⟩,_,found⟩ := List.exists_of_findSome?_eq_some eq
    obtain ⟨a,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    change a = rows i at same
    exact ⟨_,same ▸ test_ok hit⟩

private theorem verified : ∀ i : Fin 18, (BinderSocketBirth.decode source g (name i)).all fun p =>
    !p.ordered || (BinderBirthRectangle.aligned p source &&
      BinderSocketReports.equal (BinderBirthRectangle.table p (BinderBirthRectangle.lexical p source)) (rows i)) := by decide +kernel

theorem determined (i : Fin 18) (h : combined source g (name i) xs w) : w = rows i := by
  rcases h with direct | born
  · exact FrozenBinderWitness.determined i (Or.inl direct)
  · have read := (BinderSocketBirth.computed_iff closed).mp born
    obtain ⟨p,_,_,_,_,dec,_⟩ := (show BinderSocketBirth.reports _ _ _ _ _ from read)
    have check := verified i
    have order := BinderSocketBirth.required_order dec read
    rw [dec] at check
    change (!p.ordered || (_ && _)) = true at check
    rw [order] at check
    obtain ⟨unique,eq⟩ := Bool.and_eq_true_iff.mp (show (_ && _) = true from check)
    exact (BinderBirthRectangle.exact closed dec unique read).trans (BinderSocketReports.equal_iff.mp eq)

/-- These two apparent input windows already contain variables with later
    copy histories. No legal beta can expose them as these birth operands. -/
theorem false_windows (i : Fin 18) (bad : i = 13 ∨ i = 14) :
    (∃ p, BinderSocketBirth.decode source g (name i) = some p ∧ p.ordered = false) ∧
      ∀ xs w, ¬ BinderSocketBirth.reports source g (name i) xs w := by
  have no : ((BinderSocketBirth.decode source g (name i)).any fun p => !p.ordered) = true := by
    rcases bad with rfl | rfl <;> decide +kernel
  cases dec : BinderSocketBirth.decode source g (name i) with
  | none => simp [dec] at no
  | some p =>
    have off : p.ordered = false := by simpa [dec] using no
    exact ⟨⟨p,rfl,off⟩,fun _ _ hit => by simpa [off] using BinderSocketBirth.required_order dec hit⟩

theorem certificate : Certificate combined allLAPP source fs FrozenBinderWitness.stop := by
  refine ⟨FrozenBinderWitness.raw,FrozenBinderWitness.endpoint.2.1,?_⟩
  intro c mem
  obtain ⟨j,within,eq⟩ := List.mem_iff_getElem.mp (show c ∈ sites from mem)
  let i : Fin 18 := ⟨j,by simpa only [count] using within⟩
  have ident : event i = c := eq
  subst c
  exact ⟨⟨name i,FrozenBinderWitness.named i,rows i,witnessed i,fun _ _ => determined i,FrozenBinderWitness.records i⟩⟩

abbrev fires := SourceTableSemantics.Fires (reader combined) source

theorem every_maximal (h : MaximalRun (Unlabelled fires) seed out) :
    ∃ r, out = some (89,r) ∧ Readback.graphRoot? (graphOf r.net) = some (numeral 9) := by
  obtain ⟨r,fin,iso⟩ := certificate.decisions.maximal closed h
  exact ⟨r,FrozenBinderWitness.endpoint.1 ▸ fin,iso ▸ FrozenBinderWitness.endpoint.2.2⟩

private def cut (late : Bool) : Addr := if late then [.body] else []
private def prefix_ (late : Bool) : List Addr := if late then [[]] else []
private def start (late : Bool) := if late then FrozenChurchDynamicBinding.middle else initial source
private def stop (late : Bool) := if late then FrozenChurchDynamicBinding.developed else FrozenChurchDynamicBinding.middle
private def group (late : Bool) : List (Fin 18) := if late then [8,9] else [1,2]

private theorem test_group : ∀ late, (group late).all (fun i =>
    (BinderSocketBirth.decode source g (name i)).any fun p => (BinderSocketBirth.probe p (start late) (cut late)).any
      fun ws => BinderSocketReports.equal ws (rows i)) := by decide +kernel

private theorem query {late : Bool} (hi : i ∈ group late) :
    ∃ p, BinderSocketBirth.decode source g (name i) = some p ∧
      Nonempty (BinderSocketBirth.Window p (start late) (cut late)) ∧
      BinderSocketBirth.probe p (start late) (cut late) = some (rows i) := by
  have checked := List.all_eq_true.mp (test_group late) i hi
  cases dec : BinderSocketBirth.decode source g (name i) with
  | none => simp [dec] at checked
  | some p =>
    rw [dec] at checked
    cases eq : BinderSocketBirth.probe p (start late) (cut late) with
    | none => simp [eq] at checked
    | some w =>
      have same : w = rows i := BinderSocketReports.equal_iff.mp (by simpa [eq] using checked)
      have ok : BinderSocketBirth.inspect p (start late) (cut late) = true := by
        by_cases ok : BinderSocketBirth.inspect p (start late) (cut late) = true
        · exact ok
        · simp [BinderSocketBirth.probe,ok,guard,failure,Option.bind] at eq
      exact ⟨p,rfl,BinderSocketBirth.inspect_iff.mp ok,same ▸ eq⟩

/-- Each group uses just one actual upstream beta. The two native meetings
    in that group can test all proposed owners on its two endpoint graphs. -/
theorem shared_graphs (late : Bool) :
    ∃ (l r : BinderSocketBirthReplay.Graph source) (schemas : List Lamping.AG.Schema) (idx : Nat),
      Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) l schemas ∧ Lamping.AG.GraphStep (.beta idx) l r ∧
      ∀ i ∈ group late, ∃ p, BinderSocketBirth.decode source g (name i) = some p ∧
        BinderSocketBirth.probe p (start late) (cut late) = some (rows i) ∧
        BinderSocketBirthReplay.Transport p (start late) (stop late) l r := by
  have ran : run (initial source) (prefix_ late) = some (start late) := by cases late <;> decide +kernel
  have fire : step (start late) (cut late) = some (stop late) := by cases late <;> decide +kernel
  have stage : ∃ l r, LampingProjection.FamilyAccess (LampingProjection.encode source)
      (LampingProjection.encode (start late).erase) (LampingProjection.encode (stop late).erase)
      [(cut late).map LampingProjection.direction] l r := by
    cases late with
    | true => exact FrozenChurchDynamicBinding.graph_stage
    | false =>
      have beta := LampingProjection.beta_at fire
      change Lamping.Lambda.BetaAt (LampingProjection.encode (initial source).erase) []
        (LampingProjection.encode FrozenChurchDynamicBinding.middle.erase) at beta
      rw [FiniteSourceHistory.initial_erase] at beta
      change ∃ l r, LampingProjection.FamilyAccess _ (LampingProjection.encode (initial source).erase) _ [[]] l r
      rw [FiniteSourceHistory.initial_erase]
      exact LampingProjection.realize_stage ((LampingProjection.index_scoped _ 0).mpr closed)
        (.nil _) (.nil _) (Lamping.Lambda.singleContraction beta) (LampingProjection.initial_family beta)
  obtain ⟨l,r,_,_,_,_,_,_,_,_,tr,rewrite,left,right⟩ := stage
  refine ⟨l,r,_,_,tr,rewrite,?_⟩
  intro i hi
  obtain ⟨p,dec,⟨w⟩,eq⟩ := query hi
  exact ⟨p,dec,eq,BinderSocketBirthReplay.transport ran w fire left right⟩

open FrozenChurchDynamicBinding (middle developed)

/-- Follow just the first variable in the negative left arm and the use in
    the positive right arm of the second meeting. The subsequent source
    beta copies this bound variable *and its lambda* three times. -/
private def secondPins := (BinderSocketBirth.decode source g (name 1)).get (by decide +kernel)
private def selectedUse := secondPins.uses.second[0]'(by decide +kernel)
private def selectedVar := secondPins.vars.first[0]'(by decide +kernel)
private def fibre : List (Addr × Addr) := (FiniteSourceHistory.addresses developed).filterMap fun v => do
  let b ← Source.binderAt developed.erase v
  guard (CheckpointPortDescendants.ancestor middle [[.body]] v == some (Lineage.inserted selectedUse selectedVar))
  return (v,b)

theorem three_copies :
    fibre = ((FrozenChurchDynamicBinding.uses false ++ FrozenChurchDynamicBinding.uses true).map fun use =>
      let b := FrozenChurchDynamicBinding.ownerAt use
      (b ++ [.body,.body,.fn],b)) ∧
    (fibre.map Prod.snd).Nodup ∧ fibre.length = 3 ∧
    ∀ e ∈ fibre, CheckpointPortDescendants.ancestor middle [[.body]] e.2 =
      some (Lineage.inserted selectedUse secondPins.object) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro e mem
  have pass : fibre.all fun e => CheckpointPortDescendants.ancestor middle [[.body]] e.2 ==
      some (Lineage.inserted selectedUse secondPins.object) := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp pass e mem)

theorem waiting (pre : Steps (Unlabelled fires) k seed r) (live : HistoryOracle.LiveFan r p n) :
    ∃ i : Fin 18, key r p n = some (name i) ∧
      (∃ xs, reader combined source r p n xs (rows i)) ∧
      (∀ xs w, reader combined source r p n xs w → w = rows i) ∧
      ∀ d, SourceTableSemantics.Justifies (reader combined) source r p n d ↔ d = (event i).answer := by
  obtain ⟨c,mem,tab,here,exist,unique,bits⟩ := certificate.waiting closed pre live
  obtain ⟨j,within,eq⟩ := List.mem_iff_getElem.mp (show c ∈ sites from mem)
  let i : Fin 18 := ⟨j,by simpa only [count] using within⟩
  have ident : event i = c := eq
  subst c
  have sameName := Option.some.inj (tab.named.symm.trans (FrozenBinderWitness.named i))
  obtain ⟨_,rd⟩ := tab.exists_script
  have sameRows : tab.rows = rows i := determined i (sameName ▸ rd)
  exact ⟨i,here.trans (congrArg some sameName),sameRows ▸ exist,sameRows ▸ unique,bits⟩

end S8S10.PortOrigin.FrozenSocketBirthSchedules
