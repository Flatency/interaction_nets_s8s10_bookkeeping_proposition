import S8S10.CopiedFanCoverage
import S8S10.InputGraphSocketBindings

namespace S8S10.PortOrigin.InputGraphSpineBindings

open CommForkRecognition (Site Exposed check)
open SourceReportSchedules (Reports Selects)
open FiniteBindingQuery (Query Observes)
open CommResidualPorts (candidates cell)
open FanJointWitness (Cells)
open FiniteSourceHistory (initial step run)
open CopiedFanWindow (Window covers)
open VariablePortReference (owner)
open ProducerBindingTransport (Key)

def query (g : Net Tag) (k : Key) : Query :=
  let w := candidates g k.1 k.2
  ⟨[w false false,w false true,w true false,w true true],w⟩

theorem admitted : FiniteBindingQuery.admissible (query g k) f = true ↔
    ∀ i j, ∃ ws, candidates g k.1 k.2 i j = some ws ∧ ∀ p ∈ ws, f p.1 = some p.2 := by
  rw [FiniteBindingQuery.admissible_iff]
  constructor
  · intro all_ i j
    apply all_ (candidates g k.1 k.2 i j)
    cases i <;> cases j <;> simp [query]
  · intro all_ r member
    simp only [query,List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> apply all_

theorem read_eq (ok : FiniteBindingQuery.admissible (query g k) f = true) :
    FiniteBindingQuery.table (query g k) f = candidates g k.1 k.2 := by
  funext i j
  obtain ⟨ws,eq,valid⟩ := admitted.mp ok i j
  simp only [FiniteBindingQuery.table,query,eq,Option.map_some,Option.some.injEq]
  exact List.filter_eq_self.mpr (fun p hp => beq_iff_eq.mpr (valid p hp))

def accepted (g : Net Tag) (t : Term) (k : Key) := (CommForkRecognition.site k).any (check g t)

def source : Reports := fun t g k xs w => accepted g t k = true ∧ Observes t (query g k) xs w

def tables (t : Term) (base : Source.Addr → Option Source.Addr) (g : Net Tag) (k : Key)
    (xs : List Source.Addr) : Option (List Cells) := do
  guard (accepted g t k)
  let q := query g k
  FiniteBindingQuery.scanWith t q (InputGraphMeetingSpec.chart base (FiniteBindingQuery.needs q)) xs

def computed : Reports := fun t g k xs w => ∃ (ct : t.Closed) (l : List Cells),
  tables t (InputGraphBindingLookup.input t ct) g k xs = some l ∧ w ∈ l

theorem reports_iff (ct : t.Closed) : computed t g k xs w ↔ source t g k xs w := by
  have equal := funext (InputGraphBindingLookup.input_eq ct)
  cases h : accepted g t k with
  | false =>
    have no (proof : t.Closed) : tables t (InputGraphBindingLookup.input t proof) g k xs = none := by
      unfold tables; rw [h]; rfl
    simp [computed,source,no,h]
  | true =>
    have sc : tables t (InputGraphBindingLookup.input t ct) g k xs = FiniteBindingQuery.scan t (query g k) xs := by
      simp [tables,FiniteBindingQuery.scan,InputGraphMeetingSpec.chart,VariableHistorySeed.entries,h,guard,equal]
    exact ⟨fun ⟨_,_,res,mem⟩ => ⟨h,(FiniteBindingQuery.scan_iff ct).mp ⟨_,sc ▸ res,mem⟩⟩,
      fun v => ⟨ct,by simpa only [sc] using (FiniteBindingQuery.scan_iff ct).mpr v.2⟩⟩

theorem determined (ct : t.Closed) (reported : computed t g k xs w) : w = candidates g k.1 k.2 := by
  obtain ⟨_,_,_,_,_,_,_,_,yes,rfl⟩ := (reports_iff ct).mp reported
  exact read_eq yes

/-- The syntax and the physical producer path provide the source beta and
    all four bindings at its successor. No window or matching bit is supplied. -/
theorem seed (ok : Exposed g t a) : ∃ s, step (initial t) a.cut = some s ∧
    FiniteBindingQuery.admissible (query g a.key) (owner s) = true ∧
    BindingChoice.select (candidates g a.key.1 a.key.2) = some false := by
  obtain ⟨s,d,e,q,r,_,_,_,_,_,ev,inside,req,atArg,pos,moving,neg⟩ := CommForkReport.model ok
  have shape (i j) : candidates g a.key.1 a.key.2 i j = some (cell q r i j) := by
    simp [candidates,pos,moving,neg]
  have gate := admitted.mpr (fun i j => ⟨_,shape i j,fun p mem =>
    CommResidualBinding.bound ev inside req atArg mem⟩)
  have same : CommForkReport.table g a.key s = candidates g a.key.1 a.key.2 := read_eq gate
  exact ⟨s,ev.fire,gate,same ▸ CommResidualBinding.choice ev inside req atArg pos moving neg⟩

theorem start_report (ct : t.Closed) (name : CommForkRecognition.site k = some a) (ok : Exposed g t a) :
    computed t g k [a.cut] (candidates g k.1 k.2) ∧ BindingChoice.select (candidates g k.1 k.2) = some false := by
  obtain rfl := CommForkRecognition.key_of name
  obtain ⟨s,fire,gate,pick⟩ := seed ok
  exact ⟨(reports_iff ct).mpr ⟨by simp [accepted,name,CommForkRecognition.check_iff.mpr ok],
    [a.cut],[],s,s,by simp,by simp [run,fire],rfl,gate,(read_eq gate).symm⟩,pick⟩

theorem selects_iff (ct : t.Closed) : Selects computed t g k d ↔ accepted g t k = true ∧ d = false := by
  constructor
  · rintro ⟨xs,w,obs,pick⟩
    have yes := ((reports_iff ct).mp obs).1
    obtain ⟨a,name,valid⟩ := (Option.any_eq_true ..).mp yes
    have choice := (start_report ct name (CommForkRecognition.check_iff.mp valid)).2
    exact ⟨yes,Option.some.inj (pick.symm.trans (determined ct obs ▸ choice))⟩
  · rintro ⟨yes,rfl⟩
    obtain ⟨a,name,valid⟩ := (Option.any_eq_true ..).mp yes
    obtain ⟨obs,pick⟩ := start_report ct name (CommForkRecognition.check_iff.mp valid)
    exact ⟨_,_,obs,pick⟩

/-- The same single beta supplies the parent-column witness of every
    recognized copied-edge descendant, including copied negative splitters. -/
theorem descendants (A : Placement) (ct : t.Closed) (ok : Exposed (compileRoot A t) t a) :
    ∃ s, step (initial t) a.cut = some s ∧ ∀ side k,
      CopiedFanWindow.Chain (compileRoot A t) a.key side k →
      InputGraphMeetingSpec.computed t (compileRoot A t) k [a.cut] (candidates (compileRoot A t) k.1 k.2) ∧
      (Selects InputGraphMeetingSpec.computed t (compileRoot A t) k d ↔ d = false) := by
  obtain ⟨s,fire,gate,_⟩ := seed ok
  refine ⟨s,fire,fun side k chain => ?_⟩
  have win : Window t (compileRoot A t) a.key side [a.cut] s := ⟨[a.cut],[],s,by simp,by simp [run,fire],rfl,
    CopiedFanWindow.covers_iff.mpr (fun i => admitted.mp gate i side)⟩
  have report := (CopiedFanWindow.chain_window A ct chain win).1
  exact ⟨(InputGraphMeetingSpec.reports_iff ct).mpr (Or.inr report),CopiedFanCoverage.along A ct chain win⟩

end S8S10.PortOrigin.InputGraphSpineBindings
