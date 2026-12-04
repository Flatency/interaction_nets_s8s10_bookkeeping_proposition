import S8S10.FamilyWitnessErasure

namespace S8S10.PortOrigin.PortDomainAdequacy

open Development (Mark)
open CopyScopeHistory (Pins Window developed)
open RepresentativePortReplay (GraphWitness FamilyScript)
open Source (Addr)

/-- The specification of which dynamic uses each native arm denotes.
    Neither relation mentions a chosen patch or a Lamping graph. -/
structure Domain where
  caller : Mark
  owner : Mark
  row : Bool → Mark → Prop
  col : Bool → Mark → Mark → Prop

structure Exact (d : Domain) (p : Pins) : Prop where
  caller : p.funBinder = d.caller
  owner : p.argBinder = d.owner
  rows : ∀ i b, b ∈ p.binders.get i ↔ d.row i b
  cols : ∀ j m x, (m,x) ∈ p.variables.get j ↔ d.col j m x

def Domain.edge (d : Domain) (i j : Bool) (v b : Mark) : Prop :=
  ∃ use leaf, d.row i use ∧ d.col j use leaf ∧ v = Lineage.inserted use leaf ∧ b = Lineage.inserted use d.owner

/-- Compare every observed wire, including its variable and binder
    identity. Reordering an enumeration is immaterial to membership. -/
theorem entry_iff (ok : Exact d p) (report : developed p t xs out) :
    (∃ es, out i j = some es ∧ (v,b) ∈ es) ↔ d.edge i j v b := by
  rw [CopyScopeHistory.value report]
  change (∃ es, some ((p.probes i j).filterMap p.result) = some es ∧ (v,b) ∈ es) ↔ _
  simp only [Option.some.injEq,exists_eq_left']
  constructor
  · intro mem
    obtain ⟨⟨use,m,x⟩,src,value⟩ := List.mem_filterMap.mp mem
    have both : use ∈ p.binders.get i ∧ (m,x) ∈ p.variables.get j := by simpa [Pins.probes] using src
    by_cases eq : m = use
    · subst m
      obtain ⟨hv,hb⟩ := Prod.mk.inj (Option.some.inj (by simpa [Pins.result] using value : some _ = some (v,b)))
      exact ⟨use,x,(ok.rows ..).mp both.1,(ok.cols ..).mp both.2,hv.symm,ok.owner ▸ hb.symm⟩
    · simp [Pins.result,eq] at value
  · rintro ⟨use,leaf,row,col,rfl,rfl⟩
    apply List.mem_filterMap.mpr
    exact ⟨(use,use,leaf),by simp [Pins.probes,(ok.rows ..).mpr row,(ok.cols ..).mpr col],by simp [Pins.result,ok.owner]⟩

/-- An empty cell excludes all bindings only once both the ports'
    domains and their source window are known. -/
theorem empty_iff (ok : Exact d p) (report : developed p t xs out) :
    out i j = some [] ↔ ∀ v b, ¬ d.edge i j v b := by
  constructor
  · intro empty v b hit
    obtain ⟨es,eq,mem⟩ := (entry_iff ok report).mpr hit
    cases Option.some.inj (eq.symm.trans empty)
    exact List.not_mem_nil mem
  · intro no
    have known : ∃ es, out i j = some es := ⟨_,congrFun (congrFun (CopyScopeHistory.value report) i) j⟩
    obtain ⟨es,eq⟩ := known
    cases es with
    | nil => exact eq
    | cons e tail => exact (no e.1 e.2 ((entry_iff ok report).mp ⟨_,eq,List.mem_cons_self⟩)).elim

/-- Dropping negative candidates leaves all the retained positive evidence
    true in the very same lexical window and finite Lamping replay. -/
def trim (p : Pins) (keep : Bool → Mark × Mark → Bool) : Pins :=
  {p with variables := ⟨p.variables.first.filter (keep false),p.variables.second.filter (keep true)⟩}

theorem kept (mem : (m,x) ∈ (trim p keep).variables.get j) : (m,x) ∈ p.variables.get j := by
  cases j <;> exact (List.mem_filter.mp mem).1

def narrow (w : Window p s cut) (keep : Bool → Mark × Mark → Bool) : Window (trim p keep) s cut :=
  { w with cols := fun j m x h => w.cols j m x (kept h) }

theorem trim_developed (w : developed p t xs rows) (keep : Bool → Mark × Mark → Bool) :
    developed (trim p keep) t xs (trim p keep).cells := by
  obtain ⟨pre,s,_,cut,window,ran,_,eq,_⟩ := w
  exact eq ▸ CopyScopeHistory.of_window (narrow window keep) ran

theorem trim_graph {t : Term} (ct : t.Closed) (w : GraphWitness t p xs) (keep : Bool → Mark × Mark → Bool) :
    GraphWitness t (trim p keep) xs := by
  obtain ⟨family,window⟩ := (FamilyWitnessErasure.witness_iff ct).mp w
  exact (FamilyWitnessErasure.witness_iff ct).mpr ⟨family,trim_developed window keep⟩

end S8S10.PortOrigin.PortDomainAdequacy
