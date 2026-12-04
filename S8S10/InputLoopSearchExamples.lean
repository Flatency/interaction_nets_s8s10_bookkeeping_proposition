import S8S10.CommForkInputRead
import S8S10.CopiedFanChurch
import S8S10.CommForkRun
import S8S10.VariableHistoryUnique
import S8S10.HistoryWireExample

namespace S8S10.PortOrigin.InputLoopSearchExamples

open SourceReportSchedules (reader)
open FiniteBindingQuery (needs)
open VariableHistorySeed (entries Loop)
open CopiedFanSourceSearch (witness lookup)
open CopiedFanInputRead (computed fromInput)
open CommForkSubdivision (child)

namespace Church

open CopiedFanChurch (g k script rows)
open TwoCommReadbackExample (source closed)
open FrozenChurchDynamicBinding (originalPair)
open Source (Addr)

abbrev q := CopiedFanInputRead.query g k originalPair true
def firstVar : Addr := [.arg,.body,.body,.arg,.fn]
def secondVar : Addr := [.arg,.body,.body,.arg,.arg,.fn]

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Six candidates at the child use only two original variables. The two
    real binding loops end at the same original lambda; their histories
    determine which dynamic copy owns each result. -/
theorem seeds : entries source (needs q) = [(firstVar,[.arg]),(secondVar,[.arg])] ∧
    Loop source firstVar [.arg] ∧ Loop source secondVar [.arg] := by
  have eq : entries source (needs q) = [(firstVar,[.arg]),(secondVar,[.arg])] := by decide +kernel
  refine ⟨eq,?_,?_⟩
  · exact (VariableHistorySeed.entry_loop (needs := needs q) closed (eq ▸ List.mem_cons_self ..)).2
  · exact (VariableHistorySeed.entry_loop (needs := needs q) closed (eq ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _))).2

theorem first_witness : witness source g k false 1 = none ∧ witness source g k false 2 = some script := by
  decide +kernel

/-- Over all legal source schedules, budget two succeeds and budget one
    does not. Every admitting window yields the same ordered table. -/
theorem threshold (m : Nat) :
    (witness source g k false m).isSome = true ↔ 2 ≤ m := by
  constructor
  · intro hit
    obtain ⟨xs,w,le,rd,sel⟩ := (CopiedFanSourceSearch.exact_iff closed).mp hit
    apply Classical.byContradiction
    intro short
    have small : xs.length ≤ 1 := by omega
    have impossible := (CopiedFanSourceSearch.exact_iff (m := 1) closed).mpr ⟨xs,w,small,rd,sel⟩
    rw [first_witness.1] at impossible; contradiction
  · intro le
    obtain ⟨_,w,rd,sel⟩ := CopiedFanSourceSearch.sound closed first_witness.2
    exact (CopiedFanSourceSearch.exact_iff closed).mpr ⟨script,w,le,rd,sel⟩

theorem checked_table : computed source g k script rows ∧ fromInput source g k script rows := by
  have h : CopiedFanWindow.reports source g k script rows :=
    ⟨_,_,_,CopiedFanChurch.linked,CopiedFanChurch.window,rfl⟩
  exact ⟨(CopiedFanInputRead.computed_iff closed).mpr h,(CopiedFanInputRead.graph_iff closed).mpr h⟩

end Church

namespace Repeated

open HistoryWireExample (term actual flat binder target reduced orders z)
open VariableHistorySearch (walk)
open VariableHistorySeed (answer)

/-- Flattening a copied substitution use gives exactly the same variable
    mark. The search returns the realized history and excludes that false
    factorization without asking for the output binder. -/
theorem split_use (r : Bool) :
    (actual r).variable = (flat r).variable ∧ ∃ v,
      walk (VariableHistorySearch.start term) [[],target r] = some v ∧
      actual r ∈ v.histories (actual r).variable ∧ flat r ∉ v.histories (actual r).variable := by
  obtain ⟨same,correct,bad,_⟩ := HistoryWireExample.choices r
  obtain ⟨v,go,_,mem⟩ := VariableHistoryUnique.enumerated (HistoryWireExample.record r)
  refine ⟨same,v,go,mem,fun falseHist => ?_⟩
  have eq := VariableHistoryUnique.unambiguous HistoryWireExample.closed go _ _ _ mem falseHist
  exact bad (eq ▸ correct)

/-- One static loop gives different dynamic binders on the two calls.
    Either evaluation order yields both answers. -/
theorem both_calls (order : Bool) : Loop term z [.arg] ∧ binder false ≠ binder true ∧
    ∃ v, walk (VariableHistorySearch.start term) (orders order) = some v ∧
      ∀ i, answer (fun p => (entries term [z]).lookup p) v (actual i).variable = some (binder i) := by
  obtain ⟨s,ran,each⟩ := (HistoryWireExample.two_orders order).2
  obtain ⟨v,go,rfl,valid⟩ := VariableHistorySearch.replay ran
  exact ⟨(VariableHistorySeed.loop_iff HistoryWireExample.closed).mpr (by rfl),
    HistoryWireExample.different_binders,v,go,fun i =>
    (VariableHistorySeed.certified_answer HistoryWireExample.closed valid
      (VariableHistorySeed.certify HistoryWireExample.closed _) (List.mem_singleton_self z)).trans (each i)⟩

end Repeated

namespace Omega
open CommForkRun (source placement cut closed wires named frontier kidP kidN)

/-- The full closed input has no normal form. The actual producer keys in
    either native schedule yield the same report after any finite amount of
    source reduction in the disjoint omega, even with different fresh IDs. -/
theorem all_delays (swap branch : Bool) (n : Nat) :
    let xs := List.replicate n GroupedSocketOmega.right ++ [cut]
    reader computed source (frontier swap) (kidP swap branch) (kidN branch) xs (wires branch) ∧
    reader fromInput source (frontier swap) (kidP swap branch) (kidN branch) xs (wires branch) := by
  let xs := List.replicate n GroupedSocketOmega.right ++ [cut]
  have read := (CommForkRun.observed swap branch n (w := wires branch)).mpr rfl
  obtain ⟨k,atK,old⟩ := read
  cases Option.some.inj (atK.symm.trans (named swap branch))
  let d := CommForkRun.obj ++ [.body,(if branch then Branch.arg else .fn),.arg]
  have orig : CommForkHistories.reports source (frontier swap).initialNet
      (child CommForkRun.root branch d).key xs (wires branch) := old
  have checked := CommForkInputRead.extends_old closed orig
  exact ⟨⟨_,named swap branch,checked⟩,⟨_,named swap branch,(CopiedFanInputRead.graph_iff closed).mpr
    ((CopiedFanInputRead.computed_iff closed).mp checked)⟩⟩

theorem finite_search_despite_divergence (side : Bool) :
    (∀ nf, ¬ source.NormalFormOf nf) ∧
    (witness source (compileRoot placement source) (CommForkRun.child side).key false 1).isSome = true := by
  refine ⟨CommForkRun.diverges,?_⟩
  have old := (CommForkRun.observed false side 0 (w := wires side)).mpr rfl
  obtain ⟨_,hit,rep⟩ := old
  cases Option.some.inj (hit.symm.trans (named false side))
  rw [CommForkRun.same_net] at rep
  let d := CommForkRun.obj ++ [.body,(if side then Branch.arg else .fn),.arg]
  have good := CommForkInputRead.extends_old (a := CommForkRun.root) (side := side) (divider := d) closed rep
  exact (CopiedFanSourceSearch.exact_iff closed).mpr ⟨[cut],wires side,Nat.le_refl _,
    (CopiedFanInputRead.computed_iff closed).mp good,CommForkHistories.selects rep⟩

end Omega
end S8S10.PortOrigin.InputLoopSearchExamples
