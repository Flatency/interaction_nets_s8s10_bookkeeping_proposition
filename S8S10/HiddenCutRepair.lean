import S8S10.HiddenCutGap
import S8S10.ResidualCutReference

namespace S8S10.PortOrigin.HiddenCutRepair

open HiddenCutGap (producer source result eager closed)
open SourceReportSchedules (Selects reader)
open FiniteSourceHistory (initial run)
open LampingProjection (address direction)
open ResidualInitialCut (read)
open Development (Mark)
open Source (Addr)

abbrev g := compileRoot eager source
def before := (run (initial source) [[.fn]]).get (by decide +kernel)
def exposure := (read g producer before).get (by decide +kernel)
def trail (i : Bool) : List Addr :=
  [[.fn,.fn,.body],[.fn,.arg,.body,if i then .arg else .fn]]
def table (i j : Bool) : Option (List (Mark × Mark)) :=
  if i == j then some [(⟨[.arg,.body,.body,.arg],trail i⟩,⟨[.arg],trail i⟩)] else some []

theorem marked : LampingSourceTableReader.markings exposure.next exposure.rows = table := by
  funext i j; cases i <;> cases j <;> decide +kernel

theorem seen : ResidualCutReports.reports source g producer [[.fn],[]] table :=
  ⟨[[.fn]],before,exposure,by decide +kernel,(Option.some_get _).symm,(Option.some_get _).symm,rfl,marked.symm⟩

private def probe (ps : List Lamping.Lambda.Path) (s : Development.Marked) :=
  (read g producer s).isNone || (ps.map address == [[.fn]] && s == before)

private theorem paths (p : Addr) : address (p.map direction) = p := by
  induction p with
  | nil => rfl
  | cons b bs ih => cases b <;> exact congrArg (_ :: ·) ih

/-- Exhaustion checks no enabled source redex at the boundary. Thus the
    conclusion covers every legal script, irrespective of a proposed fuel. -/
theorem exact_report : ResidualCutReference.reports source g producer xs w ↔
    xs = [[.fn],[]] ∧ w = table := by
  constructor
  · rintro (old|⟨pre,s,e,aff,ran,hit,rfl,rfl⟩)
    · exact (HiddenCutGap.no_report _ _ old).elim
    · have back : (pre.map (List.map direction)).map address = pre := by
        simp [List.map_map,Function.comp_def,paths]
      have check := LampingPrefixSearch.all_runs
        (show LampingPrefixSearch.audit [] probe 3 [] (initial source) = true from by decide +kernel)
        (back.symm ▸ ran : run (initial source) ((pre.map (List.map direction)).map address) = some s)
      obtain ⟨rfl,rfl⟩ : pre = [[.fn]] ∧ s = before := by simpa [probe,hit,back] using check
      have he : e = exposure := Option.some.inj (hit.symm.trans (Option.some_get _).symm)
      subst e
      exact ⟨rfl,marked⟩
  · rintro ⟨rfl,rfl⟩
    exact .inr seen

theorem new_choice : Selects ResidualCutReference.reports source g producer d ↔ d = true := by
  apply ResidualCutReference.at_residual closed (Readback.graphInput_compile eager closed)
  exact ⟨_,_,seen,by decide +kernel⟩

theorem decision (base : r.initialNet = g) (site : ProducerBindingTransport.key r p n = some producer) :
    SourceTableSemantics.Justifies (reader ResidualCutReference.reports) source r p n d ↔ d = true := by
  rw [SharedInputGraphSpec.named _ site,base,new_choice]

end S8S10.PortOrigin.HiddenCutRepair
