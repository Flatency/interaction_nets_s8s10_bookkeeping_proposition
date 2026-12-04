import S8S10.MandatoryCopyGap
import S8S10.LocalCutSwaps
import S8S10.LampingPrefixSearch

namespace S8S10.PortOrigin.MandatoryCopyRepair

open MandatoryCopyGap (source closed g producer endpoint)
open FiniteSourceHistory (initial run)
open Source (Addr)
open ResidualInitialCut (read)
open Development (Mark)
open SourceReportSchedules (Selects)
open LocalCutHistory (combined)
open LampingProjection (address direction)

def pre : List Addr := [[.fn],[.fn,.fn],[.fn]]
def atCut := (run (initial source) pre).get (by decide +kernel)
def exposed := (read g producer atCut).get (by decide +kernel)
def old := (LampingBinderCut.window g producer).get (by decide +kernel)
def trail (i : Bool) : List Addr :=
  [[.fn,.fn,.body,.fn,.fn],[.fn,.arg,.body],[.fn,.fn,.body,.fn,.arg],[.fn,.arg,.body],
    [.fn,.fn,.body,.arg,.body,if i then .arg else .fn]]
def table (i j : Bool) : Option (List (Mark × Mark)) :=
  if i == j then some [(⟨[.arg,.body,.body,.arg],trail i⟩,⟨[.arg],trail i⟩)] else some []

theorem histories : AffineOccurrenceTransport.affine source pre = false ∧
    LocalCutHistory.check (LocalCutHistory.origins old) (initial source) pre = true := by decide +kernel

theorem markings : LampingSourceTableReader.markings exposed.next exposed.rows = table := by
  funext i j; cases i <;> cases j <;> decide +kernel

theorem observed : LocalCutHistory.reports source g producer (pre ++ [[]]) table :=
  ⟨old,pre,atCut,exposed,(Option.some_get _).symm,histories.2,(Option.some_get _).symm,
    (Option.some_get _).symm,rfl,markings.symm⟩

private theorem paths (p : Addr) : address (p.map direction) = p := by
  induction p with
  | nil => rfl
  | cons b bs ih => cases b <;> exact congrArg (_ :: ·) ih

/-- The complete ordered marked table and its script, quantified over every
    finite source run. The audit checks terminal leaves on its depth boundary. -/
theorem exact_report : combined source g producer xs w ↔ xs = pre ++ [[]] ∧ w = table := by
  constructor
  · rintro (base|⟨_,ps,s,e,_,_,ran,hit,rfl,rfl⟩)
    · exact (MandatoryCopyGap.no_report _ _ (.inl base)).elim
    · let accept := fun (p : List Lamping.Lambda.Path) (s : Development.Marked) =>
        (read g producer s).isNone || (p.map address == pre && s == atCut)
      have all_ : LampingPrefixSearch.audit [] accept 5 [] (initial source) = true := by decide +kernel
      have back : (ps.map (List.map direction)).map address = ps := by simp [List.map_map,Function.comp_def,paths]
      have check := LampingPrefixSearch.all_runs all_
        (back.symm ▸ ran : run (initial source) ((ps.map (List.map direction)).map address) = some s)
      obtain ⟨rfl,rfl⟩ : ps = pre ∧ s = atCut := by simpa [accept,hit,back] using check
      have he : e = exposed := Option.some.inj (hit.symm.trans (Option.some_get _).symm)
      subst e
      exact ⟨rfl,markings⟩
  · rintro ⟨rfl,rfl⟩
    exact .inr observed

theorem choice : Selects combined source g producer d ↔ d = true := by
  constructor
  · rintro ⟨_,_,rd,pick⟩
    obtain ⟨_,rfl⟩ := exact_report.mp rd
    exact Option.some.inj (pick.symm.trans (show BindingChoice.select table = some true from by decide +kernel))
  · rintro rfl
    exact ⟨_,_,.inr observed,by decide +kernel⟩

theorem waiting : Schedule.Trace (SourceTableSemantics.Fires (SourceReportSchedules.reader combined) source)
    MandatoryCopyGap.frames MandatoryCopyGap.seed endpoint ∧ HistoryOracle.LiveFan endpoint 16 27 ∧
    ∀ b, SourceTableSemantics.Justifies (SourceReportSchedules.reader combined) source endpoint 16 27 b ↔ b = true := by
  refine ⟨SourceTableSemantics.mono_trace ?_ MandatoryCopyGap.legal,MandatoryCopyGap.live,fun b => ?_⟩
  · rintro t r p n ps w ⟨k,named,base|res⟩
    · exact ⟨k,named,.inl base⟩
    · exact ⟨k,named,.inr (LocalCutHistory.includes res)⟩
  · rw [SharedInputGraphSpec.named _ MandatoryCopyGap.named,RefState.initialNet_of_steps (MandatoryCopyGap.raw 11).steps]
    exact choice

end S8S10.PortOrigin.MandatoryCopyRepair
