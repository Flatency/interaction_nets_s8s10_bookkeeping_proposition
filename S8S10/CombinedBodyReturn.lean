import S8S10.OriginalArgumentPosition
import S8S10.IdentityCallerSites

namespace S8S10.PortOrigin.CombinedBodyReturn

open SourceReportSchedules (Reports Consistent reader)
open VariablePortReference (Decoder)
open IdentityCallerWindow (ticket decode)
open ProducerBindingTransport (key)
open SourceTableSemantics (Fires Justifies)

abbrev direct := MultiOwnerBodyReturn.reports
abbrev transported := VariablePortReference.reports IdentityCallerWindow.decode
def reports : Reports := fun t g k xs rows => direct t g k xs rows ∨ transported t g k xs rows

/-- The exclusion uses the entire source reduction relation. It does
    not depend on a time limit, input normalization, or the two choices. -/
theorem disjoint (left : direct t g k xs rows) (right : transported t g k ys other) : False := by
  obtain ⟨⟨f,atF,window⟩,_⟩ := left
  obtain ⟨_,_,decoded,_,_⟩ := right
  obtain ⟨w,found,_⟩ := Option.map_eq_some_iff.mp decoded
  obtain ⟨z,hz,hit⟩ := Option.bind_eq_some_iff.mp found
  cases Option.some.inj (atF.symm.trans hz)
  obtain ⟨_,_,idUse,_,_,_,_⟩ := IdentityCallerWindow.certified hit
  exact OriginalArgumentPosition.no_window idUse window

theorem consistent : Consistent reports := by
  rintro t g k a b ⟨xs,rows,(l | l),sel⟩ ⟨ys,more,(r | r),sel'⟩
  · exact MultiOwnerBodyReturn.consistent ⟨xs,rows,l,sel⟩ ⟨ys,more,r,sel'⟩
  · exact (disjoint l r).elim
  · exact (disjoint r l).elim
  · exact VariablePortReference.consistent IdentityCallerWindow.decode ⟨xs,rows,l,sel⟩ ⟨ys,more,r,sel'⟩

theorem old_key (known : direct t g k xs rows) :
    reports t g k ys more ↔ direct t g k ys more :=
  ⟨fun h => h.elim id (fun r => (disjoint known r).elim),Or.inl⟩

theorem preserves_traces (path : Schedule.Trace (Fires (reader direct) t) fs r u) :
    Schedule.Trace (Fires (reader reports) t) fs r u :=
  SourceTableSemantics.mono_trace (fun ⟨k,eq,h⟩ => ⟨k,eq,.inl h⟩) path

open IdentityCallerSites (term site pos neg named domain)
abbrev read := reader reports

theorem site_reports (same : key r p n = some (named i)) (initEq : r.initialNet = site.initialNet) :
    read term r p n xs rs ↔ IdentityCallerSites.reader term r p n xs rs := by
  have here : ∀ {ys rows}, reader direct term r p n ys rows → False := fun h =>
    IdentityCallerSites.old_reader_silent i same initEq h
  constructor
  · rintro ⟨k,atK,h | h⟩
    · exact (here ⟨k,atK,h⟩).elim
    · exact ⟨_,atK,(LampingCheckpointWires.reports_iff IdentityCallerSites.closed).mpr h⟩
  · rintro ⟨k,atK,h⟩
    exact ⟨k,atK,.inr ((LampingCheckpointWires.reports_iff IdentityCallerSites.closed).mp h)⟩

theorem site_choice (same : key r p n = some (named i)) (initEq : r.initialNet = site.initialNet) :
    Justifies read term r p n d ↔ d = true := by
  constructor
  · rintro ⟨xs,rs,hit,sel⟩
    have eq := IdentityCallerSites.all_reports i same initEq ((site_reports same initEq).mp hit)
    have choice : BindingChoice.select (IdentityCallerSites.rows i) = some true := by cases i <;> decide +kernel
    rw [eq,choice] at sel
    exact (Option.some.inj sel).symm
  · rintro rfl
    obtain ⟨k,atK,hit⟩ := IdentityCallerSites.report i
    cases Option.some.inj (atK.symm.trans (IdentityCallerSites.name i))
    refine ⟨_,_,(site_reports same initEq).mpr ⟨_,same,initEq.symm ▸ hit⟩,?_⟩
    cases i <;> decide +kernel

private def mv (i : Bool) : PortOrigin.Trace.Move := ⟨pos i,neg i,.dupPos,.dupNeg⟩
private abbrev yes : Oracle := fun _ _ _ => true
private def next (r : RefState) (i : Bool) := NativeCoverageTree.next yes r (mv i)
private def frame (r : RefState) (i : Bool) := frameOf yes r (pos i) (neg i) .dupPos .dupNeg

private theorem fires (live : mv i ∈ First.moves r.net) (same : key r (pos i) (neg i) = some (named i))
    (initEq : r.initialNet = site.initialNet) : Fires read term r (frame r i) (next r i) := by
  apply SourceTableSemantics.of_justified (NativeCoverageTree.next_fire (o := yes) live)
  intro b pair
  exact (site_choice same initEq).mpr (Option.some.inj pair).symm

/-- Both actual orders of the two independent waiting pairs. Identify the
    remaining pair by its producers after the first commit. -/
theorem both_orders (i : Bool) :
    ∃ frames r, Schedule.Trace (Fires read term) frames site r ∧
      frames.map (fun f => (f.positiveId,f.negativeId,f.action.pairing)) =
        [(pos i,neg i,some true),(pos (!i),neg (!i),some true)] ∧
      key (next site i) (pos (!i)) (neg (!i)) = some (named (!i)) := by
  have a : mv i ∈ First.moves site.net := by cases i <;> decide +kernel
  have b : mv (!i) ∈ First.moves (next site i).net := by cases i <;> decide +kernel
  have same : key (next site i) (pos (!i)) (neg (!i)) = some (named (!i)) := by cases i <;> decide +kernel
  have initEq : (next site i).initialNet = site.initialNet := (NativeCoverageTree.next_fire (o := yes) a).initialNet_eq
  exact ⟨_,_,.cons (fires a (IdentityCallerSites.name i) rfl) (.cons (fires b same initEq) .nil),rfl,same⟩

end S8S10.PortOrigin.CombinedBodyReturn
