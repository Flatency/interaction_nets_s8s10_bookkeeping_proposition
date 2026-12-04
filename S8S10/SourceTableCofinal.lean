import S8S10.SourceTableNativeCoverage
import S8S10.ExecutableProducerSchedule
import S8S10.SourceTableJoin

namespace S8S10.PortOrigin.SourceTableCofinal

open Schedule (Trace)
open SourceTableSemantics (Reader Compatible Justifies Fires Mirrors explained_iff)
open CofinalProducerSchedules (Prefix Includes Horizon)
open TraceSourceJoin (contacts)
open ProducerScheduleCoverage (name)
open SourceTableReference (Covered)

/-- Restrict a checked checkpoint to any schedule whose detailed events
    it includes. Every fan retains all its possible script/table witnesses
    under the identification by the two producers. -/
theorem restrict (ok : Compatible R) (ct : t.Closed) (a b : Prefix A t)
    (inc : Includes a.frames b.frames) (checked : Trace (Fires R t) b.frames (refInit A t) b.last) :
    Trace (Fires R t) a.frames (refInit A t) a.last ∧
      Mirrors R t (refInit A t) a.frames (refInit A t) b.frames := by
  have cert := ((explained_iff ok ct (.nil (s := refInit A t))).mp checked).2
  have mirror : Mirrors R t (refInit A t) a.frames (refInit A t) b.frames := by
    intro c mem
    have inside := inc.keys a.path b.path _ (List.mem_map_of_mem (f := name) mem)
    obtain ⟨d,dm,eq⟩ := List.mem_map.mp inside
    obtain ⟨xs,rows,read,sel⟩ := cert d dm
    obtain ⟨_,cp⟩ := TraceSourceJoin.reached .nil a.path c mem
    obtain ⟨_,dp⟩ := TraceSourceJoin.reached .nil b.path d dm
    obtain ⟨lc,cb⟩ := TraceContactCommit.realized a.path c mem
    obtain ⟨ld,db⟩ := TraceContactCommit.realized b.path d dm
    obtain ⟨k,named⟩ := Option.isSome_iff_exists.mp (ok.named ct dp read sel)
    have ⟨dpin,dnin⟩ := ProducerBindingTransport.key_iff.mp named
    have ⟨cpin,cnin⟩ := ProducerBindingTransport.key_iff.mp (eq.symm.trans named)
    have rel : ∀ ms ws, R t c.state c.positive c.negative ms ws ↔ R t d.state d.positive d.negative ms ws :=
      fun _ _ => ⟨ok.transport ct cp dp lc ld (cpin.trans dpin.symm) (cnin.trans dnin.symm),
        ok.transport ct dp cp ld lc (dpin.trans cpin.symm) (dnin.trans cnin.symm)⟩
    exact ⟨d,dm,cb.symm.trans ((ok.agrees ct cp ((rel xs rows).mpr read) sel).trans
      ((ok.agrees ct dp read sel).symm.trans db)),rel⟩
  refine ⟨SourceTableSemantics.realize a.path ?_,mirror⟩
  intro c mem
  obtain ⟨d,dm,same,rel⟩ := mirror c mem
  obtain ⟨xs,rows,read,pick⟩ := cert d dm
  exact ⟨xs,rows,(rel xs rows).mpr read,same ▸ pick⟩

/-- All finite native schedules, including on divergent inputs, are
    justified exactly when each stage of this one cofinal execution is.
    The execution is fixed before the source witnesses are chosen. -/
theorem coverage_iff (ok : Compatible R) (ct : t.Closed) (stages : Nat → Prefix A t)
    (cofinal : ∀ h, Horizon (stages h) h) :
    Covered R A t ↔ ∀ h, Trace (Fires R t) (stages h).frames (refInit A t) (stages h).last := by
  rw [SourceTableNativeCoverage.covered_iff ok ct]
  constructor
  · exact fun all h => all (stages h).path
  · intro all fs u path
    let a : Prefix A t := ⟨fs,u,path⟩
    exact (restrict ok ct a (stages fs.length) (cofinal _ path (Nat.le_refl _)) (all _)).1

theorem on_chain (ok : Compatible R) (ct : t.Closed) (A : Placement) :
    Covered R A t ↔ ∀ h, let s := ExecutableProducerSchedule.chain A t h
      Trace (Fires R t) s.frames (refInit A t) s.last :=
  coverage_iff ok ct _ (ExecutableProducerSchedule.horizon ct A)

end S8S10.PortOrigin.SourceTableCofinal
