import S8S10.BareSyntaxOutput
import S8S10.LambdaConfluence

namespace S8S10

/-- If two compiled programs halt at the same labelled physical graph,
    every normal answer for one must be a normal answer for the other.
    The programs, placements, charges and reference histories may differ. -/
theorem MeetsSpec.same_physical_answers {B : Implementation R M} {g h : Live B} {read : Observer R M}
    (met : MeetsSpec meaning o B I read F obs) (ct : t.Closed) (cu : u.Closed)
    (left : Schedule.Trace (LiveFire B) cs (start B A t ct) h) (hl : Schedule.Terminal (RunStep B) h)
    (right : Schedule.Trace (LiveFire B) ds (start B C u cu) g) (hr : Schedule.Terminal (RunStep B) g)
    (same : h.val = g.val) : t.NormalFormOf v ↔ u.NormalFormOf v := by
  obtain ⟨base,_,sim,_⟩ := met
  obtain ⟨⟨x,seen⟩,l⟩ := completed_sound base sim ct left hl
  have nx := l x seen
  have r := (completed_sound base sim cu right hr).2
  have nu := r x (same ▸ seen)
  exact ⟨fun nv => nx.unique nv ▸ nu,fun nv => nu.unique nv ▸ nx⟩

/-- Every answer and only the source NF, at a reached reference halt. The
    existence of a finite machine run is the only termination premise. -/
theorem ReferenceAdequate.terminal_iff_normalFormOf (base : ReferenceAdequate meaning o obs)
    (closed : t.Closed) (run : Schedule.Steps (RefStep o) n (refInit A t) r)
    (halt : Schedule.Terminal (RefStep o) r) :
    obs.denotes r v ↔ t.NormalFormOf v := by
  obtain ⟨w,seen,nf⟩ := base.sound closed run halt
  exact ⟨fun read => obs.unique seen read ▸ nf, fun result => nf.unique result ▸ seen⟩

/-- Reference histories and terminal raw tables may differ across the two
    runs, even if the application placements are different. -/
theorem ReferenceAdequate.same_terminal_answers (base : ReferenceAdequate meaning o obs)
    (closed : t.Closed) (left : Schedule.Steps (RefStep o) n (refInit A t) r)
    (right : Schedule.Steps (RefStep o) m (refInit B t) s)
    (hr : Schedule.Terminal (RefStep o) r) (hs : Schedule.Terminal (RefStep o) s) :
    obs.denotes r v ↔ obs.denotes s v :=
  (base.terminal_iff_normalFormOf closed left hr).trans
    (base.terminal_iff_normalFormOf closed right hs).symm

/-- If the observer only produces beta-normal terms at reachable halts,
    reference adequacy splits into local answers, existence of a
    beta-convertible reading there, and termination of conservative inputs. -/
theorem referenceAdequate_iff_conversion (meaning : Paired) (o : Oracle) (obs : ReferenceObservation)
    (normalAt : ∀ {A t k r v}, t.Closed → Schedule.Steps (RefStep o) k (refInit A t) r →
      Schedule.Terminal (RefStep o) r → obs.denotes r v → v.normal = true) :
    ReferenceAdequate meaning o obs ↔ Answers meaning o ∧
      (∀ {A t k r}, t.Closed → Schedule.Steps (RefStep o) k (refInit A t) r →
        Schedule.Terminal (RefStep o) r →
        ∃ v, obs.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) →
        ∃ k r, Schedule.Steps (RefStep o) k (refInit allLAPP t) r ∧ Schedule.Terminal (RefStep o) r) := by
  constructor
  · intro base
    refine ⟨base.answers,?_,?_⟩
    · intro A t k r ht run halt
      obtain ⟨v,seen,red,_⟩ := base.sound ht run halt
      exact ⟨v,seen,(Term.churchRosser t v).2 ⟨v,red,.refl v⟩⟩
    · rintro t ht ⟨v,nf⟩
      obtain ⟨k,r,run,halt,_⟩ := base.frozenComplete ht nf
      exact ⟨k,r,run,halt⟩
  · rintro ⟨answers,reads,complete⟩
    have sound {A t k r} (ht : t.Closed) (run : Schedule.Steps (RefStep o) k (refInit A t) r)
        (halt : Schedule.Terminal (RefStep o) r) : ∃ v, obs.denotes r v ∧ t.NormalFormOf v := by
      obtain ⟨v,seen,conv⟩ := reads ht run halt
      have normal := normalAt ht run halt seen
      obtain ⟨u,left,right⟩ := (Term.churchRosser t v).1 conv
      cases right with
      | refl => exact ⟨v,seen,left,normal⟩
      | step edge _ => exact False.elim ((Term.normal_iff_no_beta _).mp normal _ edge)
    refine { answers := answers, sound := sound, frozenComplete := ?_ }
    intro t v closed nf
    obtain ⟨k,r,run,halt⟩ := complete closed ⟨v,nf⟩
    obtain ⟨w,seen,nw⟩ := sound closed run halt
    exact ⟨k,r,run,halt,nw.unique nf ▸ seen⟩

/-- A mathematical output witness obtained from an observed result. Its
    construction is outside the machine trace and needs no additional redex
    there. A local graph-to-graph unfolding requires a separate derivation. -/
theorem syntax_output_of_completed {B : Implementation R M} {read : Observer R M} {h : Live B}
    (base : ReferenceAdequate meaning o obs) (sim : Refinement o B read obs)
    (closed : t.Closed) (run : Schedule.Trace (LiveFire B) cs (start B A t closed) h)
    (halt : Schedule.Terminal (RunStep B) h) :
    ∃ v, read h.val v ∧ t.NormalFormOf v ∧
      (BareSyntaxOutput.net v).WellFormed nativeSignature [.neg] ∧
      (∀ n ∈ (BareSyntaxOutput.net v).nodes, BareSyntaxOutput.Ordinary n.2) ∧
      (BareSyntaxOutput.net v).wires.all PassiveGraph.passive = true ∧
      ReadsRoot (BareSyntaxOutput.net v) v := by
  obtain ⟨⟨v,seen⟩,correct⟩ := completed_sound base sim closed run halt
  have nf := correct v seen
  have closedResult := nf.1.scoped closed
  exact ⟨v,seen,nf,BareSyntaxOutput.wellFormed closedResult,BareSyntaxOutput.tags,
    BareSyntaxOutput.passive nf.2,BareSyntaxOutput.reads closedResult⟩

end S8S10
