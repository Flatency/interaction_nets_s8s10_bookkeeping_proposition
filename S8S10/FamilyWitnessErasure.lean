import S8S10.FamilyWitnessReference

namespace S8S10.PortOrigin.FamilyWitnessErasure

open RepresentativePortReplay (FamilyScript GraphWitness)
open FamilyWitnessReference (Decoder)
open CopyScopeHistory (Pins developed)
open SourceTableSemantics (Fires)
open Schedule (Terminal Trace Unlabelled MaximalRun)

/-- The same four native ports and finite lexical window, without
    requiring a replay of any family on a Lamping graph. -/
def sourceReports (locate : Decoder) : SourceReportSchedules.Reports := fun t g k xs rows =>
  ∃ p, locate t g k = some p ∧ developed p t xs rows

abbrev source (locate : Decoder) := SourceReportSchedules.reader (sourceReports locate)
abbrev witnessed (locate : Decoder) := FamilyWitnessReference.reader locate

/-- A Lamping graph for a specified script exists exactly when its
    entire-family property and its marked source window hold together.
    The script used for a different observation need not be complete. -/
theorem witness_iff {t : Term} (closed : t.Closed) :
    GraphWitness t p xs ↔ FamilyScript t xs ∧ developed p t xs p.cells := by
  constructor
  · rintro ⟨v,h,whole,seq,_,pre,s,_,cut,w,ran,_,end_,_⟩
    exact ⟨⟨v,h,whole,seq⟩,end_ ▸ CopyScopeHistory.of_window w ran⟩
  · exact fun ⟨whole,window⟩ => RepresentativePortReplay.of_one_script closed whole window

/-- Exact source-only statement of a certified report, also valid on a
    prefix of a diverging input. Only the existential representative is
    organized into complete family rounds. -/
theorem report_iff {t : Term} (ct : t.Closed) :
    FamilyWitnessReference.reports locate t g k ys rows ↔
    ∃ p, locate t g k = some p ∧ developed p t ys rows ∧
      ∃ xs, FamilyScript t xs ∧ developed p t xs p.cells := by
  constructor
  · rintro ⟨p,found,⟨xs,graph⟩,w⟩
    exact ⟨p,found,w,xs,(witness_iff ct).mp graph⟩
  · rintro ⟨p,found,w,xs,rep⟩
    exact ⟨p,found,⟨xs,(witness_iff ct).mpr rep⟩,w⟩

theorem forget (g : witnessed locate t r i j xs rows) : source locate t r i j xs rows := by
  obtain ⟨k,name,p,res,_,w⟩ := g
  exact ⟨k,name,p,res,w⟩

private theorem forget_step (e : Fires (witnessed locate) t r f u) : Fires (source locate) t r f u := by
  refine ⟨e.1,fun d bit => ?_⟩
  obtain ⟨xs,rows,cert,pick⟩ := e.2 d bit
  exact ⟨xs,rows,forget cert,pick⟩

/-- A single fully certified native halt suffices to erase the external
    graph-certificate requirement on every schedule from this input.
    S8S10 may take any enabled pair. No match of step indices between
    the S8S10 run and the Lamping program is required. -/
theorem agrees {t : Term} (ct : t.Closed)
    (tr : Trace (Fires (witnessed locate) t) fs (refInit A t) z) (halt : Terminal (RefStep any) z) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires (source locate) t) (Fires (witnessed locate) t) := by
  intro k r pre f s
  obtain ⟨ys,prefixPath,_⟩ := pre.labels
  constructor
  · rintro ⟨⟨b,edge⟩,atFan⟩
    refine ⟨⟨b,edge⟩,fun d bit => ?_⟩
    obtain ⟨key,p,rep,_,named,decoded,graph,_⟩ := FamilyWitnessReference.site_of_terminal
      ct tr halt prefixPath (SourcePrefixReplay.fan_active edge bit)
    obtain ⟨xs,rows,⟨other,name,q,found,window⟩,pick⟩ := atFan d bit
    cases Option.some.inj (name.symm.trans named)
    cases Option.some.inj (found.symm.trans decoded)
    exact ⟨xs,rows,⟨key,named,p,decoded,⟨rep,graph⟩,window⟩,pick⟩
  · exact forget_step

/-- Only source windows which can justify an actual fan step need a
    complete-family representative. This test quantifies over the lexical
    relation's own prefixes, even if no schedule halts. -/
def Representatives (locate : Decoder) (t : Term) (seed : RefState) : Prop :=
  ∀ {fs r i j k p ys rows d}, Trace (Fires (source locate) t) fs seed r →
    HistoryOracle.LiveFan r i j → ProducerBindingTransport.key r i j = some k →
    locate t r.initialNet k = some p → developed p t ys rows → BindingChoice.select rows = some d →
    ∃ xs, FamilyScript t xs ∧ developed p t xs p.cells

theorem agrees_iff {t : Term} (ct : t.Closed) :
    SourceAllowedRuns.AgreesFrom seed (Fires (source locate) t) (Fires (witnessed locate) t) ↔
      Representatives locate t seed := by
  constructor
  · intro same fs r i j k p ys rows d prefixPath live name found w pick
    have pre := (SourceAllowedRuns.AgreesFrom.prefixes same).mp prefixPath.steps
    let m : PortOrigin.Trace.Move := ⟨i,j,.dupPos,.dupNeg⟩
    have enabled : m ∈ First.moves r.net := (First.mem_moves ..).mpr live
    have fire := NativeCoverageTree.next_fire (o := fun _ _ _ => d) enabled
    have lexical := SourceTableSemantics.of_justified fire (R := source locate) (t := t) (by
      intro bit hit
      cases Option.some.inj (show some d = some bit from hit)
      exact ⟨ys,rows,⟨k,name,p,found,w⟩,pick⟩)
    obtain ⟨_,justified⟩ := (same pre).mp lexical
    obtain ⟨_,_,⟨k',name',q,found',⟨xs,graph⟩,_⟩,_⟩ := justified d rfl
    cases Option.some.inj (name'.symm.trans name)
    cases Option.some.inj (found'.symm.trans found)
    exact ⟨xs,(witness_iff ct).mp graph⟩
  · intro reps n r pre f s
    obtain ⟨_,prefixPath,_⟩ := pre.labels
    have lexical := SourceTableSemantics.mono_trace (fun cert => forget cert) prefixPath
    constructor
    · rintro ⟨⟨b,edge⟩,allowed⟩
      refine ⟨⟨b,edge⟩,fun d bit => ?_⟩
      obtain ⟨ys,rows,⟨k,name,p,found,w⟩,pick⟩ := allowed d bit
      have repr := reps lexical (SourcePrefixReplay.fan_active edge bit) name found w pick
      exact ⟨ys,rows,⟨k,name,(report_iff ct).mpr ⟨p,found,w,repr⟩⟩,pick⟩
    · exact forget_step

/-- Equality of finite native schedules, including frames and endpoints.
    A shared absence of reports remains a separate coverage obligation. -/
theorem traces_iff {t : Term} (ct : t.Closed) :
    (∀ fs u, Trace (Fires (source locate) t) fs seed u ↔ Trace (Fires (witnessed locate) t) fs seed u) ↔
      Representatives locate t seed := by
  constructor
  · intro paths
    apply (agrees_iff ct).mp
    intro n r pre f v
    obtain ⟨fs,cert,_⟩ := pre.labels
    constructor
    · intro edge
      have lex := (paths fs r).mpr cert
      obtain ⟨other,last⟩ := SourceDecisionView.last_edge ((paths _ _).mp (lex.append (.cons edge .nil)))
      obtain ⟨_,a⟩ := last.1
      obtain ⟨_,b⟩ := edge.1
      exact (SourceDecisionView.before a).trans (SourceDecisionView.before b).symm ▸ last
    · exact forget_step
  · exact fun all _ _ => SourceAllowedRuns.AgreesFrom.traces ((agrees_iff ct).mpr all) .nil

end S8S10.PortOrigin.FamilyWitnessErasure
