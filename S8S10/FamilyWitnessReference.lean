import S8S10.CopiedSocketSources
import S8S10.RepresentativePortReplay

namespace S8S10.PortOrigin.FamilyWitnessReference

open RepresentativePortReplay (FamilyScript GraphWitness)
open Source (Addr)
open CopyScopeHistory (Pins developed)
open Schedule (Trace MaximalRun Terminal Unlabelled)
open SourceTableSemantics (Fires Justifies)
open ProducerPolicySchedules (oracle)

/-- This relation accepts all source exposures of the decoded ports as
    soon as one exposure has a graph witness. Both the decoder's inputs
    and the family witness precede selection of the current patch. -/
abbrev Decoder := Term → Net Tag → ProducerBindingTransport.Key → Option Pins

def reports (locate : Decoder) : SourceReportSchedules.Reports := fun t g k ys out =>
  ∃ p, locate t g k = some p ∧ (∃ xs, GraphWitness t p xs) ∧ developed p t ys out

abbrev reader (locate : Decoder) := SourceReportSchedules.reader (reports locate)

theorem unique (l : reports locate t g k xs a) (r : reports locate t g k ys b) : a = b := by
  obtain ⟨p,h,_,l⟩ := l
  obtain ⟨q,j,_,r⟩ := r
  cases Option.some.inj (h.symm.trans j)
  exact CopyScopeHistory.developed_unique l r

theorem consistent (locate : Decoder) : SourceReportSchedules.Consistent (reports locate) := by
  rintro _ _ _ _ _ ⟨_,_,l,a⟩ ⟨_,_,h,b⟩
  cases unique l h
  exact Option.some.inj (a.symm.trans b)

/-- On any input, check a supplied finite list of candidate exposures.
    The finite search is used for proving existence, not in the semantics. -/
def answer (locate : Decoder) (t : Term) (tests : List SourceSocketPins.Test) : SourcePrefixReplay.Lookup := fun r i j => do
  let k ← ProducerBindingTransport.key r i j
  let p ← locate t r.initialNet k
  let _ ← tests.find? fun test => SourceSocketPins.check t p test.1 test.2
  BindingChoice.select p.cells

theorem justified {t : Term} (ct : t.Closed) (families : ∀ x ∈ tests, FamilyScript t (x.1 ++ [x.2]))
    (hit : answer locate t tests r i j = some d) : Justifies (reader locate) t r i j d := by
  obtain ⟨k,name,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨p,decoded,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨test,found,pick⟩ := Option.bind_eq_some_iff.mp hit
  have checked := List.find?_some (p := fun a : SourceSocketPins.Test => SourceSocketPins.check t p a.1 a.2) found
  have w := SourceSocketPins.witnessed (pre := test.1) (cut := test.2) checked
  have graph := RepresentativePortReplay.of_one_script ct (families test (List.mem_of_find?_eq_some found)) w
  exact ⟨_,_,⟨k,name,p,decoded,⟨_,graph⟩,w⟩,pick⟩

/-- A native halt with family evidence for every fan certifies total,
    single-valued patch justification on every reachable prefix of this
    input. Every maximal source-admitted schedule has the same length and
    terminal net, including producer history up to renaming. -/
theorem terminal_input {t : Term} (ct : t.Closed)
    (path : Trace (Fires (reader locate) t) fs (refInit A t) z) (halt : Terminal (RefStep any) z) :
    (∀ {ys u i j}, Trace (Fires (reader locate) t) ys (refInit A t) u → HistoryOracle.LiveFan u i j →
      ∃ d, ∀ b, Justifies (reader locate) t u i j b ↔ d = b) ∧
    (∀ {out}, MaximalRun (Unlabelled (Fires (reader locate) t)) (refInit A t) out →
      ∃ u, out = some (fs.length,u) ∧ graphOf (ProducerHistoryMachine.decode u) = graphOf (ProducerHistoryMachine.decode z) ∧
        graphOf u.net = graphOf z.net) := by
  obtain ⟨policy,coincide⟩ := SourceReportSchedules.exact_of_complete (consistent locate)
    (s := refInit A t) (compileRoot_wellFormed A t ct) path halt
  let inputs : SourceDecisionView.Inputs := fun a v => a = A ∧ v = t
  have rep : ReachableSourceReference.Represents (reader locate) inputs (oracle policy) := by
    rintro _ _ ⟨rfl,rfl⟩
    exact coincide
  have thisInput : inputs A t := ⟨rfl,rfl⟩
  constructor
  · intro ys u i j pre live
    exact ⟨_,ReachableSourceReference.represents_iff.mp rep ⟨A,t,thisInput,ys,u,i,j,pre,live⟩⟩
  · intro out schedule
    exact ProducerPolicySchedules.all_schedules ct ((coincide _ _).mpr path).steps
      ((ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp halt)) ((rep.maximal thisInput).mpr schedule)

/-- Once a terminal witness is known, no extra coverage hypothesis is
    needed to produce a graph witness at any waiting pair. All exposures
    of the same two producers keep the entire table, including empty cells. -/
theorem site_of_terminal {t : Term} (ct : t.Closed)
    (path : Trace (Fires (reader locate) t) fs (refInit A t) z) (halt : Terminal (RefStep any) z)
    (pre : Trace (Fires (reader locate) t) ys (refInit A t) u) (live : HistoryOracle.LiveFan u i j) :
    ∃ k p xs d, ProducerBindingTransport.key u i j = some k ∧ locate t u.initialNet k = some p ∧
      GraphWitness t p xs ∧ BindingChoice.select p.cells = some d ∧
      (∃ qs, reader locate t u i j qs p.cells) ∧
      ∀ v a b, v.initialNet = u.initialNet → ProducerBindingTransport.key v a b = some k →
        ∀ ps rows, reader locate t v a b ps rows ↔ developed p t ps rows := by
  obtain ⟨d,law⟩ := (terminal_input ct path halt).1 pre live
  obtain ⟨qs,rows,hit,bit⟩ := (law d).mpr rfl
  obtain ⟨k,name,p,site,⟨xs,graph⟩,read⟩ := hit
  cases CopyScopeHistory.value read
  refine ⟨k,p,xs,d,name,site,graph,bit,⟨qs,k,name,p,site,⟨xs,graph⟩,read⟩,?_⟩
  intro v a b base other ps out
  constructor
  · rintro ⟨k',name',q,site',_,r⟩
    cases Option.some.inj (name'.symm.trans other)
    cases Option.some.inj ((base ▸ site').symm.trans site)
    exact r
  · exact fun r => ⟨k,other,p,base.symm ▸ site,⟨xs,graph⟩,r⟩

open ProducerScheduleCoverage (events Event name)
open TraceSourceJoin (contacts)

/-- Retain the selected bit alongside both pre-interaction producers. -/
def siteEvent (e : Event) : Option (Option ProducerBindingTransport.Key × Bool) := do
  let d ← e.charge.commit.bind Action.pairing
  return (← ProducerScheduleCoverage.project e,d)

def siteLabel (c : SourceHistoryJoin.Contact) := (name c,c.answer)

private theorem labels (tr : Trace (RefFire o) fs r u) :
    (events r.past fs).filterMap siteEvent = (contacts r.past fs).map siteLabel := by
  induction tr with
  | nil => rfl
  | @cons r f v fs u edge _ ih =>
    have past : v.past = f :: r.past := by cases edge; rfl
    cases edge with
    | @fire i j a b rhs live rule =>
      by_cases both : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := both
        simpa [events,contacts,siteEvent,siteLabel,ProducerScheduleCoverage.project,name,ProducerBindingTransport.key,
          ProducerHistoryMachine.labels,GroupedReferenceProjection.charge,frameOf,actionOf,← past] using ih
      · simpa [events,contacts,siteEvent,GroupedReferenceProjection.charge,frameOf,actionOf,both,← past] using ih

theorem same_contacts (wf : s.net.WellFormed nativeSignature [.neg])
    (l : Trace (Fires (reader locate) t) xs s r) (h : Trace (Fires (reader locate) t) ys s u)
    (endL : Terminal (Unlabelled (Fires (reader locate) t)) r)
    (endR : Terminal (Unlabelled (Fires (reader locate) t)) u) :
    ((contacts s.past xs).map siteLabel).Perm ((contacts s.past ys).map siteLabel) := by
  obtain ⟨_,_,_,_,a,b,_,perm,_,_⟩ := SourceReportSchedules.join_at (consistent locate) wf l h
  cases a with
  | cons head _ => exact (endL _ ⟨_,head⟩).elim
  | nil =>
    cases b with
    | cons head _ => exact (endR _ ⟨_,head⟩).elim
    | nil =>
      simpa only [List.append_nil,labels (SourceReportSchedules.canonical_trace (consistent locate) l),
        labels (SourceReportSchedules.canonical_trace (consistent locate) h)] using perm.filterMap siteEvent

end S8S10.PortOrigin.FamilyWitnessReference
