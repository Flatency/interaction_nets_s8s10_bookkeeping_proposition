import S8S10.GroupedForkRead
import S8S10.ForkChildSearch
import S8S10.SingleScheduleAudit

namespace S8S10.PortOrigin.GroupedForkSearch

open GroupedForkRead (Located Read cells observe)
open ForkChildReference (Proposal)
open SocketCausality (atNode)
open HistoryOracle (LiveFan)
open Schedule (Steps)
open FiniteSourceHistory (step initial)
open FanJointWitness (Cells)

private instance (r : RefState) (p n : Nat) : Decidable (LiveFan r p n) := by
  unfold LiveFan ActiveAt Net.HasWire
  infer_instance

private instance (r : RefState) (p n : Nat) (t : Term) (m : Proposal) : Decidable (Located r p n t m) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,z⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,z⟩,
     fun h => ⟨h.active,h.source,h.outer,h.inner,h.ancestors,h.linked,h.root,
       h.redex,h.fn,h.arg,h.positive,h.negative,h.ports⟩⟩

/-- Parse the two current producer trees. Empty and nonempty lists of COMM
    ancestors are enumerated by the same compiler-derived parser. -/
def find (r : RefState) (p n : Nat) : Option Proposal := do
  let t ← r.source?
  let x ← atNode r p .dupPos
  let y ← atNode r n .dupNeg
  (ForkChildSearch.proposals r t x y).find? fun m => decide (Located r p n t m)

theorem sound (hit : find r p n = some m) : ∃ t, Located r p n t m := by
  obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨t,of_decide_eq_true (List.find?_some (p := fun m => decide (Located r p n t m)) h)⟩

theorem complete (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (loc : Located r p n t m) :
    (find r p n).isSome = true := by
  have member := ForkChildSearch.mem_proposals ct pre loc.outer loc.inner loc.ancestors loc.redex
  simpa only [find,loc.source,loc.positive,loc.negative,Option.bind_eq_bind,Option.bind_some] using
    (List.find?_isSome.mpr ⟨m,member,by simp [loc]⟩ :
      ((ForkChildSearch.proposals r t m.positive m.inner.tree).find? (fun m => decide (Located r p n t m))).isSome)

theorem find_congr (base : r.initialNet = u.initialNet) (left : LiveFan r p n) (right : LiveFan u a b)
    (pos : atNode r p .dupPos = atNode u a .dupPos) (neg : atNode r n .dupNeg = atNode u b .dupNeg) :
    find r p n = find u a b := by
  have src : r.source? = u.source? := congrArg (fun g => Readback.graphInput? (graphOf g)) base
  have eq (t : Term) (m : Proposal) : decide (Located r p n t m) = decide (Located u a b t m) :=
    decide_eq_decide.mpr ⟨fun loc => loc.move base right pos neg,fun loc => loc.move base.symm left pos.symm neg.symm⟩
  simp only [find,src,pos,neg,ForkChildSearch.proposals_congr base,eq]

/-- Reconstruct the source and actually contract its witnessed redex.
    The returned function reads the four marked wire lists at this site. -/
def report (r : RefState) (p n : Nat) : Option Cells := do
  let m ← find r p n
  let t ← r.source?
  let u ← step (initial t) m.cut
  return GroupedForkRead.observe r p n m u m.cut

theorem report_of_find (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : find r p n = some m) : report r p n = some (cells m) ∧ Read t r p n [] (cells m) := by
  obtain ⟨other,loc⟩ := sound hit
  have src := RefState.source_of_steps ct pre
  obtain rfl : t = other := Option.some.inj (src.symm.trans loc.source)
  obtain ⟨win⟩ := GroupedForkRead.initial_window ct pre loc
  obtain ⟨u,fire⟩ := CompiledForkBeta.step_here win.redex
  exact ⟨by simp [report,hit,src,fire,GroupedForkRead.observe_eq loc win fire],GroupedForkRead.read_initial ct pre loc⟩

/-- Even when the submitted history moves the marked redex before exposing
    it, the report at the original source cut recovers its complete table. -/
theorem report_iff (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    report r p n = some rows ↔ ∃ xs, Read t r p n xs rows := by
  constructor
  · intro hit
    obtain ⟨m,found,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨val,read⟩ := report_of_find ct pre found
    exact ⟨[],Option.some.inj (val.symm.trans hit) ▸ read⟩
  · rintro ⟨xs,read⟩
    obtain ⟨m,loc,_⟩ := GroupedForkRead.value read
    obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp (complete ct pre loc)
    obtain ⟨val,initialRead⟩ := report_of_find ct pre found
    exact val.trans (congrArg some (GroupedForkRead.agreement initialRead read))

def answer : SourcePrefixReplay.Lookup := fun r p n => (report r p n).bind BindingChoice.select

theorem answer_iff (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    answer r p n = some bit ↔ ∃ xs rows, Read t r p n xs rows ∧ BindingChoice.select rows = some bit := by
  constructor
  · rintro h
    obtain ⟨rows,hit,pick⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,read⟩ := (report_iff ct pre).mp hit
    exact ⟨xs,rows,read,pick⟩
  · rintro ⟨xs,rows,read,pick⟩
    simp only [answer,(report_iff ct pre).mpr ⟨xs,read⟩,Option.bind_some,pick]

theorem initial_iff (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    answer r p n = some bit ↔ ∃ rows, Read t r p n [] rows ∧ BindingChoice.select rows = some bit := by
  constructor
  · intro hit
    obtain ⟨rows,reported,selected⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨m,found,_⟩ := Option.bind_eq_some_iff.mp reported
    obtain ⟨val,read⟩ := report_of_find ct pre found
    exact ⟨rows,Option.some.inj (val.symm.trans reported) ▸ read,selected⟩
  · rintro ⟨rows,read,pick⟩; exact (answer_iff ct pre).mpr ⟨[],rows,read,pick⟩

theorem valid : SingleScheduleAudit.ProducerLookup answer where
  named := by
    intro c t src hit
    obtain ⟨rows,reported,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨m,found,_⟩ := Option.bind_eq_some_iff.mp reported
    obtain ⟨_,loc⟩ := sound found
    exact Option.isSome_iff_exists.mpr ⟨(m.positive,m.inner.tree),
      ProducerBindingTransport.key_iff.mpr ⟨loc.positive,loc.negative⟩⟩
  stable := by
    intro r u t p n a b src dst base left right same
    obtain ⟨key,l,h⟩ := same
    obtain ⟨lp,ln⟩ := ProducerBindingTransport.key_iff.mp l
    obtain ⟨hp,hn⟩ := ProducerBindingTransport.key_iff.mp h
    have pos := lp.trans hp.symm
    have neg := ln.trans hn.symm
    have cellsEq : ∀ m z cut, GroupedForkRead.observe r p n m z cut = GroupedForkRead.observe u a b m z cut := by
      intro m z cut
      funext i j
      simp only [GroupedForkRead.observe,ForkChildWindow.relative,pos,neg,base]
    simp only [answer,report,find_congr base left right pos neg,src,dst,cellsEq]
  sound := by
    intro A t k r p n b ct pre _ hit
    obtain ⟨_,_,read,pick⟩ := (answer_iff ct pre).mp hit
    exact GroupedForkRead.agrees ct pre read pick

end S8S10.PortOrigin.GroupedForkSearch
