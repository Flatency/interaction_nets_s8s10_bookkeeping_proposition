import S8S10.SourceTableSemantics

namespace S8S10.PortOrigin.SourceTableSemantics

open Schedule (Trace Steps)
open FrontCopyFanHistory (compareRequests)
open ProducerScheduleCoverage (events name project project_trace)
open TraceSourceJoin (contacts)

/-- Every residual fan has an opposing contact with the same bit and the
    same source evidence, including the variable and binder marks, for
    *each* submitted script. The two graph handles need not agree. -/
def Mirrors (R : Reader) (t : Term) (r : RefState) (fs : List Frame) (s : RefState) (gs : List Frame) : Prop :=
  ∀ c ∈ contacts r.past fs, ∃ d ∈ contacts s.past gs, c.answer = d.answer ∧
    ∀ xs rows, R t c.state c.positive c.negative xs rows ↔ R t d.state d.positive d.negative xs rows

private theorem transfer (ok : Compatible R) (ct : t.Closed)
    (here : Steps (RefStep compareRequests) k (refInit A t) r)
    (there : Steps (RefStep compareRequests) j (refInit A t) s)
    (residual : Trace (RefFire compareRequests) fs r u)
    (other : Trace (RefFire compareRequests) gs s v) (source : Explained R t s gs)
    (sub : (events r.past fs).Sublist (events s.past gs)) :
    Trace (Fires R t) fs r u ∧ Mirrors R t r fs s gs := by
  have keys := sub.filterMap project
  rw [project_trace residual,project_trace other] at keys
  have mirror : Mirrors R t r fs s gs := by
    intro c mem
    obtain ⟨d,old,eq⟩ := List.mem_map.mp (keys.subset (List.mem_map_of_mem (f := name) mem))
    obtain ⟨_,cp⟩ := TraceSourceJoin.reached here residual c mem
    obtain ⟨_,dp⟩ := TraceSourceJoin.reached there other d old
    obtain ⟨clive,actual⟩ := TraceContactCommit.realized residual c mem
    obtain ⟨dlive,_⟩ := TraceContactCommit.realized other d old
    obtain ⟨script,table,read,pick⟩ := source d old
    obtain ⟨key,found⟩ := Option.isSome_iff_exists.mp (ok.named ct dp read pick)
    have ⟨p₁,n₁⟩ := ProducerBindingTransport.key_iff.mp found
    have ⟨p₂,n₂⟩ := ProducerBindingTransport.key_iff.mp (eq.symm.trans found)
    have move : ∀ xs rows, R t c.state c.positive c.negative xs rows ↔
        R t d.state d.positive d.negative xs rows :=
      fun _ _ => ⟨ok.transport ct cp dp clive dlive (p₂.trans p₁.symm) (n₂.trans n₁.symm),
        ok.transport ct dp cp dlive clive (p₁.trans p₂.symm) (n₁.trans n₂.symm)⟩
    have same := ok.agrees ct cp ((move _ _).mpr read) pick
    exact ⟨d,old,actual.symm.trans same,move⟩
  refine ⟨(explained_iff ok ct here).mpr ⟨residual,?_⟩,mirror⟩
  intro c mem
  obtain ⟨d,old,same,move⟩ := mirror c mem
  obtain ⟨xs,rows,read,pick⟩ := source d old
  exact ⟨xs,rows,(move _ _).mpr read,same ▸ pick⟩

/-- Join two finite source-justified schedules from a common reached state.
    Each side only performs residual events from the opposite schedule.
    The joining graph equality is up to renaming, with producer labels
    retained. Source availability outside the two prefixes is unrestricted. -/
theorem join (ok : Compatible R) (ct : t.Closed) (history : Trace (Fires R t) hs (refInit A t) s)
    (left : Trace (Fires R t) xs s r) (right : Trace (Fires R t) ys s u) :
    ∃ fs gs r' u', Trace (Fires R t) fs r r' ∧ Trace (Fires R t) gs u u' ∧
      graphOf (ProducerHistoryMachine.decode r') = graphOf (ProducerHistoryMachine.decode u') ∧
      (events s.past (xs ++ fs)).Perm (events s.past (ys ++ gs)) ∧
      fs.length ≤ ys.length ∧ gs.length ≤ xs.length ∧
      Mirrors R t r fs s ys ∧ Mirrors R t u gs s xs := by
  have pre := ((explained_iff ok ct (.nil (s := refInit A t))).mp history).1
  obtain ⟨xp,xw⟩ := (explained_iff ok ct pre.steps).mp left
  obtain ⟨yp,yw⟩ := (explained_iff ok ct pre.steps).mp right
  have start : ProducerEventDiamond.Formed [.neg] (graphOf (ProducerHistoryMachine.decode (refInit A t))) :=
    ⟨_,rfl,ProducerHistoryMachine.implementation.initialWF A t ct⟩
  obtain ⟨formed,_⟩ := ProducerEventDiamond.formedTrace (ProducerScheduleCoverage.detailed ct .nil pre) start
  obtain ⟨_,as_,bs_,afterL,afterR,perm,subL,subR⟩ := ProducerEventDiamond.machine_join_sublists formed
    (ProducerScheduleCoverage.detailed ct pre.steps xp) (ProducerScheduleCoverage.detailed ct pre.steps yp)
  obtain ⟨fs,r',a,eqL,rfl⟩ := ProducerEventReflection.reflect ct (pre.append xp).steps afterL
  obtain ⟨gs,u',b,eqR,rfl⟩ := ProducerEventReflection.reflect ct (pre.append yp).steps afterR
  obtain ⟨l,mirrorL⟩ := transfer ok ct (pre.append xp).steps pre.steps a yp yw subL
  obtain ⟨h,mirrorR⟩ := transfer ok ct (pre.append yp).steps pre.steps b xp xw subR
  exact ⟨fs,gs,r',u',l,h,eqL.trans eqR.symm,
    by simpa only [← NativeProducerJoin.events_append xp,← NativeProducerJoin.events_append yp] using perm,
    by simpa only [NativeProducerJoin.events_length] using subL.length_le,
    by simpa only [NativeProducerJoin.events_length] using subR.length_le,mirrorL,mirrorR⟩

abbrev Step (R : Reader) (t : Term) := Schedule.Unlabelled (Fires R t)

private theorem no_tail (halt : Schedule.Terminal (Step R t) r) (path : Trace (Fires R t) fs r u) :
    fs = [] ∧ u = r := by
  cases path with
  | nil => exact ⟨rfl,rfl⟩
  | cons edge _ => exact (halt _ ⟨_,edge⟩).elim

/-- Even if the partial source semantics is blocked on an uncovered fan,
    every finite alternative extends to the same producer-labelled graph
    in exactly the remaining number of source-certified interactions. -/
theorem complete_prefix (ok : Compatible R) (ct : t.Closed) (history : Trace (Fires R t) hs (refInit A t) s)
    (done_ : Trace (Fires R t) xs s r) (halt : Schedule.Terminal (Step R t) r)
    (other : Trace (Fires R t) ys s u) :
    ∃ gs v, Trace (Fires R t) gs u v ∧ ys.length + gs.length = xs.length ∧
      graphOf (ProducerHistoryMachine.decode v) = graphOf (ProducerHistoryMachine.decode r) ∧
      (events s.past xs).Perm (events s.past (ys ++ gs)) ∧ Mirrors R t u gs s xs := by
  obtain ⟨_,gs,_,v,l,h,ge,perm,_,_,_,mirrored⟩ := join ok ct history done_ other
  obtain ⟨rfl,rfl⟩ := no_tail halt l
  rw [List.append_nil] at perm
  have length := perm.length_eq
  simp only [NativeProducerJoin.events_length,List.length_append] at length
  exact ⟨gs,v,h,length.symm,ge.symm,perm,mirrored⟩

/-- If any strict source run stops, all maximal strict runs stop after
    equally many interactions at isomorphic producer-labelled nets. -/
theorem maximal (ok : Compatible R) (ct : t.Closed) (history : Trace (Fires R t) hs (refInit A t) s)
    (done_ : Trace (Fires R t) xs s r) (halt : Schedule.Terminal (Step R t) r)
    (run : Schedule.MaximalRun (Step R t) s out) :
    ∃ u ys, out = some (xs.length,u) ∧ Trace (Fires R t) ys s u ∧
      graphOf (ProducerHistoryMachine.decode u) = graphOf (ProducerHistoryMachine.decode r) ∧
      (events s.past xs).Perm (events s.past ys) := by
  cases run with
  | finite path stopped =>
    obtain ⟨ys,other,len⟩ := path.labels
    obtain ⟨_,_,tail,sz,ge,perm,_⟩ := complete_prefix ok ct history done_ halt other
    obtain ⟨rfl,rfl⟩ := no_tail stopped tail
    exact ⟨_,ys,by simp_all,other,ge,by simpa only [List.append_nil] using perm⟩
  | infinite diverges =>
    obtain ⟨_,pre⟩ := diverges.prefixOfLength (xs.length + 1)
    obtain ⟨ys,other,len⟩ := pre.labels
    obtain ⟨_,_,_,sz,_⟩ := complete_prefix ok ct history done_ halt other
    omega

end S8S10.PortOrigin.SourceTableSemantics
