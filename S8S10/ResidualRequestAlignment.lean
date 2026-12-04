import S8S10.ResidualCommPatch
import S8S10.FirstCommReadback
import S8S10.GroupedRefinement

namespace S8S10.PortOrigin.ResidualRequestAlignment

open GroupedRequestMachine (Record Node erase init decorate)
open GroupedRequestOrigins (Label localNewborn)
open GroupedReferenceProjection (Framed)
open ResidualRequests (Descriptor advance history requestAt)
open ResidualCommPatch (Represents)
open SoleFanAncestry (Fan)

private def Tracks (names : Nat → Option Descriptor) (g : Net Node) : Prop :=
  ∀ n tag r, (n,.core tag r) ∈ g.nodes → Fan tag → ∃ d, names n = some d ∧ Represents d r

private theorem initial (A : Placement) (t : Term) :
    Tracks (history (SourceForkRequests.lookup A t) []) (init A t) := by
  intro n tag rec live fan
  obtain ⟨⟨_,a⟩,mem,eq⟩ := List.mem_map.mp live
  cases eq
  rcases fan with rfl | rfl
  · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos A t n mem)
  · obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain A t n).mpr mem)
    exact ⟨Descriptor.initial q,by simp [history,hit],by
      simp [Represents,Descriptor.initial,Descriptor.physical,GroupedRequestMachine.seed,
        SourceForkRequests.physical_request,hit,SourceForkRequests.toPhysical]⟩

private theorem at_patch (active : ActiveAt (cellSignature Record Empty) g i j (.core a p) (.core b n))
    (patch : nativeRhs bit a b = some rhs) (old : Tracks names g) :
    Tracks (advance names ⟨erase g,i,j,actionOf a b bit⟩)
      (contract (cellSignature Record Empty) g i j (.core a p) (.core b n)
        (decorate rhs (fun slot _ => localNewborn a b p n rhs slot))) := by
  intro k tag rec live fan
  change (k,.core tag rec) ∈ g.nodes.filter _ ++ (rhs.nodes.map _).map _ at live
  rcases List.mem_append.mp live with kept | fresh
  · obtain ⟨mem,ok⟩ := List.mem_filter.mp kept
    change (k != i && k != j) = true at ok
    obtain ⟨ni,nj⟩ := Bool.and_eq_true_iff.mp ok
    simpa only [advance,GroupedReferenceProjection.erase_next,if_pos (Net.lt_nextId_of_mem mem),
      if_neg (not_or.mpr ⟨bne_iff_ne.mp ni,bne_iff_ne.mp nj⟩)] using old k tag rec mem fan
  · rw [List.map_map] at fresh
    obtain ⟨⟨slot,t⟩,mem,eq⟩ := List.mem_map.mp fresh
    cases eq
    have above : ¬ g.nextId + slot < g.nextId := by omega
    by_cases both : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := both
      cases bit with
      | true =>
        have empty : rhs.nodes = [] := by
          have check : (nativeRhs true .dupPos .dupNeg).map Net.nodes = some [] := rfl
          simpa only [patch,Option.map_some,Option.some.injEq] using check
        simp [empty] at mem
      | false =>
        obtain ⟨outer,hp,rp⟩ := old i _ p active.2.1 (.inl rfl)
        obtain ⟨inner,hn,rn⟩ := old j _ n active.2.2.1 (.inr rfl)
        obtain ⟨d,h,reps⟩ := ResidualCommPatch.newborn_comm outer inner rp rn patch mem
        exact ⟨d,by simpa [advance,actionOf,GroupedReferenceProjection.erase_next,above,hp,hn] using h,reps⟩
    · have either := (BeforeFirstMeeting.newborn_front (p := p) (n := n) patch mem fan both).1
      by_cases left : a = .dupPos
      · have right : b ≠ .dupNeg := fun h => both ⟨left,h⟩
        obtain ⟨d,found,rep⟩ := old i a p active.2.1 (.inl left)
        refine ⟨d.asFront,by simp [advance,GroupedReferenceProjection.erase_next,actionOf,left,right,above,found],?_⟩
        apply ResidualCommPatch.newborn_sole d patch mem fan both
        simpa [left] using ResidualCommPatch.stored rep
      · have right := either.resolve_left left
        obtain ⟨d,found,rep⟩ := old j b n active.2.2.1 (.inr right)
        refine ⟨d.asFront,by simp [advance,GroupedReferenceProjection.erase_next,actionOf,left,right,above,found],?_⟩
        apply ResidualCommPatch.newborn_sole d patch mem fan both
        simpa [left] using ResidualCommPatch.stored rep

private theorem step (edge : Framed g f h) (old : Tracks names g) : Tracks (advance names f) h := by
  cases edge with
  | @fire c u act site live fired commit =>
    obtain ⟨i,j,pa,nb⟩ := site
    cases pa with
    | manager _ m => exact nomatch m
    | core a p =>
      cases nb with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨_,rule,eq⟩ := Option.bind_eq_some_iff.mp fired
        cases eq
        obtain ⟨bit,_,rest⟩ := Option.bind_eq_some_iff.mp rule
        obtain ⟨rhs,native,built⟩ := Option.bind_eq_some_iff.mp rest
        cases built
        cases Option.some.inj commit
        exact at_patch live native old

private theorem along (run : Schedule.Trace Framed fs g h) (old : Tracks (history base past) g) :
    Tracks (history base (fs.reverse ++ past)) h := by
  induction run generalizing past with
  | nil => exact old
  | cons edge _ ih => simpa using ih (past := _ :: past) (step edge old)

/-- Recover the lexical source split and its current copying history from
    erased frames, at any live fan, including across multiple COMM steps. -/
theorem represents (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) g)
    (live : (n,.core tag rec) ∈ g.nodes) (fan : Fan tag) :
    ∃ d, requestAt ⟨erase g,fs.reverse⟩ n = some d ∧ Represents d rec := by
  have track : Tracks (history (SourceForkRequests.lookup A t) fs.reverse) g := by
    simpa using along run (initial A t)
  simpa only [requestAt,FirstCommReadback.compiled_fork closed run,SourceForkRequests.lookup] using
    track n tag rec live fan

export ResidualRequests (keyAt compareRequests)

theorem decision (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) g)
    (pair : ActiveAt (cellSignature Record Empty) g i j (.core .dupPos p) (.core .dupNeg n)) :
    GroupedRequestOrigins.decision .dupPos .dupNeg p n = some (compareRequests ⟨erase g,fs.reverse⟩ i j) := by
  obtain ⟨x,hx,px⟩ := represents closed run pair.2.1 (.inl rfl)
  obtain ⟨y,hy,py⟩ := represents closed run pair.2.2.1 (.inr rfl)
  simp [GroupedRequestOrigins.decision,ResidualCommPatch.stored px,ResidualCommPatch.stored py,
    compareRequests,keyAt,hx,hy,Descriptor.physical]
  rfl

theorem fan_correct : GroupedRefinement.FanCorrect compareRequests := by
  intro A t fs raw closed pre i j p n pair bit answer
  exact Option.some.inj (answer.symm.trans (decision closed pre.physical pair))

theorem queried (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) raw)
    (look : RootRequestAgreement.Queried (erase raw) n) :
    GroupedStackOrder.keyAt raw n = keyAt ⟨erase raw,fs.reverse⟩ n := by
  obtain ⟨tag,live,fan⟩ := SoleFanSuffix.queried look
  obtain ⟨⟨i,cell⟩,mem,eq⟩ := List.mem_map.mp live
  cases cell with
  | manager _ m => exact nomatch m
  | core a rec =>
    cases eq
    obtain ⟨d,hit,rep⟩ := represents closed run mem fan
    rw [SoleFanPhysical.key_eq_record (SoleFanTraceProjection.nodeIds run) mem]
    simp [keyAt,hit,SoleFanPhysical.recordKey,ResidualCommPatch.stored rep,Descriptor.physical]

end S8S10.PortOrigin.ResidualRequestAlignment
