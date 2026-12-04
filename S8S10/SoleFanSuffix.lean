import S8S10.SoleFanPhysical
import S8S10.RootRequestAgreement
import S8S10.PassiveReadNormal

namespace S8S10.PortOrigin.SoleFanSuffix

open GroupedRequestMachine (Record Node erase decorate)
open GroupedReferenceProjection (Framed)
open GroupedRequestOrigins (localNewborn)
open SoleFanAncestry (ancestor Fan separate)
open SoleFanPhysical (recordKey)

/-- Look up the source request at the fan that begins this suffix. In
    particular, this lookup can already distinguish dynamic copies. -/
def keys (seed : Nat → Option K) (past : List Frame) (n : Nat) : Option K :=
  (ancestor past n).bind seed

def SeedAgrees (g : Net Node) (seed : Nat → Option K) (encode : K → GroupedStackOrder.Key) : Prop :=
  ∀ n tag rec, (n,.core tag rec) ∈ g.nodes → Fan tag → recordKey rec = (seed n).map encode

/-- A suffix residual identifies an actual fan in its first graph. Its
    physical key and the reference ancestry are preserved simultaneously. -/
private def Residual (base : Net Node) (past : List Frame) (g : Net Node) : Prop :=
  ∀ n tag rec, (n,.core tag rec) ∈ g.nodes → Fan tag →
    ∃ i a p, (i,.core a p) ∈ base.nodes ∧ Fan a ∧
      ancestor past n = some i ∧ recordKey rec = recordKey p

private theorem patch_residual (active : ActiveAt (cellSignature Record Empty) g i j (.core a p) (.core b n))
    (rule : nativeRhs bit a b = some rhs) (prior : Residual base past g)
    (apart : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    Residual base (⟨erase g,i,j,actionOf a b bit⟩ :: past)
      (contract (cellSignature Record Empty) g i j (.core a p) (.core b n)
        (decorate rhs (fun slot _ => localNewborn a b p n rhs slot))) := by
  intro out tag rec live fan
  change (out,.core tag rec) ∈ g.nodes.filter _ ++ (rhs.nodes.map _).map _ at live
  rcases List.mem_append.mp live with kept | born
  · obtain ⟨mem,outside⟩ := List.mem_filter.mp kept
    change (out != i && out != j) = true at outside
    obtain ⟨ni,nj⟩ := Bool.and_eq_true_iff.mp outside
    simpa only [ancestor,GroupedReferenceProjection.erase_next,if_pos (Net.lt_nextId_of_mem mem),
      if_neg (not_or.mpr ⟨bne_iff_ne.mp ni,bne_iff_ne.mp nj⟩)] using prior out tag rec mem fan
  · rw [List.map_map] at born
    obtain ⟨⟨slot,t⟩,mem,eq⟩ := List.mem_map.mp born
    cases eq
    have fresh : ¬ g.nextId + slot < g.nextId := by omega
    obtain ⟨either,inherited⟩ := SoleFanPhysical.newborn_key (p := p) (n := n) rule mem fan apart
    by_cases left : a = .dupPos
    · have right : b ≠ .dupNeg := fun h => apart ⟨left,h⟩
      obtain ⟨m,s,r,old,isFan,anc,origin⟩ := prior i a p active.2.1 (.inl left)
      exact ⟨m,s,r,old,isFan,by simpa [ancestor,GroupedReferenceProjection.erase_next,fresh,actionOf,left,right] using anc,
        (by simpa only [if_pos left] using inherited.trans (by simpa only [if_pos left] using origin))⟩
    · have right := either.resolve_left left
      obtain ⟨m,s,r,old,isFan,anc,origin⟩ := prior j b n active.2.2.1 (.inr right)
      exact ⟨m,s,r,old,isFan,by simpa [ancestor,GroupedReferenceProjection.erase_next,fresh,actionOf,left,right] using anc,
        (by simpa only [if_neg left] using inherited.trans (by simpa only [if_neg left] using origin))⟩

private theorem step (edge : Framed g f h) (single : f.action.pairing.isNone = true)
    (prior : Residual base past g) : Residual base (f :: past) h := by
  cases edge with
  | @fire c u action site live fired commit =>
    obtain ⟨i,j,pa,nb⟩ := site
    cases pa with
    | manager _ m => exact nomatch m
    | core a p =>
      cases nb with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨k,rule,eq⟩ := Option.bind_eq_some_iff.mp fired
        cases eq
        obtain ⟨d,_,rest⟩ := Option.bind_eq_some_iff.mp rule
        obtain ⟨rhs,native,eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        cases Option.some.inj commit
        apply patch_residual live native prior
        rintro ⟨rfl,rfl⟩
        contradiction

private theorem along (run : Schedule.Trace Framed fs g h) (single : separate fs = true)
    (prior : Residual base past g) : Residual base (fs.reverse ++ past) h := by
  induction run generalizing past with
  | nil => exact prior
  | cons edge _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp single
    simpa using ih rest (step edge one prior)

theorem ancestor_record (run : Schedule.Trace Framed fs g h) (sep : separate fs.reverse = true)
    (mem : (n,.core tag rec) ∈ h.nodes) (fan : Fan tag) :
    ∃ i a p, (i,.core a p) ∈ g.nodes ∧ Fan a ∧ ancestor fs.reverse n = some i ∧ recordKey rec = recordKey p := by
  have initial : Residual g [] g := fun n tag rec live fan => ⟨n,tag,rec,live,fan,rfl,rfl⟩
  have single : separate fs = true := by simpa [separate] using sep
  exact (by simpa using along run single initial : Residual g fs.reverse h) n tag rec mem fan

theorem key_of_trace (run : Schedule.Trace Framed fs g h) (sep : separate fs.reverse = true)
    (ids : (g.nodes.map Prod.fst).Nodup) (seedAgrees : SeedAgrees g seed encode)
    (live : (n,tag) ∈ (erase h).nodes) (fan : Fan tag) :
    GroupedStackOrder.keyAt h n = (keys seed fs.reverse n).map encode := by
  have endIds := ReachableNodeIds.graph_prefix
    (GroupedReferenceProjection.trace_physical (GroupedReferenceProjection.frames_raw run)).steps ids
  obtain ⟨⟨j,cell⟩,mem,eq⟩ := List.mem_map.mp live
  cases cell with
  | manager _ m => exact nomatch m
  | core a rec =>
    cases eq
    obtain ⟨i,s,p,old,isFan,anc,same⟩ := ancestor_record run sep mem fan
    simpa only [keys,anc,Option.bind_some] using
      (SoleFanPhysical.key_eq_record endIds mem).trans (same.trans (seedAgrees i s p old isFan))

theorem queried (look : RootRequestAgreement.Queried g n) :
    ∃ tag, (n,tag) ∈ g.nodes ∧ Fan tag := by
  rcases look with ⟨e,follow⟩ | pos
  · have shape := PassiveReadNormal.geometry g e
    rw [follow] at shape
    cases shape with
    | follow tag _ => exact ⟨_,PassiveReadNormal.label_live tag,.inr rfl⟩
  · exact ⟨_,PassiveReadNormal.label_live pos,.inl rfl⟩

theorem cursor_read [DecidableEq K] {seed : Nat → Option K} (run : Schedule.Trace Framed fs g h)
    (sep : separate fs.reverse = true) (ids : (g.nodes.map Prod.fst).Nodup)
    (seedAgrees : SeedAgrees g seed encode) (injective : Function.Injective encode)
    (fuel : Nat) (env : List Nat) (sink : Endpoint) :
    LineageRootObservation.read (erase h) (keys seed fs.reverse) fuel ⟨env,fun _ => [],sink⟩ =
      GroupedStackOrder.keyedRead h fuel env (fun _ => []) sink := by
  refine RootRequestAgreement.read_eq h _ encode injective ?_ fuel env (fun _ => []) (fun _ => []) sink (fun _ => rfl)
  intro n look
  obtain ⟨tag,live,fan⟩ := queried look
  exact key_of_trace run sep ids seedAgrees live fan

end S8S10.PortOrigin.SoleFanSuffix
