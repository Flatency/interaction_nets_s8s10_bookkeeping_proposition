import S8S10.ResidualCutDomain
import S8S10.ResidualCutReference

namespace S8S10.PortOrigin.LocalCutHistory

open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (initial run step addresses)
open ResidualCutDomain (At)
open LampingResidualOrigins (originAt)
open RepeatedSource (markAt)
open SourceReportSchedules (Reports Selects)
open ResidualInitialCut (Exposure)

private def pinOrigins (p : PropagatedSocket.Socket) := p.focus ++ p.uses

/-- Every source address consulted by the four pins. Repeated addresses
    denote the same tracked occurrence and need only be checked once. -/
def origins (w : LampingBinderCut.Window) : List Addr :=
  (pinOrigins w.pins.pos.first ++ pinOrigins w.pins.pos.second ++
   pinOrigins w.pins.neg.first ++ pinOrigins w.pins.neg.second).eraseDups

def clear (s : Marked) (xs : List Addr) : Bool :=
  xs.all fun a => (LampingResidualSockets.locate s a).isSome ||
    !(addresses s).any (fun p => originAt s p == some a)

/-- Check the initial, intermediate and final states of the supplied
    finite source script. Every step must be a genuine contraction. -/
def check (xs : List Addr) (s : Marked) : List Addr → Bool
  | [] => clear s xs
  | p :: ps => clear s xs && (step s p).any fun u => check xs u ps

private theorem at_iff : At s a p ↔ originAt s p = some a := Option.map_eq_some_iff.symm

theorem clear_iff : clear s xs = true ↔ ∀ a ∈ xs, ∀ p q, At s a p → At s a q → p = q := by
  rw [clear,List.all_eq_true]
  constructor
  · intro ok a mem p q atP atQ
    have present : (addresses s).any (fun r => originAt s r == some a) = true :=
      List.any_eq_true.mpr ⟨p,SourceMarkWords.address_mem atP.choose_spec.1,beq_iff_eq.mpr (at_iff.mp atP)⟩
    obtain ⟨r,found⟩ := Option.isSome_iff_exists.mp (by simpa [present] using ok a mem)
    have only := (ResidualCutDomain.locate_iff.mpr found).2
    exact (only p atP).trans (only q atQ).symm
  · intro ok a mem
    cases anyPos : (addresses s).any (fun p => originAt s p == some a) with
    | false => simp
    | true =>
      obtain ⟨p,_,atP⟩ := List.any_eq_true.mp anyPos
      have live := at_iff.mpr (beq_iff_eq.mp atP)
      have loc := ResidualCutDomain.locate_iff.mp ⟨live,fun q atQ => ok a mem q p atQ live⟩
      simp [loc]

/-- Any cut in the script can be used to split the check. In particular
    an ambiguous intermediate state cannot be concealed by later erasure. -/
theorem check_append (ran : run s ps = some u) :
    check xs s (ps ++ qs) = (check xs s ps && check xs u qs) := by
  induction ps generalizing s with
  | nil =>
    cases ran
    cases qs <;> simp [check]
  | cons c cs ih =>
    obtain ⟨v,fire,tail_⟩ := Option.bind_eq_some_iff.mp ran
    simp [check,fire,ih tail_,Bool.and_assoc]

theorem check_iff (ran : run s ps = some u) : check xs s ps = true ↔
    ∀ pre tail, ps = pre ++ tail → ∀ v, run s pre = some v → clear v xs = true := by
  induction ps generalizing s with
  | nil =>
    cases ran
    constructor
    · intro ok pre tail eq v reached
      cases pre <;> cases eq <;> cases reached
      exact ok
    · intro all
      exact all [] [] rfl _ rfl
  | cons c cs ih =>
    obtain ⟨v,fire,rest⟩ := Option.bind_eq_some_iff.mp ran
    simp only [check,fire,Option.any_some,Bool.and_eq_true,ih rest]
    constructor
    · rintro ⟨now,later⟩ pre tail eq y reached
      cases pre with
      | nil => cases reached; exact now
      | cons d ds =>
        cases List.cons.inj eq |>.1
        exact later ds tail (List.cons.inj eq).2 y (by simpa [run,fire] using reached)
    · intro all
      exact ⟨all [] _ rfl _ rfl,fun pre tail eq y reached =>
        all (c :: pre) tail (congrArg (c :: ·) eq) y (by simpa [run,fire] using reached)⟩

private theorem aff_head (lab : Lamping.Lambda.Labelled.LTerm) (p q : List Lamping.Lambda.Path)
    (ok : AffineOccurrenceTransport.check lab (p ++ q) = true) :
    AffineOccurrenceTransport.check lab p = true := by
  induction p generalizing lab with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append,AffineOccurrenceTransport.check] at ok ⊢
    split at ok <;> try contradiction
    rename_i h k
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ok).1,ih _ (Bool.and_eq_true_iff.mp ok).2⟩

theorem affine_prefix (yes : AffineOccurrenceTransport.affine t (pre ++ tail) = true) :
    AffineOccurrenceTransport.affine t pre = true := by
  apply aff_head (q := AffineOccurrenceTransport.paths tail)
  simpa [AffineOccurrenceTransport.affine,AffineOccurrenceTransport.paths] using yes

theorem of_affine (ran : run (initial t) ps = some s) (aff : AffineOccurrenceTransport.affine t ps = true) :
    check xs (initial t) ps = true := by
  apply (check_iff ran).mpr
  rintro pre tail rfl v reached
  apply clear_iff.mpr
  rintro a _ p q ⟨m,pm,em⟩ ⟨n,qn,en⟩
  exact AffineOccurrenceTransport.unique reached (affine_prefix aff) pm qn (em.trans en.symm)

private theorem last_of_parts {parts : List (List Addr)} (last : parts.flatten.getLast? = some a) :
    ∃ w ∈ parts, w.getLast? = some a := by
  induction parts with
  | nil => contradiction
  | cons w ws ih =>
    cases h : ws.flatten.getLast? with
    | none => exact ⟨w,by simp,by simpa [h] using last⟩
    | some q =>
      have same : q = a := by simpa [h] using last
      obtain ⟨z,member,eq⟩ := ih (same ▸ h)
      exact ⟨z,.tail _ member,eq⟩

/-- Any surviving origin already occurred before an arbitrary source
    run. Erasing the last occurrence loses that origin permanently. -/
theorem earlier (ran : run s ps = some u) (live : At u a p) : ∃ q, At s a q := by
  obtain ⟨m,atM,rfl⟩ := live
  obtain ⟨parts,_,memb,eq⟩ := SourceMarkWords.factors (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.word_mem atM)
  obtain ⟨w,mem,last⟩ := last_of_parts (show parts.flatten.getLast? = some m.origin by simp [eq,SourceMarkWords.code])
  obtain ⟨q,n,atN,code⟩ := SourceMarkWords.exists_read_of_mem (memb w mem)
  exact ⟨q,n,atN,by simpa [← code,SourceMarkWords.code] using last⟩

/-- A tracked origin which is live at the end has one actual occurrence
    at *every* earlier checkpoint of the accepted script. -/
theorem continuous (go : run s (pre ++ tail_) = some u) (ok : check xs s (pre ++ tail_) = true)
    (prefixRun : run s pre = some v) (tracked : a ∈ xs) (live : At u a p) :
    ∃ q, At v a q ∧ ∀ r, At v a r → r = q := by
  have last : run v tail_ = some u := by simpa [FiniteSourceHistory.run_append,prefixRun] using go
  obtain ⟨q,atQ⟩ := earlier last live
  have clearV := (check_iff go).mp ok pre tail_ rfl v prefixRun
  exact ⟨q,atQ,fun r atR => clear_iff.mp clearV a tracked r q atR atQ⟩

/-- Two orders of a commuting square can be exchanged within any longer
    script if their intermediate states agree on the tracked-origin check. -/
theorem square (p : step s a = some l) (q : step s b = some r)
    (p' : step l b' = some u) (q' : step r a' = some u)
    (middle : clear l xs = clear r xs) (tail_ : List Addr) :
    check xs s (a :: b' :: tail_) = check xs s (b :: a' :: tail_) := by
  simp [check,p,q,p',q',middle]

def reports : Reports := fun t g k xs table =>
  ∃ old pre s, ∃ e : Exposure s, LampingBinderCut.window g k = some old ∧
    check (origins old) (initial t) pre = true ∧ run (initial t) pre = some s ∧
    ResidualInitialCut.read g k s = some e ∧ xs = pre ++ [e.cut] ∧
    table = LampingSourceTableReader.markings e.next e.rows

theorem includes (before : ResidualCutReports.reports t g k xs w) : reports t g k xs w := by
  obtain ⟨ps,s,e,aff,ran,hit,rfl,rfl⟩ := before
  obtain ⟨⟨old,win,_⟩,_⟩ := ResidualInitialCut.read_spec hit
  exact ⟨old,ps,s,e,win,of_affine ran aff,ran,hit,rfl,rfl⟩

theorem no_comm : ¬ Selects reports t g k false := by
  rintro ⟨_,_,⟨_,_,_,_,_,_,_,hit,_,rfl⟩,pick⟩
  exact ResidualInitialCut.no_comm hit ((ResidualCutReports.choice hit).symm.trans pick)

/-- Joint success excludes every earlier source of COMM, without a
    priority rule. The grouped reader may use a different source script. -/
theorem excludes (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (local_ : reports t g k xs w) : ¬ Selects ResidualCutReference.base t g k false := by
  obtain ⟨old,pre,s,e,win,_,ran,hit,_,_⟩ := local_
  have nat_ := OldNativeCutAgreement.no_native_comm (t := t) win
  have grp : ¬ Selects BinderSubtreeReference.graphRows t g k false := by
    rintro ⟨p,a,rd,sel⟩
    exact ResidualGroupedAgreement.no_group_comm ct ran hit ⟨p,a,(GroupedSocketLamping.reports_iff ct).mp rd,sel⟩
  have ini : ¬ Selects InputGraphSocketBindings.computed t g k false := fun h =>
    OldGroupedCutAgreement.initial_no_comm t g k ((InitialCutDecision.selects_iff ct).mp h)
  have ret : ¬ Selects BinderReturnReference.returns t g k false := by
    intro h
    obtain ⟨f,found,_,pick⟩ := (ReturnPortAgreement.selects_iff ct input).mp h
    exact ReturnForkPartition.no_comm input found pick
  rw [CopiedReturnDecisions.comm_iff]
  change ¬ Selects (DescendantWindowSpec.add _ BinderReturnReference.returns) _ _ _ _
  simp only [SharedInputGraphSpec.selects_add,BinderSubtreeReference.reports,BinderSubtreeReference.base,
    ret,ini,grp,nat_,or_self,not_false_eq_true]

abbrev combined := DescendantWindowSpec.add ResidualCutReference.base reports

theorem comm_iff : Selects combined t g k false ↔ Selects ResidualCutReference.base t g k false := by
  rw [SharedInputGraphSpec.selects_add]
  simp only [no_comm,or_false]

theorem old_preserved (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (old : ∃ d, Selects ResidualCutReference.reports t g k d) :
    Selects combined t g k b ↔ Selects ResidualCutReference.reports t g k b := by
  have promote {d : Bool} (h : Selects ResidualCutReference.reports t g k d) : Selects combined t g k d := by
    rw [SharedInputGraphSpec.selects_add] at h ⊢
    rcases h with h | ⟨ps,w,rd,sel⟩
    · exact .inl h
    · exact .inr ⟨ps,w,includes rd,sel⟩
  refine ⟨?_,promote⟩
  rw [SharedInputGraphSpec.selects_add]
  rintro (base | ⟨ps,w,rd,pick⟩)
  · exact (SharedInputGraphSpec.selects_add ..).mpr (.inl base)
  · cases b with
    | false => exact False.elim (no_comm ⟨ps,w,rd,pick⟩)
    | true =>
      obtain ⟨d,hit⟩ := old
      cases d with
      | false => exact False.elim (excludes ct input rd (ResidualCutReference.comm_iff.mp hit))
      | true => exact hit

end S8S10.PortOrigin.LocalCutHistory
