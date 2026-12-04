import S8S10.SourceFiniteAgreement
import S8S10.LampingErasedReferenceChoices

namespace S8S10.PortOrigin.ErasedOrderObstruction

open LampingReadingObstructions.ErasedArgument (source closed normal_form)
open Schedule (Trace Steps Terminal MaximalRun)
open ReferenceExamples (idTerm)

abbrev eager : Placement := fun _ => true
abbrev seed := refInit eager source
abbrev selected (b : Bool) := ProducerPolicySchedules.oracle (LampingErasedReferenceChoices.policy b)

/-- Inspect the return wire of the first redex. This predicate uses only
    the wiring and tag, and mentions no physical allocation identifier. -/
def underDemand (f : Frame) : Bool := match Readback.mate f.before (.port f.negativeId 2) with
  | some (.port n 0) => Readback.label f.before n == some Tag.nfrcNeg
  | _ => false

/-- One fixed total reference oracle. The first scheduled interaction
    selects which producer policy will decide the designated fan meeting. -/
def history : Oracle := fun r => selected (r.past.getLast?.any underDemand) r

private theorem first_plain (fire : RefFire history seed f u) : f.action.pairing = none := by
  cases ans : f.action.pairing with
  | none => rfl
  | some b =>
    have live := SourcePrefixReplay.fan_active fire ans
    let m : PortOrigin.Trace.Move := ⟨f.positiveId,f.negativeId,.dupPos,.dupNeg⟩
    have all : (First.moves seed.net).all (fun x => x.a != .dupPos) = true := by decide +kernel
    have impossible := List.all_eq_true.mp all m ((First.mem_moves seed.net m).mpr live)
    contradiction

private theorem past (fire : RefFire o r f s) : s.past = f :: r.past := by cases fire; rfl

private theorem next (fire : RefFire history r f s) (old : r.past.getLast? = some e) :
    RefFire (selected (underDemand e)) r f s ∧ s.past.getLast? = some e := by
  refine ⟨?_,by simp [past fire,List.getLast?_cons,old]⟩
  have eq : ∀ p n, history r p n = selected (underDemand e) r p n := by
    intro p n; simp [history,old]
  cases fire with
  | @fire i j a b rhs active rule =>
    simpa only [frameOf,eq] using (RefFire.fire (oracle := selected (underDemand e)) active (eq i j ▸ rule))

private theorem tail (tr : Trace (RefFire history) fs r s) (old : r.past.getLast? = some e) :
    Trace (RefFire (selected (underDemand e))) fs r s := by
  induction tr with
  | nil => exact .nil
  | cons edge _ ih =>
    obtain ⟨fire,keep⟩ := next edge old
    exact .cons fire (ih keep)

private theorem follows (tr : Trace (RefFire history) fs seed z) : ∃ d, Trace (RefFire (selected d)) fs seed z := by
  cases tr with
  | nil => exact ⟨false,.nil⟩
  | @cons _ f _ _ _ edge more =>
    exact ⟨underDemand f,.cons (FixedReference.switch_nonfan edge (first_plain edge) _) (tail (e := f) more (by simp [past edge,refInit]))⟩

/-- On this input and placement every maximal schedule returns the right
    source NF, including all schedules of the history-dependent oracle. -/
theorem roots (run : MaximalRun (RefStep history) seed out) :
    ∃ k r, out = some (k,r) ∧ (k = 9 ∨ k = 15) ∧ ∀ v, ReadsRoot r.net v ↔ LampingProjection.LampingResult source v := by
  cases run with
  | finite path stop =>
    obtain ⟨fs,tr,_⟩ := path.labels
    obtain ⟨d,fixed⟩ := follows tr
    have end_ := (ref_terminal_iff (selected d) _).mpr ((ref_terminal_iff _ _).mp stop)
    obtain ⟨z,done_,same⟩ := (LampingErasedReferenceChoices.terminal_and_binding.2 d).2 (.finite fixed.steps end_)
    obtain ⟨len,eq⟩ := Prod.mk.inj (Option.some.inj done_)
    subst z
    refine ⟨_,_,rfl,?_,same⟩
    cases d <;> simp_all
  | infinite inf =>
    obtain ⟨f,start,edges⟩ := inf
    obtain ⟨first,atZero⟩ := edges 0
    have init : RefFire history seed first (f 1) := start ▸ atZero
    have old (i : Nat) : (f (i+1)).past.getLast? = some first := by
      induction i with
      | zero => simp [past init,refInit]
      | succ i ih =>
        obtain ⟨_,edge⟩ := edges (i+1)
        exact (next edge ih).2
    have fixed : Schedule.InfiniteRun (RefStep (selected (underDemand first))) seed := by
      refine ⟨f,start,?_⟩
      intro i
      cases i with
      | zero => exact ⟨first,start.symm ▸ FixedReference.switch_nonfan init (first_plain init) _⟩
      | succ i =>
        obtain ⟨frame,edge⟩ := edges (i+1)
        exact ⟨frame,(next edge (old i)).1⟩
    obtain ⟨_,eq,_⟩ := LampingErasedReferenceChoices.all_orders _ (.infinite fixed)
    contradiction

def initialMove (rootFirst : Bool) : PortOrigin.Trace.Move :=
  if rootFirst then ⟨2,1,.lam,.app⟩ else ⟨6,5,.lam,.app⟩

def afterFirst (b : Bool) := NativeCoverageTree.next history seed (initialMove b)
def finish (b : Bool) := (ReferenceDriver.finish? history 20 (afterFirst b)).getD (afterFirst b)

theorem two_lengths (b : Bool) : Steps (RefStep history) (if b then 9 else 15) seed (finish b) ∧
    Terminal (RefStep history) (finish b) ∧ ReadsRoot (finish b).net idTerm := by
  have enabled : initialMove b ∈ First.moves seed.net := by cases b <;> decide +kernel
  have first : Steps (RefStep history) 1 seed (afterFirst b) := .cons ⟨_,NativeCoverageTree.next_fire enabled⟩ .nil
  have hit : (ReferenceDriver.finish? history 20 (afterFirst b)).isSome := by cases b <;> decide +kernel
  obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp hit
  have finish_eq : finish b = z := by simp [finish,eq]
  obtain ⟨⟨k,_,rest⟩,end_⟩ := ReferenceDriver.sound eq
  obtain ⟨as_,x,_⟩ := first.labels
  obtain ⟨bs_,y,_⟩ := rest.labels
  have tr := x.append y
  have len : (finish b).past.length = (if b then 9 else 15) := by cases b <;> decide +kernel
  have count : z.past.length = (as_ ++ bs_).length := by simp [FixedReference.past_of_trace tr,refInit,Nat.add_comm]
  have read : ReadsRoot (finish b).net idTerm := ⟨8,by cases b <;> decide +kernel⟩
  exact ⟨finish_eq ▸ (count.symm.trans (finish_eq ▸ len)) ▸ tr.steps,finish_eq ▸ end_,read⟩

/-- One graph implementation cannot refine both schedules with their
    actual commits, for any choice of records, management tags, observer or
    cost bound. The failure occurs before any source-validity assumption. -/
theorem impossible (B : Implementation R M) (I : Interpretation R M) :
    ¬ PhysicalAddressReadback.Structural history B I := by
  intro sim
  obtain ⟨x,stop,_⟩ := two_lengths true
  obtain ⟨y,end_,_⟩ := two_lengths false
  obtain ⟨cs,_,_,_,all,_,_⟩ := StructuralReferenceSchedules.all_orders sim closed (.inl ⟨_,_,x,stop⟩)
  obtain ⟨_,_,l,_⟩ := all (.finite x stop)
  obtain ⟨_,_,r,_⟩ := all (.finite y end_)
  have len : 9 = (cs.filterMap Charge.commit).length := congrArg Prod.fst (Option.some.inj l)
  have len' : 15 = (cs.filterMap Charge.commit).length := congrArg Prod.fst (Option.some.inj r)
  omega

theorem no_meets (meaning : Paired) (B : Implementation R M) (I : Interpretation R M)
    (physical : Observer R M) (F : Cost.Bound) (obs : ReferenceObservation) :
    ¬ MeetsSpec meaning history B I physical F obs := by
  rintro ⟨_,_,sim,nets,sites⟩
  exact impossible B I ⟨PhysicalAddressReadback.forget sim,nets,sites⟩

/-- The obstruction can already be detected in the source-level schedule
    law. No cost function, physical candidate, or terminal decoder occurs. -/
theorem not_finite : ¬ StructuralReferenceSchedules.FiniteAgreement history := by
  intro law
  obtain ⟨x,stop,_⟩ := two_lengths true
  obtain ⟨y,end_,_⟩ := two_lengths false
  obtain ⟨xs,tr,len⟩ := x.labels
  have bound := law.bound closed (.nil (s := seed)) tr stop y
  change xs.length = 9 at len
  change 15 ≤ xs.length at bound
  omega

theorem no_source_law (rep : ReachableSourceReference.Represents S ReachableSourceReference.closedInputs history) :
    ¬ SourceFiniteAgreement.Law S := fun law => not_finite ((SourceFiniteAgreement.law_iff rep).mp law)

end S8S10.PortOrigin.ErasedOrderObstruction
