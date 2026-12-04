import S8S10.RepeatedAmbientCrossing

namespace S8S10.PortOrigin.RepeatedNextPhysicalInterval

open Schedule (Trace)
open RepeatedTrace (initial placement)
open RepeatedSource (source)
open GroupedReferenceProjection (charge)
open ExtendedSourceMachine (Fires)
open FirstCommPhysicalPrefixes (NoComm NoMeeting)

abbrev Phys := Fire FrontCopyMachine.machine
abbrev start := graphOf (GroupedRequestMachine.init placement source)

abbrev pairing (c : Charge) := c.commit.bind Action.pairing

/-- Split at the first matching physical charge. The two lists retain every
    charge, including administrative and ordinary interactions. -/
structure Cut where
  before : List Charge
  event : Charge
  after_ : List Charge

def first (test : Charge → Bool) : List Charge → Option Cut
  | [] => none
  | c :: cs => if test c then some ⟨[],c,cs⟩ else
      (first test cs).map fun k => { k with before := c :: k.before }

/-- The second test asks only whether this is a fan meeting. -/
def locate (cs : List Charge) : Option (Cut × Cut) := do
  let comm ← first (fun c => pairing c == some false) cs
  let next ← first (fun c => (pairing c).isSome) comm.after_
  return (comm,next)

private theorem found {E : α → Charge → α → Prop}
    (path : Trace E cs s t) (hit : first test cs = some k) :
    ∃ g h, Trace E k.before s g ∧ E g k.event h ∧ Trace E k.after_ h t ∧
      cs = k.before ++ k.event :: k.after_ ∧ test k.event = true ∧
      ∀ c ∈ k.before, test c = false := by
  induction path generalizing k with
  | nil => simp [first] at hit
  | @cons s c u cs t step path ih =>
    cases b : test c with
    | true =>
      simp [first,b] at hit
      subst k
      exact ⟨_,_,.nil,step,path,rfl,b,by simp⟩
    | false =>
      cases tail : first test cs with
      | none => simp [first,b,tail] at hit
      | some rest =>
        simp [first,b,tail] at hit
        subst k
        obtain ⟨g,h,pre,edge,post,split,event,quiet⟩ := ih tail
        exact ⟨g,h,.cons step pre,edge,post,congrArg (c :: ·) split,event,
          fun d mem => (List.mem_cons.mp mem).elim (fun e => e ▸ b) (quiet d)⟩

private theorem first_some_iff (test : Charge → Bool) (cs : List Charge) :
    (first test cs).isSome = true ↔ ∃ c ∈ cs, test c = true := by
  induction cs with
  | nil => simp [first]
  | cons c cs ih =>
    cases b : test c <;> simp [first,b,List.mem_cons,ih]

/-- Before the first COMM arbitrary fan actions are allowed. The remainder
    of the input may end before it contains a subsequent fan. -/
theorem locate_none_iff (cs : List Charge) : locate cs = none ↔
    NoComm cs ∨ ∃ k, first (fun c => pairing c == some false) cs = some k ∧ NoMeeting k.after_ := by
  have comm : (first (fun c => pairing c == some false) cs).isSome = true ↔ ¬ NoComm cs := by
    simp [first_some_iff,NoComm,pairing]
  cases one : first (fun c => pairing c == some false) cs with
  | none => simp [one] at comm; simp [locate,one,comm]
  | some k =>
    have yes := comm.mp (by simp [one])
    have quiet : (first (fun c => (pairing c).isSome) k.after_).isSome = true ↔ ¬ NoMeeting k.after_ := by
      rw [first_some_iff]
      simp [NoMeeting,pairing,Option.isSome_iff_ne_none]
    cases two : first (fun c => (pairing c).isSome) k.after_ <;>
      simp_all [locate]

/-- Recover both firings from an unsegmented physical execution. -/
theorem split (path : Trace Phys cs start target) (hit : locate cs = some (a,b)) :
    ∃ g h q u, Trace Phys a.before start g ∧ Phys g a.event h ∧
      NoComm a.before ∧ pairing a.event = some false ∧
      Trace Phys b.before h q ∧ NoMeeting b.before ∧ Phys q b.event u ∧
      (pairing b.event).isSome = true ∧ Trace Phys b.after_ u target ∧
      cs = a.before ++ a.event :: (b.before ++ b.event :: b.after_) := by
  obtain ⟨a',one,tail⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨b',two,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj eq
  obtain ⟨g,h,pre,comm,rest,seq,bit,no⟩ := found path one
  obtain ⟨q,u,gap,fan,post,seq',present,off⟩ := found rest two
  exact ⟨g,h,q,u,pre,comm,fun c mem => by simpa [pairing] using no c mem,
    beq_iff_eq.mp bit,gap,fun c mem => by simpa [pairing] using off c mem,
    fan,present,post,by rw [seq,seq']⟩

/-- The physical driver reaches both cuts. This checks their positions while
    leaving the second decision to the source proof. -/
theorem driver_interval : ∃ cs target a b, Trace Phys cs start target ∧
    locate cs = some (a,b) ∧ a.before.length = 19 ∧ b.before = [] ∧ b.after_.length = 18 := by
  let run := FrontCopyControls.follow 39 (GroupedRequestMachine.init placement source)
  have observed : (run.bind fun (cs,_) => (locate cs).map fun (a,b) =>
    (a.before.length,b.before.length,b.after_.length)) = some (19,0,18) := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
    decide +kernel
  obtain ⟨⟨cs,g⟩,physical,rest⟩ := Option.bind_eq_some_iff.mp observed
  cases cut : locate cs with
  | none => simp [cut] at rest
  | some k =>
    obtain ⟨a,b⟩ := k
    simp [cut] at rest
    exact ⟨cs,_,a,b,FrontCopyControls.follow_sound physical,cut,rest⟩

end S8S10.PortOrigin.RepeatedNextPhysicalInterval
