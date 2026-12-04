import S8S10.FirstCommPhysicalPrefixes
import S8S10.PhysicalCosts

namespace S8S10.PortOrigin.WaitingFanCoverage

open GroupedRequestMachine (Record Node init erase machine implementation)
open GroupedReferenceProjection (Framed charge)
open Schedule (Trace Steps)

abbrev Waiting (g : Net Node) (p n : Nat) : Prop :=
  ∃ x y, ActiveAt (cellSignature Record Empty) g p n (.core .dupPos x) (.core .dupNeg y)

theorem waiting_of_step (edge : Framed g f h) (fan : f.action.pairing.isSome = true) :
    Waiting g f.positiveId f.negativeId := by
  cases edge with
  | @fire c u a s live hit commit =>
    obtain ⟨i,j,pa,nb⟩ := s
    cases pa with
    | manager _ m => exact nomatch m
    | core p x =>
      cases nb with
      | manager _ m => exact nomatch m
      | core n y =>
        obtain ⟨_,rule,eq⟩ := Option.bind_eq_some_iff.mp hit
        cases eq
        obtain ⟨bit,_,rest⟩ := Option.bind_eq_some_iff.mp rule
        obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp rest
        cases built
        cases Option.some.inj commit
        change (actionOf p n bit).pairing.isSome = true at fan
        by_cases both : p = .dupPos ∧ n = .dupNeg
        · obtain ⟨rfl,rfl⟩ := both
          exact ⟨_,_,live⟩
        · simp [actionOf,both] at fan

private def Quiet (s t : Live implementation) : Prop :=
  ∃ c : Charge, LiveFire implementation s c t ∧ c.commit.bind Action.pairing = none

private theorem diamond : Schedule.Diamond Quiet := by
  rintro s x y ⟨a,l,la⟩ ⟨b,r,rb⟩
  rcases PhysicalSquare.labelDiamond implementation l r with ⟨eq,_⟩ | ⟨z,l',r'⟩
  · exact .inl eq
  · exact .inr ⟨z,⟨_,l',rb⟩,⟨_,r',la⟩⟩

private theorem quiet_path (run : Trace Framed fs g h) (off : SoleFanAncestry.separate fs = true)
    (start : Live implementation) (rep : start.val = graphOf g) :
    ∃ u : Live implementation, u.val = graphOf h ∧ Steps Quiet fs.length start u := by
  induction run generalizing start with
  | nil => exact ⟨start,rep,.nil⟩
  | cons edge _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp off
    have fire := (GroupedReferenceProjection.frame_raw edge).physical
    obtain ⟨v,same,live⟩ := live_admits (s := start) (rep ▸ fire)
    obtain ⟨u,last,tail⟩ := ih rest v same
    exact ⟨u,last,.cons ⟨_,live,Option.isNone_iff_eq_none.mp one⟩ tail⟩

private theorem raw_wf_step (edge : Framed g f h) (wf : g.WellFormed (cellSignature Record Empty) [.neg]) :
    h.WellFormed (cellSignature Record Empty) [.neg] := by
  cases edge with
  | @fire c u a site live hit commit =>
    obtain ⟨patch,sel,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact (RepresentativeLift.RawFire.fire (B := machine) live sel).wellFormed wf

theorem framed_wf (run : Trace Framed fs g h) (wf : g.WellFormed (cellSignature Record Empty) [.neg]) :
    h.WellFormed (cellSignature Record Empty) [.neg] := by
  induction run with
  | nil => exact wf
  | cons edge _ ih => exact ih (raw_wf_step edge wf)

private theorem keep (edge : Framed g f h) (off : f.action.pairing.isNone = true)
    (wf : g.WellFormed (cellSignature Record Empty) [.neg])
    (pair : ActiveAt (cellSignature Record Empty) g p n (.core .dupPos x) (.core .dupNeg y)) :
    ActiveAt (cellSignature Record Empty) h p n (.core .dupPos x) (.core .dupNeg y) := by
  cases edge with
  | @fire c u a s live hit commit =>
    obtain ⟨patch,rule,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    rcases live.eq_or_disjoint wf pair with ⟨_,_,left,right⟩ | apart
    · rw [left,right] at rule
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp rule
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      cases Option.some.inj commit
      contradiction
    · exact pair.after_disjoint apart

theorem records_along (run : Trace Framed fs g h) (off : SoleFanAncestry.separate fs = true)
    (wf : g.WellFormed (cellSignature Record Empty) [.neg])
    (pair : ActiveAt (cellSignature Record Empty) g p n (.core .dupPos x) (.core .dupNeg y)) :
    ActiveAt (cellSignature Record Empty) h p n (.core .dupPos x) (.core .dupNeg y) := by
  induction run with
  | nil => exact pair
  | cons edge _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp off
    exact ih rest (raw_wf_step edge wf) (keep edge one wf pair)

theorem waiting_along (run : Trace Framed fs g h) (off : SoleFanAncestry.separate fs = true)
    (wf : g.WellFormed (cellSignature Record Empty) [.neg]) (pair : Waiting g p n) : Waiting h p n := by
  obtain ⟨x,y,pair⟩ := pair
  exact ⟨x,y,records_along run off wf pair⟩

private theorem lift_quiet (closed : t.Closed) {s u : Live implementation} (path : Steps Quiet k s u)
    (rep : graphOf g = s.val) (pre : Trace Framed gs (init A t) g) :
    ∃ h fs, graphOf h = u.val ∧ Trace Framed fs g h ∧ SoleFanAncestry.separate fs = true := by
  induction path generalizing g gs with
  | nil => exact ⟨g,[],rep,.nil,rfl⟩
  | @cons s u _ _ edge _ ih =>
    obtain ⟨c,fire,none⟩ := edge
    change Fire machine s.val c u.val at fire
    rw [← rep] at fire
    obtain ⟨v,f,step,paid,next⟩ := GroupedRepresentativeFrames.physical_frame_from closed pre fire
    obtain ⟨h,fs,finish,tail,off⟩ := ih next (pre.append (.cons step .nil))
    refine ⟨h,f :: fs,finish,.cons step tail,Bool.and_eq_true_iff.mpr ⟨?_,off⟩⟩
    rw [paid] at none
    exact Option.isNone_iff_eq_none.mpr none

/-- After the scheduler has left all fan pairs untouched, it can complete to
    the same quotient as a witness which exhausted the non-fan interactions.
    Every waiting fan pair remains present at its own two principals. -/
theorem complete (closed : t.Closed) (pre : Trace Framed ps (init A t) startNet)
    (witness : Trace Framed ws startNet saturated) (only : SoleFanAncestry.separate ws = true)
    (stop : ∀ {c q}, Fire machine (graphOf saturated) c q → c.commit.bind Action.pairing ≠ none)
    (run : Trace Framed fs startNet raw) (off : SoleFanAncestry.separate fs = true) :
    ∃ h, graphOf h = graphOf saturated ∧ ∀ p n, Waiting raw p n → Waiting h p n := by
  let first : Live implementation := ⟨graphOf startNet,A,t,_,closed,
    (GroupedReferenceProjection.trace_physical (GroupedReferenceProjection.frames_raw pre)).steps⟩
  obtain ⟨endState,endGraph,canonical⟩ := quiet_path witness only first rfl
  obtain ⟨current,curGraph,actual⟩ := quiet_path run off first rfl
  have halted : Schedule.Terminal Quiet endState := by
    rintro u ⟨c,step,absent⟩
    change Fire machine endState.val c u.val at step
    rw [endGraph] at step
    exact stop step absent
  obtain ⟨_,_,rest⟩ := Schedule.completePrefix diamond canonical halted actual
  obtain ⟨h,_,finalEq,path,single⟩ := lift_quiet closed rest curGraph.symm (pre.append run)
  have wf := framed_wf (pre.append run) (implementation.initialWF A t closed)
  exact ⟨h,finalEq.trans endGraph,fun _ _ wait => waiting_along path single wf wait⟩

private def principal : Wire → Bool
  | (.port _ 0,.port _ 0) => true
  | _ => false

private theorem principal_map (f : Nat → Nat) (a b : Endpoint) :
    principal (renameEndpoint f a,renameEndpoint f b) = principal (a,b) := by
  cases a <;> cases b <;> try rfl
  case port.pin i k j => cases k <;> rfl
  case port.port i k j l => cases k <;> cases l <;> rfl

private theorem principal_swap (a b : Endpoint) : principal (a,b) = principal (b,a) := by
  cases a <;> cases b <;> try rfl
  case pin.port i j k => cases k <;> rfl
  case port.pin i k j => cases k <;> rfl
  case port.port i k j l => cases k <;> cases l <;> rfl

/-- Principal wires are counted irrespective of node numbering and wire
    orientation. At a quiescent representative this can bound waiting pairs
    in other representatives reached by commuting an arbitrary prefix. -/
def principalCount : Graph α → Nat := Quot.lift (fun g => (g.wires.filter principal).length) (by
  intro g h rel
  cases rel with
  | rename f inv left right =>
    simp [Net.renameNodes,List.filter_map,Function.comp_def,principal_map]
  | order ns ws => exact (ws.filter principal).length_eq
  | flip a b tail wires => cases flag : principal (b,a) <;> simp [wires,principal_swap a b,flag])

def unordered (p n : Nat) := (min p n,max p n)

private def pairKey : Wire → Nat × Nat
  | (.port p _,.port n _) => unordered p n
  | _ => (0,0)

private def principalPairs (g : Net Node) := (g.wires.filter principal).map pairKey

private theorem waiting_mem (wait : Waiting g p n) : unordered p n ∈ principalPairs g := by
  obtain ⟨x,y,pair⟩ := wait
  rcases pair.2.2.2.2.2 with h | h
  · exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  · exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,rfl⟩,by simp [pairKey,unordered,Nat.min_comm,Nat.max_comm]⟩

private theorem three {xs : List α} {a b c d : α} (size : xs.length = 3)
    (distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c) (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hd : d ∈ xs) :
    d = a ∨ d = b ∨ d = c := by
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z, xs = [x,y,z] := by
    cases xs with
    | nil => contradiction
    | cons x xs => cases xs with
      | nil => simp at size
      | cons y xs => cases xs with
        | nil => simp at size
        | cons z xs => cases xs with
          | nil => exact ⟨_,_,_,rfl⟩
          | cons => simp at size
  simp only [List.mem_cons,List.not_mem_nil,or_false] at *
  grind

private theorem orient (wf : g.WellFormed (cellSignature Record Empty) [.neg])
    (one : Waiting g p n) (two : Waiting g i j) (eq : unordered p n = unordered i j) :
    (p,n) = (i,j) := by
  obtain ⟨_,_,l⟩ := one
  obtain ⟨_,_,r⟩ := two
  rcases l.eq_or_disjoint wf r with ⟨rfl,rfl,_,_⟩ | apart
  · rfl
  · have lo := congrArg Prod.fst eq
    have hi := congrArg Prod.snd eq
    simp only [unordered] at lo hi
    rcases apart with ⟨_,_,_,_⟩
    omega

/-- The three initially pending pairs exhaust every possible next fan
    interaction if the non-fan completion has just three principal wires. -/
theorem three_waiting (closed : t.Closed) (pre : Trace Framed ps (init A t) startNet)
    (witness : Trace Framed ws startNet saturated) (only : SoleFanAncestry.separate ws = true)
    (stop : ∀ {c q}, Fire machine (graphOf saturated) c q → c.commit.bind Action.pairing ≠ none)
    (count : principalCount (graphOf saturated) = 3)
    (a : Waiting startNet p₁ n₁) (b : Waiting startNet p₂ n₂) (c : Waiting startNet p₃ n₃)
    (distinct : unordered p₁ n₁ ≠ unordered p₂ n₂ ∧ unordered p₁ n₁ ≠ unordered p₃ n₃ ∧
      unordered p₂ n₂ ≠ unordered p₃ n₃)
    (run : Trace Framed fs startNet raw) (off : SoleFanAncestry.separate fs = true) (next : Waiting raw p n) :
    (p,n) = (p₁,n₁) ∨ (p,n) = (p₂,n₂) ∨ (p,n) = (p₃,n₃) := by
  obtain ⟨h,same,persist⟩ := complete closed pre witness only stop run off
  have size : (principalPairs h).length = 3 := by
    simpa only [principalPairs,List.length_map] using (congrArg principalCount same).trans count
  have startWF := framed_wf pre (implementation.initialWF A t closed)
  have now := framed_wf run startWF
  have x := waiting_along run off startWF a
  have y := waiting_along run off startWF b
  have z := waiting_along run off startWF c
  rcases three size distinct (waiting_mem (persist _ _ x)) (waiting_mem (persist _ _ y))
      (waiting_mem (persist _ _ z)) (waiting_mem (persist _ _ next)) with l|m|r
  · exact .inl (orient now next x l)
  · exact .inr (.inl (orient now next y m))
  · exact .inr (.inr (orient now next z r))

end S8S10.PortOrigin.WaitingFanCoverage
