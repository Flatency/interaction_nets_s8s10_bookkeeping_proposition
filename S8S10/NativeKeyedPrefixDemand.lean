import S8S10.NativeKeyedObservedKeys

namespace S8S10.PortOrigin.NativeKeyedPrefixDemand
open FanContext (Context)
open NativeBalancedFanRead (rawMove setStack)
open NativeKeyedBetaBody (Compatible)

private inductive Layer (K : Type u) where
  | neutral (v : Readback.View)
  | push (name : K) (bit : Bool) (next : Endpoint)
  | pop (name : K) (owner : Nat)

private def physical (g : Net Tag) (key : Nat → Tag → K) (e : Endpoint) : Layer K :=
  match Readback.mate g e with
  | some (.port n s) =>
    match Readback.label g n,s with
    | some .dupNeg,1 => .push (key n .dupNeg) false (.port n 0)
    | some .dupNeg,2 => .push (key n .dupNeg) true (.port n 0)
    | some .dupPos,0 => .pop (key n .dupPos) n
    | tag,u => .neutral (NativeOrdinaryComponentRead.classify tag n u)
  | _ => .neutral .stuck

private def Layer.run [DecidableEq K] (layer : Layer K) (ctx : Context K) :
    Readback.View × Context K :=
  match layer with
  | .neutral v => (v,ctx)
  | .push key b next => (.follow next,FanContext.push key b ctx)
  | .pop key n =>
    match ctx key with
    | [] => (.stuck,ctx)
    | b::tail => (.follow (.port n (if b then 2 else 1)),setStack ctx key tail)

private theorem run_actual [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (e) (ctx) :
    (physical g key e).run ctx = rawMove g key e ctx := by
  cases mate : Readback.mate g e with
  | none => simp only [physical,rawMove,Layer.run,mate]
  | some ep =>
    cases ep with
    | pin => simp only [physical,rawMove,Layer.run,mate]
    | port n slot =>
      cases label : Readback.label g n with
      | none => rcases slot with _|_|_|slot <;> simp only [physical,rawMove,mate,label,Option.map_none,NativeBalancedFanRead.action,Layer.run]
      | some tag =>
        cases tag <;> rcases slot with _|_|_|slot <;>
          simp only [physical,rawMove,mate,label,Option.map_some,NativeBalancedFanRead.action,Layer.run] <;> rfl

abbrev Need (K : Type u) := K → Nat

def Agree (d : Need K) (old other : Context K) : Prop :=
  ∀ key, (old key).take (d key) = (other key).take (d key)

private def Layer.pull [DecidableEq K] (layer : Layer K) (down : Need K) : Need K :=
  match layer with
  | .neutral _ => down
  | .push key _ _ => fun k => if k = key then down k - 1 else down k
  | .pop key _ => fun k => if k = key then down k + 1 else down k

/-- A failed pop still checks whether its stack was empty. Every other
head move is fixed independently of the incoming stack. -/
private theorem layer_agree [DecidableEq K] {op : Layer K}
    (same : Agree (op.pull down) left right) :
    (op.run left).1 = (op.run right).1 ∧ Agree down (op.run left).2 (op.run right).2 := by
  cases op with
  | neutral v => exact ⟨rfl,same⟩
  | push name bit next =>
    refine ⟨rfl,?_⟩
    intro k
    by_cases h : k = name
    · subst k
      have eq : (left name).take (down name-1) = (right name).take (down name-1) := by
        simpa [Layer.pull] using same name
      have carry : (FanContext.push name bit left) name = bit :: left name := by simp [FanContext.push]
      have carry' : (FanContext.push name bit right) name = bit :: right name := by simp [FanContext.push]
      change ((FanContext.push name bit left) name).take (down name) =
        ((FanContext.push name bit right) name).take (down name)
      rw [carry,carry']
      cases m : down name with
      | zero => rfl
      | succ q =>
        simp only [m,Nat.succ_sub_one] at eq
        exact congrArg (List.cons bit) eq
    · simpa only [Layer.run,FanContext.push,if_neg h,Layer.pull] using same k
  | pop name owner =>
    have eq : (left name).take (down name+1) = (right name).take (down name+1) := by
      simpa [Layer.pull] using same name
    cases l : left name with
    | nil =>
      cases r : right name with
      | nil =>
        refine ⟨by simp [Layer.run,l,r],?_⟩
        intro k
        simp only [Layer.run,l,r]
        by_cases eq' : k = name
        · subst k; simp [l,r]
        · simpa only [Layer.pull,if_neg eq'] using same k
      | cons bit tail =>
        simp [l,r,List.take_succ_cons] at eq
    | cons bit tail =>
      cases r : right name with
      | nil => simp [l,r,List.take_succ_cons] at eq
      | cons bit' tail' =>
        rw [l,r,List.take_succ_cons,List.take_succ_cons] at eq
        obtain ⟨sameBit,tailEq⟩ := List.cons.inj eq
        subst bit' 
        refine ⟨by simp [Layer.run,l,r],?_⟩
        intro k
        by_cases h : k = name
        · subst k
          simpa only [Layer.run,l,r,setStack,if_pos rfl] using tailEq
        · simpa only [Layer.run,l,r,setStack,if_neg h,Layer.pull] using same k

private theorem agree_mono (h : Agree hi left right) (le : ∀ k, lo k ≤ hi k) :
    Agree lo left right := by
  intro k
  have cut := congrArg (List.take (lo k)) (h k)
  simpa only [List.take_take,Nat.min_eq_left (le k)] using cut

/-- Required prefix depth per key for the old finite view tree. An APP or
LAPP takes a pointwise maximum because both children start at the same
incoming stack. A push can discharge one required bit; a pop needs one
extra bit. No binder identity or source term is an input. -/
def demand [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) :
    Nat → Context K → Endpoint → Need K
  | 0,_,_ => fun _ => 0
  | fuel+1,old,e =>
    let op := physical g key e
    let (v,next) := rawMove g key e old
    op.pull <| match v with
    | .abstraction n => demand g key fuel next (.port n 2)
    | .application f a => fun k => max (demand g key fuel next f k) (demand g key fuel next a k)
    | .follow q => demand g key fuel next q
    | _ => fun _ => 0

/-- Equality of just the computed prefixes is sufficient for the existing
compatibility predicate. In particular unread tails may differ even at a
key that is visited. This is a fixed-net theorem, not a rewrite invariant. -/
theorem compatible [DecidableEq K] {key : Nat → Tag → K}
    (same : Agree (demand g key fuel old e) old other) :
    Compatible (rawMove g key) fuel old other e := by
  induction fuel generalizing old other e with
  | zero => trivial
  | succ k ih =>
    obtain ⟨v,next,hit⟩ : ∃ v next, rawMove g key e old = (v,next) := ⟨_,_,rfl⟩
    have agree := layer_agree (op := physical g key e) (by simpa only [demand,hit] using same)
    rw [run_actual,run_actual,hit] at agree
    refine ⟨by simpa only [hit] using agree.1,?_⟩
    cases v <;> simp only [hit] <;> first | trivial | skip
    case abstraction n => exact ih agree.2
    case application f a =>
      exact ⟨ih (agree_mono agree.2 (fun key => Nat.le_max_left ..)),
        ih (agree_mono agree.2 (fun key => Nat.le_max_right ..))⟩
    case follow q => exact ih agree.2

private theorem layer_reflect [DecidableEq K] {op : Layer K}
    (head : (op.run left).1 = (op.run right).1)
    (below : Agree down (op.run left).2 (op.run right).2) :
    Agree (op.pull down) left right := by
  cases op with
  | neutral => exact below
  | push name bit dest =>
    intro k
    by_cases h : k = name
    · subst k
      have eq : (bit::left name).take (down name) = (bit::right name).take (down name) := by
        simpa [Layer.run,FanContext.push] using below name
      have cut : (left name).take (down name-1) = (right name).take (down name-1) := by
        cases m : down name with
        | zero => rfl
        | succ q =>
          rw [m] at eq
          exact (List.cons.inj eq).2
      simpa [Layer.pull] using cut
    · simpa only [Layer.run,FanContext.push,if_neg h,Layer.pull] using below k
  | pop name owner =>
    intro k
    cases l : left name with
    | nil =>
      cases r : right name with
      | nil =>
        by_cases h : k = name
        · subst k; simp [l,r]
        · simpa only [Layer.run,Layer.pull,l,r,if_neg h] using below k
      | cons rbit rtail => simp [Layer.run,l,r] at head
    | cons lbit ltail =>
      cases r : right name with
      | nil => simp [Layer.run,l,r] at head
      | cons rbit rtail =>
        by_cases h : k = name
        · subst k
          have agreeBit : lbit = rbit := by
            cases lbit <;> cases rbit <;> simp_all [Layer.run]
          have eq : ltail.take (down name) = rtail.take (down name) := by
            have downEq := below name
            simpa [Layer.run,l,r,setStack] using downEq
          subst rbit
          have joined : (left name).take (down name+1) = (right name).take (down name+1) := by
            rw [l,r,List.take_succ_cons,List.take_succ_cons,eq]
          simpa [Layer.pull] using joined
        · simpa only [Layer.run,Layer.pull,l,r,setStack,if_neg h] using below k

private theorem max_agree (a : Agree low left right) (b : Agree high left right) :
    Agree (fun k => max (low k) (high k)) left right := by
  intro k
  dsimp only
  rcases Nat.le_total (low k) (high k) with le|le
  · rw [Nat.max_eq_right le]
    exact b k
  · rw [Nat.max_eq_left le]
    exact a k

/-- The criterion is exact for replaying the same finite view tree. This
is stronger than equality of the decoded result: different cursor routes
can of course denote the same term. -/
theorem compatible_iff [DecidableEq K] {key : Nat → Tag → K} :
    Compatible (rawMove g key) fuel old other e ↔ Agree (demand g key fuel old e) old other := by
  refine ⟨?_,compatible⟩
  induction fuel generalizing old other e with
  | zero =>
    intro _ name
    rfl
  | succ k ih =>
    intro yes
    have heads := yes.1
    obtain ⟨v,next,hit⟩ : ∃ v next, rawMove g key e old = (v,next) := ⟨_,_,rfl⟩
    have follow := yes.2
    rw [hit] at follow
    simp only [demand,hit]
    apply layer_reflect
    · simpa only [run_actual] using heads
    · rw [run_actual,run_actual,hit]
      cases v <;> first | exact fun _ => rfl | skip
      case abstraction n => exact ih follow
      case application f a => exact max_agree (ih follow.1) (ih follow.2)
      case follow q => exact ih follow

private def Bounded (need : Need K) (ctx : Context K) :=
  ∀ k, need k ≤ (ctx k).length

private theorem pull_bounded [DecidableEq K] {op : Layer K}
    (active : (op.run old).1 ≠ .stuck)
    (bounded : Bounded down (op.run old).2) : Bounded (op.pull down) old := by
  cases op with
  | neutral => exact bounded
  | push name bit next =>
    intro k
    by_cases eq : k = name
    · subst k
      have h : down name ≤ (old name).length + 1 := by
        simpa [Layer.run,FanContext.push] using bounded name
      change (if name = name then down name - 1 else down name) ≤ (old name).length
      rw [if_pos rfl]
      omega
    · simpa only [Layer.run,FanContext.push,Layer.pull,if_neg eq] using bounded k
  | pop name owner =>
    cases h : old name with
    | nil => exact (active (by simp [Layer.run,h])).elim
    | cons bit tail =>
      intro k
      by_cases eq : k = name
      · subst k
        have b : down name ≤ tail.length := by simpa [Layer.run,h,setStack] using bounded name
        change (if name = name then down name + 1 else down name) ≤ (old name).length
        rw [if_pos rfl,h,List.length_cons]
        omega
      · simpa only [Layer.run,h,setStack,Layer.pull,if_neg eq] using bounded k

/-- A successful finite read consumes no initially missing stack bits.
The statement follows from the actual finite view tree, including both
children of each application. -/
theorem requires_present_bits [DecidableEq K] {key : Nat → Tag → K}
    (read : NativeBalancedFanRead.rawRead g key fuel env ctx e = some t) (name : K) :
    demand g key fuel ctx e name ≤ (ctx name).length := by
  have h : Bounded (demand g key fuel ctx e) ctx := by
    induction fuel generalizing env ctx e t with
    | zero => contradiction
    | succ k ih =>
      obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      simp only [demand,mv]
      apply pull_bounded
      · rw [run_actual,mv]
        intro bad
        simp only [NativeBalancedFanRead.rawRead,NativeBalancedFanRead.decode.eq_2,mv,bad] at read
        contradiction
      · rw [run_actual,mv]
        cases v
        all_goals simp only [NativeBalancedFanRead.rawRead,NativeBalancedFanRead.decode.eq_2,mv] at read
        case stuck => contradiction
        case binder => intro _; exact Nat.zero_le _
        case abstraction n =>
          obtain ⟨b,yes,_⟩ := Option.map_eq_some_iff.mp read
          exact ih yes
        case application f a =>
          obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨arg,right,_⟩ := Option.map_eq_some_iff.mp rest
          intro x
          exact Nat.max_le.mpr ⟨ih left x,ih right x⟩
        case follow q => exact ih read
  exact h name

/-- If a subreader succeeds from empty stacks, it is insulated from every
incoming context, on the same graph and at the same fuel. No global
reachability or rewriting conclusion is implied. -/
theorem compatible_of_empty_read [DecidableEq K] {key : Nat → Tag → K}
    (read : NativeBalancedFanRead.rawRead g key fuel env (fun _ => []) e = some t)
    (other : Context K) :
    Compatible (rawMove g key) fuel (fun _ => []) other e := by
  apply compatible
  intro k
  have zero : demand g key fuel (fun _ => []) e k = 0 :=
    Nat.le_zero.mp (requires_present_bits read k)
  simp only [zero,List.take_zero]

theorem replay_of_empty [DecidableEq K] {key : Nat → Tag → K}
    (read : NativeBalancedFanRead.rawRead g key fuel env (fun _ => []) e = some t)
    (other : Context K) :
    NativeBalancedFanRead.rawRead g key fuel env other e = some t :=
  NativeKeyedBetaBody.compatible_read (compatible_of_empty_read read other) read

/-- Comparable finite view trees require the same prefix depths even if
their unread stack tails differ. -/
theorem demand_congr [DecidableEq K] {key : Nat → Tag → K}
    (same : Compatible (rawMove g key) fuel left right e) :
    demand g key fuel left e = demand g key fuel right e := by
  induction fuel generalizing left right e with
  | zero => rfl
  | succ k ih =>
    obtain ⟨v,next,leftHit⟩ : ∃ v next, rawMove g key e left = (v,next) := ⟨_,_,rfl⟩
    obtain ⟨w,out,rightHit⟩ : ∃ w out, rawMove g key e right = (w,out) := ⟨_,_,rfl⟩
    have form := same.1
    simp only [leftHit,rightHit] at form
    subst w
    have follow := same.2
    simp only [leftHit,rightHit] at follow
    cases v <;> simp only [demand,leftHit,rightHit] <;> first | rfl | skip
    case abstraction n => rw [ih follow]
    case application f a => rw [ih follow.1,ih follow.2]
    case follow q => rw [ih follow]

/-- Existing non-direct-beta Compatibility checks may compare two
arbitrary nonempty contexts when the fixed subreader also succeeds from
empty stacks. This builds only compatibility, not the remaining body
head or substitution support. -/
theorem pair_compatible_of_empty_read [DecidableEq K] {key : Nat → Tag → K}
    (read : NativeBalancedFanRead.rawRead g key fuel env (fun _ => []) e = some t)
    (left right : Context K) :
    Compatible (rawMove g key) fuel left right e := by
  apply compatible
  rw [← demand_congr (compatible_of_empty_read read left)]
  intro k
  have zero : demand g key fuel (fun _ => []) e k = 0 :=
    Nat.le_zero.mp (requires_present_bits read k)
  simp only [zero,List.take_zero]

end S8S10.PortOrigin.NativeKeyedPrefixDemand
