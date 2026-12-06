import S8S10.NativeKeyedReadCore
import S8S10.PassiveReadNormal
import S8S10.ReadbackSockets
import S8S10.GuardedStack

/-! A child of the raw keyed reader has a unique predecessor on the
same regular graph. This is a proof-side inverse, not a native rule. -/
namespace S8S10.PortOrigin.NativeKeyedCursorInverse
open NativeBalancedFanRead (action rawMove setStack)
open NativeOrdinaryComponentRead (classify)
open FanContext (Context push)

abbrev Cursor (K : Type u) := Endpoint × Context K

/-- Syntax branch and opened lambda frame carried by one child move.
Transparent hops carry neither. -/
inductive Child : Readback.View → Endpoint → List Branch → List Nat → Prop
  | body : Child (.abstraction n) (.port n 2) [.body] [n]
  | fn : Child (.application f a) f [.fn] []
  | arg : Child (.application f a) a [.arg] []
  | follow : Child (.follow e) e [] []

variable {K : Type u} [DecidableEq K] {key : Nat → Tag → K}

def Layer (g : Net Tag) (key : Nat → Tag → K) (src dst : Cursor K)
    (path : List Branch) (frames : List Nat) : Prop :=
  let (v,next) := rawMove g key src.1 src.2
  dst.2 = next ∧ Child v dst.1 path frames

theorem Layer.of_move (mv : rawMove g key e st = (v,next)) (child : Child v q p frames) :
    Layer g key (e,st) (q,next) p frames := by
  simp only [Layer,mv]
  exact ⟨trivial,child⟩

private def inverseAction (tag : Option Tag) (key : Tag → K) (slot : Nat) (st : Context K) :
    Option (Nat × Context K) :=
  match tag,slot with
  | some .lam,2 => some (0,st)
  | some .app,0 | some .app,1 => some (2,st)
  | some .lapp,1 | some .lapp,2 => some (0,st)
  | some .frc,0 | some .nfrcNeg,0 | some .nfrcPos,0 => some (1,st)
  | some .frc,1 | some .nfrcNeg,1 | some .nfrcPos,1 => some (0,st)
  | some .dupNeg,0 =>
    match st (key .dupNeg) with
    | [] => none
    | b::tail => some (if b then 2 else 1,setStack st (key .dupNeg) tail)
  | some .dupPos,1 => some (0,push (key .dupPos) false st)
  | some .dupPos,2 => some (0,push (key .dupPos) true st)
  | _,_ => none

private theorem unpush (st : Context K) (name : K) (b : Bool) :
    setStack (push name b st) name (st name) = st := by
  funext k
  by_cases h : k = name <;> simp [setStack,push,h]

private theorem repush {st : Context K} (h : st name = b :: tail) : push name b (setStack st name tail) = st := by
  funext k
  by_cases eq : k = name
  · subst k
    simp [push,setStack,h]
  · simp [push,setStack,eq]

private theorem no_stuck (h : Child .stuck e path frames) : False := by cases h
private theorem no_binder (h : Child (.binder n) e path frames) : False := by cases h

set_option maxHeartbeats 1800000 in
private theorem inverse_action (tag : Option Tag) (key : Tag → K) (n slot : Nat)
    (old : Context K) {v out} (mv : action (tag.map fun a => (a,key a)) n slot old = (v,out))
    (child : Child v e path frames) :
    ∃ outSlot, e = .port n outSlot ∧ inverseAction tag key outSlot out = some (slot,old) := by
  cases tag with
  | none =>
    simp [action,classify] at mv
    cases mv.1
    exact (no_stuck child).elim
  | some a =>
    cases a <;> rcases slot with _|_|_|k <;>
      simp [action,classify] at mv
    all_goals try
      obtain ⟨rfl,rfl⟩ := mv
      first
      | exact (no_stuck child).elim
      | exact (no_binder child).elim
      | cases child <;> exact ⟨_,rfl,rfl⟩
    case some.dupNeg.succ.zero =>
      obtain ⟨rfl,rfl⟩ := mv
      cases child
      have top : push (key .dupNeg) false old (key .dupNeg) = false :: old (key .dupNeg) := by simp [push]
      exact ⟨0,rfl,by simp only [inverseAction,top]; rw [unpush]; rfl⟩
    case some.dupNeg.succ.succ.zero =>
      obtain ⟨rfl,rfl⟩ := mv
      cases child
      have top : push (key .dupNeg) true old (key .dupNeg) = true :: old (key .dupNeg) := by simp [push]
      exact ⟨0,rfl,by simp only [inverseAction,top]; rw [unpush]; rfl⟩
    case some.dupPos.zero =>
      cases h : old (key .dupPos) with
      | nil =>
        rw [h] at mv
        cases mv
        cases child
      | cons b tail =>
        rw [h] at mv
        cases mv
        cases child
        cases b
        · exact ⟨1,rfl,by rw [inverseAction,repush h]⟩
        · exact ⟨2,rfl,by rw [inverseAction,repush h]⟩


/-- Given the child socket, recover the old inspection slot and stack
locally, then reverse the one wire the old cursor inspected. -/
def predecessor (g : Net Tag) (key : Nat → Tag → K) : Cursor K → Option (Cursor K)
  | (.pin _,_) => none
  | (.port n slot,st) => (inverseAction (Readback.label g n) (key n) slot st).bind
    fun old => (Readback.mate g (.port n old.1)).map fun older => (older,old.2)

theorem predecessor_of_layer (reg : FanNativeWires.Regular g)
    (h : Layer g key src dst path frames) : predecessor g key dst = some src := by
  obtain ⟨e,old⟩ := src
  obtain ⟨q,out⟩ := dst
  unfold Layer at h
  cases wire : Readback.mate g e with
  | none => exact (no_stuck (by simpa [rawMove,wire] using h.2)).elim
  | some other =>
    cases other with
    | pin p => exact (no_stuck (by simpa [rawMove,wire] using h.2)).elim
    | port n slot =>
      obtain ⟨v,next,mv⟩ : ∃ v next,
          action ((Readback.label g n).map fun t => (t,key n t)) n slot old = (v,next) :=
        ⟨_,_,rfl⟩
      simp only [rawMove,wire,mv] at h
      obtain ⟨rfl,child⟩ := h
      obtain ⟨j,rfl,undo⟩ := inverse_action _ _ _ _ _ mv child
      have back := ReadbackSockets.mate_of_wire reg (PassiveReadNormal.mate_wire wire).symm
      simp [predecessor,undo,back]

theorem unique_parent (reg : FanNativeWires.Regular g)
    (left : Layer g key a c p f) (right : Layer g key b c q h) : a = b :=
  Option.some.inj ((predecessor_of_layer reg left).symm.trans (predecessor_of_layer reg right))

private theorem app_distinct
    (h : (rawMove g key e st).1 = .application f a) : f ≠ a := by
  unfold rawMove at h
  cases wire : Readback.mate g e <;> simp only [wire] at h
  · cases h
  · rename_i other
    cases other with
    | pin n => cases h
    | port n slot =>
      cases tag : Readback.label g n with
      | none => simp [action,classify,tag] at h
      | some t =>
        cases t <;> rcases slot with _|_|_|k <;>
          simp [action,classify,tag] at h
        all_goals
          first
          | obtain ⟨rfl,rfl⟩ := h
            simp
          | split at h <;> cases h

private theorem layer_same_labels (h : Layer g key a b p f) (j : Layer g key a b q r) :
    p = q ∧ f = r := by
  obtain ⟨dest,out⟩ := b
  obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key a.1 a.2 = (v,next) := ⟨_,_,rfl⟩
  simp only [Layer,mv] at h j
  have parents := h.2
  have other := j.2
  cases parents <;> cases other <;>
    first | exact ⟨rfl,rfl⟩ | exact (app_distinct (congrArg Prod.fst mv) rfl).elim

/-- A rooted route records actual child moves, including transparent
ones, in physical order. Frames here are ordered outermost first. -/
inductive Route (g : Net Tag) (key : Nat → Tag → K) (root : Cursor K) :
    Cursor K → Nat → List Branch → List Nat → Prop
  | start : Route g key root root 0 [] []
  | extend (pre : Route g key root prev n p fs) (edge : Layer g key prev dst q gs) :
      Route g key root dst (n+1) (p ++ q) (fs ++ gs)

/-- At a boundary pin the predecessor is absent. Backwards induction
therefore fixes the depth, source address and lambda visits of a cursor. -/
theorem Route.unique (reg : FanNativeWires.Regular g)
    (left : Route g key (.pin pin,st) end_ n p f)
    (right : Route g key (.pin pin,st) end_ m q h) :
    n = m ∧ p = q ∧ f = h := by
  induction left generalizing m q h with
  | start =>
    cases right with
    | start => exact ⟨rfl,rfl,rfl⟩
    | extend pre edge => have impossible := predecessor_of_layer reg edge; cases impossible
  | extend pre edge ih =>
    cases right with
    | start => have impossible := predecessor_of_layer reg edge; cases impossible
    | extend other move =>
      have eq := unique_parent reg edge move
      cases eq
      obtain ⟨rfl,rfl,rfl⟩ := ih other
      obtain ⟨rfl,rfl⟩ := layer_same_labels edge move
      exact ⟨rfl,rfl,rfl⟩

theorem Route.append (first : Route g key start_ mid n p f)
    (last : Route g key mid end_ m q h) :
    Route g key start_ end_ (n+m) (p ++ q) (f ++ h) := by
  induction last with
  | start => simpa using first
  | extend pre edge ih =>
    simp only [Nat.add_succ,← List.append_assoc]; exact Route.extend ih edge

/-- A reachable cursor cannot recur after a nonempty sequence of raw
reader children. The claim does not imply termination: the full keyed
context can change unboundedly. -/
theorem Route.no_return (reg : FanNativeWires.Regular g)
    (rooted : Route g key (.pin pin,st) end_ n p f)
    (loop : Route g key end_ end_ m q h) (nonempty : 0 < m) : False := by
  have depth := ((rooted.append loop).unique reg rooted).1
  omega

/-- A backwards walk reaches a physical negative fan and diverges along
its two auxiliary wires. Each preceding backwards step has the same
physical endpoint in both walks. -/
inductive ReverseFork (g : Net Tag) (key : Nat → Tag → K) :
    Cursor K → Cursor K → Prop
  | fork (tag : Readback.label g n = some .dupNeg)
      (leftTop : l (key n .dupNeg) = b :: xs)
      (rightTop : r (key n .dupNeg) = (!b) :: ys)
      (leftWire : Readback.mate g (.port n (if b then 2 else 1)) = some x)
      (rightWire : Readback.mate g (.port n (if !b then 2 else 1)) = some y)
      (different : x ≠ y) :
      ReverseFork g key (.port n 0,l) (.port n 0,r)
  | back (left : predecessor g key (e,l) = some (d,l'))
      (right : predecessor g key (e,r) = some (d,r'))
      (rest : ReverseFork g key (d,l') (d,r')) :
      ReverseFork g key (e,l) (e,r)

/-- The only inverse action whose incoming socket depends on context
is a pop at a negative fan's principal socket. -/
private theorem inverse_slot_fork {tag : Option Tag} {label : Tag → K}
    (left : inverseAction tag label slot l = some (i,l'))
    (right : inverseAction tag label slot r = some (j,r'))
    (different : i ≠ j) :
    tag = some .dupNeg ∧ slot = 0 ∧
    ∃ b xs ys, l (label .dupNeg) = b :: xs ∧ r (label .dupNeg) = (!b) :: ys ∧
      i = (if b then 2 else 1) ∧ j = (if !b then 2 else 1) := by
  cases tag with
  | none => simp [inverseAction] at left
  | some t =>
    cases t <;> rcases slot with _|_|_|k <;> simp [inverseAction] at left right
    all_goals try
      (obtain ⟨rfl,_⟩ := left; obtain ⟨rfl,_⟩ := right; exact (different rfl).elim)
    case dupNeg.zero =>
      cases lx : l (label .dupNeg) with
      | nil => simp [lx] at left
      | cons b xs =>
        cases rx : r (label .dupNeg) with
        | nil => simp [rx] at right
        | cons c ys =>
          simp only [lx,rx,Option.some.injEq,Prod.mk.injEq] at left right
          cases b <;> cases c <;> simp_all

private theorem reverse_fork_of_distinct_parent
    (left : predecessor g key (e,l) = some (x,l'))
    (right : predecessor g key (e,r) = some (y,r'))
    (different : x ≠ y) : ReverseFork g key (e,l) (e,r) := by
  cases e with
  | pin p => simp [predecessor] at left
  | port n slot =>
    simp only [predecessor] at left right
    cases il : inverseAction (Readback.label g n) (key n) slot l with
    | none => simp [il] at left
    | some ilv =>
      obtain ⟨i,si⟩ := ilv
      cases ir : inverseAction (Readback.label g n) (key n) slot r with
      | none => simp [ir] at right
      | some irv =>
        obtain ⟨j,sj⟩ := irv
        cases wl : Readback.mate g (.port n i) <;> simp [il,wl] at left
        case some x' =>
          cases wr : Readback.mate g (.port n j) <;> simp [ir,wr] at right
          case some y' =>
            obtain ⟨rfl,_⟩ := left
            obtain ⟨rfl,_⟩ := right
            have ne : i ≠ j := by
              intro eq
              subst j
              exact different (Option.some.inj (wl.symm.trans wr))
            obtain ⟨tag,rfl,b,xs,ys,tl,tr,rfl,rfl⟩ := inverse_slot_fork il ir ne
            exact .fork tag tl tr wl wr different

/-- Distinct contexts at the same physical socket on two routes from the
same boundary cursor have a witnessed backwards divergence. This locates
an actual fan, not merely an abstract difference of contexts. -/
theorem Route.reverse_fork (reg : FanNativeWires.Regular g)
    (left : Route g key (.pin pin,st) a n p f)
    (right : Route g key (.pin pin,st) b m q h)
    (same : a.1 = b.1) (different : a.2 ≠ b.2) :
    ReverseFork g key a b := by
  induction left generalizing b m q h with
  | start =>
    cases right with
    | start => exact (different rfl).elim
    | extend pre edge =>
      have inv := predecessor_of_layer reg edge
      obtain ⟨ep,ct⟩ := b
      change Endpoint.pin pin = ep at same
      subst ep
      cases inv
  | @extend prev n p f dst q gs pre edge ih =>
    cases right with
    | start =>
      have inv := predecessor_of_layer reg edge
      obtain ⟨ep,ct⟩ := dst
      change ep = Endpoint.pin pin at same
      subst ep
      cases inv
    | @extend old m q h _ qq hh pr er =>
      have li := predecessor_of_layer reg edge
      have ri := predecessor_of_layer reg er
      obtain ⟨de,dl⟩ := dst
      obtain ⟨df,dr⟩ := b
      change de = df at same
      subst df
      by_cases flat : prev.1 = old.1
      · have distinction : prev.2 ≠ old.2 := by
          intro heads
          have both : prev = old := Prod.ext flat heads
          subst old
          exact different (edge.1.trans er.1.symm)
        obtain ⟨ep,cl⟩ := prev
        obtain ⟨eq,cr⟩ := old
        change ep = eq at flat
        subst eq
        exact .back li ri (ih pr rfl distinction)
      · exact reverse_fork_of_distinct_parent li ri flat

open GuardedStack (Op Runs)

private theorem inverse_common_op {tag : Option Tag} {label : Tag → K}
    (left : inverseAction tag label slot l = some (i,l'))
    (right : inverseAction tag label slot r = some (i,r'))
    (k : K) :
    ∃ op, Runs [op] (l k) (l' k) ∧ Runs [op] (r k) (r' k) := by
  cases tag with
  | none => simp [inverseAction] at left
  | some t =>
    cases t <;> rcases slot with _|_|_|j <;> simp [inverseAction] at left right
    all_goals try
      (obtain ⟨_,rfl⟩ := left; obtain ⟨_,rfl⟩ := right; exact ⟨.idle,.idle .nil,.idle .nil⟩)
    case dupNeg.zero =>
      cases hl : l (label .dupNeg) with
      | nil => simp [hl] at left
      | cons b xs =>
        cases hr : r (label .dupNeg) with
        | nil => simp [hr] at right
        | cons c ys =>
          simp only [hl,hr,Option.some.injEq,Prod.mk.injEq] at left right
          obtain ⟨li,rfl⟩ := left
          obtain ⟨ri,rfl⟩ := right
          have bits : b = c := by cases b <;> cases c <;> simp_all <;> omega
          subst c
          by_cases h : k = label .dupNeg
          · subst k
            rw [hl,hr]
            simpa only [setStack,if_pos rfl] using
              (show ∃ op, Runs [op] (b::xs) xs ∧ Runs [op] (b::ys) ys from
                ⟨.pop b,.pop .nil,.pop .nil⟩)
          · simpa only [setStack,if_neg h] using
              (show ∃ op, Runs [op] (l k) (l k) ∧ Runs [op] (r k) (r k) from
                ⟨.idle,.idle .nil,.idle .nil⟩)
    all_goals
      obtain ⟨_,rfl⟩ := left
      obtain ⟨_,rfl⟩ := right
      by_cases h : k = label .dupPos
      · subst k
        simp only [push]
        exact ⟨.push _, .push .nil, .push .nil⟩
      · simpa only [push,if_neg h] using
          (show ∃ op, Runs [op] (l k) (l k) ∧ Runs [op] (r k) (r k) from
            ⟨.idle,.idle .nil,.idle .nil⟩)

private theorem predecessor_common_op (reg : FanNativeWires.Regular g)
    (left : predecessor g key (e,l) = some (d,l'))
    (right : predecessor g key (e,r) = some (d,r')) (k : K) :
    ∃ op, Runs [op] (l k) (l' k) ∧ Runs [op] (r k) (r' k) := by
  cases e with
  | pin p => simp [predecessor] at left
  | port n slot =>
    simp only [predecessor] at left right
    cases il : inverseAction (Readback.label g n) (key n) slot l with
    | none => simp [il] at left
    | some ilv =>
      obtain ⟨i,si⟩ := ilv
      cases ir : inverseAction (Readback.label g n) (key n) slot r with
      | none => simp [ir] at right
      | some irv =>
        obtain ⟨j,sj⟩ := irv
        cases wl : Readback.mate g (.port n i) <;> simp [il,wl] at left
        case some x =>
          cases wr : Readback.mate g (.port n j) <;> simp [ir,wr] at right
          case some y =>
            obtain ⟨rfl,rfl⟩ := left
            obtain ⟨rfl,rfl⟩ := right
            have same := Option.some.inj
              ((ReadbackSockets.mate_of_wire reg (PassiveReadNormal.mate_wire wl).symm).symm.trans
                (ReadbackSockets.mate_of_wire reg (PassiveReadNormal.mate_wire wr).symm))
            have eq := congrArg (fun e => match e with | .port _ s => s | .pin _ => 0) same
            change i = j at eq
            subst j
            exact inverse_common_op il ir k

private theorem prepend_run (first : Runs [op] s s') (rest : Runs w s' t) :
    Runs (op::w) s t := by
  cases first with
  | idle h => cases h; exact .idle rest
  | push h => cases h; exact .push rest
  | pop h => cases h; exact .pop rest

private theorem ReverseFork.runs (reg : FanNativeWires.Regular g)
    (trace : ReverseFork g key a c) :
    ∃ n b xs ys w x y, Readback.label g n = some .dupNeg ∧
      Readback.mate g (.port n (if b then 2 else 1)) = some x ∧
      Readback.mate g (.port n (if !b then 2 else 1)) = some y ∧ x ≠ y ∧
      Runs w (a.2 (key n .dupNeg)) (b::xs) ∧
      Runs w (c.2 (key n .dupNeg)) ((!b)::ys) := by
  induction trace with
  | fork tag top other wl wr different =>
    exact ⟨_,_,_,_,[],_,_,tag,wl,wr,different,by simpa only [Prod.snd,top] using Runs.nil,by simpa only [Prod.snd,other] using Runs.nil⟩
  | back left right _ ih =>
    obtain ⟨n,b,xs,ys,w,x,y,tag,wl,wr,different,lr,rr⟩ := ih
    obtain ⟨op,ls,rs⟩ := predecessor_common_op reg left right (key n .dupNeg)
    exact ⟨n,b,xs,ys,op::w,x,y,tag,wl,wr,different,prepend_run ls lr,prepend_run rs rr⟩

/-- The actual shared backwards socket suffix takes precisely the common
prefix of the responsible key's stacks up to their first different bit.
The remaining stacks start with the branches of the real negative fan. -/
theorem ReverseFork.first_difference (reg : FanNativeWires.Regular g)
    (trace : ReverseFork g key a c) :
    ∃ n b xs ys w front x y, Readback.label g n = some .dupNeg ∧
      Readback.mate g (.port n (if b then 2 else 1)) = some x ∧
      Readback.mate g (.port n (if !b then 2 else 1)) = some y ∧ x ≠ y ∧
      GuardedStack.summarize w = some ⟨front,[]⟩ ∧
      a.2 (key n .dupNeg) = front ++ b::xs ∧
      c.2 (key n .dupNeg) = front ++ (!b)::ys := by
  obtain ⟨n,b,xs,ys,w,x,y,tag,wl,wr,different,l,r⟩ := trace.runs reg
  obtain ⟨ls,lw,lt,li,lo⟩ := (GuardedStack.summarize_spec _ _ _).mpr l
  obtain ⟨rs,rw,rt,ri,ro⟩ := (GuardedStack.summarize_spec _ _ _).mpr r
  have eq := Option.some.inj (lw.symm.trans rw)
  subst rs
  have nil : ls.put = [] := by
    cases put : ls.put with
    | nil => rfl
    | cons bit bits =>
      simp only [put,List.cons_append,List.cons.injEq] at lo ro
      cases b <;> cases bit <;> simp_all
  simp only [nil,List.nil_append] at lo ro
  subst lt
  subst rt
  exact ⟨n,b,xs,ys,w,ls.take,x,y,tag,wl,wr,different,by cases ls; simp_all,li,ri⟩

end S8S10.PortOrigin.NativeKeyedCursorInverse
