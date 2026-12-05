import S8S10.NativeLamPendingFrame

/-! Ordered outstanding fan loans. Records are in pop order, oldest first.
The virtual stack puts every borrowed bit back before the executable tail.
This algebra does not identify producers merely from equal keys or bits:
a caller must connect each return to actual physical geometry. In particular,
no new request push or copied lexical frame is admitted while loans are open. -/
namespace S8S10.PortOrigin.NativeLamPendingLoans

open NativeLamLatestCopiedFrame (Tracked)
open NativeLamFramePositions (Frames)
open NativeLamIdentityRead (Key)
open NativeBalancedFanRead (setStack rawMove action)
open FanContext (Context push)

/-- An actual positive fan and the branch selected when its head was popped.
The auxiliary cursor carries this branch even while it is absent from the stack.
The record alone contains no claim about that fan's production history. -/
structure Loan where
  front : Nat
  bit : Bool
  deriving DecidableEq, Repr

def Loan.cursor (loan : Loan) : Endpoint := .port loan.front (loan.bit.toNat+1)

def bits (loans : List Loan) : List Bool := loans.map Loan.bit

variable {K : Type u} [DecidableEq K]

/-- Restore all borrowed bits virtually, in their original stack order. -/
def virtual (q : K) (loans : List Loan) (ctx : Context K) : Context K :=
  setStack ctx q (bits loans ++ ctx q)

theorem virtual_nil (q : K) (ctx : Context K) : virtual q [] ctx = ctx := by
  funext k
  by_cases same : k = q
  · subst k; simp [virtual,bits,setStack]
  · simp [virtual,setStack,same]

/-- A genuine next pop appends its own physical cursor record. -/
theorem virtual_borrow (q : K) (loans : List Loan) (front : Nat)
    (ctx : Context K) (top : ctx q = b::tail) :
    virtual q (loans ++ [⟨front,b⟩]) (setStack ctx q tail) = virtual q loans ctx := by
  funext k
  by_cases same : k = q
  · subst k; simp [virtual,bits,setStack,top,List.append_assoc]
  · simp [virtual,setStack,same]

/-- Returning the latest loan restores exactly the same virtual context. -/
theorem virtual_release (q : K) (loans : List Loan) (loan : Loan) (ctx : Context K) :
    virtual q loans (push q loan.bit ctx) = virtual q (loans ++ [loan]) ctx := by
  funext k
  by_cases same : k = q
  · subst k; simp [virtual,bits,setStack,push,List.append_assoc]
  · simp [virtual,setStack,push,same]

/-- Loan metadata is kept separately from the actual reader context. -/
def Pending (f : Frame) (q : Key) (frames : Frames) (loans : List Loan)
    (ctx : Context Key) : Prop := Tracked f q frames (virtual q loans ctx)

theorem Pending.empty_iff : Pending f q frames [] ctx ↔ Tracked f q frames ctx := by
  simp only [Pending,virtual_nil]

theorem Pending.start (tracked : Tracked f q frames ctx) : Pending f q frames [] ctx :=
  Pending.empty_iff.mpr tracked

theorem Pending.borrow (pending : Pending f q frames loans ctx)
    (top : ctx q = b::tail) (front : Nat) :
    Pending f q frames (loans ++ [⟨front,b⟩]) (setStack ctx q tail) := by
  unfold Pending
  rw [virtual_borrow q loans front ctx top]
  exact pending

theorem Pending.release (pending : Pending f q frames (loans ++ [loan]) ctx) :
    Pending f q frames loans (push q loan.bit ctx) := by
  unfold Pending
  rw [virtual_release]
  exact pending

/-- Other-key changes preserve the loan invariant; the selected tail is fixed. -/
theorem Pending.transport (pending : Pending f q frames loans ctx)
    (same : next q = ctx q) : Pending f q frames loans next := by
  apply Tracked.transport pending
  simp [virtual,setStack,same]

/-- Retained lexical frames are safe while loans are open. New copied frames
are deliberately not a constructor of this loan-prefix interface. -/
theorem Pending.retained_cons (pending : Pending f q frames loans ctx)
    (away : n ≠ f.positiveId) : Pending f q ((n,n)::frames) loans ctx :=
  Tracked.kept away pending

/-- Discharging all loans yields ready Tracked without any leaf-head premise. -/
theorem Pending.ready (pending : Pending f q frames [] ctx) : Tracked f q frames ctx :=
  Pending.empty_iff.mp pending

/-- Exact executable positive-fan layer; the loan cursor is its actual child. -/
theorem positive_layer {key : Nat → Tag → K}
    (mate : Readback.mate g e = some (.port front 0))
    (label : Readback.label g front = some .dupPos)
    (sameKey : key front .dupPos = q) (top : ctx q = b::tail) :
    rawMove g key e ctx =
      (.follow (Loan.cursor ⟨front,b⟩),setStack ctx q tail) := by
  cases b <;> simp [rawMove,mate,label,sameKey,action,top,Loan.cursor]

/-- A negative auxiliary returns exactly its physical branch bit. Its owner
need not equal the positive front owner; matching production is a separate fact. -/
theorem negative_layer {key : Nat → Tag → K}
    (mate : Readback.mate g e = some (.port front (b.toNat+1)))
    (label : Readback.label g front = some .dupNeg)
    (sameKey : key front .dupNeg = q) :
    rawMove g key e ctx = (.follow (.port front 0),push q b ctx) := by
  cases b <;> simp [rawMove,mate,label,sameKey,action]

/-- Real pop plus virtual preservation, with actual key equality as an explicit
input (e.g. from retained production history), not a fabricated branch key. -/
theorem borrow_at_positive {key : Nat → Tag → Key}
    (pending : Pending f q frames loans ctx)
    (mate : Readback.mate g e = some (.port front 0))
    (label : Readback.label g front = some .dupPos)
    (sameKey : key front .dupPos = q) (top : ctx q = b::tail) :
    rawMove g key e ctx =
      (.follow (Loan.cursor ⟨front,b⟩),setStack ctx q tail) ∧
    Pending f q frames (loans ++ [⟨front,b⟩]) (setStack ctx q tail) :=
  ⟨positive_layer mate label sameKey top,pending.borrow top front⟩

/-- For a nonstuck actual positive layer, the head and selected cursor are
derived from execution rather than supplied as a chosen branch. -/
theorem borrow_at_readable_positive {key : Nat → Tag → Key}
    (pending : Pending f q frames loans ctx)
    (mate : Readback.mate g e = some (.port front 0))
    (label : Readback.label g front = some .dupPos)
    (sameKey : key front .dupPos = q)
    (move : rawMove g key e ctx = (view,next)) (readable : view ≠ .stuck) :
    ∃ b tail, ctx q = b::tail ∧ view = .follow (Loan.cursor ⟨front,b⟩) ∧
      next = setStack ctx q tail ∧
      Pending f q frames (loans ++ [⟨front,b⟩]) next := by
  cases top : ctx q with
  | nil =>
      have actual : (.stuck,ctx) = (view,next) := by
        simpa only [rawMove,mate,label,Option.map_some,sameKey,action,top] using move
      exact False.elim (readable (congrArg Prod.fst actual).symm)
  | cons b tail =>
      have actual := (positive_layer mate label sameKey top).symm.trans move
      have viewEq : view = .follow (Loan.cursor ⟨front,b⟩) := (congrArg Prod.fst actual).symm
      have nextEq : next = setStack ctx q tail := (congrArg Prod.snd actual).symm
      refine ⟨b,tail,rfl,viewEq,nextEq,?_⟩
      rw [nextEq]
      exact pending.borrow top front

/-- LIFO return: geometry must give an actual negative auxiliary with the
last loan's bit. Equality of key alone would not supply this slot fact. -/
theorem return_at_negative {key : Nat → Tag → Key}
    (pending : Pending f q frames (loans ++ [loan]) ctx)
    (mate : Readback.mate g e = some (.port front (loan.bit.toNat+1)))
    (label : Readback.label g front = some .dupNeg)
    (sameKey : key front .dupNeg = q) :
    rawMove g key e ctx = (.follow (.port front 0),push q loan.bit ctx) ∧
    Pending f q frames loans (push q loan.bit ctx) :=
  ⟨negative_layer mate label sameKey,pending.release⟩

/-- Removing a non-final record moves its bit past all younger outstanding
loans. This is the exact residual equation for that order change. -/
theorem virtual_nonlifo_iff (q : K) (before after : List Loan) (loan : Loan)
    (returned : Bool) (ctx : Context K) :
    virtual q (before ++ after) (push q returned ctx) =
      virtual q (before ++ loan::after) ctx ↔
    loan.bit :: bits after = bits after ++ [returned] := by
  constructor
  · intro same
    have atq := congrFun same q
    simp only [virtual,setStack,ite_true,push,bits,List.map_append,List.map_cons] at atq
    simp only [List.append_assoc,List.cons_append] at atq
    have tailEq := (List.append_right_inj (before.map Loan.bit)).mp atq
    have cancelled : (after.map Loan.bit ++ [returned]) ++ ctx q =
        (loan.bit :: after.map Loan.bit) ++ ctx q := by
      simpa only [List.append_assoc,List.singleton_append,List.cons_append] using tailEq
    exact ((List.append_left_inj (ctx q)).mp cancelled).symm
  · intro commute
    funext k
    by_cases same : k = q
    · subst k
      simp only [virtual,setStack,ite_true,push,bits,List.map_append,List.map_cons]
      simp only [List.append_assoc,List.cons_append]
      apply congrArg (List.append (before.map Loan.bit))
      have appended := congrArg (fun stack => stack ++ ctx q) commute
      simpa only [bits,List.append_assoc,List.singleton_append,List.cons_append] using appended.symm
    · simp [virtual,setStack,push,same]

/-- A singleton commutes past a finite word exactly when every crossed bit
is that singleton and the returned bit agrees. No physical LIFO follows. -/
theorem bit_commute_iff (b c : Bool) (word : List Bool) :
    b::word = word ++ [c] ↔ c = b ∧ ∀ x ∈ word, x = b := by
  induction word with
  | nil => simp [eq_comm]
  | cons a word ih =>
    constructor
    · intro same
      have heads : b = a := (List.cons.inj same).1
      subst a
      have rest : b::word = word ++ [c] := (List.cons.inj same).2
      obtain ⟨cb,all⟩ := ih.mp rest
      exact ⟨cb,by simpa using all⟩
    · rintro ⟨cb,all⟩
      have ab : a = b := all a (by simp)
      subst a
      have rest : ∀ x ∈ word, x = b := fun x hx => all x (by simp [hx])
      exact congrArg (List.cons b) (ih.mpr ⟨cb,rest⟩)

/-- Precise non-LIFO condition: all bypassed records carry the same bit.
Different producer IDs with identical bits are intentionally not distinguished
by stack equality. This is an algebraic equivalence, not a reachable example. -/
theorem virtual_nonlifo_bits_iff (q : K) (before after : List Loan) (loan : Loan)
    (returned : Bool) (ctx : Context K) :
    virtual q (before ++ after) (push q returned ctx) =
      virtual q (before ++ loan::after) ctx ↔
    returned = loan.bit ∧ ∀ later ∈ after, later.bit = loan.bit := by
  rw [virtual_nonlifo_iff,bit_commute_iff]
  simp [bits]

/-- The explicit commuting condition is sufficient to transport Tracked
by preserving the full virtual context. It is not supplied by matching
the key, and is not asserted necessary for the weaker Tracked predicate. -/
theorem Pending.release_nonlifo
    (pending : Pending f q frames (before ++ loan::after) ctx)
    (returned : Bool) (sameBit : returned = loan.bit)
    (crossed : ∀ later ∈ after, later.bit = loan.bit) :
    Pending f q frames (before ++ after) (push q returned ctx) := by
  unfold Pending
  rw [(virtual_nonlifo_bits_iff q before after loan returned ctx).mpr ⟨sameBit,crossed⟩]
  exact pending

/-- A finite algebraic loan-prefix: it may leave this key unchanged, pop
and register a real branch record, or return the most recent record. It has
no free same-key push and no lexical-frame transition. Actual paths must
supply the physical layers separately (e.g. the two bridges above). -/
inductive Prefix (q : K) : List Loan → Context K → List Loan → Context K → Prop where
  | nil : Prefix q loans ctx loans ctx
  | quiet (pre : Prefix q initial initialCtx loans ctx) (same : next q = ctx q) :
      Prefix q initial initialCtx loans next
  | borrow (pre : Prefix q initial initialCtx loans ctx) (top : ctx q = b::tail)
      (front : Nat) :
      Prefix q initial initialCtx (loans ++ [⟨front,b⟩]) (setStack ctx q tail)
  | release (pre : Prefix q initial initialCtx (loans ++ [loan]) ctx) :
      Prefix q initial initialCtx loans (push q loan.bit ctx)

/-- Every intermediate prefix, including multiple unreturned pops, preserves
exactly the virtual bit stack; its other keys remain unrestricted. -/
theorem Prefix.virtual_stack {q : K} (pre : Prefix q initial initialCtx loans ctx) :
    bits loans ++ ctx q = bits initial ++ initialCtx q := by
  induction pre with
  | nil => rfl
  | quiet pre same ih => simpa only [same] using ih
  | borrow pre top front ih =>
      simpa [bits,setStack,List.append_assoc,top] using ih
  | release pre ih =>
      simpa [bits,push,List.append_assoc] using ih

/-- Fixed lexical frames remain virtually tracked through the entire prefix. -/
theorem Prefix.preserves (pre : Prefix q initial initialCtx loans ctx)
    (pending : Pending f q frames initial initialCtx) : Pending f q frames loans ctx := by
  apply Tracked.transport pending
  simpa only [virtual,setStack,ite_true] using pre.virtual_stack

/-- Finishing all loans returns the selected stack, independently of any
reader result, terminal binder, or leaf test. -/
theorem Prefix.complete_stack {q : K} (pre : Prefix q [] initialCtx [] ctx) : ctx q = initialCtx q := by
  simpa only [bits,List.map_nil,List.nil_append] using pre.virtual_stack

theorem Prefix.complete (pre : Prefix q [] initialCtx [] ctx)
    (tracked : Tracked f q frames initialCtx) : Tracked f q frames ctx :=
  (pre.preserves (Pending.start tracked)).ready

end S8S10.PortOrigin.NativeLamPendingLoans
