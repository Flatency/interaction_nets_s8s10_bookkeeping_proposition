import S8S10.PortOriginLineage

namespace S8S10.PortOrigin.FiniteFanChain

open Development (Mark Marked)

/-- A retained socket can supply either input of marked substitution. -/
inductive CopyOp where
  | asObject (use : Mark)
  | asUse (obj : Mark)
  deriving DecidableEq, Repr

def CopyOp.argument : CopyOp → Mark
  | .asObject use => use
  | .asUse obj => obj

def CopyOp.apply : CopyOp → Mark → Mark
  | .asObject use, current => Lineage.inserted use current
  | .asUse obj, current => Lineage.inserted current obj

/-- Evaluate the successive copy operations in execution order. -/
def follow (seed : Mark) : List CopyOp → Mark
  | [] => seed
  | op :: rest => follow (op.apply seed) rest

theorem follow_append (seed : Mark) (xs ys : List CopyOp) :
    follow seed (xs ++ ys) = follow (follow seed xs) ys := by
  induction xs generalizing seed with
  | nil => rfl
  | cons op rest ih => exact ih (op.apply seed)

/-- Include the origin at the end of the ancestry so that one insertion
    becomes concatenation, even when the selected object is already a copy. -/
def ancestry (m : Mark) : List Source.Addr := m.copies ++ [m.origin]

theorem ancestry_inserted (use obj : Mark) :
    ancestry (Lineage.inserted use obj) = ancestry use ++ ancestry obj := by
  simp [ancestry, Lineage.inserted, List.append_assoc]

/-- Which addresses will be added before and after the starting ancestry?
    Later uses wrap earlier ones, whereas later objects go at the end. -/
def context : List CopyOp → List Source.Addr × List Source.Addr
  | [] => ([], [])
  | .asObject use :: rest => ((context rest).1 ++ ancestry use, (context rest).2)
  | .asUse obj :: rest => ((context rest).1, ancestry obj ++ (context rest).2)

theorem ancestry_follow (seed : Mark) (ops : List CopyOp) :
    ancestry (follow seed ops) = (context ops).1 ++ ancestry seed ++ (context ops).2 := by
  induction ops generalizing seed with
  | nil => simp [follow, context]
  | cons op rest ih =>
    cases op <;> simp [follow, ih, context, CopyOp.apply, ancestry_inserted, List.append_assoc]

variable {K : Type u}

/-- Keys describe observations, e.g. a state, node and socket or a marked
    subtree and address. The object socket must actually return the named
    payload. The output socket obeys the local insertion rule. -/
structure Step (read : K → Option Mark) (input output : K) (op : CopyOp) where
  argument : K
  argument_read : read argument = some op.argument
  output_read : read output = (read input).map op.apply

/-- Select a path through a rewrite with an arbitrary finite family of
    object and output sockets. Each choice has its own object and output. -/
def Step.ofPorts {read : K → Option Mark} {input : K} {arity : Nat}
    (argument output : Fin arity → K) (ops : Fin arity → CopyOp)
    (objects : ∀ i, read (argument i) = some (ops i).argument)
    (sockets : ∀ i, read (output i) = (read input).map (ops i).apply)
    (i : Fin arity) : Step read input (output i) (ops i) :=
  ⟨argument i, objects i, sockets i⟩

/-- The output key of one rewrite is the input key of the next. Thus the
    intervening request cannot be replaced with an unrelated observation. -/
inductive Chain (read : K → Option Mark) : K → K → List CopyOp → Type u where
  | nil : Chain read a a []
  | cons : Step read a b op → Chain read b c rest → Chain read a c (op :: rest)
  | wait : read a = read b → Chain read b c ops → Chain read a c ops

variable {read : K → Option Mark}

def Chain.append : Chain read a b xs → Chain read b c ys → Chain read a c (xs ++ ys)
  | .nil, second => second
  | .cons edge tail, second => .cons edge (tail.append second)
  | .wait stays tail, second => .wait stays (tail.append second)

/-- Every finite chain computes its observable endpoint from the first
    observed request and the ordered marks at the selected object sockets. -/
theorem Chain.end_read (chain : Chain read a b objects) {seed : Mark}
    (start : read a = some seed) : read b = some (follow seed objects) := by
  induction chain generalizing seed with
  | nil => exact start
  | cons edge _ ih =>
    exact ih (by rw [edge.output_read, start]; rfl)
  | wait stays _ ih => exact ih (stays.symm.trans start)

/-- A cut anywhere in the list exposes the *same key* to both pieces.
    In particular, a successful starting read determines the actual
    intermediate residual by applying end_read to the first piece. -/
theorem Chain.split (chain : Chain read a c ops) (cut : ops = xs ++ ys) :
    ∃ b, Nonempty (Chain read a b xs) ∧ Nonempty (Chain read b c ys) := by
  induction chain generalizing xs ys with
  | nil =>
    cases xs with
    | nil => cases cut; exact ⟨_, ⟨.nil⟩, ⟨.nil⟩⟩
    | cons => contradiction
  | wait stays _ ih =>
    obtain ⟨b, ⟨pre⟩, post⟩ := ih cut
    exact ⟨b, ⟨.wait stays pre⟩, post⟩
  | cons edge tail ih =>
    cases xs with
    | nil => cases cut; exact ⟨_, ⟨.nil⟩, ⟨.cons edge tail⟩⟩
    | cons op rest =>
      obtain ⟨rfl, eq⟩ := List.cons.inj cut
      obtain ⟨b, ⟨pre⟩, post⟩ := ih eq
      exact ⟨b, ⟨.cons edge pre⟩, post⟩

/-- Independent histories may use different physical allocations, different
    source addresses and even distinct key types. Alignment requires the
    same initial request and the same sequence of selected object marks. -/
theorem aligned {L : Type v} {read' : L → Option Mark} {a' b' : L}
    (left : Chain read a b objects) (right : Chain read' a' b' objects)
    {seed : Mark} (start : read a = some seed) (start' : read' a' = some seed) :
    read b = read' b' :=
  (left.end_read start).trans (right.end_read start').symm

end S8S10.PortOrigin.FiniteFanChain
