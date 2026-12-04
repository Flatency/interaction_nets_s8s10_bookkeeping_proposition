import S8S10.FrozenSocketOrigins

namespace S8S10.PortOrigin.BodyReturnPorts

open Source (Addr subtermAt)
open Development (Mark)
open CopyScopeHistory (Pins)
open FrozenSocketOrigins (Origin locate reqMarks)

/-- All variable leaves, relative to the root of a syntactic body.
    Under a lambda, a nested binder still has its ordinary de Bruijn index. -/
def leaves : Term → List Addr
  | .var _ => [[]]
  | .lam b => (leaves b).map (.body :: ·)
  | .app f a => (leaves f).map (.fn :: ·) ++ (leaves a).map (.arg :: ·)

theorem mem_leaves (body : Term) (p : Addr) :
    p ∈ leaves body ↔ ∃ k, subtermAt body p = some (.var k) := by
  induction body generalizing p with
  | var k => cases p with
    | nil => simp [leaves,subtermAt]
    | cons dir rest => cases dir <;> simp [leaves,subtermAt]
  | lam b ih => cases p with
    | nil => simp [leaves,subtermAt]
    | cons dir rest => cases dir <;> simp [leaves,subtermAt,ih]
  | app f a hf ha => cases p with
    | nil => simp [leaves,subtermAt]
    | cons dir rest => cases dir <;> simp [leaves,subtermAt,hf,ha]

def singleBinder (body : Term) : Bool :=
  (leaves body).all fun p => subtermAt body p == some (.var (p.count .body))

/-- Every variable represented at this socket has this owner. In
    particular a locally shadowed variable rejects this interpretation. -/
theorem owner_of_leaf (owns : singleBinder body = true) (atLam : subtermAt t owner = some (.lam body))
    (use : subtermAt body p = some (.var n)) : Source.binderAt t (owner ++ .body :: p) = some owner :=
  Source.binderAt_of_body_index atLam (beq_iff_eq.mp (List.all_eq_true.mp owns p ((mem_leaves ..).mpr ⟨n,use⟩)))

def leafMark (binder : Mark) (p : Addr) : Mark := ⟨binder.origin ++ .body :: p,binder.copies⟩

def pinsFor (r c : SourceSocketPins.Request) (binder : Mark) (body : Term) : Pins :=
  let vs := (leaves body).map (leafMark binder)
  let col (b : Bool) := (c.uses.get b).flatMap fun x => vs.map (x,·)
  ⟨r.caller,binder,r.uses,⟨col false,col true⟩⟩

/-- Both directions matter: no source leaf of this body, or arm of the
    negative request, can be silently omitted from the negative socket. -/
theorem variable_iff (r c : SourceSocketPins.Request) (owner : Mark) (body : Term) (j : Bool) (m x : Mark) :
    (m,x) ∈ (pinsFor r c owner body).variables.get j ↔
      m ∈ c.uses.get j ∧ ∃ p n, subtermAt body p = some (.var n) ∧ x = leafMark owner p := by
  cases j <;> simp [pinsFor,Branches.get,List.mem_flatMap,List.mem_map,mem_leaves,eq_comm, and_left_comm,and_comm,
    and_assoc,exists_and_left]

/-- Verify the original APP return/body wire, the two dynamic object
    addresses, the moving request owners, and the entire lexical domain.
    The two branch lists are not compared. -/
def infer (t : Term) (g : Net Tag) (pos neg : Origin) : Option Pins := do
  let .front (.node .app ap) 1 q := pos | none
  let .front (.node .lam lh) 1 v := neg | none
  let [app] := ap.marks | none
  let [owner] := lh.marks | none
  guard (app == (⟨owner.origin ++ [.body],owner.copies⟩ : Mark))
  let (a,.app) ← SocketCausality.resolve g (.application app.origin) | none
  let (l,.lam) ← SocketCausality.resolve g (.lambda owner.origin) | none
  guard (g.HasWire (.port a 2) (.port l 2))
  let some (.lam body) := subtermAt t owner.origin | none
  let .app _ _ := body | none
  guard (singleBinder body)
  let row ← reqMarks q
  let col ← reqMarks v
  guard (row.caller == col.caller)
  return pinsFor row col owner body

def fromKey (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) : Option Pins := do
  infer t g (← locate g k.1) (← locate g k.2)

def pins (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) : Option Pins :=
  FrozenSocketOrigins.pins t g k <|> fromKey t g k

end S8S10.PortOrigin.BodyReturnPorts
