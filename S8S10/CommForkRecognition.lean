import S8S10.CommForkWalk

namespace S8S10.PortOrigin.CommForkRecognition

open Source (Addr)
open SocketCausality (Tree)
open ProducerBindingTransport (Key)
open CommForkWalk (Spine)

structure Site where
  object : Addr
  caller : Addr
  divider : Addr
  spine : Spine
  deriving DecidableEq, Repr

def Site.key (a : Site) := CommForkWalk.key a.object a.caller a.divider a.spine

private def parse (obj : Addr) : Tree → Addr → Option (Addr × Addr × Spine)
  | .input _,_ => none
  | .output a slot l r,end_ => do
    if a == actionOf .lam .dupNeg false then
      guard (slot == 2 && l == .input (.lambda obj))
      let .input (.fork caller divider) := r | none
      return (caller,divider,.start end_)
    else
      guard (a == actionOf .dupPos .dupNeg false && (slot == 2 || slot == 3))
      let .input (.fork parent div) := r | none
      guard (parent == obj)
      let (caller,divider,s) ← parse obj l div
      return (caller,divider,.next s (slot == 3) end_)

private theorem parse_pos (obj caller d : Addr) (s : Spine) :
    parse obj (CommForkWalk.pos obj caller d s) s.divider = some (caller,d,s) := by
  induction s with
  | start => simp [CommForkWalk.pos,Spine.divider,parse,guard]
  | next p side d' ih =>
    have ne : (actionOf .dupPos .dupNeg false == actionOf .lam .dupNeg false) = false := by decide
    simp only [Spine.divider] at ih
    cases side <;> simp [CommForkWalk.pos,CommForkWalk.neg,CommResidualPorts.out,parse,Spine.divider,ne,ih,guard]

/-- Recover the lexical anchors and all previous COMM slots from a pair of
    principal producer names. No allocation identifiers are part of the result. -/
def site (k : Key) : Option Site := do
  let .input (.fork obj d) := k.2 | none
  let (caller,divider,s) ← parse obj k.1 d
  let found : Site := ⟨obj,caller,divider,s⟩
  guard (found.key == k)
  return found

theorem named (a : Site) : site a.key = some a := by
  cases a with | mk obj c d s =>
    simp [site,Site.key,CommForkWalk.key,CommForkWalk.neg,parse_pos,guard]

theorem key_of (h : site k = some a) : a.key = k := by
  unfold site at h
  split at h <;> try contradiction
  obtain ⟨⟨c,d,s⟩,_,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,test,last⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj last
  unfold guard at test; split at test <;> first | exact beq_iff_eq.mp (by assumption) | contradiction

def Site.cut (a : Site) : Addr := a.caller.dropLast
def Site.inner (a : Site) : Addr := a.object.drop (a.cut.length+1)

/-- The compiler and source term supply all the inputs to the single beta
    event. Gates concern syntax, names and input wires only. -/
structure Exposed (g : Net Tag) (t : Term) (a : Site) : Prop where
  input : Readback.graphInput? (graphOf g) = some t
  fn : a.caller = a.cut ++ [.fn]
  arg : a.object = FirstForkBinding.object a.cut a.inner
  syntax_ : ∃ body actual payload, Source.subtermAt t a.cut = some (.app (.lam body) actual) ∧
    Source.subtermAt actual a.inner = some (.lam payload)
  callerNode : ∃ id : Nat, SocketCausality.resolve g (.fork a.caller a.divider) = some (id,.dupNeg)
  path : CommForkWalk.linked g a.object a.spine = true

/-- This predicate is computable on a finite input and producer prefix. -/
def check (g : Net Tag) (t : Term) (a : Site) : Bool := Id.run do
  if Readback.graphInput? (graphOf g) != some t then return false
  if a.caller != a.cut ++ [.fn] || a.object != FirstForkBinding.object a.cut a.inner then return false
  let some (.app (.lam _) actual) := Source.subtermAt t a.cut | return false
  let some (.lam _) := Source.subtermAt actual a.inner | return false
  let some (_, .dupNeg) := SocketCausality.resolve g (.fork a.caller a.divider) | return false
  return CommForkWalk.linked g a.object a.spine

theorem check_iff : check g t a = true ↔ Exposed g t a := by
  constructor
  · intro h
    unfold check at h
    dsimp at h
    split at h <;> try contradiction
    rename_i inp
    split at h <;> try contradiction
    rename_i tags
    split at h <;> try contradiction
    rename_i body actual redex
    split at h <;> try contradiction
    rename_i payload lam
    split at h <;> try contradiction
    rename_i id res
    simp at inp tags
    exact ⟨inp,tags.1,by simpa [FirstForkBinding.object] using tags.2,⟨body,actual,payload,redex,lam⟩,⟨id,res⟩,h⟩
  · rintro ⟨inp,fn_,arg,⟨b,v,p,red,la⟩,⟨id,nd⟩,ok⟩
    have cc : (a.caller != a.cut ++ [.fn]) = false := by rw [fn_]; simp
    have oc : (a.object != FirstForkBinding.object a.cut a.inner) = false := by rw [arg]; simp
    simp only [check,inp,bne_self_eq_false,cc,oc,Bool.false_or,Bool.false_eq_true,↓reduceIte,
      red,la,nd,ok,Id.run,Bind.bind,Pure.pure]

end S8S10.PortOrigin.CommForkRecognition
