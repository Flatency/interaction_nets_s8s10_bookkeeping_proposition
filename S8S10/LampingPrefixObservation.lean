import S8S10.LampingJoinedPorts

namespace S8S10.PortOrigin.LampingPrefixObservation

open Lamping
open Source (Addr)
open Development (Marked Mark)
open LampingProjection (encode direction address familyAt)
open LampingJoinedPorts (events table ReadsAt Window)
open FiniteSourceHistory (initial run)

abbrev Cells (α : Type) := Bool → Bool → Option (List α)

/-- Visit selected redexes inside-out. A selected application fires after
    its selected descendants, so its descendants are each visited once. -/
def script : Lambda.Marked → List Lambda.Path
  | .var _ => []
  | .lam b => (script b).map (.body :: ·)
  | .app _ f a => (script f).map (.fn :: ·) ++ (script a).map (.arg :: ·)
  | .red _ b a => (script b).map (.fn :: .body :: ·) ++ ((script a).map (.arg :: ·) ++ [[]])

private theorem liftScript {wrap : Lambda.Marked → Lambda.Marked} {atPath : Lambda.Path → Lambda.Path} (h : Lambda.Marked.RelativeHistory ps m n)
    (lift : ∀ {p s u}, Lambda.Marked.StepAt p s u → Lambda.Marked.StepAt (atPath p) (wrap s) (wrap u)) :
    Lambda.Marked.RelativeHistory (ps.map atPath) (wrap m) (wrap n) := by
  induction h with
  | nil => exact .nil _
  | cons head _ ih => exact .cons (lift head) ih

theorem script_valid (m : Lambda.Marked) : Lambda.Marked.RelativeHistory (script m) m m.dev := by
  induction m with
  | var => exact .nil _
  | lam b ih => exact liftScript ih (fun h => .lam h)
  | app _ f a hf ha => exact (liftScript hf (fun h => .appL h)).append (liftScript ha (fun h => .appR h))
  | red _ b a hb ha =>
    exact (liftScript hb (fun h => .redL h)).append ((liftScript ha (fun h => .redR h)).append (.cons (.root ..) (.nil _)))

def insideOut (h : Lambda.ParallelStep F m n) : Lambda.ParallelStep F m n :=
  let selected := Lambda.Marked.mark F m
  ⟨script selected,selected.dev,(Lambda.Marked.completeOld_iff ..).mpr ⟨script_valid _,Lambda.Marked.normal_dev _⟩,
    ((LampingProjection.developSelection F m).endpoint h)⟩

/-- Contract the port's member, finish its family, then the opposite
    family. The member has already fired in the caller's marked snapshot. -/
def tail (mid : Lambda.Term) (p : Lambda.Path) (u : Lambda.Term) (F G : List Lambda.Path) : List Addr :=
  let first := (Lambda.Marked.mark [p] mid).dev
  let whole := (Lambda.Marked.mark F mid).dev
  ((script (Lambda.Marked.mark (Lambda.Marked.setResidualPositions F first) u) ++
    script (Lambda.Marked.mark (Lambda.Marked.setResidualPositions G whole) whole.erase)).map address)

structure Stage where
  before : Marked
  left : Marked
  right : Marked
  leftTail : List Addr
  rightTail : List Addr

/-- Read the common lambda term after both port-selected families. The
    two marked residual histories are run separately. -/
def Stage.endpoint (st : Stage) : Option Term := do
  let a ← run (initial st.left.erase) st.leftTail
  let b ← run (initial st.right.erase) st.rightTail
  guard (a.erase == b.erase)
  return a.erase

theorem window_endpoint {hp : Lambda.BetaAt mid p (encode u.erase)} {hq : Lambda.BetaAt mid q (encode z.erase)}
    (w : Window src hp hq F G dst) :
    let st := Stage.mk s u z (tail mid p (encode u.erase) F G) (tail mid q (encode z.erase) G F)
    ∃ v, st.endpoint = some v ∧ encode v = dst := by
  let l := (Lambda.ParallelHistory.single (insideOut w.leftRest)).append (.single (insideOut w.afterLeft))
  let r := (Lambda.ParallelHistory.single (insideOut w.rightRest)).append (.single (insideOut w.afterRight))
  obtain ⟨a,ra,ea⟩ := LampingProjection.replay_history l.derivation.valid (congrArg encode (FiniteSourceHistory.initial_erase u.erase))
  obtain ⟨b,rb,eb⟩ := LampingProjection.replay_history r.derivation.valid (congrArg encode (FiniteSourceHistory.initial_erase z.erase))
  simp only [l,r,Lambda.ParallelHistory.derivation_append,Lambda.ParallelHistory.single_derivation,Lambda.Derivation.append] at ra rb
  change run (initial u.erase) (tail mid p (encode u.erase) F G) = some a at ra
  change run (initial z.erase) (tail mid q (encode z.erase) G F) = some b at rb
  exact ⟨a.erase,by simp [Stage.endpoint,ra,rb,LampingProjection.encode_injective (eb.trans ea.symm),guard],ea⟩

def stageAt (t : Term) (g : Net Tag) (key : ProducerBindingTransport.Key) (moves : List Lambda.Path)
    (s : Marked) : Option Stage := do
  let ((p,u),(q,z)) ← events g s key
  let F ← familyAt (encode t) moves (p.map direction)
  let G ← familyAt (encode t) moves (q.map direction)
  let mid := encode s.erase
  return ⟨s,u,z,tail mid (p.map direction) (encode u.erase) F G,tail mid (q.map direction) (encode z.erase) G F⟩

/-- Replay the source script, then look up both families relative to the original input. -/
def stage (t : Term) (g : Net Tag) (key : ProducerBindingTransport.Key) (moves : List Lambda.Path) : Option Stage := do
  stageAt t g key moves (← run (initial t) (moves.map address))

def Stage.cells (st : Stage) (g : Net Tag) (key : ProducerBindingTransport.Key) : Cells (Addr × Addr) :=
  table g st.before key st.leftTail st.rightTail

/-- Each side records the variable and binder as marked occurrences in
    its own post-substitution term, before the residual developments. -/
abbrev Parents := (Mark × Mark) × (Mark × Mark)

def parentCells (u z : Marked) (xs ys : List Addr) (cells : Cells (Addr × Addr)) : Cells Parents := fun i j => do
  let edges ← cells i j
  edges.mapM fun (v,b) => do
    let (lv,lb) ← LampingResidualOrigins.wire u xs v b
    let (rv,rb) ← LampingResidualOrigins.wire z ys v b
    return ((lv.2,lb.2),(rv.2,rb.2))

def Stage.parents (st : Stage) (g : Net Tag) (key : ProducerBindingTransport.Key) : Cells Parents :=
  parentCells st.left st.right st.leftTail st.rightTail (st.cells g key)

def observe (t : Term) (g : Net Tag) (key : ProducerBindingTransport.Key) (moves : List Lambda.Path) :=
  (stage t g key moves).map (fun st => st.cells g key)

private theorem snapshot {past : Lambda.ParallelHistory (encode t) mid}
    (ran : run (initial t) (past.derivation.paths.map address) = some s) : encode s.erase = mid := by
  obtain ⟨_,r,e⟩ := LampingProjection.replay_history past.derivation.valid (congrArg encode (FiniteSourceHistory.initial_erase t))
  cases Option.some.inj (ran.symm.trans r)
  exact e

/-- Both kinds of observation are independent of the chosen realizations.
    The earlier marked endpoints, including their full copy words, are
    recovered using Flatency's permutation theorem for labelled histories. -/
theorem window_observations (found : events g s key = some ((p,u),(q,z)))
    {hp : Lambda.BetaAt mid (p.map direction) (encode u.erase)} {hq : Lambda.BetaAt mid (q.map direction) (encode z.erase)}
    (w : Window src hp hq F G dst) :
    let xs := w.left.derivation.paths.map address
    let ys := w.right.derivation.paths.map address
    let st := Stage.mk s u z (tail mid (p.map direction) (encode u.erase) F G) (tail mid (q.map direction) (encode z.erase) G F)
    table g s key xs ys = st.cells g key ∧
      parentCells u z xs ys (table g s key xs ys) = st.parents g key := by
  have lp := Lambda.PermEq.comp (.development w.leftRest (insideOut w.leftRest)) (.development w.afterLeft (insideOut w.afterLeft))
  have rp := Lambda.PermEq.comp (.development w.rightRest (insideOut w.rightRest)) (.development w.afterRight (insideOut w.afterRight))
  have eq := LampingJoinedPorts.permutation found lp rp
  have left := LampingResidualOrigins.wire_permutation lp
  have right := LampingResidualOrigins.wire_permutation rp
  dsimp only
  have pathsL : ((Lambda.ParallelHistory.single (insideOut w.leftRest)).append (.single (insideOut w.afterLeft))).derivation.paths.map address =
      tail mid (p.map direction) (encode u.erase) F G := by simp only [Lambda.ParallelHistory.derivation_append,Lambda.ParallelHistory.single_derivation,Lambda.Derivation.append]; rfl
  have pathsR : ((Lambda.ParallelHistory.single (insideOut w.rightRest)).append (.single (insideOut w.afterRight))).derivation.paths.map address =
      tail mid (q.map direction) (encode z.erase) G F := by simp only [Lambda.ParallelHistory.derivation_append,Lambda.ParallelHistory.single_derivation,Lambda.Derivation.append]; rfl
  rw [pathsL,pathsR] at eq
  rw [pathsL] at left
  rw [pathsR] at right
  refine ⟨eq,?_⟩
  funext i j
  simp only [LampingJoinedPorts.Window.left,LampingJoinedPorts.Window.right,Stage.parents,Stage.cells,parentCells,eq,left,right]

theorem of_reads {past : Lambda.ParallelHistory (encode t) mid} (read : ReadsAt past g s key cells) :
    observe t g key past.derivation.paths = some cells := by
  obtain ⟨ran,p,u,q,z,found,hp,hq,F,G,dst,cf,cg,w,_,_,rfl⟩ := read
  simp [observe,stage,stageAt,ran,found,cf,cg,Stage.cells,snapshot ran]
  exact (window_observations found w).1.symm

/-- Exact executable characterization on every finite complete prefix,
    with no source normal-form premise and no graph or patch supplied. -/
theorem observe_iff (ct : t.Closed) {past : Lambda.ParallelHistory (encode t) mid} (whole : Lambda.CompleteDerivation past) :
    observe t g key past.derivation.paths = some cells ↔ ∃ s, ReadsAt past g s key cells := by
  constructor
  · intro ok
    obtain ⟨s,ran,reads⟩ := LampingJoinedPorts.reference_table ct whole
    cases found : events g s key with
    | none => simp [observe,stage,stageAt,ran,found] at ok
    | some pair =>
      obtain ⟨other,read,_⟩ := reads (Option.isSome_iff_exists.mpr ⟨_,found⟩)
      cases Option.some.inj ((of_reads read).symm.trans ok)
      exact ⟨s,read⟩
  · rintro ⟨s,read⟩
    exact of_reads read

/-- A native contact may be exposed at any finite complete source prefix.
    Coordinates describe that observation's endpoint. Parents refer to the
    two marked states just after the selected source contractions. -/
def AtContact (t : Term) (r : RefState) (p n : Nat) (coords : Cells (Addr × Addr)) (origins : Cells Parents) : Prop :=
  ∃ key, ProducerBindingTransport.key r p n = some key ∧
    ∃ (mid : Lambda.Term) (past : Lambda.ParallelHistory (encode t) mid) (st : Stage),
      Lambda.CompleteDerivation past ∧ stage t r.initialNet key past.derivation.paths = some st ∧
      st.cells r.initialNet key = coords ∧ st.parents r.initialNet key = origins

/-- A sufficient test for a forced patch. Require a witness and check
    every admissible finite source observation of the native contact. -/
def Forces (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  (∃ xs marks, AtContact t r p n xs marks) ∧
    ∀ xs marks, AtContact t r p n xs marks → BindingChoice.select xs = some d

theorem Forces.unique (left : Forces t r p n a) (right : Forces t r p n b) : a = b := by
  obtain ⟨xs,marks,seen⟩ := left.1
  exact Option.some.inj ((left.2 xs marks seen).symm.trans (right.2 xs marks seen))

theorem AtContact.reference (ct : t.Closed) (h : AtContact t r p n coords origins) :
    ∃ key, ProducerBindingTransport.key r p n = some key ∧
      ∃ (mid : Lambda.Term) (past : Lambda.ParallelHistory (encode t) mid), ∃ s, Lambda.CompleteDerivation past ∧
        ReadsAt past r.initialNet s key coords := by
  obtain ⟨key,named,mid,past,st,whole,found,rfl,_⟩ := h
  obtain ⟨s,read⟩ := (observe_iff (g := r.initialNet) (key := key) ct whole).mp
    (show observe t r.initialNet key past.derivation.paths = some (st.cells r.initialNet key) by simp [observe,found])
  exact ⟨key,named,mid,past,s,whole,read⟩

theorem stage_inputs (hit : stage t g key moves = some st) :
    run (initial t) (moves.map address) = some st.before ∧ ∃ p q,
      events g st.before key = some ((p,st.left),(q,st.right)) := by
  obtain ⟨s,ran,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨⟨p,u⟩,⟨q,z⟩⟩,ev,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨ran,p,q,ev⟩

end S8S10.PortOrigin.LampingPrefixObservation
