import Lamping.Lamping.ReadbackFramedPaths
import Lamping.Lamping.RootObservationCoverage
import Lamping.Lamping.InitialTransparency

namespace S8S10.PortOrigin.NativeFanRelabelling

open Lamping Lamping.Graph Lamping.AG

/-- Insert the supplied root datum under all the constructors of a level. -/
private def insert (seed : Level) : Level → Level
  | .empty => seed
  | .o x => .o (insert seed x)
  | .star x => .star (insert seed x)
  | .pair x y => .pair (insert seed x) (insert seed y)

private def height : Level → Nat
  | .empty => 0
  | .o x | .star x => height x + 1
  | .pair x y => max (height x) (height y) + 1

private theorem insert_height (seed x : Level) : height (insert seed x) = height x + height seed := by
  induction x <;> simp_all [insert,height] <;> omega

private theorem insert_injective (seed : Level) : Function.Injective (insert seed) := by
  intro x
  induction x with
  | empty =>
    intro y eq
    have h := congrArg height eq
    rw [insert_height,insert_height] at h
    cases y <;> simp_all [height]
  | o x ih =>
    intro y eq
    cases y with
    | empty => have h := congrArg height eq; rw [insert_height,insert_height] at h; simp [height] at h
    | o z => exact congrArg Level.o (ih (Level.o.inj eq))
    | star z | pair z w => cases eq
  | star x ih =>
    intro y eq
    cases y with
    | empty => have h := congrArg height eq; rw [insert_height,insert_height] at h; simp [height] at h
    | star z => exact congrArg Level.star (ih (Level.star.inj eq))
    | o z | pair z w => cases eq
  | pair x y ih jh =>
    intro z eq
    have h := congrArg height eq
    rw [insert_height,insert_height] at h
    cases z <;> simp only [height,insert,Level.pair.injEq] at * <;>
      first | exact ⟨ih eq.1,jh eq.2⟩ | exact congrArg₂ Level.pair (ih eq.1) (jh eq.2) | contradiction | omega

/-- Change the input independently at each fan index. The offset accounts for
    `Context.replace` when its argument is a tail of the complete context. -/
def change (seed : Context) (offset : Nat) (old : Context) : Context where
  get k := insert (seed.get (offset + k)) (old.get k)
  finite := by
    obtain ⟨l,hl⟩ := old.finite
    obtain ⟨s,hs⟩ := seed.finite
    exact ⟨max l s,fun k bound => by simp [hl k (by omega),hs (offset+k) (by omega),insert]⟩

@[simp] theorem change_empty (seed : Context) : change seed 0 Context.empty = seed := by
  ext k
  simp [change,insert]

private theorem change_replace (seed : Context) (offset : Nat) (a b : Context) (i : Nat) :
    change seed offset (a.replace i b) = (change seed offset a).replace i (change seed (offset+i) b) := by
  ext k
  by_cases h : k < i
  · simp [change,Context.replace,h]
  · simp [change,Context.replace,h,show offset+i+(k-i) = offset+k by omega]

private theorem change_cons (seed : Context) (offset : Nat) (b : Context) (x : Level) :
    change seed offset (b.cons x) =
      (change seed (offset+1) b).cons (insert (seed.get offset) x) := by
  ext k
  cases k <;> simp [change,Context.cons,Nat.add_comm,Nat.add_left_comm]

theorem shell_iff (seed : Context) (w : Nat) (a b : Context) :
    Context.SameShell w (change seed 0 a) (change seed 0 b) ↔ Context.SameShell w a b :=
  ⟨fun h k lt => insert_injective _ (h k lt),fun h k lt => congrArg (insert _) (h k lt)⟩

variable {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
variable {g : Net signature N B W} {root : B}

/-- Native syntax, fans, garbage and transparent wire vertices exhaust the
    port translation. Levels on all of these nodes may be chosen independently. -/
def FanControls (g : Net signature N B W) : Prop :=
  ∀ n, (g.label n).sort ≠ .op .cro ∧ (g.label n).sort ≠ .op .bra

private theorem passage (seed : Context) (h : Passage i kind p q a b)
    (cro : kind ≠ .op .cro) (bra : kind ≠ .op .bra) :
    Passage i kind p q (change seed 0 a) (change seed 0 b) := by
  cases h with
  | fanO => simp only [change_replace,change_cons,insert]; exact .fanO ..
  | fanStar => simp only [change_replace,change_cons,insert]; exact .fanStar ..
  | cro | bra => contradiction
  | appFun => exact .appFun _
  | appArg => exact .appArg _
  | lamBody => exact .lamBody _

private theorem labelled_turn (native : FanControls g) (seed : Context) (turn : LabelledTurn g x y a b) :
    LabelledTurn g x y (change seed 0 a) (change seed 0 b) := by
  cases turn with
  | transparent => exact .transparent ..
  | node n p q rule =>
    apply LabelledTurn.node
    cases rule with
    | direct h => exact .direct (passage seed h (native n).1 (native n).2)
    | inverse h => exact .inverse (passage seed h (native n).1 (native n).2)

theorem labelling (native : FanControls g) (seed : Context) (labels : Labelling g es a b) :
    Labelling g es (change seed 0 a) (change seed 0 b) := by
  induction labels with
  | single => exact .single _ _
  | cons turn _ ih => exact .cons (labelled_turn native seed turn) ih

theorem arbitrary_input (native : FanControls g) (labels : Labelling g es Context.empty b) (a : Context) :
    Labelling g es a (change a 0 b) := by simpa only [change_empty] using labelling native a labels

/-- A suffix witnessed under any input is valid at the empty input on the
    same path. The fan words can be cancelled even at a positive lambda width. -/
theorem empty_seam (native : FanControls g) (binding : BindingLoop g loop seam final)
    (ctx : Port (g.label binding.binder).sort) (last : pre.getLast? = some (g.wire (.inl ⟨binding.binder,ctx⟩)))
    (before : Labelling g pre old seam) (whole : Labelling g (pre ++ loop) Context.empty output) :
    ∃ middle, Labelling g pre Context.empty middle ∧ Labelling g loop middle output ∧
      Context.SameShell (g.label binding.binder).index middle output := by
  obtain ⟨middle,next,left,right,turn⟩ := whole.split_seam pre loop _ _ last binding.start
  rw [Pairing.involutive] at turn
  have same : middle = next := by
    cases turn with
    | node _ _ _ tr => simpa only [binding.isLam,ProperContextInvariant] using tr.proper_context
  subst next
  have seamEq := (arbitrary_input native left old).output_unique before
  have finalEq := ((seamEq ▸ labelling native old right : Labelling g loop seam (change old 0 output))).output_unique binding.proper
  exact ⟨middle,left,right,(shell_iff old ..).mp (by rw [seamEq,finalEq]; exact binding.shell)⟩

private theorem body_word {kind : Kind} (body : Port kind) (sort : kind = .op .lam) (role : HEq body lamBody) :
    (match kind,body with
    | .op .app,.inl () => [Lambda.Step.fn] | .op .app,.inr true => [.arg]
    | .op .lam,.inr true => [.body] | _,_ => []) = [.body] := by
  subst kind
  cases eq_of_heq role
  rfl

private theorem last_nonempty {α : Type} (pre : List α) (loop : List α) (non : loop ≠ []) :
    (pre ++ loop).getLast? = loop.getLast? := by
  rw [List.getLast?_append]
  cases h : loop.getLast? with
  | none => exact (non (List.getLast?_eq_none_iff.mp h)).elim
  | some => rfl

theorem same_binder {n : N} {bind : Port (g.label n).sort} (binding : BindingLoop g loop seam final)
    (finish : (pre ++ loop).getLast? = some (g.wire (.inl ⟨n,bind⟩))) : binding.binder = n := by
  rw [last_nonempty pre loop binding.proper.nonempty,binding.finish] at finish
  have eq := congrArg g.wire.mate (Option.some.inj finish)
  simp only [Pairing.involutive] at eq
  exact congrArg Sigma.fst (Sum.inl.inj eq)

open Lamping.AG.Readback

variable [DecidableEq N] [DecidableEq B] [DecidableEq W]

/-- The machine tests exactly the lexical suffixes of this empty-input
    traversal, including alternatives originally labelled under another input. -/
theorem suffix_candidate (native : FanControls g) (framed : FramedPath g root [] path output frames)
    (arrival : NodePort signature N g.label) (finish : path.getLast? = some (g.wire (.inl arrival)))
    (suffix : BindingSuffix g path k) : k ∈ binderCandidates g frames arrival.1 path output := by
  obtain ⟨pre,loop,old,seam,final,binding,ctx,split,_,last,left,index⟩ := suffix
  have whole : Labelling g (pre ++ loop) Context.empty (Context.ofList output) := split ▸ framed.labels
  obtain ⟨middle,prefixLabels,_,shell⟩ := empty_seam native binding ctx last left whole
  have sameNode := same_binder binding (pre := pre) (split ▸ finish)
  obtain ⟨tail,loopEq⟩ := List.head?_eq_some_iff.mp binding.start
  have split' := split.trans (congrArg (pre ++ ·) loopEq)
  obtain ⟨frame,distance,atFrame,stem,dep⟩ := FramedPath.body_frame_exists g framed pre _ tail split'
    (body_word binding.body binding.isLam binding.body_role)
  obtain ⟨ix,_,_,_,_,_,atNode,_,saved⟩ := FramedPath.frame_origin g framed frame (List.mem_of_getElem? atFrame)
  have node : frame.node = binding.binder := congrArg Sigma.fst (Sum.inl.inj (atNode.symm.trans dep))
  rw [stem] at saved
  have mid := saved.output_unique prefixLabels
  obtain ⟨tail',cut,depth⟩ := FramedPath.frame_cut g framed frame distance atFrame
  rw [stem,dep] at cut
  rw [dep] at depth
  have tails := (List.cons.inj (List.append_cancel_left (cut.symm.trans split'))).2
  have d : k = distance := by rw [index,loopEq,← tails,depth]
  rw [d]
  apply (mem_binderCandidates frames arrival.1 path output distance).mpr
  exact ⟨frame,List.mk_mem_zipIdx_iff_getElem?.mpr atFrame,node.trans sameNode,
    by rw [ix,node,mid]; exact shell,tail,by rw [stem,dep]; exact split'⟩

end S8S10.PortOrigin.NativeFanRelabelling
