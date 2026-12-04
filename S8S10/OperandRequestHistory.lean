import S8S10.ForkChildWindow

namespace S8S10.PortOrigin.OperandRequestHistory

open Source (Addr)
open SocketCausality (Tree atNode feasible physical)
open DynamicBinderAncestry (commOut lappOut lamOut)
open GroupedRequestOrigins (Label)

structure Origin where
  lambda : Addr
  owner : Addr
  divider : Addr
  deriving DecidableEq

private def seedName : Tree → Tree → Option Origin
  | .input (.lambda l), .input (.fork o d) => some ⟨l,o,d⟩
  | _,_ => none

private theorem seeds (h : seedName x y = some a) :
    x = .input (.lambda a.lambda) ∧ y = .input (.fork a.owner a.divider) := by
  unfold seedName at h
  split at h <;> cases h
  exact ⟨rfl,rfl⟩

/-- A positive column inherits its request through COMM. A negative operand
    or function output inherits its request through LAPP duplication. Both
    searches stop at the corresponding output of the initial lambda spread. -/
def origin (positive : Bool) : Tree → Option Origin
  | .input _ => none
  | .output a slot x y =>
    if a = actionOf .lam .dupNeg false ∧ slot = (if positive then 2 else 3) then
      seedName x y
    else if slot = 2 ∨ slot = 3 then
      if positive then
        if a = actionOf .dupPos .dupNeg false then origin true x else none
      else
        if a = actionOf .lapp .dupNeg false then origin false y else none
    else none

private theorem comm_record (g : Net Tag) (seed : FrontCopyReplay.Labels) (x y : Tree) (b : Bool) :
    (physical g seed (commOut (2+b.toNat) x y)).bind Label.request = (physical g seed x).bind Label.request :=
  ForkChildWindow.request_along g seed x [(b,y)]

private theorem lapp_record (g : Net Tag) (seed : FrontCopyReplay.Labels) (x y : Tree) (b : Bool) :
    (physical g seed (lappOut (2+b.toNat) x y)).bind Label.request = (physical g seed y).bind Label.request := by
  simp only [lappOut,physical]
  generalize physical g seed x = p
  generalize physical g seed y = n
  cases n with
  | none => cases b <;> rfl
  | some l => cases l <;> cases b <;> rfl

private abbrev initialFork (a : Origin) : Tree := .input (.fork a.owner a.divider)

private theorem inherits (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (read : origin side tree = some a) (typed : feasible r.initialNet tree tag = true) :
    feasible r.initialNet (initialFork a) .dupNeg = true ∧
    (physical r.initialNet (FrontCopySeed.seed r) tree).bind Label.request =
      (physical r.initialNet (FrontCopySeed.seed r) (initialFork a)).bind Label.request ∧
    ∀ b, SocketCausality.groups r.initialNet tree b = SocketCausality.groups r.initialNet (initialFork a) b := by
  induction tree generalizing side tag with
  | input => contradiction
  | output act slot x y left right =>
    rw [origin] at read
    by_cases atSeed : act = actionOf .lam .dupNeg false ∧ slot = (if side then 2 else 3)
    · rw [if_pos atSeed] at read
      obtain ⟨rfl,rfl⟩ := atSeed
      obtain ⟨rfl,rfl⟩ := seeds read
      obtain ⟨lam,fork⟩ := DynamicBinderAncestry.inputs typed
      have l := SocketCausality.lambda_seed ct pre lam
      obtain ⟨q,rec,_⟩ := SocketCausality.fork_seed ct pre fork
      refine ⟨fork,?_,?_⟩
      · unfold initialFork
        rw [rec,physical,l,rec]
        cases side <;> rfl
      · intro b
        cases side <;> cases b <;> rfl
    · rw [if_neg atSeed] at read
      by_cases slotOk : slot = 2 ∨ slot = 3
      · rw [if_pos slotOk] at read
        cases side with
        | false =>
          simp only [Bool.false_eq_true,if_false] at read
          split at read <;> try contradiction
          rename_i h
          subst act
          obtain ⟨ok,eq,groups⟩ := right read (DynamicBinderAncestry.inputs typed).2
          refine ⟨ok,?_,?_⟩
          · rcases slotOk with rfl | rfl
            · exact (lapp_record _ _ x y false).trans eq
            · exact (lapp_record _ _ x y true).trans eq
          · intro b
            rcases slotOk with rfl | rfl <;> cases b <;> exact groups _
        | true =>
          simp only [if_true] at read
          split at read <;> try contradiction
          rename_i h
          subst act
          obtain ⟨ok,eq,groups⟩ := left read (DynamicBinderAncestry.inputs typed).1
          refine ⟨ok,?_,?_⟩
          · rcases slotOk with rfl | rfl
            · exact (comm_record _ _ x y false).trans eq
            · exact (comm_record _ _ x y true).trans eq
          · intro b
            rcases slotOk with rfl | rfl <;> cases b <;> exact groups _
      · simp [slotOk] at read

/-- Return the candidate source beta address shared by the two producer
    histories. Source substitution and the four lexical cells are checked
    separately at this address. -/
def anchor (r : RefState) (p n : Nat) : Option Addr := do
  let x ← atNode r p .dupPos
  let y ← atNode r n .dupNeg
  let l ← origin true x
  let h ← origin false y
  guard (l == h)
  return l.owner.dropLast

theorem anchor_origins (hit : anchor r p n = some cut) :
    ∃ x y a, atNode r p .dupPos = some x ∧ atNode r n .dupNeg = some y ∧
      origin true x = some a ∧ origin false y = some a ∧ a.owner.dropLast = cut := by
  obtain ⟨x,hx,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,hy,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨l,hl,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨h,hh,hit⟩ := Option.bind_eq_some_iff.mp hit
  have same : l = h := by
    by_cases ne : l = h
    · exact ne
    · obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp hit
      simp [guard,ne] at ok
  subst h
  exact ⟨x,y,l,hx,hy,hl,hh,by simpa [guard] using hit⟩

theorem anchor_physical (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : anchor r p n = some cut) : FrontCopyReplay.oracle r p n = true := by
  obtain ⟨_,_,_,hx,hy,hl,hh,_⟩ := anchor_origins hit
  have ⟨ok,lp,_⟩ := inherits ct pre hl (SocketCausality.feasible_of_extract hx)
  have ⟨_,rp,_⟩ := inherits ct pre hh (SocketCausality.feasible_of_extract hy)
  obtain ⟨q,qrec,_⟩ := SocketCausality.fork_seed ct pre ok
  rw [qrec] at lp rp
  simp [FrontCopyReplay.oracle,GroupedRequestOrigins.decision,SocketCausality.records hx,
    SocketCausality.records hy,lp,rp,Label.request]

/-- Every port which returns a focus carries its own branch of the same
    compiler fork. Equality of present-day port lists is a consequence of
    the two native histories. Lists may contain multiple parameter uses. -/
theorem anchor_uses (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : anchor r p n = some cut) :
    ∃ id d, Compiler.CompiledForks.rootLookup A t id = some d ∧ d.owner.dropLast = cut ∧
      ∀ b s, (PropagatedSocket.socket r p .dupPos b = some s ∨ PropagatedSocket.socket r n .dupNeg b = some s) →
        s.uses = GroupedRequestMachine.absoluteUses d b := by
  obtain ⟨_,_,_,hx,hy,hl,hr,cutAt⟩ := anchor_origins hit
  obtain ⟨ok,_,left⟩ := inherits ct pre hl (SocketCausality.feasible_of_extract hx)
  obtain ⟨_,_,right⟩ := inherits ct pre hr (SocketCausality.feasible_of_extract hy)
  obtain ⟨id,d,lookup,owner,_,groups⟩ := SocketCausality.fork_origin ct pre ok
  refine ⟨id,d,lookup,owner ▸ cutAt,?_⟩
  intro b s read
  rcases read with l | h
  · exact SocketCausality.socket_uses hx ((left b).trans (groups b)) l
  · exact SocketCausality.socket_uses hy ((right b).trans (groups b)) h

/-- An inherited group is nonempty and every member is bound by the same
    source lambda. Across two actual ports a common source use exists
    exactly when the two native branch indices agree. -/
theorem anchor_partition (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : anchor r p n = some cut) :
    ∃ owner, owner.dropLast = cut ∧
      (∀ b s, (PropagatedSocket.socket r p .dupPos b = some s ∨ PropagatedSocket.socket r n .dupNeg b = some s) →
        (∃ u, u ∈ s.uses) ∧ ∀ u ∈ s.uses, Source.binderAt t u = some owner) ∧
      ∀ i j a z, PropagatedSocket.socket r p .dupPos i = some a → PropagatedSocket.socket r n .dupNeg j = some z →
        ((∃ u ∈ a.uses, u ∈ z.uses) ↔ i = j) := by
  obtain ⟨id,d,lookup,cutAt,uses⟩ := anchor_uses ct pre hit
  have valid := CompiledForkCells.valid_lookup lookup
  have pop (i : Bool) : ∃ u, u ∈ GroupedRequestMachine.absoluteUses d i := by
    obtain ⟨v,hv⟩ := CompiledForkCells.populated valid i
    rw [ForkChainLabels.absolute_arm]
    exact ⟨_,List.mem_map_of_mem hv⟩
  refine ⟨d.owner,cutAt,?_,?_⟩
  · intro b s read
    rw [uses b s read]
    refine ⟨pop b,?_⟩
    intro u member
    rw [ForkChainLabels.absolute_arm] at member
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp member
    exact Source.binderAt_of_body_index valid.lambda (CompiledForkCells.valid_arm valid b v hv)
  · intro i j a z pos neg
    rw [uses i a (.inl pos),uses j z (.inr neg)]
    constructor
    · rintro ⟨u,hi,hj⟩
      rw [ForkChainLabels.absolute_arm] at hi hj
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hj
      obtain rfl : y = x := by simpa using eq
      cases i <;> cases j <;> first | rfl | exact (valid.separate _ hx hy).elim | exact (valid.separate _ hy hx).elim
    · rintro rfl
      obtain ⟨u,mem⟩ := pop i
      exact ⟨u,mem,mem⟩

theorem anchor_retained (path : Schedule.Trace (RefFire o) fs r u)
    (live : HistoryOracle.LiveFan r p n)
    (away : ∀ f ∈ fs, DisjointPair f.positiveId f.negativeId p n) :
    anchor u p n = anchor r p n := by
  have x := SocketCausality.retained path live.2.1 (fun f hf => ⟨(away f hf).1,(away f hf).2.1⟩)
  have y := SocketCausality.retained path live.2.2.1 (fun f hf => ⟨(away f hf).2.2.1,(away f hf).2.2.2⟩)
  simp only [anchor,x,y]

end S8S10.PortOrigin.OperandRequestHistory
