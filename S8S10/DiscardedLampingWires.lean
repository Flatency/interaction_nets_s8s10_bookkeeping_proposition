import S8S10.CompletePortLamping
import S8S10.DiscardedSourceHistories
import S8S10.FrozenDiscardComponentsHead

namespace S8S10.PortOrigin.DiscardedLampingWires

open Source (Addr)
open Development (Mark Marked)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run addresses)
open DiscardedSourceHistories (program Move address bodyMoves bodyOrigin)
open SourceMarkSubstitution (expand lift)
open LampingCheckpointWires (after inputWire)
open AddressWireTransport (atAddress)

/-- Start with the access relation of this term's own Flatency initial graph.
    Transport that relation along the given finite ordinary beta history. -/
abbrev wires (t : Term) (ps : List Addr) := after (inputWire t) (initial t) ps

/-- One pair of source snapshots serves every address and every pair of marks.
    The last equivalence also rules out wires with an endpoint outside the image. -/
structure Correspondence (b a : Term) (outer inner : List Addr) (s u : Marked) : Prop where
  order : addresses s = addresses u
  marks : ∀ p, markAt s p = (markAt u p).map (expand bodyOrigin)
  binds : ∀ v l, atAddress s (wires (program b a) outer) v l ↔ atAddress u (wires b inner) v l
  endpoints : ∀ y k, wires (program b a) outer y k ↔
    ∃ x l, wires b inner x l ∧ expand bodyOrigin x = y ∧ expand bodyOrigin l = k

/-- Test any specified dynamic variable and binder directly. Stripping the
    common prefix is an inverse on their origin and on every copy address. -/
theorem Correspondence.embedded (h : Correspondence b a outer inner s u) (x l : Mark) :
    wires (program b a) outer (expand bodyOrigin x) (expand bodyOrigin l) ↔ wires b inner x l := by
  rw [h.endpoints]
  constructor
  · rintro ⟨y,k,edge,ex,el⟩
    exact DiscardedSourceHistories.injective ex ▸ DiscardedSourceHistories.injective el ▸ edge
  · intro edge; exact ⟨x,l,edge,rfl,rfl⟩

private theorem compare (cb : b.Closed) (ca : a.Closed)
    (outerRun : run (initial (program b a)) outer = some s)
    (innerRun : run (initial b) inner = some u) (image : s = lift bodyOrigin u) :
    Correspondence b a outer inner s u := by
  have cw : (program b a).Closed := FrozenDiscardComponents.closedSource cb ca
  have erase : s.erase = u.erase := (congrArg Marked.erase image).trans (SourceMarkSubstitution.erase ..)
  have marks (p : Addr) : markAt s p = (markAt u p).map (expand bodyOrigin) := by
    rw [image]; exact SourceMarkSubstitution.at_path ..
  have order (v : Marked) : addresses (lift bodyOrigin v) = addresses v := by
    induction v <;> simp_all [lift,IdentityOperandMarks.mapMarks,addresses]
  refine ⟨image ▸ order u,marks,?_,?_⟩
  · intro v l
    rw [AddressWireTransport.input cw outerRun,AddressWireTransport.input cb innerRun,erase]
  · intro y k
    have whole := (SocketRowLamping.binding (x := y) (b := k) cw outerRun).trans
      (VariablePortReference.owner_iff outerRun)
    apply whole.trans
    constructor
    · rintro ⟨v,l,atVar,atBinder,lex⟩
      rw [marks] at atVar atBinder
      obtain ⟨x,atX,xEq⟩ := Option.map_eq_some_iff.mp atVar
      obtain ⟨m,atM,mEq⟩ := Option.map_eq_some_iff.mp atBinder
      exact ⟨x,m,(SocketRowLamping.binding cb innerRun).mpr
        ((VariablePortReference.owner_iff innerRun).mpr ⟨v,l,atX,atM,erase ▸ lex⟩),xEq,mEq⟩
    · rintro ⟨x,m,edge,rfl,rfl⟩
      obtain ⟨v,l,atX,atM,lex⟩ := (VariablePortReference.owner_iff innerRun).mp
        ((SocketRowLamping.binding cb innerRun).mp edge)
      exact ⟨v,l,by simp [marks,atX],by simp [marks,atM],erase.symm ▸ lex⟩

/-- Factor any legal history at the first outer contraction. The prefix may
    interleave arbitrary legal steps in the body and in the discarded operand. -/
theorem project (cb : b.Closed) (ca : a.Closed)
    (ran : run (initial (program b a)) (pre ++ [] :: post) = some s) (first : [] ∉ pre) :
    ∃ (moves : List Move) (u : Marked), moves.map address = pre ∧
      run (initial b) (bodyMoves moves ++ post) = some u ∧
      Correspondence b a (pre ++ [] :: post) (bodyMoves moves ++ post) s u := by
  obtain ⟨moves,u,parse,inner,image⟩ := DiscardedSourceHistories.project cb ran first
  exact ⟨moves,u,parse,inner,compare cb ca ran inner image⟩

/-- Prefix a body's script with the outer beta. This realizes any legal body
    history, including a finite segment of an infinite reduction. -/
theorem realize (cb : b.Closed) (ca : a.Closed) (ran : run (initial b) ps = some u) :
    run (initial (program b a)) ([] :: ps) = some (lift bodyOrigin u) ∧
      Correspondence b a ([] :: ps) ps (lift bodyOrigin u) u := by
  have fires : ∃ z, run (initial (program b a)) [[]] = some z := ⟨_,rfl⟩
  obtain ⟨z,fires⟩ := fires
  obtain ⟨moves,small,hpre,hsmall,eq⟩ :=
    DiscardedSourceHistories.project (pre := []) (post := []) cb fires List.not_mem_nil
  obtain rfl : moves = [] := List.map_eq_nil_iff.mp hpre
  obtain rfl : initial b = small := Option.some.inj hsmall
  have big : run (initial (program b a)) ([[]] ++ ps) = some (lift bodyOrigin u) := by
    rw [FiniteSourceHistory.run_append,fires]
    simp only [Option.bind_some,eq,SourceMarkSubstitution.run_eq,ran,Option.map_some]
  exact ⟨big,compare cb ca big ran rfl⟩

open CompletePortLamping (Ports entries table transported)
open IdentityOperandCells (mapCells mapPair)

/-- Preserve the order of all admitted occurrence pairs as well as both of
    their marks. Each arm can constrain either of the two source addresses. -/
private theorem ordered_entries (h : Correspondence b a outer inner s u)
    (left right : Addr → Addr → Bool) :
    entries s (transported (program b a) outer s) left right =
      (entries u (transported b inner u) left right).map (mapPair (expand bodyOrigin)) := by
  classical
  have eq : transported (program b a) outer s = transported b inner u :=
    funext fun v => funext fun l => propext (h.binds v l)
  simp only [entries,h.order,eq,List.map_flatMap]
  apply congrArg (fun f => (addresses u).flatMap f)
  funext v
  rw [List.map_filterMap]
  apply congrArg (fun f => (addresses u).filterMap f)
  funext l
  by_cases admit : left v l = true ∧ right v l = true ∧ transported b inner u v l
  · simp only [admit,h.marks]
    cases markAt u v <;> cases markAt u l <;> rfl
  · simp [admit]

/-- Both inputs use the same interpreted address arms; each positive and
    negative arm is arbitrary, including an unresolved arm. -/
theorem Correspondence.table (h : Correspondence b a outer inner s u) (p : Ports) :
    table s (transported (program b a) outer s) p =
      mapCells (expand bodyOrigin) (table u (transported b inner u) p) := by
  funext i j
  cases l : p.positive i <;> cases r : p.negative j <;>
    simp [CompletePortLamping.table,mapCells,l,r,ordered_entries h]

theorem Correspondence.select (h : Correspondence b a outer inner s u) (p : Ports) :
    BindingChoice.select (CompletePortLamping.table s (transported (program b a) outer s) p) =
      BindingChoice.select (CompletePortLamping.table u (transported b inner u) p) := by
  rw [h.table,IdentityOperandCells.select_mapCells]

/-- Compare the results of two independently interpreted arms. A missing arm
    must stay missing. A present arm only needs to agree on actual bindings. -/
def sameArm (edge : Addr → Addr → Prop) : CompletePortLamping.Arm → CompletePortLamping.Arm → Prop
  | none,none => True
  | some left,some right => ∀ v l, edge v l → left v l = right v l
  | _,_ => False

private theorem same_entries (s : Marked) (edge : Addr → Addr → Prop)
    (pl : ∀ v l, edge v l → left v l = otherLeft v l)
    (pr : ∀ v l, edge v l → right v l = otherRight v l) :
    entries s edge left right = entries s edge otherLeft otherRight := by
  classical
  unfold entries
  apply congrArg (fun f => (addresses s).flatMap f)
  funext v
  apply congrArg (fun f => (addresses s).filterMap f)
  funext l
  by_cases hit : edge v l
  · simp only [pl v l hit,pr v l hit]
  · simp [hit]

/-- Each input may resolve its own four arms. Agreement of the individual
    arms on source bindings suffices, regardless of their behavior elsewhere. -/
theorem Correspondence.decoded (h : Correspondence b a outer inner s u) (p q : Ports)
    (pos : ∀ i, sameArm (transported b inner u) (p.positive i) (q.positive i))
    (neg : ∀ j, sameArm (transported b inner u) (p.negative j) (q.negative j)) :
    CompletePortLamping.table s (transported (program b a) outer s) p =
      mapCells (expand bodyOrigin) (CompletePortLamping.table u (transported b inner u) q) ∧
    BindingChoice.select (CompletePortLamping.table s (transported (program b a) outer s) p) =
      BindingChoice.select (CompletePortLamping.table u (transported b inner u) q) := by
  have eq : CompletePortLamping.table u (transported b inner u) p =
      CompletePortLamping.table u (transported b inner u) q := by
    funext i j
    have hp := pos i
    have hn := neg j
    cases l : p.positive i <;> cases k : q.positive i <;>
      simp only [l,k,sameArm] at hp <;> try contradiction
    · simp [CompletePortLamping.table,l,k]
    · cases r : p.negative j <;> cases m : q.negative j <;>
        simp only [r,m,sameArm] at hn <;> try contradiction
      · simp [CompletePortLamping.table,l,k,r,m]
      · simp [CompletePortLamping.table,l,k,r,m,same_entries u _ hp hn]
  exact ⟨(h.table p).trans (congrArg (mapCells (expand bodyOrigin)) eq),
    (h.select p).trans (congrArg BindingChoice.select eq)⟩

end S8S10.PortOrigin.DiscardedLampingWires

