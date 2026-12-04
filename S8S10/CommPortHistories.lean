import S8S10.CommPortBindings
import S8S10.ProducerShellExamples

namespace S8S10.PortOrigin.CommPortHistories

open Source (Addr)
open Development (Marked)
open CompletePortLamping (Arm PortMap)
open TotalProducerHistory (Tree)
open CompiledSiteNames (Name)
open FiniteSourceHistory (run initial)
open CommPortBindings (comm row column carry joint)

/-- Only leaves outside the COMM part of the producer tree consult the
    base port semantics. Every leaf must exhibit its own legal source cut. -/
def leaf : Tree Name → Prop
  | .input _ => True
  | .output a _ _ _ => a ≠ comm

/-- Each interior node denotes a real row/column output on the native
    patch. Its two input cuts can be earlier than that output and can
    differ from one another. They must both develop to the displayed cut. -/
inductive History (P : PortMap) (t : Term) (g : Net Tag) : Tree Name → Bool → Bool → Marked → Type where
  | start (p : Tree Name) (pol i : Bool) (xs : List Addr) (s : Marked) (base : leaf p)
      (legal : run (initial t) xs = some s) : History P t g p pol i s
  | cross {p n i j s z u} (pol : Bool)
      (left : History P t g p true i s) (right : History P t g n false j z)
      (ps qs : List Addr) (lp : run s ps = some u) (rp : run z qs = some u) :
      History P t g (if pol then column p n j else row p n i) pol (if pol then i else j) u

/-- Read and save each intermediate auxiliary at its own cut. -/
def History.arm : History P t g tree pol i s → Arm
  | .start p pol i xs s _ _ => P t g pol p xs s i
  | @History.cross _ _ _ _ _ _ _ s z _ _ l r ps qs _ _ =>
    joint (carry s ps l.arm) (carry z qs r.arm)

/-- Read only at the leaves, using the full suffix on each route. -/
def History.fromLeaves (h : History P t g tree pol i s) (ds : List Addr) : Arm :=
  match h with
  | .start p pol i xs state _ _ => carry state ds (P t g pol p xs state i)
  | .cross _ l r ps qs _ _ =>
    joint (l.fromLeaves (ps ++ ds)) (r.fromLeaves (qs ++ ds))

/-- On any finite nested COMM ancestry, intermediate source checkpoints
    can be eliminated without changing the domain or any admitted binding.
    Neither the number of checkpoints nor any source normalization proof
    is part of the statement. -/
theorem History.fromLeaves_eq (h : History P t g tree pol i s) {ds u} (end_ : run s ds = some u) :
    h.fromLeaves ds = carry s ds h.arm := by
  induction h generalizing ds u with
  | start => rfl
  | cross pol l r ps qs lp rp il ir =>
    simp only [fromLeaves,arm,CommPortBindings.carry_grid lp rp end_]
    rw [il (by simpa only [FiniteSourceHistory.run_append,lp,Option.bind_some] using end_),
      ir (by simpa only [FiniteSourceHistory.run_append,rp,Option.bind_some] using end_)]

theorem History.permuted (h : History P t g tree pol i s)
    {l r : Lamping.Lambda.ParallelHistory (LampingProjection.encode s.erase) dst}
    (perm : Lamping.Lambda.PermEq l r) :
    h.fromLeaves (l.derivation.paths.map LampingProjection.address) =
      h.fromLeaves (r.derivation.paths.map LampingProjection.address) := by
  obtain ⟨_,_,left,right,_⟩ := LampingResidualOrigins.permutation (s := s) perm rfl
  rw [h.fromLeaves_eq left,h.fromLeaves_eq right,CommPortBindings.carry_permuted h.arm perm]

def laterPorts (left : ∀ i, History P t g p true i s) (right : ∀ j, History P t g n false j s)
    (ds : List Addr) : CompletePortLamping.Ports :=
  ⟨fun i => (left i).fromLeaves ds,fun j => (right j).fromLeaves ds⟩

private theorem cell_at_erase (same : u.erase = z.erase) (q : CompletePortLamping.Ports) (i j : Bool) :
    ProducerShellExamples.cell u q i j = ProducerShellExamples.cell z q i j := by
  have wire (l r : Addr → Addr → Bool) : ProducerShellExamples.wire u l r = ProducerShellExamples.wire z l r :=
    Bool.eq_iff_iff.mpr (by simp only [ProducerShellExamples.wire_iff,same])
  cases hl : q.positive i <;> cases hr : q.negative j <;> simp [ProducerShellExamples.cell,hl,hr,wire]

/-- Permutation-equivalent source suffixes preserve all four observations
    (unread, empty or occupied) and hence the public selector, including its
    possible failure. The chronological marks at the endpoints may differ. -/
theorem permuted_choice (left : ∀ i, History P t g p true i s) (right : ∀ j, History P t g n false j s)
    {l r : Lamping.Lambda.ParallelHistory (LampingProjection.encode s.erase) dst}
    (perm : Lamping.Lambda.PermEq l r) :
    let xs := l.derivation.paths.map LampingProjection.address
    let ys := r.derivation.paths.map LampingProjection.address
    ∃ a b, run s xs = some a ∧ run s ys = some b ∧
      let first := CompletePortLamping.table a (CompletePortLamping.lexical a) (laterPorts left right xs)
      let second := CompletePortLamping.table b (CompletePortLamping.lexical b) (laterPorts left right ys)
      (∀ i j, ((first i j).map fun ws => !ws.isEmpty) = ((second i j).map fun ws => !ws.isEmpty)) ∧
        BindingChoice.select first = BindingChoice.select second := by
  dsimp only
  obtain ⟨a,b,la,lb,ea,eb,_⟩ := LampingResidualOrigins.permutation (s := s) perm rfl
  refine ⟨a,b,la,lb,?_⟩
  have same : a.erase = b.erase := LampingProjection.encode_injective (ea.trans eb.symm)
  have ports : laterPorts left right (l.derivation.paths.map LampingProjection.address) =
      laterPorts left right (r.derivation.paths.map LampingProjection.address) := by
    unfold laterPorts
    rw [show (fun i => (left i).fromLeaves _) = _ from funext fun i => (left i).permuted perm,
      show (fun j => (right j).fromLeaves _) = _ from funext fun j => (right j).permuted perm]
  rw [ports]
  constructor
  · intro i j
    rw [ProducerShellExamples.cell_exact,ProducerShellExamples.cell_exact,cell_at_erase same]
  · rw [ProducerShellExamples.selected,ProducerShellExamples.selected]
    apply congrArg BindingChoice.select
    funext i j
    simp only [ProducerShellExamples.grid,cell_at_erase same]

abbrev Agrees (s : Marked) := Option.Rel (fun (l r : Addr → Addr → Bool) =>
  ∀ v a, CompletePortLamping.lexical s v a → l v a = r v a)

private theorem identical (s : Marked) (arm : Arm) : Agrees s arm arm := by
  cases arm with
  | none => exact .none
  | some test => exact .some fun _ _ _ => rfl

private theorem carried {a b : Arm} (ok : Agrees s a b) : Agrees s (carry s [] a) b := by
  cases ok with
  | none => exact .none
  | some eq => exact .some fun v a bound => (CommPortBindings.carry_nil_at _ bound).trans (eq v a bound)

private theorem combined {a b c d : Arm} (left : Agrees s a b) (right : Agrees s c d) :
    Agrees s (joint a c) (joint b d) := by
  cases left with
  | none => exact .none
  | some l =>
    cases right with
    | none => exact .none
    | some r =>
      exact .some fun v a edge => by simp only [l v a edge,r v a edge]

private theorem at_same_cut (left : History P t g p true i s) (right : History P t g n false j s)
    (l : Agrees s left.arm (CommPortBindings.map P t g true p xs s i))
    (r : Agrees s right.arm (CommPortBindings.map P t g false n xs s j)) (pol : Bool) :
    ∃ h : History P t g (if pol then column p n j else row p n i) pol (if pol then i else j) s,
      Agrees s h.arm (CommPortBindings.map P t g pol (if pol then column p n j else row p n i)
        xs s (if pol then i else j)) := by
  refine ⟨.cross pol left right [] [] rfl rfl,?_⟩
  have both := combined (carried l) (carried r)
  cases pol <;> simpa only [Bool.false_eq_true,↓reduceIte,History.arm,
    CommPortBindings.row_arm,CommPortBindings.column_arm] using both

private theorem output_slot {pol : Bool} {net : Net Tag} (patch : TotalProducerHistory.rhs comm = some net)
    (node : net.nodes.lookup slot = some (if pol then .dupPos else .dupNeg)) :
    ∃ b : Bool, slot = if pol then 2 + b.toNat else b.toNat := by
  have same : net = (nativeRhs false .dupPos .dupNeg).getD default := (Option.some.inj patch).symm
  subst net
  cases pol <;> rcases slot with _ | (_ | (_ | (_ | slot))) <;>
    first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction

/-- At every named fan in every raw native prefix one can start the
    timed history from a single legal cut. All its chronological leaf
    observations have the same definedness and agree on every lexical wire
    with the port interpretation obtained directly from the producer.
    A missing base arm remains missing in this construction. -/
theorem on_prefix {id : Nat} {pol : Bool} (P : PortMap) (source : run (initial t) xs = some s)
    (pre : Schedule.Trace LampingReferenceTraces.AnyFire fs (refInit A t) r)
    (named : CompleteMeetingKeys.vertex t r id (if pol then .dupPos else .dupNeg) = some tree) (i : Bool) :
    ∃ h : History P t (compileRoot A t) tree pol i s,
      Agrees s h.arm (CommPortBindings.map P t (compileRoot A t) pol tree xs s i) := by
  let g := compileRoot A t
  let inv : NativePortInduction.Invariant := fun tag tr => ∀ (pol side : Bool),
    tag = (if pol then .dupPos else .dupNeg) →
    ∃ h : History P t g tr pol side s, Agrees s h.arm (CommPortBindings.map P t g pol tr xs s side)
  suffices rules : NativePortInduction.Rules LampingReferenceTraces.AnyFire A t inv from
    (NativePortInduction.rules_iff (fun step => step)).mp rules pre named pol i rfl
  constructor
  · intro _ _ name _ _ pol side _
    exact ⟨.start (.input name) pol side xs s trivial source,identical s _⟩
  · intro _ _ f _ net slot tag p n _ _ _ _ patch decl left right pol side tagEq
    by_cases crossing : f.action = comm
    · rw [crossing] at patch ⊢
      obtain ⟨branch,atSlot⟩ := output_slot (pol := pol) patch (tagEq ▸ decl)
      subst slot
      have plus (b : Bool) := left true b (congrArg Action.positive crossing)
      have minus (b : Bool) := right false b (congrArg Action.negative crossing)
      cases pol with
      | true =>
        obtain ⟨a,ha⟩ := plus side
        obtain ⟨b,hb⟩ := minus branch
        exact at_same_cut a b ha hb true
      | false =>
        obtain ⟨a,ha⟩ := plus branch
        obtain ⟨b,hb⟩ := minus side
        exact at_same_cut a b ha hb false
    · refine ⟨.start (.output f.action slot p n) pol side xs s crossing source,?_⟩
      rw [CommPortBindings.other P crossing]
      exact identical s _

/-- All four histories exist at every reachable encounter of a closed input.
    Their lexical table is the complete ordered report of the producer map,
    including unavailable arms and observed empty cells. -/
theorem meeting (P : PortMap) (ct : t.Closed)
    (pre : Schedule.Trace LampingReferenceTraces.AnyFire fs (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) (source : run (initial t) xs = some s) :
    ∃ k, CompleteMeetingKeys.key t r p n = some k ∧
      ∃ (left : ∀ i, History P t (compileRoot A t) k.1 true i s)
        (right : ∀ j, History P t (compileRoot A t) k.2 false j s),
      CompletePortLamping.table s (CompletePortLamping.transported t xs s)
          ⟨fun i => (left i).arm, fun j => (right j).arm⟩ =
        CompletePortLamping.table s (CompletePortLamping.transported t xs s)
          (CompletePortLamping.ports (CommPortBindings.map P) t (compileRoot A t) k xs s) := by
  obtain ⟨_,native⟩ := FiniteNativeReplay.raw_iff.mp pre
  obtain ⟨k,named⟩ := CompleteMeetingKeys.total ct native.steps live
  obtain ⟨pname,nname⟩ := CompleteMeetingKeys.key_iff.mp named
  have ls (i : Bool) := on_prefix (pol := true) P source pre pname i
  have rs (j : Bool) := on_prefix (pol := false) P source pre nname j
  classical
  refine ⟨k,named,fun i => (ls i).choose, fun j => (rs j).choose,?_⟩
  have wires : CompletePortLamping.transported t xs s = CompletePortLamping.lexical s :=
    funext fun _ => funext fun _ => propext (AddressWireTransport.input ct source)
  rw [wires]
  exact LampingPublicCriterion.tables_eq s ⟨fun i => (ls i).choose_spec,fun j => (rs j).choose_spec⟩

end S8S10.PortOrigin.CommPortHistories
