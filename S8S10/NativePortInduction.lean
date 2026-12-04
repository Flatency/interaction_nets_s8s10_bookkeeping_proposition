import S8S10.LampingPublicCriterion

namespace S8S10.PortOrigin.NativePortInduction

open Schedule (Trace)
open TotalProducerHistory (Tree extract rhs)
open CompiledSiteNames (Name)
open CompleteMeetingKeys (vertex)
open SourceTableSemantics (Fires Reader)
open LampingReferenceTraces (AnyFire)

private theorem after_fire (edge : RefFire o r f u) :
    vertex t u = extract (CompiledSiteNames.seed (SourcePlacementRecovery.placement r) t)
      r.initialNet (f :: r.past) := by
  have log : u.past = f :: r.past := by cases edge; rfl
  simp only [vertex,SourcePlacementRecovery.placement,edge.initialNet_eq,log]

/-- The actual output slot and the two consumed producers determine the
    newborn name even when a parent is a demand or an eraser. -/
theorem newborn {t : Term} (edge : RefFire o r f u)
    (left : vertex t r f.positiveId f.action.positive = some p)
    (right : vertex t r f.negativeId f.action.negative = some n)
    (patch : rhs f.action = some net) (decl : net.nodes.lookup slot = some tag) :
    vertex t u (f.before.nextId + slot) tag = some (.output f.action slot p n) := by
  rw [after_fire edge]
  unfold vertex at left right
  have fresh : ¬ f.before.nextId + slot < f.before.nextId := by omega
  simp [extract,fresh,patch,decl,guard,left,right]

/-- A previously named cell keeps its complete name when both principals
    of the interaction belong to other cells. -/
theorem survivor {t : Term} {id : Nat} (edge : RefFire o r f u) (old : id < f.before.nextId)
    (left : id ≠ f.positiveId) (right : id ≠ f.negativeId) :
    vertex t u id tag = vertex t r id tag := by
  rw [after_fire edge]
  simp [extract,old,left,right,guard,vertex]

abbrev Invariant := Tag → Tree Name → Prop

/-- Check only compiler inputs and outputs of steps that can actually fire
    along a prefix of E. A transfer may inspect the RHS wires and
    use a stronger invariant on the two parents, including non-fan parents. -/
structure Rules (E : RefState → Frame → RefState → Prop) (A : Placement) (t : Term) (I : Invariant) : Prop where
  input : ∀ {id tag name}, (id,tag) ∈ (compileRoot A t).nodes →
    CompiledSiteNames.seed (SourcePlacementRecovery.placement (refInit A t)) t id tag = some name →
    I tag (.input name)
  output : ∀ {fs r f u net slot tag p n},
    Trace E fs (refInit A t) r → E r f u →
    vertex t r f.positiveId f.action.positive = some p →
    vertex t r f.negativeId f.action.negative = some n →
    rhs f.action = some net → net.nodes.lookup slot = some tag →
    I f.action.positive p → I f.action.negative n → I tag (.output f.action slot p n)

def AtState (I : Invariant) (t : Term) (r : RefState) : Prop :=
  ∀ {id : Nat} {tag tree}, vertex t r id tag = some tree → I tag tree

private theorem initial (rules : Rules E A t I) : AtState I t (refInit A t) := by
  intro id tag tree named
  obtain ⟨name,rfl,mem,seed⟩ := TotalProducerHistory.base_input named
  exact rules.input mem seed

private theorem advance (native : ∀ {r f u}, E r f u → AnyFire r f u) (rules : Rules E A t I)
    (pre : Trace E fs (refInit A t) r) (before : AtState I t r) (edge : E r f u) : AtState I t u := by
  obtain ⟨_,fire⟩ := native edge
  intro id tag tree named
  rw [after_fire fire] at named
  by_cases old : id < f.before.nextId
  · exact before (TotalProducerHistory.old_input old named).2
  · obtain ⟨net,p,n,patch,slot,left,right,rfl⟩ := TotalProducerHistory.born old named
    exact rules.output pre edge left right patch slot (before left) (before right)

/-- The rule obligations are equivalent to the invariant on the named
    cells of every admitted finite prefix. Both directions restrict to
    actual steps, so unreachable patch/input combinations need no clause. -/
theorem rules_iff (native : ∀ {r f u}, E r f u → AnyFire r f u) : Rules E A t I ↔
    ∀ {fs r}, Trace E fs (refInit A t) r → AtState I t r := by
  constructor
  · intro rules fs r pre
    have go {v w ys} (path : Trace E ys v w) :
        ∀ {zs}, Trace E zs (refInit A t) v → AtState I t v → AtState I t w := by
      induction path with
      | nil => exact fun _ good => good
      | cons edge _ ih =>
        intro zs earlier good
        exact ih (earlier.append (.cons edge .nil)) (advance native rules earlier good edge)
    intro id tag tree named
    exact go pre .nil (initial rules) named
  · intro all
    constructor
    · intro id tag name mem seed
      apply all (r := refInit A t) .nil (id := id)
      change extract _ (compileRoot A t) [] id tag = some (.input name)
      simp [extract,mem,seed]
    · intro fs r f u net slot tag p n pre edge left right patch decl _ _
      obtain ⟨_,fire⟩ := native edge
      exact all (pre.append (.cons edge .nil)) (newborn fire left right patch decl)

private theorem native_reader (edge : Fires R t r f u) : AnyFire r f u := by
  obtain ⟨_,fire⟩ := edge.1
  exact ⟨_,fire⟩

/-- Proving the transfer for the bare native relation makes it available
    to every source report policy, even before its coverage is known. -/
theorem Rules.of_raw (rules : Rules AnyFire A t I) : Rules (Fires R t) A t I :=
  ⟨rules.input,fun pre edge => rules.output (FiniteNativeReplay.forgetReader pre) (native_reader edge)⟩

/-- The leaves of a fan's full ancestry point to actual nonempty, disjoint
    use groups of a source binder. These are original lexical occurrences. -/
def SourceForks (A : Placement) (t : Term) : Invariant := fun tag tree =>
  SoleFanAncestry.Fan tag → ∃ x,
    CompleteMeetingKeys.ancestry (SourcePlacementRecovery.fromGraph (compileRoot A t)) t tree = some x ∧
    ∀ q ∈ x.leaves, SourceForkRequests.Truth t q

/-- An all-rule instance. Even an arbitrary past choice at an earlier
    fan pair preserves the original lexical meaning of each ancestry leaf. -/
theorem sourceFork_rules (A : Placement) (ct : t.Closed) : Rules AnyFire A t (SourceForks A t) := by
  apply (rules_iff (fun edge => edge)).mpr
  intro fs r path id tag tree named fan
  obtain ⟨o,real⟩ := FiniteNativeReplay.raw_iff.mp path
  have raw := real.steps
  have base := RefState.initialNet_of_steps raw
  have replay : Schedule.Steps (RefStep o) fs.length (refInit (SourcePlacementRecovery.placement r) t) r := by
    unfold refInit
    rw [SourcePlacementRecovery.compile_recovered ct raw,base]
    exact raw
  have resident := (CompleteMeetingKeys.resident ct raw).mpr ⟨tree,named⟩
  obtain ⟨x,origin,_,leaves⟩ := BilateralPortAncestry.live ct replay resident fan
  refine ⟨x,?_,fun q mem => (leaves q mem).2⟩
  simpa only [SourcePlacementRecovery.placement,base] using (CompleteMeetingKeys.ancestry_eq named).symm.trans origin

/-- Test any candidate lambda in any graph matching the *input*. Its
    loop identifies exactly the source owner of this ancestral use. -/
theorem sourceFork_loop {N B W : Type} [Lamping.Graph.FiniteNames N]
    [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g : Lamping.Graph.Net Lamping.AG.signature N B W} {root : B}
    (matchesTerm : Lamping.AG.Matches g root (LampingProjection.encode t))
    (truth : SourceForkRequests.Truth t q) (use : v ∈ q.left ++ q.right) :
    (∃ es, LampingBindingCursor.LexicalLoop g root v owner es) ↔ owner = q.owner := by
  rw [← LampingBindingCursor.binding_iff matchesTerm,truth.lexical v use]
  simp [eq_comm]

open Source (Addr)
open Development (Marked)
open CompletePortLamping (PortMap lexical sourceReports)
open CompleteKeyReference (reader)

/-- At a fan, resolve each auxiliary to the same extent and compare its
    membership only on actual variable-to-lambda wires in this source cut. -/
def AgreesAt (P Q : PortMap) (t : Term) (g : Net Tag) (xs : List Addr) (s : Marked) : Invariant :=
  fun tag tree => ∀ pol : Bool, tag = (if pol then .dupPos else .dupNeg) → ∀ i,
    Option.Rel (fun a b => ∀ v owner, lexical s v owner → a v owner = b v owner)
      (P t g pol tree xs s i) (Q t g pol tree xs s i)

/-- Replacing a port interpretation can be justified at the input and at
    each local birth. There is no premise comparing the four arms at a
    meeting, the selected patch, or the order of two runs. -/
theorem portAgreement_of_rules {P Q : PortMap}
    (proofs : ∀ (A : Placement) (t : Term) (xs : List Addr) (s : Marked), t.Closed →
      FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some s →
      ∃ I, Rules (Fires (reader (sourceReports P)) t) A t I ∧
        ∀ {tag tree}, I tag tree → AgreesAt P Q t (compileRoot A t) xs s tag tree) :
    LampingPublicCriterion.portAgreement P Q := by
  intro site key xs s named ran
  obtain ⟨inv,rules,observe⟩ := proofs site.placement site.term xs s site.allowed ran
  obtain ⟨_,native⟩ := FiniteNativeReplay.fixed site.path
  rw [RefState.initialNet_of_steps native.steps]
  obtain ⟨left,right⟩ := CompleteMeetingKeys.key_iff.mp named
  exact ⟨observe ((rules_iff native_reader).mp rules site.path left) true rfl,
    observe ((rules_iff native_reader).mp rules site.path right) false rfl⟩

end S8S10.PortOrigin.NativePortInduction
