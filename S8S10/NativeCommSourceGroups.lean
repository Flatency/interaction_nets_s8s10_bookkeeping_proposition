import S8S10.SparseForkSeparation
import S8S10.SourceForkRequests
import S8S10.SparseBindingEvidence

namespace S8S10.PortOrigin.NativeCommSourceGroups
open Source (Addr binderAt)
open Development (Mark)
open GroupedRequestOrigins (Request History)
open GroupedLambdaSockets (accepts fork fork_iff)
variable {q : Request} {mark a b actual : Mark} {id : Nat}

/-- Two accepted uses of the same lexical binder must be the same use,
regardless of repetitions or other binders in the actual copy word. -/
theorem fork_unique (lu : binderAt t u = some binder) (lv : binderAt t v = some binder)
    (hu : fork t u word = true) (hv : fork t v word = true) : u = v := by
  obtain ⟨a,ha,hu⟩ := fork_iff.mp hu
  obtain ⟨b,hb,hv⟩ := fork_iff.mp hv
  have ea := Option.some.inj (ha.symm.trans lu)
  have eb := Option.some.inj (hb.symm.trans lv)
  subst a; subst b
  exact List.singleton_inj.mp (hu.symm.trans hv)

/-- Every ticket of a complete dynamic source group retains the use selected
by this crossing. No singleton assumption on owner or object marks. -/
theorem ticket_use (ticket : mark ∈ (q.through side object).marks) :
    ∃ use ∈ q.uses.get side, use ∈ mark.copies := by
  change mark ∈ q.owner.marks.flatMap (fun owner =>
    (q.uses.get side).flatMap (fun use =>
      (q.copyBase object).marks.map (Lineage.inserted ⟨use,owner.copies⟩))) at ticket
  obtain ⟨owner,_,rest⟩ := List.mem_flatMap.mp ticket
  obtain ⟨use,hu,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨base,_,rfl⟩ := List.mem_map.mp rest
  exact ⟨use,hu,by simp [Lineage.inserted]⟩

/-- Opposite source groups cannot both admit the same occurrence mark.
Quantifies every mark, including those on partially exposed source reports. -/
theorem disjoint_groups
    (lexical : ∀ side use, use ∈ q.uses.get side → binderAt t use = some binder)
    (separate : ∀ use ∈ q.uses.first, use ∉ q.uses.second)
    (left : a ∈ (q.through false leftObject).marks)
    (right : b ∈ (q.through true rightObject).marks)
    (seen : accepts t a actual = true) : accepts t b actual ≠ true := by
  intro other
  obtain ⟨u,hu,cu⟩ := ticket_use left
  obtain ⟨v,hv,cv⟩ := ticket_use right
  have first := List.all_eq_true.mp (Bool.and_eq_true_iff.mp seen).2 u cu
  have second := List.all_eq_true.mp (Bool.and_eq_true_iff.mp other).2 v cv
  have eq := fork_unique (lexical false u hu) (lexical true v hv) first second
  exact separate u hu (eq.symm ▸ hv)

/-- Actual compiler request lookup discharges the source partition laws.
The two passive object histories and all their marks remain arbitrary. -/
theorem compiled_groups (found : SourceForkRequests.lookup A t id = some input)
    (left : a ∈ ((⟨owner,input.cut,⟨input.left,input.right⟩⟩ : Request).through false leftObject).marks)
    (right : b ∈ ((⟨owner,input.cut,⟨input.left,input.right⟩⟩ : Request).through true rightObject).marks)
    (seen : accepts t a actual = true) : accepts t b actual ≠ true := by
  have valid := SourceForkRequests.truth found
  apply disjoint_groups (binder := input.owner) _ valid.separate left right seen
  intro side use mem
  apply valid.lexical use
  cases side
  · exact List.mem_append_left _ mem
  · exact List.mem_append_right _ mem

/-- Read both real producer origins independently. The fromKey result uses
exactly the two source group axes; no proposed patch or selected bit occurs. -/
theorem from_key_groups
    (pos : FrozenSocketOrigins.locate g key.1 = some (.front (.node .lam hp) 0 q))
    (neg : FrozenSocketOrigins.locate g key.2 = some (.front (.node .lam hn) 1 q))
    (decoded : GroupedLambdaSockets.fromKey g key = some sockets) :
    sockets.positive = ⟨(q.through false hp).marks,(q.through true hp).marks⟩ ∧
    sockets.negative = ⟨(q.through false hn).marks,(q.through true hn).marks⟩ := by
  simp only [GroupedLambdaSockets.fromKey,GroupedLambdaSockets.front,pos,neg] at decoded
  cases decoded
  exact ⟨rfl,rfl⟩

/-- Semantic exclusion for the actual decoded positive-false / negative-true
arms, including every mark of every source history. It excludes simultaneous
admission of ONE mark; it does not identify a variable's mark with its binder. -/
theorem from_key_disjoint
    (pos : FrozenSocketOrigins.locate g key.1 = some (.front (.node .lam hp) 0 q))
    (neg : FrozenSocketOrigins.locate g key.2 = some (.front (.node .lam hn) 1 q))
    (decoded : GroupedLambdaSockets.fromKey g key = some sockets)
    (lexical : ∀ side use, use ∈ q.uses.get side → binderAt t use = some binder)
    (separate : ∀ use ∈ q.uses.first, use ∉ q.uses.second)
    (left : a ∈ sockets.positive.first) (right : b ∈ sockets.negative.second)
    (seen : accepts t a actual = true) : accepts t b actual ≠ true := by
  obtain ⟨l,r⟩ := from_key_groups pos neg decoded
  rw [l] at left
  rw [r] at right
  exact disjoint_groups lexical separate left right seen

/-- Every pair of tickets on opposite arms has an actual lexical clash,
even with arbitrarily many marks in the two dynamic groups. -/
theorem group_clash
    (lexical : ∀ side use, use ∈ q.uses.get side → binderAt t use = some binder)
    (separate : ∀ use ∈ q.uses.first, use ∉ q.uses.second)
    (off : i ≠ j)
    (left : a ∈ (q.through i leftObject).marks)
    (right : b ∈ (q.through j rightObject).marks) :
    SparseForkSeparation.clash t a b = true := by
  obtain ⟨u,hu,cu⟩ := ticket_use left
  obtain ⟨v,hv,cv⟩ := ticket_use right
  have different : u ≠ v := by
    intro eq
    subst v
    cases i <;> cases j <;> first | exact (off rfl).elim | exact separate u hu hv | exact separate u hv hu
  apply SparseForkSeparation.clash_iff.mpr
  intro compatible
  exact different (compatible u cu v cv binder (lexical i u hu) (lexical j v hv))

/-- The real fromKey axes satisfy the source separation check uniformly,
without executing a source script or inspecting the eventual pairing. -/
theorem from_key_separated
    (pos : FrozenSocketOrigins.locate g key.1 = some (.front (.node .lam hp) 0 q))
    (neg : FrozenSocketOrigins.locate g key.2 = some (.front (.node .lam hn) 1 q))
    (decoded : GroupedLambdaSockets.fromKey g key = some sockets)
    (lexical : ∀ side use, use ∈ q.uses.get side → binderAt t use = some binder)
    (separate : ∀ use ∈ q.uses.first, use ∉ q.uses.second) (off : i ≠ j) :
    SparseForkSeparation.separated t sockets i j = true := by
  obtain ⟨l,r⟩ := from_key_groups pos neg decoded
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  have left : a ∈ (q.through i hp).marks := by cases i <;> simpa [l,Branches.get] using ha
  have right : b ∈ (q.through j hn).marks := by cases j <;> simpa [r,Branches.get] using hb
  exact group_clash lexical separate off left right

/-- The exclusion is about actual variable/binder incidence, over ALL finite
legal source histories. Incomplete exposure does not weaken the conclusion. -/
theorem from_key_no_wire
    (pos : FrozenSocketOrigins.locate g key.1 = some (.front (.node .lam hp) 0 q))
    (neg : FrozenSocketOrigins.locate g key.2 = some (.front (.node .lam hn) 1 q))
    (decoded : GroupedLambdaSockets.fromKey g key = some sockets)
    (lexical : ∀ side use, use ∈ q.uses.get side → binderAt t use = some binder)
    (separate : ∀ use ∈ q.uses.first, use ∉ q.uses.second) (off : i ≠ j)
    (wire : SparseGroupedSource.Wire) : ¬ SparseGroupedSource.CellWire t sockets i j wire :=
  SparseForkSeparation.no_wire (from_key_separated pos neg decoded lexical separate off) wire

/-- Both complete snapshots and single-cell partial reports are excluded.
No joint exposure or ability to select a patch is assumed of the report. -/
theorem from_key_no_partial_cross
    (pos : FrozenSocketOrigins.locate g key.1 = some (.front (.node .lam hp) 0 q))
    (neg : FrozenSocketOrigins.locate g key.2 = some (.front (.node .lam hn) 1 q))
    (decoded : GroupedLambdaSockets.fromKey g key = some sockets)
    (lexical : ∀ side use, use ∈ q.uses.get side → binderAt t use = some binder)
    (separate : ∀ use ∈ q.uses.first, use ∉ q.uses.second) :
    ¬ PositiveReportSupport.OffDiagonal SparseBindingEvidence.allRows t g key := by
  rintro ⟨ps,rows,read,i,j,off,binding⟩
  have absent := from_key_no_wire pos neg decoded lexical separate off
  rcases read with full | singleCell
  · obtain ⟨wire,hit⟩ := SparseGroupedSource.report_wire decoded full binding
    exact absent wire hit
  · obtain ⟨tickets,s,a,b,got,ran,_,rfl⟩ := singleCell
    cases Option.some.inj (got.symm.trans decoded)
    obtain ⟨rfl,rfl,wire,hit⟩ := SparseBindingEvidence.single_binding.mp binding
    exact absent wire ⟨ps,s,ran,hit⟩

/-- A compiler-origin subclass: both actual body/binder fronts carry the
same use partition recovered from a real input fork. Lexical truth and
separation follow from lookup; neither is an additional report assumption. -/
theorem compiled_no_partial_cross
    (found : SourceForkRequests.lookup A t id = some input)
    (uses : q.uses = ⟨input.left,input.right⟩)
    (pos : FrozenSocketOrigins.locate g key.1 = some (.front (.node .lam hp) 0 q))
    (neg : FrozenSocketOrigins.locate g key.2 = some (.front (.node .lam hn) 1 q))
    (decoded : GroupedLambdaSockets.fromKey g key = some sockets) :
    ¬ PositiveReportSupport.OffDiagonal SparseBindingEvidence.allRows t g key := by
  have truth := SourceForkRequests.truth found
  apply from_key_no_partial_cross (binder := input.owner) pos neg decoded
  · intro side use mem
    rw [uses] at mem
    apply truth.lexical use
    cases side
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ mem
  · simpa only [uses] using truth.separate

end S8S10.PortOrigin.NativeCommSourceGroups
