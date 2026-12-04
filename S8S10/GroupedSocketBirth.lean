import S8S10.GroupedLambdaSockets

namespace S8S10.PortOrigin.GroupedSocketBirth

open GroupedLambdaSockets (Axis Sockets fromKey)
open FrozenSocketOrigins (Origin Object)
open GroupedRequestOrigins (Request History)
open FrozenRequestBinding (Lexical base)
open Source (binderAt)
open Development (Mark)
open SocketCausality (Tree)

def axis (q : Request) (h : History) : Axis := ⟨(q.through false h).marks,(q.through true h).marks⟩

theorem members (q : Request) (h : History) :
    m ∈ (axis q h).get i ↔ ∃ o ∈ q.owner.marks, ∃ use ∈ q.uses.get i, ∃ b ∈ (q.copyBase h).marks,
      Lineage.inserted ⟨use,o.copies⟩ b = m := by
  change _ ↔ _
  cases i <;> change _ ∈ q.owner.marks.flatMap _ ↔ _ <;>
    simp only [List.mem_flatMap,List.mem_map]

/-- Both native fronts of an actual LAM copy carry the same ordered
    partition, including when the copy subdivides a previously copied arm. -/
private theorem outputs (h : History) (r : Origin) (moving : r.request = some q) :
    let f := fun slot => FrozenSocketOrigins.birth (actionOf .lam .dupNeg false) slot (.object (.node .lam h)) r
    f 2 = some (.front (.node .lam h) 0 q) ∧ f 3 = some (.front (.node .lam h) 1 q) := by
  have neg : ((actionOf .lam .dupNeg false).positive == Tag.dupPos) = false := by decide
  cases q with | mk caller seg uses =>
    cases uses with | mk l rs =>
      simp only [FrozenSocketOrigins.birth,neg,Bool.false_eq_true,↓reduceIte,moving]
      exact ⟨rfl,rfl⟩

def pair (l r : Tree) : ProducerBindingTransport.Key :=
  (.output (actionOf .lam .dupNeg false) 2 l r,.output (actionOf .lam .dupNeg false) 3 l r)

theorem native (lhs : FrozenSocketOrigins.locate g l = some (.object (.node .lam h)))
    (rhs : FrozenSocketOrigins.locate g r = some orig) (moving : orig.request = some q) :
    fromKey g (pair l r) = some ⟨axis q h,axis q h⟩ := by
  simp [fromKey,pair,GroupedLambdaSockets.front,FrozenSocketOrigins.locate,lhs,rhs,(outputs h orig moving).1,(outputs h orig moving).2,axis,guard]

/-- Every member of either arm is inserted at a use bound to the
    producing request's lambda in the decoded input term. -/
theorem lexical_origin (input : Readback.graphInput? (graphOf g) = some t)
    (rhs : FrozenSocketOrigins.locate g r = some orig) (moving : orig.request = some q)
    (mem : m ∈ (axis q h).get i) :
    ∃ o ∈ q.owner.marks, ∃ use ∈ q.uses.get i, ∃ b ∈ (q.copyBase h).marks,
      binderAt t use = some o.origin ∧ m = Lineage.inserted ⟨use,o.copies⟩ b := by
  have ok := FrozenRequestBinding.located input rhs
  have lex : Lexical t q := by
    cases orig with
    | object obj => cases obj <;> cases moving; exact ok
    | front obj aux req => cases moving; exact ok.2
  obtain ⟨o,om,use,um,b,bm,eq⟩ := (members q h).mp mem
  exact ⟨o,om,use,um,b,bm,(FrozenRequestBinding.base_mark _ om).symm ▸ lex i use um,eq.symm⟩

end S8S10.PortOrigin.GroupedSocketBirth
