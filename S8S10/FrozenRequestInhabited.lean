import S8S10.FirstForkNative

namespace S8S10.PortOrigin.FrozenRequestInhabited

open GroupedRequestOrigins (History Request)
open FrozenSocketOrigins (Object Origin locate ordered)

private def Good : History → Prop
  | .source _ => True
  | .copy parent uses obj => Good parent ∧ uses ≠ [] ∧ Good obj

private theorem marks (ok : Good h) : h.marks ≠ [] := by
  induction h with
  | source _ => simp [History.marks]
  | copy caller sites obj l r =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (l ok.1)
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ ok.2.1
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (r ok.2.2)
    apply List.ne_nil_of_mem (a := Lineage.inserted ⟨p,x.copies⟩ y)
    change _ ∈ caller.marks.flatMap _
    exact List.mem_flatMap.mpr ⟨_,hx,List.mem_flatMap.mpr ⟨_,hp,List.mem_map.mpr ⟨_,hy,rfl⟩⟩⟩

private def Pop (q : Request) := Good q.owner ∧ ∀ b, q.uses.get b ≠ []

private theorem through (qok : Pop q) (obj : Good h) (b) : Good (q.through b h) := by
  refine ⟨qok.1,qok.2 b,?_⟩
  cases h with
  | source => trivial
  | copy o sites u =>
    simp only [Request.copyBase,History.intervalBase]
    split <;> first | exact obj.2.2 | exact obj

private def ObjOK : Object → Prop
  | .node _ h => Good h
  | .splitter q => Pop q

private def OK : Origin → Prop
  | .object v => ObjOK v
  | .front v _ q => ObjOK v ∧ Pop q

private theorem req (ok : OK origin) (h : origin.request = some q) : Pop q := by
  cases origin with
  | object o => cases o <;> cases h; exact ok
  | front => cases h; exact ok.2

private theorem copied (good : ObjOK obj) (valid : Pop q) (b) : ObjOK (obj.copied q b) := by
  cases obj with
  | node => exact through valid good b
  | splitter s => exact ⟨through valid good.1 b,good.2⟩

private theorem born (lh : OK l) (rh : OK r) (fire : FrozenSocketOrigins.birth a slot l r = some child) : OK child := by
  unfold FrozenSocketOrigins.birth at fire
  dsimp only at fire
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp fire
  let left := a.positive == Tag.dupPos
  have moving : OK (if left then l else r) := by cases left <;> assumption
  have passive : OK (if left then r else l) := by cases left <;> assumption
  obtain ⟨q,take,h⟩ := Option.bind_eq_some_iff.mp h
  have valid := req moving take
  generalize ho : (if left then r else l) = other at passive
  change (match (if left then r else l) with | .object obj => _ | _ => _) = _ at h
  rw [ho] at h
  cases other with
  | front => contradiction
  | object obj =>
    obtain ⟨rhs,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨route,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases route with
    | copy b => obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h; cases h; exact copied passive valid b
    | front aux bs =>
      cases h
      exact ⟨passive,valid.1,fun i => by cases i <;> apply valid.2⟩

private theorem located (input : Readback.graphInput? (graphOf g) = some t) (hit : locate g tree = some o) : OK o := by
  induction tree generalizing o with
  | output a n l r ih ij =>
    obtain ⟨pos,hp,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨neg,hn,h⟩ := Option.bind_eq_some_iff.mp h
    exact born (ih hp) (ij hn) h
  | input obj =>
    obtain ⟨⟨id,tag⟩,res,h⟩ := Option.bind_eq_some_iff.mp hit
    cases obj with
    | application | lambda => obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h; cases h; trivial
    | fork owner cut =>
      obtain ⟨_,check,_⟩ := Option.bind_eq_some_iff.mp h
      have tag_ : tag = .dupNeg := by cases tag <;> simp_all [guard]
      subst tag
      obtain ⟨_,q,_,_,root,found⟩ := FirstForkNative.request input res
      cases Option.some.inj (hit.symm.trans found)
      obtain ⟨d,where_,base,_,arms⟩ := GroupedRequestMachine.rootRequest_lexical root
      refine ⟨by rw [base]; trivial,fun i => ?_⟩
      obtain ⟨p,mem⟩ := CompiledForkCells.populated (CompiledForkCells.valid_lookup where_) i
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
      rw [(arms i).1]
      exact List.ne_nil_of_mem (List.mem_map.mpr ⟨u,hu,rfl⟩)

/-- Any two actual requests decoded from the input and finite native producers
    have inhabited owner and use lists on every branch, including after COMM.
    This concerns candidate occurrences, before testing any source binding. -/
theorem branches (input : Readback.graphInput? (graphOf g) = some t)
    (pos : locate g p = some o) (front : o.request = some q)
    (neg : locate g n = some (.object (.splitter s))) (i j : Bool) :
    (q.through i s.owner).marks ≠ [] ∧ s.uses.get j ≠ [] := by
  have moving := req (located input pos) front
  have passive : Pop s := located input neg
  exact ⟨marks (through moving passive.1 i),passive.2 j⟩

end S8S10.PortOrigin.FrozenRequestInhabited
