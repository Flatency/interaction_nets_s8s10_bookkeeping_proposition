import S8S10.ReturnSocketGeometry
import S8S10.ReturnRequestGroups

namespace S8S10.PortOrigin.ReturnForkPartition

open Source (Addr)
open Compiler (lexicalSites Builder)
open Compiler.CompiledForks (Origin rootLookup)
open GroupedRequestMachine (absoluteUses)

private theorem ordered {id : Nat} (t : Term)
    (hit : Compiler.CompiledForks.lookup A id path sink s t = some d) :
    d.sites.map Prod.fst = lexicalSites 0 d.body := by
  induction t generalizing path sink s d with
  | var => contradiction
  | lam b ih =>
    simp only [Compiler.CompiledForks.lookup] at hit
    split at hit
    · obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact Compiler.location_paths ..
    · obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ih (d := c) h
  | app f a hf ha =>
    simp only [Compiler.CompiledForks.lookup] at hit
    cases mode : A path <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at hit <;>
      split at hit <;> obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp hit <;>
      first | exact hf (d := c) h | exact ha (d := c) h

private def addresses (d : Origin) :=
  (lexicalSites 0 d.body).map fun p => d.owner ++ .body :: p

private theorem nodup (d : Origin) : (addresses d).Nodup := by
  have unique : (lexicalSites 0 d.body).Nodup := by
    rw [← Compiler.location_paths d.body (fun _ => false) [] (.pin 0) (⟨0,[],[]⟩ : Builder) 0]
    exact Compiler.location_paths_nodup ..
  exact unique.map _ (by intro x y h eq; exact h (by simpa using eq))

private theorem before {xs l r : List Addr} {x y : Addr}
    (unique : xs.Nodup) (span : ∃ pre post, xs = pre ++ (l ++ r) ++ post) (hx : x ∈ l) (hy : y ∈ r) :
    xs.idxOf x < xs.idxOf y := by
  obtain ⟨pre,post,rfl⟩ := span
  rw [show pre ++ (l ++ r) ++ post = (pre ++ l) ++ (r ++ post) by simp [List.append_assoc]] at unique ⊢
  obtain ⟨_,_,apart⟩ := List.nodup_append.mp unique
  have left := List.mem_append_right pre hx
  have right := List.mem_append_left post hy
  have away : y ∉ pre ++ l := fun atY => apart y atY y right rfl
  rw [List.idxOf_append,if_pos left,List.idxOf_append (a := y),if_neg away]
  have bound := List.idxOf_lt_length_of_mem left
  omega

private theorem increasing {id : Nat} (found : rootLookup A t id = some d)
    (hx : x ∈ absoluteUses d false) (hy : y ∈ absoluteUses d true) :
    (addresses d).idxOf x < (addresses d).idxOf y := by
  have live := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,found⟩)
  obtain ⟨_,hit,valid⟩ := Compiler.CompiledForks.compileRoot_fork A t id live
  cases Option.some.inj (hit.symm.trans found)
  obtain ⟨pre,post,seq⟩ := valid.split.interval
  let path := fun (u : Addr × Endpoint) => d.owner ++ .body :: u.1
  apply before (nodup _) _ hx hy
  refine ⟨pre.map path,post.map path,?_⟩
  simp only [addresses,← ordered t found,List.map_map,seq,List.map_append,absoluteUses]
  rfl

private theorem binder {id : Nat} (found : rootLookup A t id = some d) :
    Source.subtermAt t d.owner = some (.lam d.body) := by
  have live := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,found⟩)
  obtain ⟨_,hit,v⟩ := Compiler.CompiledForks.compileRoot_fork A t id live
  cases Option.some.inj (hit.symm.trans found)
  exact v.lambda

def Common (p q : List Addr) : Prop := ∃ x ∈ p, x ∈ q

/-- In the compiler's own branch order the two off-diagonal intersections
    cannot both be populated. Placements and physical identifiers may differ. -/
theorem ordered_forks (one : rootLookup A t i = some d) (two : rootLookup B t j = some e)
    (owner : d.owner = e.owner) :
    ¬ (Common (absoluteUses d false) (absoluteUses e true) ∧
      Common (absoluteUses d true) (absoluteUses e false)) := by
  rintro ⟨⟨x,hx,kx⟩,y,hy,ky⟩
  have a := increasing one hx hy
  have b := increasing two ky kx
  have body : d.body = e.body := by simpa [owner,binder two] using (binder one).symm
  have same : addresses d = addresses e := by simp [addresses,owner,body]
  rw [same] at a
  omega

private def orderedLayout (a : Action) (slot : Nat) : Bool :=
  (PropagatedSocket.frontLayout a slot).all fun (_,_,bs) => bs.first != bs.second

private theorem layout_order (a : Action) (slot : Nat) : orderedLayout a slot = true := by
  obtain ⟨p,n,bit⟩ := a
  have reduce : ∀ (p n : Tag) (b : Bool) (slot : Fin 4), orderedLayout ⟨p,n,some b⟩ slot = true := by
    intro p n
    cases p <;> cases n <;> decide +kernel
  rcases slot with _ | (_ | (_ | (_ | slot)))
  all_goals first
    | exact reduce p n (bit.getD false) ⟨_,by decide⟩
    | skip
  cases p <;> cases n <;> cases bit with
    | none => rfl
    | some b => cases b <;> rfl

private def FromFork (A : Placement) (t : Term) (uses : Branches (List Addr)) : Prop :=
  ∃ id d, ∃ order : Bool → Bool, rootLookup A t id = some d ∧ Function.Surjective order ∧
    ∀ b, uses.get b = absoluteUses d (order b)

private def Obj (A : Placement) (t : Term) : FrozenSocketOrigins.Object → Prop
  | .node _ _ => True
  | .splitter q => FromFork A t q.uses

private def Known (A : Placement) (t : Term) : FrozenSocketOrigins.Origin → Prop
  | .object o => Obj A t o
  | .front o _ q => Obj A t o ∧ FromFork A t q.uses

private theorem known_request (known : Known A t o) (req : o.request = some q) : FromFork A t q.uses := by
  cases o with
  | object obj => cases obj <;> cases req; exact known
  | front => cases req; exact known.2

private theorem copied (known : Obj A t o) : Obj A t (o.copied q b) := by
  cases o <;> exact known

private theorem born (one : Known A t l) (two : Known A t r)
    (hit : FrozenSocketOrigins.birth a slot l r = some o) : Known A t o := by
  unfold FrozenSocketOrigins.birth at hit
  dsimp only at hit
  obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨q,req,h⟩ := Option.bind_eq_some_iff.mp h
  have moving : Known A t (if a.positive == .dupPos then l else r) := by split <;> assumption
  have passive : Known A t (if a.positive == .dupPos then r else l) := by split <;> assumption
  obtain ⟨id,d,order,fork,onto,axes⟩ := known_request moving req
  split at h <;> try contradiction
  rename_i obj e
  rw [e] at passive
  obtain ⟨rhs,patch,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨route,routed,h⟩ := Option.bind_eq_some_iff.mp h
  cases route with
  | copy b =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact copied passive
  | front aux bs =>
    cases h
    have layout : PropagatedSocket.frontLayout a slot = some (a.positive == .dupPos,aux,bs) := by
      simp only [PropagatedSocket.frontLayout,ok,patch,bind,Option.bind,routed]; rfl
    have different := layout_order a slot
    simp [orderedLayout,layout] at different
    have perm : Function.Surjective bs.get := by
      rcases bs with ⟨i,j⟩
      cases i <;> cases j <;> simp_all [Function.Surjective,Bool.forall_bool,Bool.exists_bool,Branches.get]
    exact ⟨passive,id,d,order ∘ bs.get,fork,fun b => by
      obtain ⟨v,rfl⟩ := onto b
      obtain ⟨v,rfl⟩ := perm v
      exact ⟨v,rfl⟩,fun b => by cases b <;> apply axes⟩

private theorem located (input : Readback.graphInput? (graphOf g) = some t)
    (hit : FrozenSocketOrigins.locate g tree = some o) : Known (SourcePlacementRecovery.fromGraph g) t o := by
  induction tree generalizing o with
  | output a n l r ih ij =>
    obtain ⟨pos,hp,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨neg,hn,h⟩ := Option.bind_eq_some_iff.mp h
    exact born (ih hp) (ij hn) h
  | input name =>
    obtain ⟨⟨id,tag⟩,res,h⟩ := Option.bind_eq_some_iff.mp hit
    cases name with
    | application | lambda => obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h; cases h; trivial
    | fork owner cut =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q,original,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xs,hx,rest⟩ := Option.bind_eq_some_iff.mp original
      obtain ⟨ys,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
      cases rest
      cases h
      have read (b : Bool) {us : List Addr}
          (arm : SocketCausality.groups g (.input (.fork owner cut)) b = some us) :
          (rootLookup (SourcePlacementRecovery.fromGraph g) t id).map (absoluteUses · b) = some us := by
        change (do
          let (i,_) ← SocketCausality.resolve g (.fork owner cut)
          let d ← (Readback.graphInput? (graphOf g)).bind fun u =>
            rootLookup (SourcePlacementRecovery.fromGraph g) u i
          return absoluteUses d b) = some us at arm
        rw [res,input] at arm
        cases found : rootLookup (SourcePlacementRecovery.fromGraph g) t id <;> simp_all
      obtain ⟨d,found,rx⟩ := Option.map_eq_some_iff.mp (read false hx)
      have ry := read true hy
      simp [found] at ry
      exact ⟨id,d,fun b => b,found,fun b => ⟨b,rfl⟩,fun b => by cases b <;> exact (by assumption : _ = _).symm⟩

private theorem bound (found : rootLookup A t i = some d) (atUse : x ∈ absoluteUses d b) :
    Source.binderAt t x = some d.owner := by
  have live := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,found⟩)
  obtain ⟨_,hit,v⟩ := Compiler.CompiledForks.compileRoot_fork A t i live
  cases Option.some.inj (hit.symm.trans found)
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp atUse
  apply v.absolute_binder
  apply List.mem_map_of_mem
  cases b
  · exact List.mem_append_left _ mem
  · exact List.mem_append_right _ mem

/-- At least one cell is empty even for copied objects or requests. The
    successful return decoder suffices without a common cut or a copy window. -/
theorem missing (input : Readback.graphInput? (graphOf g) = some t)
    (found : MultiOwnerBodyReturn.fromKey t g k = some f) :
    ∃ i j, ¬ BindingChoice.binding (ReturnPortAgreement.cells f) i j := by
  obtain ⟨_,_,_,_,pos,neg,_,_,row,col⟩ := ReturnSocketGeometry.key_data found
  obtain ⟨i,d,lr,one,lonto,rs⟩ := (located input pos).2
  obtain ⟨j,e,cr,two,conto,cs⟩ := (located input neg).2
  have shape (i j : Bool) : BindingChoice.binding (ReturnPortAgreement.cells f) i j ↔
      Common (absoluteUses d (lr i)) (absoluteUses e (cr j)) := by
    simp [BindingChoice.binding,ReturnPortAgreement.cells,Common,ReturnRequestGroups.reqMarks_sites row,
      ReturnRequestGroups.reqMarks_sites col,rs,cs]
  obtain ⟨a,ha⟩ := lonto false
  obtain ⟨b,hb⟩ := lonto true
  obtain ⟨x,hx⟩ := conto true
  obtain ⟨y,hy⟩ := conto false
  by_cases entry : BindingChoice.binding (ReturnPortAgreement.cells f) a x
  · have off := (shape a x).mp entry
    rw [ha,hx] at off
    obtain ⟨site,ld,re⟩ := off
    have own := Option.some.inj ((bound one ld).symm.trans (bound two re))
    refine ⟨b,y,fun occupied => ?_⟩
    have other := (shape b y).mp occupied
    rw [hb,hy] at other
    exact ordered_forks one two own ⟨⟨site,ld,re⟩,other⟩
  · exact ⟨a,x,entry⟩

/-- On every decoded APP return COMM is excluded by the native lexical splits. -/
theorem no_comm (input : Readback.graphInput? (graphOf g) = some t)
    (found : MultiOwnerBodyReturn.fromKey t g k = some f) :
    BindingChoice.select (ReturnPortAgreement.cells f) ≠ some false := by
  intro selected
  obtain ⟨i,j,empty⟩ := missing input found
  have fit := ((BindingChoice.select_eq_some_iff _ _).mp selected).2 false
  exact empty ((fit.mpr rfl i j).mp (Patch.supports_comm i j))

/-- Each frozen moving request, including a copied splitter, has one original
    compiler fork. Its two arm lists differ only by a permutation. -/
theorem request_origin (input : Readback.graphInput? (graphOf g) = some t)
    (hit : FrozenSocketOrigins.locate g tree = some o) (req : o.request = some q) :
    ∃ id d, ∃ order : Bool → Bool,
      rootLookup (SourcePlacementRecovery.fromGraph g) t id = some d ∧ Function.Surjective order ∧
      ∀ b, q.uses.get b = absoluteUses d (order b) :=
  known_request (located input hit) req

end S8S10.PortOrigin.ReturnForkPartition
