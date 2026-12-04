import S8S10.GroupedSocketDomain
import S8S10.LampingAdministrativeBindings
import S8S10.LampingBindingCursor

namespace S8S10.PortOrigin.GroupedCellAccess

open Source (Addr binderAt)
open Development (Mark Marked)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open FiniteSourceHistory (run initial)
open GroupedLambdaSockets (Sockets Shell unique)
open LambdaSocketRows (scope leaves Hit)
open LampingProjection (encode AccessBinds)
open LampingCheckpointWires (after seed)

/-- Both addresses refer to the current snapshot. The path in the hit is
    relative to the selected negative lambda. -/
structure Candidate where
  useSite : Addr
  binderSite : Addr
  hit : Hit
  deriving DecidableEq, Repr

def candidate (pos neg : Shell) (leaf : Addr × Mark) : Candidate :=
  ⟨neg.1 ++ leaf.1,pos.1,⟨leaf.1,leaf.2,pos.2.1⟩⟩

private def gather (xs : List α) (f : α → Option (List β)) : Option (List β) :=
  (xs.mapM f).map List.flatten

/-- Every ticket of each selected arm must have a unique shell. The other
    two arms are never queried. Keep all candidate leaves, in ticket order. -/
def locate (t : Term) (s : Marked) (k : Sockets) (i j : Bool) : Option (List Candidate) := do
  let ps := k.positive.get i
  let ns := k.negative.get j
  guard (!ps.isEmpty && !ns.isEmpty)
  gather ps fun p => do
    let pos ← unique t s p []
    gather ns fun n => do
      let neg ← unique t s n (scope p n pos.1)
      return (leaves [.body] neg.2.2).map (candidate pos neg)

def readWith (t : Term) (s : Marked) (k : Sockets) (i j : Bool) (test : Candidate → Bool) :
    Option (List Hit) :=
  (locate t s k i j).map fun cs => (cs.filter test).map Candidate.hit

def sourceCell (t : Term) (s : Marked) (k : Sockets) (i j : Bool) :=
  readWith t s k i j (fun c => binderAt s.erase c.useSite == some c.binderSite)

private theorem gather_mem {xs : List α} {f : α → Option (List β)} (ok : gather xs f = some ys) :
    y ∈ ys ↔ ∃ x ∈ xs, ∃ out, f x = some out ∧ y ∈ out := by
  obtain ⟨outs,map_,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [List.mem_flatten,GroupedSocketDomain.map_mem map_]
  exact ⟨fun ⟨out,⟨x,h,found⟩,v⟩ => ⟨x,h,out,found,v⟩,
    fun ⟨x,h,out,found,v⟩ => ⟨out,⟨x,h,found⟩,v⟩⟩

private theorem mapM_at {xs : List α} {f : α → Option β}
    (ok : xs.mapM f = some ys) {x : α} (mem : x ∈ xs) : ∃ out, f x = some out := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons z zs ih =>
    cases head : f z <;> cases tail_ : zs.mapM f <;> simp [head,tail_] at ok
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,head⟩
    · exact ih tail_ rest

private theorem gather_total {xs : List α} {f : α → Option (List β)}
    (ok : gather xs f = some ys) {x : α} (mem : x ∈ xs) : ∃ out, f x = some out := by
  obtain ⟨outs,map_,_⟩ := Option.map_eq_some_iff.mp ok
  exact mapM_at map_ mem

private theorem gather_exists {xs : List α} {f : α → Option (List β)} :
    (∃ ys, gather xs f = some ys) ↔ ∀ x ∈ xs, ∃ out, f x = some out := by
  constructor
  · rintro ⟨_,go⟩ _ mem
    exact gather_total go mem
  · intro total
    have mapSome : ∃ outs, xs.mapM f = some outs := by
      induction xs with
      | nil => exact ⟨[],rfl⟩
      | cons x rest ih =>
        obtain ⟨head,hx⟩ := total x List.mem_cons_self
        obtain ⟨tail_,ht⟩ := ih fun y hy => total y (List.mem_cons_of_mem _ hy)
        exact ⟨head :: tail_,by simp [hx,ht]⟩
    obtain ⟨outs,ok⟩ := mapSome
    exact ⟨outs.flatten,by simp [gather,ok]⟩

/-- Only the selected two arms occur in the criterion for a defined cell. -/
theorem domain : (∃ hits, sourceCell t s k i j = some hits) ↔
    (k.positive.get i).isEmpty = false ∧ (k.negative.get j).isEmpty = false ∧
      ∀ p ∈ k.positive.get i, ∃ pos : Shell, unique t s p [] = some pos ∧
        ∀ n ∈ k.negative.get j, ∃ neg : Shell, unique t s n (scope p n pos.1) = some neg := by
  have defined : (∃ hits, sourceCell t s k i j = some hits) ↔ ∃ cs, locate t s k i j = some cs := by
    unfold sourceCell readWith
    cases locate t s k i j <;> simp
  rw [defined]
  unfold locate
  dsimp only
  by_cases ps : (k.positive.get i).isEmpty = false
  · by_cases ns : (k.negative.get j).isEmpty = false
    · simp only [ps,ns,Bool.not_false,Bool.and_self,guard,↓reduceIte,true_and,pure_bind,gather_exists]
      constructor
      · intro all p hp
        obtain ⟨_,go⟩ := all p hp
        obtain ⟨pos,pick,ok⟩ := Option.bind_eq_some_iff.mp go
        refine ⟨pos,pick,fun n hn => ?_⟩
        obtain ⟨_,atN⟩ := gather_total ok hn
        obtain ⟨neg,take,_⟩ := Option.bind_eq_some_iff.mp atN
        exact ⟨neg,take⟩
      · intro all p hp
        obtain ⟨pos,pick,each⟩ := all p hp
        let f := fun n => do
          let neg ← unique t s n (scope p n pos.1)
          return (leaves [.body] neg.2.2).map (candidate pos neg)
        obtain ⟨ys,go⟩ := (gather_exists (xs := k.negative.get j) (f := f)).mpr (fun n hn => by
          obtain ⟨neg,take⟩ := each n hn
          exact ⟨(leaves [.body] neg.2.2).map (candidate pos neg),by simp [f,take]⟩)
        exact ⟨ys,Option.bind_eq_some_iff.mpr ⟨pos,pick,go⟩⟩
    · simp_all [guard,Alternative.failure]
  · simp_all [guard,Alternative.failure]

theorem same_arms {k k' : Sockets} (p : k.positive.get i = k'.positive.get i')
    (n : k.negative.get j = k'.negative.get j') :
    sourceCell t s k i j = sourceCell t s k' i' j' := by simp [sourceCell,readWith,locate,p,n]

/-- A candidate names a particular variable of a particular negative shell.
    For nested sockets, that shell is searched beneath the positive copy. -/
def Geometry (t : Term) (s : Marked) (k : Sockets) (i j : Bool) (c : Candidate) : Prop :=
  ∃ p ∈ k.positive.get i, ∃ pos : Shell, unique t s p [] = some pos ∧
    ∃ n ∈ k.negative.get j, ∃ neg : Shell, unique t s n (scope p n pos.1) = some neg ∧
      ∃ leaf ∈ leaves [.body] neg.2.2, candidate pos neg leaf = c

theorem candidate_iff (found : locate t s k i j = some cs) : c ∈ cs ↔ Geometry t s k i j c := by
  obtain ⟨_,_,outer⟩ := Option.bind_eq_some_iff.mp found
  constructor
  · intro mem
    obtain ⟨p,pm,ps,atP,pc⟩ := (gather_mem outer).mp mem
    obtain ⟨pos,pick,nested⟩ := Option.bind_eq_some_iff.mp atP
    obtain ⟨n,nm,ns,atN,nc⟩ := (gather_mem nested).mp pc
    obtain ⟨neg,take,eq⟩ := Option.bind_eq_some_iff.mp atN
    cases eq
    exact ⟨p,pm,pos,pick,n,nm,neg,take,List.mem_map.mp nc⟩
  · rintro ⟨p,pm,pos,pick,n,nm,neg,take,leaf,lm,eq⟩
    obtain ⟨ps,atP⟩ := gather_total outer pm
    obtain ⟨pos',pick',nested⟩ := Option.bind_eq_some_iff.mp atP
    cases Option.some.inj (pick.symm.trans pick')
    apply (gather_mem outer).mpr ⟨p,pm,ps,atP,?_⟩
    apply (gather_mem nested).mpr
    exact ⟨n,nm,_,Option.bind_eq_some_iff.mpr ⟨neg,take,rfl⟩,List.mem_map.mpr ⟨leaf,lm,eq⟩⟩

private theorem lambdaAt (found : unique t s ticket region = some sh) :
    subtree s sh.1 = some (.lam sh.2.1 sh.2.2) :=
  (GroupedSocketDomain.shell_iff.mp (by rw [GroupedSocketDomain.unique_iff.mp found]; exact .head _)).2.1

theorem Geometry.marks (shape : Geometry t s k i j c) :
    markAt s c.useSite = some c.hit.varMark ∧ markAt s c.binderSite = some c.hit.binder := by
  obtain ⟨_,_,pos,pick,_,_,neg,take,⟨path,x⟩,lm,rfl⟩ := shape
  obtain ⟨q,idx,rfl,var_⟩ := (LambdaSocketGeometry.leaf_iff _).mp lm
  have leaf : markAt neg.2.2 q = some x := by
    simpa using (DynamicBinderPorts.under var_ []).trans (show markAt (.var x idx) [] = some x from rfl)
  exact ⟨(DynamicBinderPorts.under (lambdaAt take) (.body :: q)).trans leaf,by
    simpa [candidate] using (DynamicBinderPorts.under (lambdaAt pick) []).trans
      (show markAt (.lam pos.2.1 pos.2.2) [] = some pos.2.1 from rfl)⟩

theorem Geometry.binding (shape : Geometry t s k i j c) (ran : run (initial t) ps = some s) :
    binderAt s.erase c.useSite = some c.binderSite ↔
      VariablePortReference.owner s c.hit.varMark = some c.hit.binder := by
  obtain ⟨v,b⟩ := shape.marks
  rw [VariablePortReference.owner_iff ran]
  constructor
  · exact fun lex => ⟨_,_,v,b,lex⟩
  · rintro ⟨otherV,otherB,x,y,lex⟩
    have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
    have sameV := Option.some.inj ((SourceMarkWords.address_of_read free x).symm.trans (SourceMarkWords.address_of_read free v))
    have sameB := Option.some.inj ((SourceMarkWords.address_of_read free y).symm.trans (SourceMarkWords.address_of_read free b))
    simpa only [sameV,sameB] using lex

theorem read_mem (read : readWith t s k i j test = some hits) : h ∈ hits ↔
    ∃ c, Geometry t s k i j c ∧ test c = true ∧ c.hit = h := by
  obtain ⟨cs,found,rfl⟩ := Option.map_eq_some_iff.mp read
  simp only [List.mem_map,List.mem_filter,candidate_iff found]
  exact ⟨fun ⟨c,⟨geom,ok⟩,eq⟩ => ⟨c,geom,ok,eq⟩,fun ⟨c,geom,ok,eq⟩ => ⟨c,⟨geom,ok⟩,eq⟩⟩

/-- A successful empty list certifies absence for this cell. A failed search
    does not satisfy the hypothesis, even when another cell is readable. -/
theorem lexical (read : sourceCell t s k i j = some hits) : h ∈ hits ↔
    ∃ c, Geometry t s k i j c ∧ binderAt s.erase c.useSite = some c.binderSite ∧ c.hit = h := by
  simpa only [beq_iff_eq] using read_mem (test := fun c => binderAt s.erase c.useSite == some c.binderSite) read

/-- The grouped wire predicate characterizes every hit of a readable cell,
    regardless of the availability of the opposite column. -/
theorem wire_iff (ran : run (initial t) ps = some s) (read : sourceCell t s k i j = some hits) :
    h ∈ hits ↔ GroupedSocketDomain.Wire t s k i j h := by
  rw [lexical read]
  constructor
  · rintro ⟨c,geom,lex,rfl⟩
    have owns := (geom.binding ran).mp lex
    obtain ⟨p,pm,pos,pick,n,nm,neg,take,⟨path,x⟩,lm,rfl⟩ := geom
    exact ⟨p,pm,pos,pick,n,nm,neg,take,(LambdaSocketGeometry.leaf_iff _).mp lm,rfl,owns⟩
  · rintro ⟨p,pm,pos,pick,n,nm,neg,take,leaf,bind,owns⟩
    let c := candidate pos neg (h.path,h.varMark)
    have geom : Geometry t s k i j c := ⟨p,pm,pos,pick,n,nm,neg,take,_,(LambdaSocketGeometry.leaf_iff _).mpr leaf,rfl⟩
    have hitEq : c.hit = h := by cases h; simp_all [c,candidate]
    exact ⟨c,geom,(geom.binding ran).mpr (hitEq.symm ▸ owns),hitEq⟩

theorem full_row (ran : run (initial t) ps = some s) (read : sourceCell t s k i j = some hits)
    (located : GroupedLambdaSockets.locate t s k i = some rows)
    (allRead : GroupedLambdaSockets.read rows s = some answers) :
    h ∈ hits ↔ ∃ a ∈ answers, h ∈ a.get j :=
  (wire_iff ran read).trans (GroupedSocketDomain.group_iff located allRead).symm

theorem of_full_row (located : GroupedLambdaSockets.locate t s k i = some rows) (j : Bool) :
    ∃ hits, sourceCell t s k i j = some hits := by
  obtain ⟨_,guard_,all⟩ := Option.bind_eq_some_iff.mp located
  have good : (!(k.positive.get i).isEmpty && !k.negative.first.isEmpty && !k.negative.second.isEmpty) = true := by
    apply Classical.byContradiction
    intro fail
    simp [fail,guard,Alternative.failure] at guard_
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at good
  apply domain.mpr
  refine ⟨good.1.1,by cases j; exact good.1.2; exact good.2,fun p pm => ?_⟩
  obtain ⟨row,pr⟩ := mapM_at all pm
  obtain ⟨pos,pick,_,both⟩ := GroupedSocketDomain.splitPiece pr
  refine ⟨pos,pick,fun n nm => ?_⟩
  obtain ⟨_,map_,_⟩ := Option.bind_eq_some_iff.mp (both j)
  exact mapM_at map_ nm

open Classical in
noncomputable def graphCell (t : Term) (s : Marked) (k : Sockets) (i j : Bool) (access : Addr → Addr → Prop) :=
  readWith t s k i j fun c => decide (access c.useSite c.binderSite)

open Classical in
noncomputable def carriedCell (t : Term) (s : Marked) (k : Sockets) (i j : Bool) (w : LampingCheckpointWires.Wires) :=
  readWith t s k i j fun c => decide (w c.hit.varMark c.hit.binder)

private theorem read_congr {a b : Candidate → Bool} (same : ∀ c, Geometry t s k i j c → a c = b c) :
    readWith t s k i j a = readWith t s k i j b := by
  unfold readWith
  cases found : locate t s k i j with
  | none => rfl
  | some cs =>
    simp only [Option.map_some]
    rw [List.filter_congr (fun c mem => same c ((candidate_iff found).mp mem))]

theorem graph_eq (matches_ : ∀ v a, access v a ↔ binderAt s.erase v = some a) :
    graphCell t s k i j access = sourceCell t s k i j := by
  apply read_congr
  intro c _
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq,beq_iff_eq] using matches_ c.useSite c.binderSite)

theorem carried_eq (ran : run (initial t) ps = some s) (edges : ∀ x b, w x b ↔ VariablePortReference.owner s x = some b) :
    carriedCell t s k i j w = sourceCell t s k i j := by
  apply read_congr
  intro c shape
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,beq_iff_eq]
  exact (edges _ _).trans (shape.binding ran).symm

section Graph
open Lamping
open Lambda.Labelled (initLabels)
open LampingAdministrativeBindings (Administrative)

theorem matching_loop {B N W : Type} [Graph.FiniteNames B] [Graph.FiniteNames N] [Graph.FiniteNames W]
    {g : Graph.Net AG.signature N B W} {root : B} (matched : AG.Matches g root (encode s.erase))
    (read : sourceCell t s k i j = some hits) : h ∈ hits ↔
    ∃ c, Geometry t s k i j c ∧ (∃ es, LampingBindingCursor.LexicalLoop g root c.useSite c.binderSite es) ∧ c.hit = h := by
  rw [lexical read]
  apply exists_congr
  intro c
  exact and_congr_right fun _ => and_congr_left fun _ => LampingBindingCursor.binding_iff matched

/-- Select the replay of the upstream prefix once. On every administrative
    suffix, the actual access relation gives the same cell, including its
    domain and ordering. Any ordinary source continuation may then transport
    these wires. No graph realization of that ordinary continuation is assumed. -/
theorem projected (ct : t.Closed) {g : AG.ActualNet (AG.Boundary (initLabels (encode t)).erase)}
    (pre : AG.GraphTrace (AG.ActualNet.initial _) g schemas) :
    ∃ (label : Lambda.Labelled.LTerm) (hist : Lambda.ParallelHistory (initLabels (encode t)).erase label.erase) (s : Marked),
      AG.LabelledGraphProjection (AG.ActualNet.initial _) g (.inl ()) schemas (initLabels (encode t)) label hist ∧
      run (initial t) (hist.derivation.paths.map LampingProjection.address) = some s ∧
      ∀ {h ss}, AG.GraphTrace g h ss → Administrative ss →
        (∀ k i j, graphCell t s k i j (AccessBinds h.net (.inl ())) = sourceCell t s k i j) ∧
        (∀ k i j, graphCell t s k i j (fun v b => ∃ es, LampingBindingCursor.LexicalLoop h.net (.inl ()) v b es) =
          sourceCell t s k i j) ∧
        (∀ qs u, run s qs = some u → ∀ k i j,
          carriedCell t u k i j (after (seed s (AccessBinds h.net (.inl ()))) s qs) = sourceCell t u k i j) := by
  obtain ⟨label,hist,s,projection,ran,_,all⟩ := LampingAdministrativeBindings.stable_after_prefix ct pre
  refine ⟨label,hist,s,projection,ran,fun tail_ aux => ?_⟩
  obtain ⟨_,match_,_⟩ := all tail_ aux
  obtain ⟨_,_,_,_,_,_,_,_,matched,edges⟩ := LampingProjection.project ct _ (pre.trans tail_)
  refine ⟨fun _ _ _ => graph_eq match_,fun _ _ _ => graph_eq (fun v b =>
    (LampingBindingCursor.binding_iff matched).symm.trans ((edges v b).symm.trans (match_ v b))),
    fun qs u go k i j => ?_⟩
  have ran' : run (initial t) (hist.derivation.paths.map LampingProjection.address ++ qs) = some u := by
    rw [FiniteSourceHistory.run_append,ran]; exact go
  apply carried_eq ran'
  intro x b
  apply LampingCheckpointWires.after_iff ct ran go
  intro y a
  simp only [seed,match_,VariablePortReference.owner_iff ran]

end Graph

example :
    let t := Term.lam (.var 0)
    let root : Mark := ⟨[],[]⟩
    let missing : Mark := ⟨[.arg],[]⟩
    let k : Sockets := ⟨⟨[root],[]⟩,⟨[root],[missing]⟩⟩
    sourceCell t (initial t) k false false = some [⟨[.body],⟨[.body],[]⟩,root⟩] ∧
    sourceCell t (initial t) k false true = none := by decide +kernel

/-- The inner variable belongs to the inner lambda. Its body is visible to
    both rows, so the outer row can certify an empty cell at this checkpoint. -/
example :
    let t := Term.lam (.lam (.var 0))
    let outer : Mark := ⟨[],[]⟩
    let inner : Mark := ⟨[.body],[]⟩
    let k : Sockets := ⟨⟨[outer],[inner]⟩,⟨[inner],[]⟩⟩
    sourceCell t (initial t) k false false = some [] ∧
    sourceCell t (initial t) k true false = some [⟨[.body],⟨[.body,.body],[]⟩,inner⟩] ∧
    sourceCell t (initial t) k false true = none := by decide +kernel

end S8S10.PortOrigin.GroupedCellAccess
