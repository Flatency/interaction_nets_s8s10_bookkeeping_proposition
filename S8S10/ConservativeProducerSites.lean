import S8S10.ConservativeProducerRoot
import S8S10.IdentityOperandSyntaxSeed

namespace S8S10.PortOrigin.ConservativeProducerSites

open Compiler
open Compiler.BinderUsePartition (Tree layout layout_spec build_layout)
open CompiledSiteNames (Name Role Index termIndex treeIndex lamIndex appIndex child binderKey seed)
open IdentityOperandReduction (program header rootBuilder)

private def shift (v : Nat × Tag) : Nat × Tag := (v.1+2,v.2)
private def Moved (a b : Index α) := b.keys = a.keys ∧ ∀ k, b.read k = (a.read k).map shift

private def order (t : Tree α) := (t.nodes.map Prod.fst).reverse
private theorem order_fork (n : Nat) (x y : Tree α) :
    order (.fork n x y) = n :: (order x ++ order y) := by simp [order,Tree.nodes,List.reverse_append]

private theorem count (t : Tree α) (ok : t.Balanced) :
    t.nodes.length = if t.uses.length = 0 then 1 else t.uses.length-1 := by
  induction t with
  | erase | leaf => rfl
  | fork n l r hl hr =>
    obtain ⟨ls,rs,_,lb,rb⟩ := ok
    simp only [Tree.nodes,Tree.uses,List.length_append,List.length_singleton,hl lb,hr rb]
    split <;> split <;> split <;> omega

private theorem congrTree (l : Tree α) (r : Tree β) (a : l.Balanced) (b : r.Balanced)
    (size : l.uses.length = r.uses.length) (ids : (order l).map (·+2) = order r) :
    Moved (treeIndex l) (treeIndex r) := by
  induction l generalizing r with
  | erase n =>
    cases r with
    | erase m =>
      obtain rfl : n+2 = m := List.singleton_inj.mp ids
      refine ⟨rfl,?_⟩
      rintro ⟨p,k⟩; cases p <;> cases k <;> rfl
    | leaf => cases size
    | fork _ p q => have := b.1; simp [Tree.uses] at size; omega
  | leaf x =>
    cases r with
    | erase => cases size
    | leaf => exact ⟨rfl,fun _ => rfl⟩
    | fork _ p q => have := b.1; have := b.2.1; simp [Tree.uses] at size; omega
  | fork n l r' hl hr =>
    cases r with
    | erase m => have ls := a.1; simp only [Tree.uses,List.length_append,List.length_nil] at size; omega
    | leaf y => have ls := a.1; have rs := a.2.1; simp only [Tree.uses,List.length_append,List.length_singleton] at size; omega
    | fork m p q =>
      obtain ⟨_,_,ls,bl,br⟩ := a
      obtain ⟨_,_,ps,bp,bq⟩ := b
      simp only [Tree.uses,List.length_append] at size
      have c := ls.trans (size ▸ ps.symm)
      rw [order_fork,order_fork,List.map_cons,List.map_append] at ids
      obtain ⟨rfl,joined⟩ := List.cons.inj ids
      have len : ((order l).map (·+2)).length = (order p).length := by
        simp only [order,List.length_map,List.length_reverse,count l bl,count p bp,c]
      obtain ⟨ol,orr⟩ := List.append_inj joined len
      obtain ⟨kl,rl⟩ := hl p bl bp c ol
      obtain ⟨kr,rr⟩ := hr q br bq (by omega) orr
      refine ⟨by simp only [treeIndex,kl,kr],?_⟩
      rintro ⟨path,k⟩
      cases path with
      | nil => cases k <;> rfl
      | cons d path => cases d <;> first | exact rl _ | exact rr _

private theorem indices (start n : Nat) :
    (List.range' start n).map (·+2) = List.range' (start+2) n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [List.range'_succ,List.map_cons,ih]

private theorem sameLayout (x y : List Endpoint) (sizes : x.length = y.length) (start : Nat) :
    Moved (treeIndex (layout start x)) (treeIndex (layout (start+2) y)) ∧
      (layout start x).nodes.length = (layout (start+2) y).nodes.length := by
  let l := layout start x
  let r := layout (start+2) y
  obtain ⟨(lx : l.uses = x),bl,ol⟩ := layout_spec start x
  obtain ⟨(ry : r.uses = y),br,orr⟩ := layout_spec (start+2) y
  have sz : l.uses.length = r.uses.length := by rw [lx,ry,sizes]
  have len : l.nodes.length = r.nodes.length := by rw [count _ bl,count _ br,sz]
  have seq : (order l).map (·+2) = order r := by
    unfold order
    rw [ol,orr,indices,len]
  exact ⟨congrTree l r bl br sz seq,len⟩

private theorem lam (base : Nat) {v : Nat} (eq : v = base+2) (body : Moved b d) (wires : Moved l r) :
    Moved (lamIndex base b l) (lamIndex v d r) := by
  subst v
  refine ⟨by simp only [lamIndex,body.1,wires.1],?_⟩
  rintro ⟨p,k⟩
  cases p with
  | nil => cases k <;> first | rfl | exact wires.2 _
  | cons e p => cases e <;> first | rfl | exact body.2 _

private theorem app (base : Nat) {v : Nat} (eq : v = base+2) (tag : Tag) (fn : Moved f g) (arg : Moved a b) :
    Moved (appIndex base tag f a) (appIndex v tag g b) := by
  subst v
  refine ⟨by simp only [appIndex,fn.1,arg.1],?_⟩
  rintro ⟨p,k⟩
  cases p with
  | nil => cases k <;> rfl
  | cons e p => cases e <;> first | rfl | exact fn.2 _ | exact arg.2 _

private theorem binderLength (b : Term) (p q : List Branch) (u v : Endpoint) (s w : Builder) :
    (binderSinks (emit allLAPP p u s b).2).length = (binderSinks (emit allLAPP q v w b).2).length := by
  have eq := (Compiler.location_paths b allLAPP p u s 0).trans (Compiler.location_paths b allLAPP q v w 0).symm
  simpa only [← Compiler.binder_locations,List.length_map] using congrArg List.length eq

private theorem termShift (t : Term) (p q : List Branch) (u v : Endpoint) (s w : Builder)
    (base : w.next = s.next+2) :
    Moved (termIndex allLAPP p u s t) (termIndex allLAPP q v w t) ∧
      (emit allLAPP q v w t).1.next = (emit allLAPP p u s t).1.next+2 := by
  induction t generalizing p q u v s w with
  | var => exact ⟨⟨rfl,fun _ => rfl⟩,base⟩
  | app f a ihf iha =>
    let x := (s.cell .lapp).link u (.port s.next 0)
    let y := (w.cell .lapp).link v (.port w.next 0)
    obtain ⟨fn,shifted⟩ := ihf (p++[.fn]) (q++[.fn]) (.port s.next 2) (.port w.next 2) x y
      (by change w.next+1 = s.next+1+2; omega)
    obtain ⟨arg,ending⟩ := iha (p++[.arg]) (q++[.arg]) (.port s.next 1) (.port w.next 1) _ _ shifted
    exact ⟨app s.next base .lapp fn arg,ending⟩
  | lam b ih =>
    let x := (s.cell .lam).link u (.port s.next 0)
    let y := (w.cell .lam).link v (.port w.next 0)
    let l := (emit allLAPP (p++[.body]) (.port s.next 2) x b)
    let r := (emit allLAPP (q++[.body]) (.port w.next 2) y b)
    obtain ⟨bod,shifted⟩ := ih (p++[.body]) (q++[.body]) (.port s.next 2) (.port w.next 2) x y
      (by change w.next+1 = s.next+1+2; omega)
    change r.1.next = l.1.next+2 at shifted
    obtain ⟨binders,sizes⟩ := sameLayout (binderSinks l.2) (binderSinks r.2) (binderLength b ..) l.1.next
    rw [← shifted] at binders sizes
    have sizeX := (build_layout (id : Endpoint → Endpoint) l.1 (.port s.next 1) (binderSinks l.2)).1
    have sizeY := (build_layout (id : Endpoint → Endpoint) r.1 (.port w.next 1) (binderSinks r.2)).1
    simp only [List.map_id] at sizeX sizeY
    refine ⟨lam s.next base bod binders,?_⟩
    change (bindTree r.1 _ _).next = (bindTree l.1 _ _).next+2
    rw [sizeX,sizeY,sizes,shifted]
    omega

private abbrev smallSites (t : Term) := termIndex allLAPP [] (.port 0 0) rootBuilder t
private abbrev largeSites (t : Term) := termIndex allLAPP [.arg] (.port 1 1) (header false) t
private def site (x : CompiledSiteNames.Site) : Name := .site x.1 x.2
private def nested (x : CompiledSiteNames.Site) : Name := .site (.arg :: x.1) x.2

private theorem indices_moved (t : Term) : Moved (smallSites t) (largeSites t) :=
  (termShift t [] [.arg] (.port 0 0) (.port 1 1) rootBuilder (header false) rfl).1

theorem resolve_operand (t : Term) (p : List Branch) (k : Role) :
    CompiledSiteNames.resolve allLAPP (program t) (.site (.arg :: p) k) =
      (CompiledSiteNames.resolve allLAPP t (.site p k)).map (fun a => (a.1+2,a.2)) :=
  (indices_moved t).2 (p,k)

private theorem keys (t : Term) :
    (CompiledSiteNames.index allLAPP (program t)).keys =
      [.root,.site [] .syntax,.site [.fn] .syntax] ++ (smallSites t).keys.map nested := by
  change .root :: ([([],Role.syntax),([Branch.fn],Role.syntax)] ++
    (largeSites t).keys.map (child Branch.arg)).map site = _
  simp only [List.map_append,List.map_map,(indices_moved t).1]
  rfl

/-- A chosen initial source name keeps its exact binder route or syntax role
    when the operand is relocated under the argument of the identity wrapper. -/
theorem seed_operand {t : Term} (pos : 0 < i) (old : seed allLAPP t i tag = some (.site p role)) :
    seed allLAPP (program t) (i+2) tag = some (.site (.arg :: p) role) := by
  let little := fun nm => CompiledSiteNames.resolve allLAPP t nm == some (i,tag)
  let big := fun nm => CompiledSiteNames.resolve allLAPP (program t) nm == some (i+2,tag)
  have le : (i,tag) ∈ (compileRoot allLAPP t).nodes := CompiledSiteNames.seed_domain.mp ⟨_,old⟩
  have le' : (i+2,tag) ∈ (compileRoot allLAPP (program t)).nodes :=
    IdentityOperandSyntaxSeed.shifted (A := allLAPP) le pos
  have sm : little .root = false := by
    change (some (0,Tag.nfrcNeg) == some (i,tag)) = false
    simpa [beq_iff_eq] using (show ¬ (0 = i ∧ Tag.nfrcNeg = tag) by omega)
  have bg : big .root = false := by
    change (some (0,Tag.nfrcNeg) == some (i+2,tag)) = false
    simp
  have app0 : big (.site [] .syntax) = false := by
    change (some (1,Tag.lapp) == some (i+2,tag)) = false
    simp
  have id0 : big (.site [.fn] .syntax) = false := by
    change (some (2,Tag.lam) == some (i+2,tag)) = false
    simp [Nat.ne_of_gt pos]
  have same : big ∘ nested = little ∘ site := by
    funext x
    obtain ⟨q,rl⟩ := x
    change (CompiledSiteNames.resolve _ _ (.site (.arg :: q) rl) == some (i+2,tag)) = _
    rw [resolve_operand]
    change (_ == _) = (CompiledSiteNames.resolve allLAPP t (.site q rl) == some (i,tag))
    cases res : CompiledSiteNames.resolve allLAPP t (.site q rl) with
    | none => rfl
    | some x =>
      rcases x with ⟨j,a⟩
      apply Bool.eq_iff_iff.mpr
      simp [beq_iff_eq]
  rw [seed,if_pos le] at old
  change ((.root :: (smallSites t).keys.map site).find? little) = _ at old
  simp only [List.find?_cons,sm,List.find?_map] at old
  obtain ⟨⟨p',k'⟩,hit,eq⟩ := Option.map_eq_some_iff.mp old
  cases eq
  rw [seed,if_pos le',keys]
  change (.root :: .site [] .syntax :: .site [.fn] .syntax :: (smallSites t).keys.map nested).find? big = _
  simp only [List.find?_cons,bg,app0,id0,List.find?_map,same,hit]
  rfl

open TotalProducerHistory (extract Tree)
open FrozenHeadBeta (initial base rotated afterBeta rotationEvent betaEvent)
open ConservativeProducerRoot (graft)

/-- Node relocation for the two native head steps of a frozen identity
    wrapper. The root moves to the residual demand; all other nodes are
    retained operand cells. -/
def relocated (t : Term) (i : Nat) := if i = 0 then base (.var 0) t + 1 else i+2

private theorem surviving (f : Frame) (old : i < f.before.nextId)
    (p : i ≠ f.positiveId) (n : i ≠ f.negativeId) :
    extract book g (f::fs) i tag = extract book g fs i tag := by
  simp [extract,old,p,n,guard]

/-- All actual operand labels, including every initial fork and eraser,
    have precisely the grafted producer tree after the two native steps.
    This also describes the root, whose graft is a newly produced demand.
    No subsequent execution of the operand or normalization is assumed. -/
theorem after_beta_site {t : Term} (ct : t.Closed) (named : seed allLAPP t i tag = some name) :
    extract (seed allLAPP (program t)) (initial (.var 0) t).net (afterBeta (.var 0) t).past
      (relocated t i) tag = some (graft (.input name)) := by
  have live := CompiledSiteNames.seed_domain.mp ⟨_,named⟩
  by_cases zero : i = 0
  · subst i
    have demand := IdentityOperandSyntaxSeed.root allLAPP t
    have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed allLAPP t ct)
    obtain rfl : tag = .nfrcNeg := reg.tag_eq live demand
    have root : seed allLAPP t 0 .nfrcNeg = some .root := by rw [seed,if_pos live]; rfl
    cases Option.some.inj (root.symm.trans named)
    exact ConservativeProducerRoot.after_beta_demand (IdentityNormalDriver.source_closed ct)
  · have pos : 0 < i := Nat.pos_of_ne_zero zero
    cases name with
    | root =>
      have eq : some (0,Tag.nfrcNeg) = some (i,tag) := CompiledSiteNames.seed_resolves named
      exact False.elim (zero (Prod.mk.inj (Option.some.inj eq)).1.symm)
    | site p k =>
      have big := IdentityOperandSyntaxSeed.shifted (A := allLAPP) live pos
      have atInitial : (i+2,tag) ∈ (initial (.var 0) t).net.nodes := big
      have atRot : (i+2,tag) ∈ (rotated (.var 0) t).net.nodes :=
        FanExchangeGraph.contract_member.mpr (.inl ⟨big,by omega,by omega⟩)
      have ini := (initial (.var 0) t).net.lt_nextId_of_mem atInitial
      have rot := (rotated (.var 0) t).net.lt_nextId_of_mem atRot
      rw [relocated,if_neg zero]
      change extract _ _ [betaEvent (.var 0) t,rotationEvent (.var 0) t] (i+2) tag = _
      rw [surviving _ rot (show i+2 ≠ 2 by omega) (show i+2 ≠ base (.var 0) t from Nat.ne_of_lt ini),
        surviving _ ini (show i+2 ≠ 1 by omega) (show i+2 ≠ 0 by omega)]
      simp only [extract,if_pos atInitial,seed_operand pos named,Option.map_some,graft]

end S8S10.PortOrigin.ConservativeProducerSites
