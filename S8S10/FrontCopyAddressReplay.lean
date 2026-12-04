import S8S10.FrontCopyAddressMap
import S8S10.ContractWellFormed
import S8S10.CoreObservation

namespace S8S10.PortOrigin.FrontCopyAddressReplay

open Schedule (Trace Terminal)
open Source (Addr)
open GroupedRequestMachine (Node Record)
open FrontCopyMachine (machine)
open FrontCopyAddressMap (node patch)
open RepresentativeLift (RawFire)

abbrev image (f : Addr → Addr) := Graph.mapLabels (node f)
private abbrev sig := cellSignature Record Empty

private theorem principal (f : Addr → Addr) (a : Node) : sig.principal (node f a) = sig.principal a := by
  cases a with | core => rfl | manager _ m => exact nomatch m

private theorem aux (f : Addr → Addr) (a : Node) : sig.aux (node f a) = sig.aux a := by
  cases a with | core => rfl | manager _ m => exact nomatch m

private theorem next (g : Net Node) (f : Addr → Addr) : (g.mapLabels (node f)).nextId = g.nextId := by
  obtain ⟨ns,ws⟩ := g
  induction ns with
  | nil => rfl
  | cons a ns ih => exact congrArg (max (a.1+1)) ih

theorem contract_image (f : Addr → Addr) (g rhs : Net Node) (i j : Nat) (a b : Node) :
    (contract sig g i j a b rhs).mapLabels (node f) =
      contract sig (g.mapLabels (node f)) i j (node f a) (node f b) (rhs.mapLabels (node f)) := by
  unfold contract
  rw [next,aux,aux]
  unfold Net.mapLabels
  simp only [Net.mk.injEq,List.map_append,List.map_map,List.filter_map]
  exact ⟨by congr 1,trivial⟩

theorem forward_active (f : Addr → Addr) (h : ActiveAt sig g i j a b) :
    ActiveAt sig (g.mapLabels (node f)) i j (node f a) (node f b) :=
  ⟨h.1,List.mem_map_of_mem (f := fun v => (v.1,node f v.2)) h.2.1,
    List.mem_map_of_mem (f := fun v => (v.1,node f v.2)) h.2.2.1,
    (principal f a).trans h.2.2.2.1,(principal f b).trans h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem reflect_active (f : Addr → Addr) (h : ActiveAt sig (g.mapLabels (node f)) i j x y) :
    ∃ a b, x = node f a ∧ y = node f b ∧ ActiveAt sig g i j a b := by
  obtain ⟨⟨_,a⟩,first,eq⟩ := List.mem_map.mp h.2.1
  cases eq
  obtain ⟨⟨_,b⟩,second,eq⟩ := List.mem_map.mp h.2.2.1
  cases eq
  exact ⟨a,b,rfl,rfl,h.1,first,second,(principal f a).symm.trans h.2.2.2.1,
    (principal f b).symm.trans h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem raw_forward (inj : Function.Injective f) (e : RawFire machine g c h) :
    RawFire machine (g.mapLabels (node f)) c (h.mapLabels (node f)) := by
  cases e with
  | @fire i j a b k live fired =>
    have sel := (FrontCopyAddressMap.rule inj a b).trans (congrArg (Option.map (patch f)) fired)
    have raw := RawFire.fire (B := machine) (forward_active f live) sel
    rw [contract_image]
    simpa only [patch,noManagers] using raw

/-- Both input labels of an actual firing have preimages because both are
    resident in the relabelled representative. No inverse on other labels is used. -/
theorem raw_back (inj : Function.Injective f) (e : RawFire machine (g.mapLabels (node f)) c h) :
    ∃ u, RawFire machine g c u ∧ u.mapLabels (node f) = h := by
  cases e with
  | @fire i j x y lhs live fired =>
    obtain ⟨a,b,rfl,rfl,act⟩ := reflect_active f live
    obtain ⟨k,hit,eq⟩ := Option.map_eq_some_iff.mp ((FrontCopyAddressMap.rule inj a b).symm.trans fired)
    cases eq
    exact ⟨_,by simpa only [patch,noManagers] using (RawFire.fire (B := machine) act hit),contract_image ..⟩

theorem forward_step (inj : Function.Injective f) (e : Fire machine g c h) :
    Fire machine (image f g) c (image f h) := by
  cases e with
  | fire live rule => exact (raw_forward inj (.fire live rule)).graph

theorem declared (f : Addr → Addr) (h : RepresentativeFire.PortsDeclared g) :
    RepresentativeFire.PortsDeclared (g.mapLabels (node f)) := by
  have liftEnd {e} (proof : RepresentativeFire.Declares g e) : RepresentativeFire.Declares (g.mapLabels (node f)) e := by
    cases e with
    | pin => trivial
    | port n k => obtain ⟨a,mem⟩ := proof; exact ⟨_,List.mem_map_of_mem (f := fun v => (v.1,node f v.2)) mem⟩
  intro w mem
  exact ⟨liftEnd (h w mem).1,liftEnd (h w mem).2⟩

theorem reflect_step (inj : Function.Injective f) (wf : g.WellFormed sig boundary)
    (e : Fire machine (image f (graphOf g)) c h) :
    ∃ u, RawFire machine g c u ∧ image f (graphOf u) = h := by
  obtain ⟨raw,one,eq⟩ := RepresentativeLift.lift_step (declared f (.of_wellFormed wf)) e
  obtain ⟨u,original,same⟩ := raw_back inj one
  exact ⟨u,original,(congrArg graphOf same).trans eq⟩

theorem forward (inj : Function.Injective f) (path : Trace (Fire machine) cs g h) :
    Trace (Fire machine) cs (image f g) (image f h) := by
  induction path with
  | nil => exact .nil
  | cons edge _ ih => exact .cons (forward_step inj edge) ih

/-- Lift every step to the successive representatives of the original graph,
    retaining the charged label list and the particular mapped endpoint. -/
theorem reflect (inj : Function.Injective f) (wf : g.WellFormed sig boundary)
    (path : Trace (Fire machine) cs (image f (graphOf g)) target) :
    ∃ u, Trace (RawFire machine) cs g u ∧ image f (graphOf u) = target := by
  induction cs generalizing g target with
  | nil => cases path; exact ⟨g,.nil,rfl⟩
  | cons c cs ih =>
    cases path with
    | cons e tail =>
      obtain ⟨mid,step,eq⟩ := reflect_step inj wf e
      obtain ⟨last,more,output⟩ := ih (step.wellFormed wf) (eq.symm ▸ tail)
      exact ⟨last,.cons step more,output⟩

private theorem graph_trace (path : Trace (RawFire machine) cs g u) :
    Trace (Fire machine) cs (graphOf g) (graphOf u) := by
  induction path with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.graph ih

theorem reflect_iff (inj : Function.Injective f) (wf : g.WellFormed sig boundary) :
    Trace (Fire machine) cs (image f (graphOf g)) target ↔
      ∃ h, Trace (Fire machine) cs (graphOf g) h ∧ image f h = target := by
  constructor
  · intro tr
    obtain ⟨u,raw,eq⟩ := reflect inj wf tr
    exact ⟨graphOf u,graph_trace raw,eq⟩
  · rintro ⟨h,path,rfl⟩
    exact forward inj path

/-- Injectivity of the labelled graph image follows from a left inverse on
    node labels. Only labels in the image are ever passed to its inverse law. -/
theorem image_injective (inj : Function.Injective f) : Function.Injective (image f) := by
  classical
  let undo (y : Node) : Node := if hit : ∃ x, node f x = y then hit.choose else .core .lam none
  have left (x : Node) : undo (node f x) = x := by
    have exists_ : ∃ a, node f a = node f x := ⟨x,rfl⟩
    simp only [undo,dif_pos exists_]
    exact FrontCopyAddressMap.node_inj inj exists_.choose_spec
  have restore (x : Graph Node) : Graph.mapLabels undo (image f x) = x := by
    induction x using Quot.ind with
    | _ g =>
      change graphOf ((g.mapLabels (node f)).mapLabels undo) = graphOf g
      apply congrArg graphOf
      obtain ⟨ns,ws⟩ := g
      simp [Net.mapLabels,List.map_map,Function.comp_def,left]
  intro x y same
  exact (restore _).symm.trans ((congrArg (Graph.mapLabels undo) same).trans (restore _))

theorem trace_iff (inj : Function.Injective f) (wf : g.WellFormed sig boundary) :
    Trace (Fire machine) cs (image f (graphOf g)) (image f h) ↔ Trace (Fire machine) cs (graphOf g) h := by
  constructor
  · intro path
    obtain ⟨u,pre,eq⟩ := (reflect_iff inj wf).mp path
    exact (image_injective inj eq) ▸ pre
  · exact forward inj

theorem terminal_iff (inj : Function.Injective f) (wf : g.WellFormed sig boundary) :
    Terminal (PhysStep machine) (image f (graphOf g)) ↔ Terminal (PhysStep machine) (graphOf g) := by
  constructor
  · rintro stopped u ⟨c,step⟩
    exact stopped _ ⟨c,forward_step inj step⟩
  · rintro stopped u ⟨c,step⟩
    obtain ⟨v,original,_⟩ := reflect_step inj wf step
    exact stopped _ ⟨c,original.graph⟩

end S8S10.PortOrigin.FrontCopyAddressReplay
