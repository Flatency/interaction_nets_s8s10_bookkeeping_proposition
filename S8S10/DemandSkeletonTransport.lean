import S8S10.DemandSkeletonInventory
import S8S10.DemandSkeletonPaths
import S8S10.DemandSkeletonRead
import S8S10.ContractWellFormed

namespace S8S10.DemandSkeletonTransport

open AffineAdminPatch (syntaxTag shapePreserving unary)
open DemandSkeletonInventory (Visible Same Named)
open DemandSkeletonCuts (Admits names)
open DemandSkeletonPaths (socketOf OrdinaryEnd NamesInjective path_iff_admits)
open DemandSkeletonRead (Simulation)

theorem cuts_trace (path : Schedule.Trace (RefFire o) fs r u)
    (wf : r.net.WellFormed nativeSignature boundary)
    (preserves : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true) (vis) :
    Admits r.net (names r.past) vis ↔ Admits u.net (names u.past) vis := by
  induction path with
  | nil => rfl
  | cons edge tail ih =>
    apply Iff.trans ?_ (ih (edge.wellFormed wf) (fun f mem => preserves f (.tail _ mem)))
    have shape := preserves _ (List.mem_cons_self ..)
    cases edge with
    | fire hit rule =>
      rw [DemandSkeletonCuts.names_frame rule]
      exact DemandSkeletonCuts.step wf hit shape rule _ _

private theorem injective (unique : Named g name) : NamesInjective g name := by
  intro i j a b x y ox oy
  exact unique ⟨a,x,ox,rfl⟩ ⟨b,y,oy,rfl⟩

/-- A stable name identifies its unique current syntax node even if a physical
    interaction replaced the cell or exchanged the APP/LAPP port layouts. -/
noncomputable def byName (g : Net Tag) (name : Nat → Nat) (k : Nat) : Nat := open Classical in
  if h : ∃ n, (∃ t, Visible g n t) ∧ name n = k then h.choose else 0

private theorem chosen (unique : Named g name) (live : Visible g n t) :
    byName g name (name n) = n := by
  classical
  have exists_ : ∃ m, (∃ u, Visible g m u) ∧ name m = name n := ⟨n,⟨t,live⟩,rfl⟩
  rw [byName,dif_pos exists_]
  obtain ⟨u,hu⟩ := exists_.choose_spec.1
  exact unique hu live exists_.choose_spec.2

theorem simulation (wg : g.WellFormed nativeSignature boundary)
    (wh : h.WellFormed nativeSignature boundary) (inventory : Same g ng h nh)
    (cuts : ∀ vis, Admits g ng vis ↔ Admits h nh vis) :
    Simulation g h (fun n => byName h nh (ng n)) := by
  let f := fun n => byName h nh (ng n)
  have node {n t} (v : Visible g n t) : Visible h (f n) t ∧ nh (f n) = ng n := by
    obtain ⟨m,live,eq,_⟩ := inventory.forward v
    have id : f n = m := by simpa only [f,← eq] using chosen inventory.right live
    exact id ▸ ⟨live,eq⟩
  have sockets {x y} (p : DemandSkeletonRead.Paired g h f x y) :
      OrdinaryEnd g x ∧ OrdinaryEnd h y ∧ socketOf g ng x = socketOf h nh y := by
    cases p with
    | pin => exact ⟨.pin _,.pin _,rfl⟩
    | @port n t u old new keep kind k =>
      obtain ⟨⟨s,live,ordinary,_⟩,nameEq⟩ := node (t := syntaxTag t) ⟨_,old,keep,rfl⟩
      have same := (FanNativeWires.Regular.of_wellFormed wh).tag_eq live new
      refine ⟨.port old keep _,.port new (same ▸ ordinary) _,?_⟩
      simp only [DemandSkeletonRead.socket,socketOf,DemandSkeletonCuts.tag_live wg old,
        DemandSkeletonCuts.tag_live wh new,DemandSkeletonRead.syntaxSlot_involutive,nameEq]
  refine ⟨?_,?_,?_⟩
  · intro n t live keep
    obtain ⟨u,mem,_,eq⟩ := (node (t := syntaxTag t) ⟨_,live,keep,rfl⟩).1
    exact ⟨u,mem,eq.symm⟩
  · intro i j li lj eq
    have vi : Visible g i .lam := ⟨_,li,rfl,rfl⟩
    have vj : Visible g j .lam := ⟨_,lj,rfl,rfl⟩
    exact inventory.left vi vj ((node vi).2.symm.trans ((congrArg nh eq).trans (node vj).2))
  · intro x x' y y' px py path
    obtain ⟨ox,ox',ex⟩ := sockets px
    obtain ⟨oy,oy',ey⟩ := sockets py
    have ne := path.distinct (FanNativeWires.Regular.of_wellFormed wg)
    have ne' : x' ≠ y' := by
      rintro rfl
      exact ne (DemandSkeletonPaths.socketOf_injective (injective inventory.left) ox oy (ex.trans ey.symm))
    apply (path_iff_admits wh (injective inventory.right) ox' oy' ne').mpr
    intro vis adm
    rw [← ex,← ey]
    exact (path_iff_admits wg (injective inventory.left) ox oy ne).mp path vis ((cuts vis).mpr adm)

private theorem step_read (edge : RefFire o r f u) (wf : r.net.WellFormed nativeSignature boundary)
    (preserves : shapePreserving f.action.positive f.action.negative = true) :
    DemandTransparentRead.ReadsRoot r.net v ↔ DemandTransparentRead.ReadsRoot u.net v := by
  have target := edge.wellFormed wf
  cases edge with | @fire i j a b rhs hit rule =>
    let after := contract nativeSignature r.net i j a b rhs
    let nh := DemandSkeletonCuts.residual r.net.nextId i j a rhs id
    have inv : Same r.net id after nh :=
      DemandSkeletonInventory.step wf hit preserves rule id (DemandSkeletonInventory.named_initial _)
    have cuts := DemandSkeletonCuts.step wf hit preserves rule id
    have back : Same after nh r.net id :=
      ⟨inv.right,inv.left,fun k t => (inv.occurs k t).symm⟩
    exact DemandSkeletonRead.root_iff (FanNativeWires.Regular.of_wellFormed wf)
      (FanNativeWires.Regular.of_wellFormed target) (simulation wf target inv cuts)
      (simulation target wf back (fun vis => (cuts vis).symm))

/-- Read equivalence starts at any prefix, including one that has already
    performed beta or a copying interaction. -/
theorem read_iff (path : Schedule.Trace (RefFire o) fs r u)
    (wf : r.net.WellFormed nativeSignature boundary)
    (preserves : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true) :
    DemandTransparentRead.ReadsRoot r.net v ↔ DemandTransparentRead.ReadsRoot u.net v := by
  induction path with
  | nil => rfl
  | cons edge _ ih =>
    exact (step_read edge wf (preserves _ (List.mem_cons_self ..))).trans
      (ih (edge.wellFormed wf) (fun f mem => preserves f (.tail _ mem)))

end S8S10.DemandSkeletonTransport
