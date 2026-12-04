import S8S10.CompilerForkPath
import S8S10.GroupedCopyHistory
import S8S10.GroupedRequestMachine

namespace S8S10.PortOrigin.ForkChainLabels

open Compiler.CompiledForks (Origin rootLookup)
open CompilerForkPath (linked first)
open GroupedRequestMachine (rootRequest absoluteUses)
open GroupedRequestOrigins (History Label Request localNewborn)
open Source (Addr)

abbrev lamPatch : Net Tag := (nativeRhs false .lam .dupNeg).getD default

theorem copy_birth (q : Request) (record : History) (b : Bool) :
    localNewborn .lam .dupNeg (some (.syntax record)) (some (.fork q)) lamPatch b.toNat =
      some (.syntax (q.through b record)) :=
  (GroupedRequestOrigins.lam_birth q record b .body).1

theorem front_birth (q : Request) (record : History) (side : LamSide) :
    localNewborn .lam .dupNeg (some (.syntax record)) (some (.fork q)) lamPatch
      (if side = .binder then 2 else 3) = some (.front q (some (record,side))) :=
  (GroupedRequestOrigins.lam_birth q record false side).2

/-- Follow the selected lambda copy in each actual RHS. Each requesting
    record is read by identifier from the original compilation. -/
def foldCopies (A : Placement) (t : Term) : List (Nat × Bool) → Option Label → Option Label
  | [], record => record
  | (n, b) :: rest, record =>
    foldCopies A t rest (localNewborn .lam .dupNeg record ((rootRequest A t n).map Label.fork)
      lamPatch b.toNat)

private theorem request_of_origin (h : rootLookup A t n = some d) :
    ∃ q, rootRequest A t n = some q := by
  apply Option.isSome_iff_exists.mp
  exact (GroupedRequestMachine.rootRequest_domain A t n).mpr
    ((Compiler.CompiledForks.rootLookup_domain A t n).mp (Option.isSome_iff_exists.mpr ⟨d,h⟩))

theorem absolute_arm (d : Origin) (b : Bool) :
    absoluteUses d b = (CompilerForkPath.arm d b).map (fun p => d.owner ++ .body :: p) := by
  simp [absoluteUses,CompilerForkPath.arm,List.map_map]

/-- The physical parent request's selected group equals the entire physical
    child request, including the absolute address prefix from the common owner. -/
theorem request_edge (h : CompilerForkPath.edge (compileRoot A t) (rootLookup A t) n b child = true)
    (atParent : rootRequest A t n = some q) (atChild : rootRequest A t child = some r) :
    q.owner = r.owner ∧ q.uses.get b = r.segment := by
  obtain ⟨a,c,ha,hc,_,owner,partition⟩ := CompilerForkPath.edge_spec h
  obtain ⟨da,hda,qa,_,armsA⟩ := GroupedRequestMachine.rootRequest_lexical atParent
  obtain ⟨dc,hdc,rc,_,armsC⟩ := GroupedRequestMachine.rootRequest_lexical atChild
  obtain rfl := Option.some.inj (hda.symm.trans ha)
  obtain rfl := Option.some.inj (hdc.symm.trans hc)
  refine ⟨by rw [qa,rc,owner], ?_⟩
  change q.uses.get b = r.uses.get false ++ r.uses.get true
  rw [(armsA b).1,(armsC false).1,(armsC true).1,absolute_arm,absolute_arm,absolute_arm,
    partition,owner,CompilerForkPath.positions,List.map_append]

/-- With at least one ancestor, the final input carries the entire last fork's
    group over the original base. With none, the input is the initial record. -/
def input (chain : List (Nat × Bool)) (q : Request) (initial base : History) : History :=
  if chain.isEmpty then initial else .copy q.owner q.segment base

private theorem fold_exact
    (h : linked (compileRoot A t) (rootLookup A t) chain last = true)
    (endReq : rootRequest A t last = some final)
    (startReq : rootRequest A t (first chain last) = some current)
    (hb : current.copyBase record = base) :
    foldCopies A t chain (some (.syntax record)) = some (.syntax (input chain final record base)) ∧
    final.copyBase (input chain final record base) = base := by
  induction chain generalizing current record with
  | nil =>
    have same := Option.some.inj (startReq.symm.trans endReq)
    subst current
    exact ⟨rfl,hb⟩
  | cons p rest ih =>
    obtain ⟨n,b⟩ := p
    obtain ⟨edge,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,d,_,hd,_,_,_⟩ := CompilerForkPath.edge_spec edge
    obtain ⟨child,childReq⟩ := request_of_origin hd
    obtain ⟨same,group⟩ := request_edge edge startReq childReq
    have next : current.through b record = .copy child.owner child.segment base := by
      simp only [Request.through,hb,same,group]
    have baseChild : child.copyBase (current.through b record) = base := by
      simp [next,Request.copyBase,History.intervalBase]
    obtain ⟨folded,lastBase⟩ := ih tail childReq baseChild
    have exactInput : input rest final (current.through b record) base =
        input ((n,b) :: rest) final record base := by
      cases rest with
      | nil =>
        obtain rfl := Option.some.inj (childReq.symm.trans endReq)
        exact next
      | cons => rfl
    refine ⟨?_,exactInput ▸ lastBase⟩
    change rootRequest A t n = some current at startReq
    simp only [foldCopies,startReq,Option.map_some]
    rw [copy_birth,folded,exactInput]

theorem linked_input (object : Addr)
    (h : linked (compileRoot A t) (rootLookup A t) chain last = true) :
    ∃ q, rootRequest A t last = some q ∧
      foldCopies A t chain (some (.syntax (.source object))) =
        some (.syntax (input chain q (.source object) (.source object))) ∧
      q.copyBase (input chain q (.source object) (.source object)) = .source object := by
  obtain ⟨d,found⟩ := CompilerForkPath.linked_last h
  obtain ⟨q,endReq⟩ := request_of_origin found
  have root : ∃ d, rootLookup A t (first chain last) = some d := by
    cases chain with
    | nil => exact ⟨d,found⟩
    | cons p ps =>
      obtain ⟨a,_,ha,_,_,_,_⟩ := CompilerForkPath.edge_spec (Bool.and_eq_true_iff.mp h).1
      exact ⟨a,ha⟩
  obtain ⟨_,hit⟩ := root
  obtain ⟨current,startReq⟩ := request_of_origin hit
  exact ⟨q,endReq,fold_exact h endReq startReq (record := .source object) rfl⟩

/-- Both final RHS fronts, and each of their two auxiliary ports, return the
    final lexical list in order with the original lambda as their target. -/
theorem linked_ports (object : Addr)
    (h : linked (compileRoot A t) (rootLookup A t) chain last = true) :
    ∃ d, rootLookup A t last = some d ∧ ∀ (side : LamSide) (b : Bool),
      Label.ports (localNewborn .lam .dupNeg
        (foldCopies A t chain (some (.syntax (.source object))))
        ((rootRequest A t last).map Label.fork) lamPatch (if side = .binder then 2 else 3)) b =
      some ((absoluteUses d b).map fun p => (⟨⟨object,[]⟩,side,⟨p,[]⟩⟩ : Lineage.Port)) := by
  obtain ⟨q,endReq,folded,hb⟩ := linked_input object h
  obtain ⟨d,found,owner,_,arms⟩ := GroupedRequestMachine.rootRequest_lexical endReq
  refine ⟨d,found,fun side b => ?_⟩
  rw [folded,endReq,Option.map_some,front_birth]
  change some ((q.through b _).appliedPorts side) = _
  simp [Request.through,hb,owner,(arms b).1,History.appliedPorts,History.marks]
  exact List.map_eq_flatMap.symm

end S8S10.PortOrigin.ForkChainLabels
