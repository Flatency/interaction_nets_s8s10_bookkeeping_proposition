import S8S10.NativeCopiedBinderCorridor

/-! Actual terminal binder paths after a lambda-copy. Each old negative
push survives along its physical route. At the newly installed front,
the reported last write selects the actual copied binder. -/
namespace S8S10.PortOrigin.NativeCopiedBinderLeaf
open NativeKeyedCopiedOperand (output native_patch)
open NativeKeyedBinderLastWrite (Corridor)
open NativeBalancedFanRead (rawMove action setStack)
open NativeKeyedBodyHeads (Descends)
open NativeAnnRetainedLayer (RetainedKeys)
open FanNativeWires (Regular route)
open FanContext (push)

private theorem fan_route {gain p n i slot : Nat} (hp : i ≠ p) (hn : i ≠ n) :
    route .lam p n gain (.port i slot) = some (.port i slot) := by
  simp [route,hp,hn]

private theorem visible [DecidableEq K] {key : Nat → Tag → K}
    (reg : Regular g) (w : g.HasWire e (.port v slot)) (fan : (v,.dupNeg) ∈ g.nodes) :
    rawMove g key e ctx = action (some (.dupNeg,key v .dupNeg)) v slot ctx := by
  simp only [rawMove,ReadbackSockets.mate_of_wire reg w,ReadbackSockets.label_of_mem reg fan,Option.map_some]

/-- The transported variable corridor spends fuel only on transparent
fan moves. This stronger witness also constructs its terminal read. -/
inductive Followed (move : NativeReadCorridorTransfer.Move K) :
    Nat → FanContext.Context K → Endpoint → FanContext.Context K → Endpoint → Prop where
  | here : Followed move 0 ctx e ctx e
  | hop (step : move e ctx = (.follow q,next)) (rest : Followed move k next q final target) :
      Followed move (k+1) ctx e final target

theorem Followed.descends (path : Followed m k ctx e next q) (env : List Nat) :
    Descends m env ctx e env next q := by
  induction path with
  | here => exact .here
  | hop step _ ih => exact .follow step ih

theorem Followed.read (path : Followed m k ctx e next q)
    (hit : NativeBalancedFanRead.decode m fuel env next q = some term) :
    NativeBalancedFanRead.decode m (k+fuel) env ctx e = some term := by
  induction path with
  | here => simpa using hit
  | @hop e ctx q next k final target step rest ih =>
    change NativeBalancedFanRead.decode m (k+1+fuel) env ctx e = some term
    rw [show k+1+fuel = (k+fuel)+1 by omega]
    simpa only [NativeBalancedFanRead.decode.eq_2,step] using ih hit

set_option maxHeartbeats 700000 in
/-- The exact last-write report determines which new lambda binder
this physically transported use reaches. Body and lexical reading
beyond this leaf are not assumed. No whole-net key uniqueness or ban
on a newly active interior contact is needed. -/
theorem installed_leaf_follow [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (keep : RetainedKeys g p n oldKey key)
    (front : key (g.nextId+2) .dupPos = name)
    (path : Corridor g oldKey name p e written)
    (entry : route .lam p n g.nextId e = some z)
    (selected : written.or (ctx name).head? = some b) :
    ∃ spent target next, Followed (rawMove (output g p n) key) spent ctx z next target ∧
      (rawMove (output g p n) key target next).1 = .binder (g.nextId+b.toNat) := by
  have reg := Regular.of_wellFormed wf
  have newReg : Regular (output g p n) := Regular.of_wellFormed (contract_wellFormed wf copy
    (nativeRhs_valid _ _ false _ (native_patch false)))
  induction path generalizing ctx z with
  | direct wire =>
    have head : (ctx name).head? = some b := selected
    cases stack : ctx name with
    | nil => rw [stack] at head; cases head
    | cons bit tail =>
      rw [stack] at head
      have eq : bit = b := Option.some.inj head
      subst bit
      obtain ⟨begin,finish⟩ := NativeKeyedCopiedOperand.layers (key := key) wf copy wire entry ctx
      let next := setStack ctx name tail
      have step : rawMove (output g p n) key z ctx =
          (.follow (.port (g.nextId+2) (if b then 2 else 1)),next) := by
        rw [begin,front]
        simp only [action,stack,next]
      refine ⟨1,.port (g.nextId+2) (if b then 2 else 1),next,.hop step .here,?_⟩
      rw [finish b]
  | @via endpoint v later bit wire fan tail ih =>
    have hp : v ≠ p := by intro eq; subst v; cases reg.tag_eq fan copy.2.1
    have hn : v ≠ n := by
      intro eq
      subst v
      exact NativeKeyedOldSyntaxCopy.binder_not_principal reg
        (NativeBinderCorridorPersistence.Corridor.to_binder_path tail) copy.2.2.2.2.2.symm
    have afterWire : (output g p n).HasWire z (.port v (bit.toNat+1)) := (FanNativeWires.wire_iff reg copy (.inr rfl) (native_patch false) _ _).mpr
      (.inl ⟨_,_,wire,entry,fan_route hp hn⟩)
    have still : (v,.dupNeg) ∈ (output g p n).nodes := by
      unfold output
      exact contract_retains_node (s := nativeSignature) (a := .lam) (b := .dupNeg)
        (i := p) (j := n) (g := g) (rhs := NativeKeyedCopiedOperand.patch) fan hp hn
    let next := push (oldKey v .dupNeg) bit ctx
    have step : rawMove (output g p n) key z ctx = (.follow (.port v 0),next) := by
      rw [visible (key := key) (ctx := ctx) newReg afterWire still,←keep v .dupNeg fan hp hn]
      cases bit <;> rfl
    have head : later.or (next name).head? = some b := by
      change (later.or (if oldKey v .dupNeg = name then some bit else none)).or
        (ctx name).head? = some b at selected
      unfold next push
      by_cases same : oldKey v .dupNeg = name
      · rw [same] at selected ⊢
        cases later <;> simpa using selected
      · have orient := Ne.symm same
        cases later <;> simpa [same,orient] using selected
    obtain ⟨spent,target,final,trace,hit⟩ := ih (fan_route hp hn) head
    exact ⟨spent+1,target,final,.hop step trace,hit⟩

/-- Preserve the original public interface which only exposes actual
descent, while the stronger witness above can also transport fuel. -/
theorem installed_leaf [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (keep : RetainedKeys g p n oldKey key)
    (front : key (g.nextId+2) .dupPos = name)
    (path : Corridor g oldKey name p e written)
    (entry : route .lam p n g.nextId e = some z)
    (selected : written.or (ctx name).head? = some b) :
    ∃ target next, Descends (rawMove (output g p n) key) env ctx z env next target ∧
      (rawMove (output g p n) key target next).1 = .binder (g.nextId+b.toNat) := by
  obtain ⟨_,target,next,follow,binder⟩ := installed_leaf_follow
    wf copy keep front path entry selected
  exact ⟨target,next,follow.descends env,binder⟩


private theorem positions_cons (x n : Nat) (env : List Nat) :
    NativeBalancedFanRead.positions (x::env) n =
      (if x = n then [0] else []) ++ (NativeBalancedFanRead.positions env n).map Nat.succ := by
  unfold NativeBalancedFanRead.positions
  rw [List.zipIdx_cons,List.zipIdx_succ,List.filterMap_cons,List.filterMap_map,List.map_filterMap]
  by_cases eq : x = n <;> simp [eq,Function.comp_def]

/-- Relabel only the old copied binder's frame. No unrelated owner
may equal the newly allocated name; indices therefore do not move. -/
def replaceFrame (env : List Nat) (old new : Nat) : List Nat :=
  env.map fun owner => if owner = old then new else owner

theorem positions_replace (fresh : new ∉ env) :
    NativeBalancedFanRead.positions (replaceFrame env old new) new =
      NativeBalancedFanRead.positions env old := by
  induction env with
  | nil => rfl
  | cons x env ih =>
    have xnew : x ≠ new := fun eq => fresh (List.mem_cons.mpr (.inl eq.symm))
    have other : new ∉ env := fun hit => fresh (.tail _ hit)
    simp only [replaceFrame,List.map_cons,positions_cons]
    have rest := ih other
    change NativeBalancedFanRead.positions (replaceFrame env old new) new =
      NativeBalancedFanRead.positions env old at rest
    change (if (if x = old then new else x) = new then [0] else []) ++
      (NativeBalancedFanRead.positions (replaceFrame env old new) new).map Nat.succ = _
    rw [rest]
    by_cases eq : x = old <;> simp [eq,xnew]

/-- The transported leaf computes the old de Bruijn index in the
corresponding lexical environment. Neither target fuel nor a target
read is supplied. The last-write condition is the actual branch
selection at a retained terminal corridor. -/
theorem read_leaf [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (copy : ActiveAt nativeSignature g p n .lam .dupNeg)
    (keep : RetainedKeys g p n oldKey key)
    (front : key (g.nextId+2) .dupPos = name)
    (path : Corridor g oldKey name p e written)
    (entry : route .lam p n g.nextId e = some z)
    (selected : written.or (ctx name).head? = some b)
    (atOld : NativeBalancedFanRead.positions env p = [idx])
    (fresh : g.nextId+b.toNat ∉ env) :
    ∃ fuel, NativeBalancedFanRead.rawRead (output g p n) key fuel
      (replaceFrame env p (g.nextId+b.toNat)) ctx z = some (.var idx) := by
  obtain ⟨spent,target,next,trace,binder⟩ :=
    installed_leaf_follow wf copy keep front path entry selected
  let env' := replaceFrame env p (g.nextId+b.toNat)
  have index : NativeBalancedFanRead.positions env' (g.nextId+b.toNat) = [idx] :=
    (positions_replace fresh).trans atOld
  obtain ⟨v,after,layer⟩ : ∃ v after, rawMove (output g p n) key target next = (v,after) := ⟨_,_,rfl⟩
  have same : v = .binder (g.nextId+b.toNat) := by simpa only [layer] using binder
  subst v
  have leaf : NativeBalancedFanRead.decode (rawMove (output g p n) key) 1 env' next target =
      some (.var idx) := by
    simp only [NativeBalancedFanRead.decode.eq_2,layer,index]
  exact ⟨spent+1,trace.read leaf⟩

end S8S10.PortOrigin.NativeCopiedBinderLeaf
