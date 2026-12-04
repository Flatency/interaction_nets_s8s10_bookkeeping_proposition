import S8S10.AffineAdminContext
import S8S10.FanResidualOrigins

namespace S8S10.DemandSkeletonCuts

open AffineAdminPatch (unary syntaxSlot kept redex shapePreserving)
open AffineAdminContext (onInput update localPort InputCut PlugCut)
open ContractColorExtension (Mono)

def tagAt (g : Net Tag) (n : Nat) := (g.nodes.lookup n).getD .lam
def ordinal (g : Net Tag) (n : Nat) := ((kept g).map Prod.fst).idxOf n

/-- Prescribe an observable color independently at each named logical socket,
    while giving both sockets of each demand node the same hidden color. -/
def paint (g : Net Tag) (name : Nat → Nat) (visible : Endpoint → Bool) (hidden : Nat → Bool) : Endpoint → Bool
  | .pin k => visible (.pin k)
  | .port n k =>
    let t := tagAt g n
    if unary t then hidden n else visible (.port (name n) (syntaxSlot t k))

def Admits (g : Net Tag) (name : Nat → Nat) (visible : Endpoint → Bool) : Prop :=
  ∃ hidden, Mono (paint g name visible hidden) g.wires

def parent (i j : Nat) (a : Tag) (rank : Nat) : Nat := if !unary a && rank == 0 then i else j

/-- A fresh syntax node inherits the name of its predecessor in the open
    patch. Disjoint older nodes retain their names. -/
def residual (base i j : Nat) (a : Tag) (rhs : Net Tag) (name : Nat → Nat) (n : Nat) : Nat :=
  if n < base then name n else name (parent i j a (ordinal rhs (n-base)))

def names : List Frame → Nat → Nat
  | [] => id
  | f :: past =>
    let a := f.action.positive
    let b := f.action.negative
    let rhs := (nativeRhs (f.action.pairing.getD false) a b).getD default
    residual f.before.nextId f.positiveId f.negativeId a rhs (names past)

theorem names_frame (found : nativeRhs (o r i j) a b = some rhs) :
    names (frameOf o r i j a b :: r.past) = residual r.net.nextId i j a rhs (names r.past) := by
  change residual r.net.nextId i j a
    ((nativeRhs ((actionOf a b (o r i j)).pairing.getD false) a b).getD default) (names r.past) = _
  rw [PortOrigin.Lineage.actual_patch,found]
  rfl

private def ports (name : Nat → Nat) (vis : Endpoint → Bool) (i j : Nat) (a : Tag) (rank k : Nat) :=
  vis (.port (name (parent i j a rank)) k)

private theorem local_eq (g : Net Tag) (syn u n k) :
    localPort g syn u n k = if unary (tagAt g n) then u n else syn (ordinal g n) (syntaxSlot (tagAt g n) k) := by
  unfold tagAt
  cases h : unary ((g.nodes.lookup n).getD .lam) <;>
    simp [localPort,AffineAdminPatch.projectEnd,h,ordinal,ContractColorExtension.lift] <;> rfl

private theorem active_ports (a b : Tag) (i j : Nat) (name : Nat → Nat) (vis : Endpoint → Bool) (u k) :
    localPort (redex a b) (ports name vis i j a) u 0 k =
      (if unary a then u 0 else vis (.port (name i) (syntaxSlot a k))) ∧
    localPort (redex a b) (ports name vis i j a) u 1 k =
      (if unary b then u 1 else vis (.port (name j) (syntaxSlot b k))) := by
  have t0 : tagAt (redex a b) 0 = a := rfl
  have t1 : tagAt (redex a b) 1 = b := rfl
  simp only [local_eq,t0,t1]
  cases ha : unary a <;> cases hb : unary b <;>
    simp [redex,ordinal,kept,ports,parent,ha,hb] <;> rfl

private theorem mono_congr (h : ∀ e, e ∈ FanNativeWires.ends ws → c e = d e) :
    Mono c ws ↔ Mono d ws := by
  apply forall_congr'; intro x; apply forall_congr'; intro y
  apply forall_congr'; intro edge
  have w : (x,y) ∈ ws := edge
  have first : x ∈ FanNativeWires.ends ws := List.mem_flatMap.mpr ⟨_,w,by simp⟩
  have second : y ∈ FanNativeWires.ends ws := List.mem_flatMap.mpr ⟨_,w,by simp⟩
  rw [h x first,h y second]

theorem tag_live (wf : g.WellFormed nativeSignature boundary) (live : (n,t) ∈ g.nodes) :
    tagAt g n = t := by
  exact congrArg (fun v : Option Tag => v.getD .lam) (PortOrigin.FanResidualReplay.lookup_of_unique
    (PortOrigin.FanResidualReplay.regular_unique (FanNativeWires.Regular.of_wellFormed wf)) live)

private theorem input_iff (wf : g.WellFormed nativeSignature boundary)
    (hit : ActiveAt nativeSignature g i j a b) (name vis) :
    Admits g name vis ↔ ∃ old,
      InputCut g i j a b (paint g name vis old) (ports name vis i j a) := by
  have split (old u : Nat → Bool) :
      onInput i j (paint g name vis old) (localPort (redex a b) (ports name vis i j a) u) =
      paint g name vis (fun n => if n = i then u 0 else if n = j then u 1 else old n) := by
    funext e
    cases e with
    | pin => rfl
    | port n k =>
      by_cases pi : n = i
      · subst n; simp [onInput,paint,tag_live wf hit.2.1,(active_ports a b i j name vis u k).1]
      · by_cases nj : n = j
        · subst n; simp [onInput,paint,pi,tag_live wf hit.2.2.1,(active_ports a b i j name vis u k).2]
        · simp [onInput,paint,pi,nj]
  constructor
  · rintro ⟨h,ok⟩
    let u := fun n : Nat => if n = 0 then h i else h j
    refine ⟨h,u,?_⟩
    rw [split]
    have restore : (fun n => if n = i then u 0 else if n = j then u 1 else h n) = h := by
      funext n; split <;> first | subst_vars; rfl | split <;> subst_vars <;> rfl
    rwa [restore]
  · rintro ⟨old,u,ok⟩
    rw [split] at ok
    exact ⟨_,ok⟩

private theorem output_iff (wf : g.WellFormed nativeSignature boundary)
    (hit : ActiveAt nativeSignature g i j a b) (rule : nativeRhs bit a b = some rhs) (name vis) :
    Admits (contract nativeSignature g i j a b rhs) (residual g.nextId i j a rhs name) vis ↔
      ∃ old, PlugCut g i j a b rhs (paint g name vis old) (ports name vis i j a) := by
  let after := contract nativeSignature g i j a b rhs
  have typed := nativeRhs_valid _ _ _ _ rule
  have wf' : after.WellFormed nativeSignature boundary := by
    exact contract_wellFormed wf hit typed
  let names := residual g.nextId i j a rhs name
  let merge := fun (old u : Nat → Bool) n => if n < g.nextId then old n else u (n-g.nextId)
  have split (old u : Nat → Bool) :
      Mono (update g.nextId (paint g name vis old) (localPort rhs (ports name vis i j a) u)) after.wires ↔
      Mono (paint after names vis (merge old u)) after.wires := by
    apply mono_congr
    intro e present
    cases e with
    | pin => rfl
    | port n k =>
      obtain ⟨t,mem,_⟩ := ReachableSlots.of_wf wf' present
      have tag := tag_live wf' mem
      rcases List.mem_append.mp mem with older|born
      · obtain ⟨orig,_⟩ := List.mem_filter.mp older
        have small := g.lt_nextId_of_mem orig
        simp [update,paint,tag,tag_live wf orig,names,residual,merge,small]
      · obtain ⟨⟨q,v⟩,member,eq⟩ := List.mem_map.mp born
        cases eq
        have beyond : ¬ g.nextId+q < g.nextId := by omega
        simp [update,paint,local_eq,tag,tag_live typed member,names,residual,merge,beyond,ports]
  constructor
  · rintro ⟨h,ok⟩
    refine ⟨h,fun q => h (g.nextId+q),(split ..).mpr ?_⟩
    have restore : merge h (fun q => h (g.nextId+q)) = h := by
      funext n; dsimp [merge]; split <;> first | rfl | congr 1 <;> omega
    rwa [restore]
  · rintro ⟨old,u,ok⟩
    exact ⟨_,(split ..).mp ok⟩

theorem step (wf : g.WellFormed nativeSignature boundary) (hit : ActiveAt nativeSignature g i j a b)
    (shape : shapePreserving a b = true) (rule : nativeRhs bit a b = some rhs) (name vis) :
    Admits g name vis ↔ Admits (contract nativeSignature g i j a b rhs)
        (residual g.nextId i j a rhs name) vis := by
  rw [input_iff wf hit,output_iff wf hit rule]
  exact exists_congr fun _ => AffineAdminContext.shape_fire wf hit shape rule _ _

end S8S10.DemandSkeletonCuts
