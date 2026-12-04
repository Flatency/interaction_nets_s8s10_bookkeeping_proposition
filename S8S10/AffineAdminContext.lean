import S8S10.AffineAdminPatch
import S8S10.ContractColorExtension
import S8S10.ReachableSlots

namespace S8S10.AffineAdminContext

open ContractWire ContractColorExtension AffineAdminPatch
open FanNativeWires (deg ends end_of_wire)
open ContractInventory (jointEnds joint_count)

private def linearB (p : Net Tag) : Bool :=
  let ids := unaryIds p
  let links := projectLinks p
  decide ids.Nodup && ids.all (fun k => deg (.socket k) links == 2) &&
    (jointEnds links).all (fun | .outer e => decide (deg (.outer e) links ≤ 1)
                                | .socket k => ids.contains k)

set_option maxRecDepth 8192 in
private theorem native_linear (h : shapePreserving a b = true) (rule : nativeRhs bit a b = some q) :
    linearB (redex a b) = true ∧ linearB q = true := by
  cases a <;> cases b <;> first | contradiction | skip
  all_goals cases bit <;> cases rule <;> decide +kernel

private theorem mono_ordered (c : Endpoint → Bool) (ws : List Wire) :
    Mono c (((ws.map ordered).foldr insertWire [])) ↔ Mono c ws := by
  have each (w : Wire) (rest : List Wire) : Mono c (w :: rest) ↔ c w.1 = c w.2 ∧ Mono c rest := by
    obtain ⟨x,y⟩ := w
    simp [Mono]; grind
  have ins (w : Wire) (rest : List Wire) : Mono c (insertWire w rest) ↔ c w.1 = c w.2 ∧ Mono c rest := by
    induction rest with
    | nil => exact each w []
    | cons head tail ih =>
      unfold insertWire
      split
      · exact each w _
      · simp only [each,ih]; grind
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map_cons,List.foldr_cons,ins,each,ih]
    obtain ⟨u,v⟩ := w
    unfold ordered
    split <;> simp [eq_comm]

/-- A Boolean coloring of all ordered pins and canonical syntax ports
    extends over the physical unary wires exactly when it colors every
    projected wire monochromatically. -/
private theorem local_iff (valid : linearB q = true) (c : Endpoint → Bool) :
    Mono c (project q).wires ↔ ∃ u, Mono (fun e => lift c u (projectEnd q e)) q.wires := by
  simp only [linearB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  obtain ⟨⟨unique,two⟩,each⟩ := valid
  let links := projectLinks q
  have absent (j : Joint) (h : j ∉ jointEnds links) : deg j links = 0 := by
    rw [joint_count,List.count_eq_zero.mpr h]
  have sockets (k : Nat) : deg (.socket k) links = if k ∈ unaryIds q then 2 else 0 := by
    split
    next h => exact beq_iff_eq.mp (two _ h)
    next h => apply absent; intro m; exact h (List.contains_iff_mem.mp (each _ m))
  have outer (e : Endpoint) : deg (.outer e) links ≤ 1 := by
    by_cases live : Joint.outer e ∈ jointEnds links
    · exact of_decide_eq_true (each _ live)
    · rw [absent _ live]; decide
  unfold project
  rw [mono_ordered,
    ContractColorExtension.glue_iff _ unique sockets outer]
  apply exists_congr
  intro u
  constructor
  · exact fun mono x y edge => mono _ _ (List.mem_map_of_mem (f := fun (x,y) =>
      (projectEnd q x,projectEnd q y)) edge)
  · intro mono x y edge
    obtain ⟨⟨l,r⟩,member,eq⟩ := List.mem_map.mp edge
    cases eq
    exact mono _ _ member

private def boundaryColor (syntaxColor : Nat → Nat → Bool) (seam : Nat → Bool) : Endpoint → Bool
  | .pin k => seam k
  | .port n k => syntaxColor n k

/-- The two physical slots of a unary receive one hidden color. The three
    distinct logical sockets of each surviving syntax node are prescribed
    independently, including slot 1 of each lambda. -/
def localPort (p : Net Tag) (syntaxColor : Nat → Nat → Bool) (hidden : Nat → Bool)
    (n k : Nat) : Bool := lift (boundaryColor syntaxColor (fun _ => false)) hidden (projectEnd p (.port n k))

theorem localPort_of_lookup (found : p.nodes.lookup n = some t) (syn u k) :
    localPort p syn u n k =
      if unary t then u n else syn (((kept p).map Prod.fst).idxOf n) (syntaxSlot t k) := by
  simp only [localPort,projectEnd,found,Option.getD_some]
  split <;> rfl

private theorem local_port (p : Net Tag) (syn : Nat → Nat → Bool) (u seam : Nat → Bool) (n k : Nat) :
    lift (boundaryColor syn seam) u (projectEnd p (.port n k)) = localPort p syn u n k := by
  simp only [projectEnd,localPort]; split <;> rfl

def update (base : Nat) (frame : Endpoint → Bool) (ports : Nat → Nat → Bool) : Endpoint → Bool
  | .pin k => frame (.pin k)
  | .port n k => if n < base then frame (.port n k) else ports (n-base) k

/-- Test the actual contractum while fixing every frame endpoint and every
    retained patch syntax socket. Only unary colors inside the patch vary. -/
def PlugCut (g : Net Tag) (i j : Nat) (a b : Tag) (patch : Net Tag)
    (frame : Endpoint → Bool) (syn : Nat → Nat → Bool) : Prop :=
  ∃ u, Mono (update g.nextId frame (localPort patch syn u))
    (contract nativeSignature g i j a b patch).wires

private theorem old_update {g : Net Tag} (wf : g.WellFormed nativeSignature boundary) (frame : Endpoint → Bool)
    (ports : Nat → Nat → Bool) (seam : Nat → Bool) (e : Endpoint) (mem : e ∈ ends g.wires) :
    oldColor i j width (update g.nextId frame ports) seam c e = oldColor i j width frame seam c e := by
  cases e with
  | pin => rfl
  | port n k =>
    obtain ⟨_,member,_⟩ := ReachableSlots.of_wf wf mem
    have below := g.lt_nextId_of_mem member
    by_cases hi : n = i <;> by_cases hj : n = j <;> cases k <;>
      simp [oldColor,oldEnd,hi,hj,update,lift,below] <;> split <;> rfl

private theorem plug_iff (wf : g.WellFormed nativeSignature boundary) (active : ActiveAt nativeSignature g i j a b)
    (typed : ValidRHS nativeSignature a b p) (linear : linearB p = true) (frame syn) :
    PlugCut g i j a b p frame syn ↔ ∃ seam,
      Mono (oldColor i j a.aux.length frame seam false) g.wires ∧
      Mono (boundaryColor syn seam) (project p).wires := by
  have old (u seam) :
      Mono (oldColor i j a.aux.length (update g.nextId frame (localPort p syn u)) seam false) g.wires ↔
      Mono (oldColor i j a.aux.length frame seam false) g.wires := by
    apply forall_congr'; intro x; apply forall_congr'; intro y
    apply forall_congr'; intro edge
    rw [old_update wf _ _ _ _ (end_of_wire (Or.inl edge)),
      old_update wf _ _ _ _ (end_of_wire (Or.inr edge))]
  have fresh (u seam) :
      rhsColor g.nextId (update g.nextId frame (localPort p syn u)) seam =
        (fun e => lift (boundaryColor syn seam) u (projectEnd p e)) := by
    funext e
    cases e with
    | pin => rfl
    | port n k =>
      rw [local_port]
      have high : ¬ g.nextId + n < g.nextId := by omega
      simp [rhsColor,newEnd,lift,update,high]
  constructor
  · rintro ⟨u,mono⟩
    obtain ⟨seam,res,patch⟩ := (contract_iff wf active typed _ false).mp mono
    rw [fresh] at patch
    exact ⟨seam,(old ..).mp res,(local_iff linear _).mpr ⟨u,patch⟩⟩
  · rintro ⟨seam,res,cut⟩
    obtain ⟨u,patch⟩ := (local_iff linear _).mp cut
    exact ⟨u,(contract_iff wf active typed _ false).mpr ⟨seam,(old ..).mpr res,by rwa [fresh]⟩⟩

/-- An arbitrary incident frame, including one joining two seam sockets,
    has the same visible cuts when physically plugged with the open active
    pair or with its actual shape-preserving native contractum. -/
theorem shape_plug (wf : g.WellFormed nativeSignature boundary) (active : ActiveAt nativeSignature g i j a b)
    (shape : shapePreserving a b = true) (rule : nativeRhs bit a b = some rhs) (frame syn) :
    PlugCut g i j a b (redex a b) frame syn ↔ PlugCut g i j a b rhs frame syn := by
  obtain ⟨redexWF,same,_⟩ := shape_incidence a b bit shape rule
  obtain ⟨lhs,rhsLinear⟩ := native_linear shape rule
  rw [plug_iff wf active redexWF lhs,plug_iff wf active (nativeRhs_valid _ _ _ _ rule) rhsLinear,same]

theorem native_plug (wf : g.WellFormed nativeSignature boundary) (active : ActiveAt nativeSignature g i j a b)
    (admin : administrative a b = true) (rule : nativeRhs bit a b = some rhs) (frame syn) :
    PlugCut g i j a b (redex a b) frame syn ↔ PlugCut g i j a b rhs frame syn :=
  shape_plug wf active (shape_of_administrative admin) rule frame syn

def onInput (i j : Nat) (frame : Endpoint → Bool) (ports : Nat → Nat → Bool) : Endpoint → Bool
  | .pin k => frame (.pin k)
  | .port n k => if n = i then ports 0 k else if n = j then ports 1 k else frame (.port n k)

/-- Original graph, with its contracted syntax cells named in redex order.
    All exterior endpoints keep precisely the prescribed frame coloring. -/
def InputCut (g : Net Tag) (i j : Nat) (a b : Tag) (frame : Endpoint → Bool) (syn : Nat → Nat → Bool) : Prop :=
  ∃ u, Mono (onInput i j frame (localPort (redex a b) syn u)) g.wires

private theorem redex_wires (a b : Tag) (seam : Nat → Bool) (ports : Nat → Nat → Bool) :
    Mono (boundaryColor ports seam) (redex a b).wires ↔
      ports 0 0 = ports 1 0 ∧
      (∀ k, k < a.aux.length → seam k = ports 0 (k+1)) ∧
      (∀ k, k < b.aux.length → seam (a.aux.length+k) = ports 1 (k+1)) := by
  constructor
  · intro h
    refine ⟨h (.port 0 0) (.port 1 0) (by simp [redex]),fun k hk => h (.pin k) (.port 0 (k+1)) ?_,
      fun k hk => h (.pin (a.aux.length+k)) (.port 1 (k+1)) ?_⟩
    · simp [redex,hk]
    · simp [redex,hk]
  · rintro ⟨p,l,r⟩ x y member
    simp [redex] at member
    rcases member with ⟨rfl,rfl⟩ | ⟨k,h,rfl,rfl⟩ | ⟨k,h,rfl,rfl⟩
    · exact p
    · exact l k h
    · simpa [boundaryColor,Nat.add_comm] using r k h

private theorem principal_color (wf : g.WellFormed nativeSignature boundary)
    (active : ActiveAt nativeSignature g i j a b) (c d : Bool) (frame seam) :
    Mono (oldColor i j width frame seam c) g.wires → Mono (oldColor i j width frame seam d) g.wires := by
  have dropped (e : Endpoint) : oldEnd i j width e = none ↔ e = .port i 0 ∨ e = .port j 0 := by
    cases e with
    | pin => simp [oldEnd]
    | port n k => by_cases hi : n = i <;> by_cases hj : n = j <;> cases k <;> simp_all [oldEnd]
  have paired {x y : Endpoint} (w : g.HasWire x y) :
      oldEnd i j width x = none → oldEnd i j width y = none := by
    rw [dropped,dropped]
    rintro (rfl | rfl)
    · exact .inr (unique_mate (ContractWirePath.ends_unique wf) w active.2.2.2.2.2)
    · exact .inl (unique_mate (ContractWirePath.ends_unique wf) w active.2.2.2.2.2.symm)
  intro old x y edge
  have before := old _ _ edge
  cases hx : oldEnd i j width x with
  | none => simp [oldColor,hx,paired (Or.inl edge) hx]
  | some =>
    cases hy : oldEnd i j width y with
    | none => have bad := paired (Or.inr edge) hy; simp [hx] at bad
    | some => simpa [oldColor,hx,hy] using before

private theorem input_frame (wf : g.WellFormed nativeSignature boundary)
    (active : ActiveAt nativeSignature g i j a b) (ports : Nat → Nat → Bool) (frame seam)
    (localWires : Mono (boundaryColor ports seam) (redex a b).wires) :
    Mono (onInput i j frame ports) g.wires ↔ Mono (oldColor i j a.aux.length frame seam false) g.wires := by
  obtain ⟨principal,left,right⟩ := (redex_wires ..).mp localWires
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have eq {e f} (edge : g.HasWire e f) :
      oldColor i j a.aux.length frame seam (ports 0 0) e = onInput i j frame ports e := by
    cases e with
    | pin => rfl
    | port n k =>
      by_cases hi : n = i
      · subst n
        have bound := FanNativeWires.slot_of_wire reg active.2.1 edge
        cases k with
        | zero => simp [oldColor,oldEnd,onInput]
        | succ k => simpa [oldColor,oldEnd,onInput,lift] using left k (by omega)
      · by_cases hj : n = j
        · subst n
          have bound := FanNativeWires.slot_of_wire reg active.2.2.1 edge
          cases k with
          | zero => simpa [oldColor,oldEnd,onInput,hi] using principal
          | succ k => simpa [oldColor,oldEnd,onInput,hi,lift] using right k (by omega)
        · simp [oldColor,oldEnd,onInput,hi,hj,lift]
  constructor
  · intro old
    apply principal_color wf active (ports 0 0) false
    intro x y edge
    rw [eq (Or.inl edge),eq (Or.inr edge)]
    exact old _ _ edge
  · intro res x y edge
    have c := principal_color wf active false (ports 0 0) _ _ res _ _ edge
    rw [eq (Or.inl edge),eq (Or.inr edge)] at c
    exact c

private theorem actual_local (p : Net Tag) (syn u seam) :
    (fun e => lift (boundaryColor syn seam) u (projectEnd p e)) = boundaryColor (localPort p syn u) seam := by
  funext e
  cases e with
  | pin => rfl
  | port n k => exact local_port .. 

/-- Literal before/after cut equivalence for one physical contraction.
    Syntax sockets in the active pair and in its replacement are named by
    their retained ordinal and canonical APP orientation. This fixes each
    fan's branch slots individually, including when the demand crosses it. -/
theorem shape_fire (wf : g.WellFormed nativeSignature boundary) (active : ActiveAt nativeSignature g i j a b)
    (shape : shapePreserving a b = true) (rule : nativeRhs bit a b = some rhs) (frame syn) :
    InputCut g i j a b frame syn ↔ PlugCut g i j a b rhs frame syn := by
  have linear := (native_linear shape rule).1
  rw [← shape_plug wf active shape rule,plug_iff wf active (shape_incidence a b bit shape rule).1 linear]
  constructor
  · rintro ⟨u,mono⟩
    let p := localPort (redex a b) syn u
    let width := a.aux.length
    let seam (k : Nat) := if k < width then p 0 (k+1) else p 1 (k-width+1)
    have principal : p 0 0 = p 1 0 := by
      have edge := active.2.2.2.2.2
      have ne := active.1.symm
      rcases edge with w | w
      · simpa [onInput,ne,p] using mono _ _ w
      · simpa [onInput,ne,p] using (mono _ _ w).symm
    have localWires : Mono (boundaryColor p seam) (redex a b).wires := by
      apply (redex_wires ..).mpr
      exact ⟨principal, fun k h => by simp [seam,width,h],
        fun k _ => by simp [seam,width,show ¬a.aux.length+k < a.aux.length by omega]⟩
    refine ⟨seam,(input_frame wf active p frame seam localWires).mp mono,(local_iff linear _).mpr ⟨u,?_⟩⟩
    rwa [actual_local]
  · rintro ⟨seam,res,cut⟩
    obtain ⟨u,inside⟩ := (local_iff linear _).mp cut
    rw [actual_local] at inside
    exact ⟨u,(input_frame wf active _ frame seam inside).mpr res⟩

theorem native_fire (wf : g.WellFormed nativeSignature boundary) (active : ActiveAt nativeSignature g i j a b)
    (admin : administrative a b = true) (rule : nativeRhs bit a b = some rhs) (frame syn) :
    InputCut g i j a b frame syn ↔ PlugCut g i j a b rhs frame syn :=
  shape_fire wf active (shape_of_administrative admin) rule frame syn

/-- Read the native patch and the preserved cut directly from a physical
    reference step. Fresh local IDs are offsets from the input allocator. -/
theorem raw_step (wf : r.net.WellFormed nativeSignature boundary) (step : RefFire o r f t)
    (shape : shapePreserving f.action.positive f.action.negative = true) :
    ∃ rhs, nativeRhs (o r f.positiveId f.negativeId) f.action.positive f.action.negative = some rhs ∧
      ∀ frame syn, InputCut r.net f.positiveId f.negativeId f.action.positive f.action.negative frame syn ↔
        ∃ u, Mono (update r.net.nextId frame (localPort rhs syn u)) t.net.wires := by
  cases step with
  | fire active rule =>
    exact ⟨_, rule, fun frame syn => shape_fire wf active shape rule frame syn⟩

end S8S10.AffineAdminContext
