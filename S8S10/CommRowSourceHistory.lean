import S8S10.CommPortHistories
import S8S10.ProducerShellRows

namespace S8S10.PortOrigin.CommRowSourceHistory

open Source (Addr)
open Development (Marked)
open TotalProducerHistory (Tree)
open CompiledSiteNames (Name)
open CompleteMeetingKeys (Key)
open CompletePortLamping (Arm Ports PortMap ports table lexical transported)
open CommPortBindings (row column joint carry)
open FiniteSourceHistory (initial run)

abbrev Producer := Tree Name

/-- Read the row number at the principal boundary pin in the native RHS. -/
def rowIndex : Producer → Option Bool
  | .input _ => none
  | .output act slot _ _ => BilateralPortGeometry.row act slot

theorem row_index (p n : Producer) (i : Bool) : rowIndex (row p n i) = some i :=
  BilateralPortGeometry.row_iff.mpr ⟨rfl,rfl⟩

def columnIndex : Producer → Option Bool
  | .input _ => none
  | .output act slot _ _ => GroupedResidualPins.commPort act slot

theorem column_index (p n : Producer) (j : Bool) : columnIndex (column p n j) = some j :=
  GroupedResidualPins.port_iff.mpr ⟨rfl,rfl⟩

/-- Four actual lexical wires are required at the birth of a negative row. -/
def full (s : Marked) (q : Ports) : Bool :=
  [false,true].all fun i => [false,true].all fun j => ProducerShellExamples.cell s q i j == some true

theorem full_iff (s : Marked) (q : Ports) : full s q = true ↔
    ∀ i j, ∃ l r v a, q.positive i = some l ∧ q.negative j = some r ∧
      Source.binderAt s.erase v = some a ∧ l v a = true ∧ r v a = true := by
  have each : full s q = true ↔ ∀ i j, ProducerShellExamples.cell s q i j = some true := by
    simp [full,Bool.forall_bool,and_assoc]
  rw [each]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  cases l : q.positive i <;> cases r : q.negative j <;>
    simp [ProducerShellExamples.cell,l,r,ProducerShellExamples.wire_iff]

theorem full_select (s : Marked) (q : Ports) : full s q = true ↔
    BindingChoice.select (table s (lexical s) q) = some false := by
  let w := table s (lexical s) q
  have one (i j : Bool) : ProducerShellExamples.cell s q i j = some true ↔ BindingChoice.binding w i j := by
    rw [← ProducerShellExamples.cell_exact]
    unfold BindingChoice.binding
    change ((w i j).map fun xs => !xs.isEmpty) = some true ↔ _
    cases h : w i j <;> simp
  have occ : full s q = true ↔ ∀ i j, BindingChoice.binding w i j := by
    simp only [← one]
    simp [full,Bool.forall_bool,and_assoc]
  rw [occ]
  constructor
  · intro seen
    refine BindingChoice.select_by_occupancy false (fun i j => ?_) (fun i j => ?_)
    · change (w i j).isSome = true
      cases h : w i j with
      | none => simpa [BindingChoice.binding,h] using seen i j
      | some => rfl
    · exact ⟨fun _ => Patch.supports_comm i j,fun _ => seen i j⟩
  · intro selected i j
    exact ((((BindingChoice.select_eq_some_iff w false).mp selected).2 false).mpr rfl i j).mp (Patch.supports_comm i j)

def old (t : Term) (g : Net Tag) (p : Producer) :=
  CompleteMeetingKeys.legacy (SourcePlacementRecovery.fromGraph g) t g p

def event (t : Term) (g : Net Tag) (p : Producer) (s : Marked) :=
  (old t g p).bind (LampingProducerPorts.event g s)

theorem event_step (hit : event t g p s = some (v,u)) : FiniteSourceHistory.step s v = some u := by
  obtain ⟨_,_,ev⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,_,fired⟩ := LampingProducerPorts.event_source ev
  exact fired

/-- Use the current positive producer's own beta. The negative auxiliaries
    transport the two saved cells of the actual row through the entire suffix. -/
def afterRow (t : Term) (g : Net Tag) (p : Producer) (i : Bool) (q : Ports)
    (birth before after : Marked) (ds : List Addr) : Ports :=
  ⟨fun side => do
      let tree ← old t g p
      let pin ← LampingProducerPorts.positive g after tree side
      return fun v a => pin.admits before after v a,
    fun j => carry birth ds (joint (q.positive i) (q.negative j))⟩

/-- A positive column can face an operand at the very same source event.
    All its positive auxiliaries retain their original parent cell. -/
def atColumn (P : PortMap) (t : Term) (g : Net Tag) (n : Producer) (j : Bool)
    (q : Ports) (xs : List Addr) (s : Marked) : Ports :=
  ⟨fun i => joint (q.positive i) (q.negative j),P t g false n xs s⟩

/-- All births belong to one finite ordinary source script. The previously
    admitted wires (with their occurrence/binder tests) are the data passed
    down to a daughter; her parent pair is recovered from her native name. -/
inductive Reads (P : PortMap) (t : Term) (g : Net Tag) : Key → List Addr → Marked → Ports → Prop where
  | base {p n ps s} (leaf : rowIndex n = none) (head : columnIndex p = none)
      (legal : run (initial t) ps = some s) :
      Reads P t g (p,n) ps s (ports P t g (p,n) ps s)
  | inheritRow {p n ps birth q ds before cut after} (pos : Producer) (i : Bool)
      (prior : Reads P t g (p,n) ps birth q) (occupied : full birth q = true)
      (later : run birth ds = some before) (found : event t g pos before = some (cut,after)) :
      Reads P t g (pos,row p n i) (ps ++ ds ++ [cut]) after
        (afterRow t g pos i q birth before after (ds ++ [cut]))
  | inheritColumn {p n ps s q} (neg : Producer) (j : Bool) (other : rowIndex neg = none)
      (prior : Reads P t g (p,n) ps s q) (occupied : full s q = true) :
      Reads P t g (column p n j,neg) ps s (atColumn P t g neg j q ps s)

theorem Reads.legal (h : Reads P t g nm xs s q) : run (initial t) xs = some s := by
  induction h with
  | base _ _ ran => exact ran
  | inheritRow pos i prior occupied later found ih =>
    simp [FiniteSourceHistory.run_append,ih,later,FiniteSourceHistory.run,event_step found]
  | inheritColumn _ _ _ _ _ ih => exact ih

theorem base_iff (leaf : rowIndex n = none) (head : columnIndex p = none) : Reads P t g (p,n) xs s q ↔
    run (initial t) xs = some s ∧ q = ports P t g (p,n) xs s := by
  constructor
  · intro h
    cases h with
    | base _ _ ran => exact ⟨ran,rfl⟩
    | inheritRow => rw [row_index] at leaf; contradiction
    | inheritColumn => rw [column_index] at head; contradiction
  · rintro ⟨ran,rfl⟩; exact .base leaf head ran

theorem row_iff : Reads P t g (pos,row p n i) xs s q ↔
    ∃ ps birth prev ds before cut, Reads P t g (p,n) ps birth prev ∧ full birth prev = true ∧
      run birth ds = some before ∧ event t g pos before = some (cut,s) ∧ xs = ps ++ ds ++ [cut] ∧
      q = afterRow t g pos i prev birth before s (ds ++ [cut]) := by
  constructor
  · intro h
    generalize eqN : (pos,row p n i) = k at h
    cases h with
    | base leaf _ ran => cases eqN; rw [row_index] at leaf; contradiction
    | inheritRow head j prior four go ev =>
      obtain ⟨headEq,shape⟩ := Prod.mk.inj eqN
      obtain ⟨_,which,ep,en⟩ := TotalProducerHistory.Tree.output.inj shape
      have eq : i = j := by cases i <;> cases j <;> simp_all
      subst_vars
      exact ⟨_,_,_,_,_,_,prior,four,go,ev,rfl,rfl⟩
    | inheritColumn neg _ other =>
      have en : row p n i = neg := congrArg Prod.snd eqN
      rw [← en,row_index] at other
      contradiction
  · rintro ⟨_,_,_,_,_,_,prior,four,go,ev,rfl,rfl⟩
    exact .inheritRow pos i prior four go ev

theorem column_iff (leaf : rowIndex neg = none) : Reads P t g (column p n j,neg) xs s q ↔
    ∃ prev, Reads P t g (p,n) xs s prev ∧ full s prev = true ∧ q = atColumn P t g neg j prev xs s := by
  constructor
  · intro h
    generalize eqK : (column p n j,neg) = k at h
    cases h with
    | base _ head => cases eqK; rw [column_index] at head; contradiction
    | inheritRow => have en := congrArg Prod.snd eqK; rw [show neg = _ from en,row_index] at leaf; contradiction
    | inheritColumn _ side _ prior four =>
      obtain ⟨shape,negEq⟩ := Prod.mk.inj eqK
      obtain ⟨_,which,ep,en⟩ := TotalProducerHistory.Tree.output.inj shape
      have eq : j = side := by cases j <;> cases side <;> simp_all
      subst_vars
      exact ⟨_,prior,four,rfl⟩
  · rintro ⟨_,prior,four,rfl⟩; exact .inheritColumn neg j leaf prior four

/-- Depth counts consecutive negative row births in the actual producer name. -/
def depth : Producer → Nat
  | .input _ => 0
  | .output a k _ n => if (BilateralPortGeometry.row a k).isSome then depth n + 1 else 0

theorem depth_base (leaf : rowIndex n = none) : depth n = 0 := by
  cases n with
  | input => rfl
  | output a k p n => simp [rowIndex] at leaf; simp [depth,leaf]

theorem depth_row (p n : Producer) (i : Bool) : depth (row p n i) = depth n + 1 := by
  have index : BilateralPortGeometry.row CommPortBindings.comm i.toNat = some i := row_index p n i
  simp [depth,index]

theorem Reads.depth_bound (h : Reads P t g nm xs s q) : depth nm.2 ≤ xs.length := by
  induction h with
  | base leaf => simp [depth_base leaf]
  | inheritRow pos i prior occupied later found ih =>
    simp only [depth_row,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega
  | inheritColumn _ _ other => simp [depth_base other]

def reportsWith (e : Term → List Addr → Marked → Addr → Addr → Prop) (P : PortMap) : CompleteKeyReference.Reports :=
  fun t g k xs w => ∃ s q, Reads P t g k xs s q ∧ table s (e t xs s) q = w

abbrev reports := reportsWith transported

/-- Existing four-port theorems apply directly at any contact with two base
    producers. This works for physical graph, transported and lexical edges. -/
theorem base_reports (neg : rowIndex n = none) (pos : columnIndex p = none) :
    reportsWith e P t g (p,n) xs w ↔ CompletePortLamping.reports P e t g (p,n) xs w := by
  constructor
  · rintro ⟨s,q,h,tableEq⟩
    obtain ⟨ran,rfl⟩ := (base_iff neg pos).mp h
    exact ⟨s,ran,tableEq⟩
  · rintro ⟨s,ran,tableEq⟩
    exact ⟨s,_,.base neg pos ran,tableEq⟩

theorem lexical_iff (ct : t.Closed) : reports P t g k xs w ↔ reportsWith (fun _ _ => lexical) P t g k xs w := by
  apply exists_congr; intro s
  apply exists_congr; intro q
  apply and_congr_right; intro h
  have eq : transported t xs s = lexical s := funext fun _ => funext fun _ => propext (AddressWireTransport.input ct h.legal)
  simp only [eq]

end S8S10.PortOrigin.CommRowSourceHistory
