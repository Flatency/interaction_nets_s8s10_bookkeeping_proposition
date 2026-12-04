import S8S10.LastCopyDecision

namespace S8S10.PortOrigin.LocalFanPatch

open Schedule (Steps Trace Terminal)
open GroupedReferenceProjection (charge)

/-- Compile a lexical fork once. The dynamic table has just a fan/fan test
    and the records created at the four COMM slots. -/
structure Policy (R : Type) where
  seed : SourceForkRequests.Request → R
  decidePair : Option R → Option R → Bool
  born : R → R → Nat → Option R

abbrev Node (R : Type) := Cell (Option R) Empty

def mask (tag : Tag) (rec : Option R) : Option R :=
  if tag = .dupPos ∨ tag = .dupNeg then rec else none

def decorate (g : Net Tag) (rec : Nat → Option R) : Net (Node R) :=
  ⟨g.nodes.map (fun (i,a) => (i,.core a (mask a (rec i)))),g.wires⟩

theorem decorate_wf (g : Net Tag) (rec : Nat → Option R) (bd : List Polarity) :
    (decorate g rec).wellFormedB (cellSignature _ Empty) bd = g.wellFormedB nativeSignature bd := by
  have ports : (decorate g rec).portList (cellSignature _ Empty) bd = g.portList nativeSignature bd := by
    simp [Net.portList,decorate,List.flatMap_map,cellSignature,nativeSignature]
  simp only [Net.wellFormedB,Net.polarized,ports]
  simp [decorate,List.map_map,Function.comp_def]

variable (K : Policy R)

def newborn (action : Action) (p n : Option R) (slot : Nat) : Option R :=
  match action.pairing with
  | some true => none
  | some false => do K.born (← p) (← n) slot
  | none =>
    if action.positive = .dupPos then p else if action.negative = .dupNeg then n else none

def rule : Node R → Node R → Option (Patch (Option R) Empty)
  | .core a p,.core b n => do
    let d := K.decidePair p n
    let rhs ← nativeRhs d a b
    let action := actionOf a b d
    return ⟨decorate rhs (newborn K action p n),some action⟩
  | .manager _ m,_ => nomatch m
  | _,.manager _ m => nomatch m

def machine : Machine (Option R) Empty where
  rule := rule K
  typed := by
    rintro (⟨a,p⟩ | ⟨_,m⟩) (⟨b,n⟩ | ⟨_,m⟩) patch selected <;> try exact nomatch m
    obtain ⟨rhs,found,eq⟩ := Option.bind_eq_some_iff.mp selected
    cases eq
    change (decorate rhs _).wellFormedB _ (rhsBoundary nativeSignature a b) = true
    rw [decorate_wf]
    exact nativeRhs_valid _ _ _ _ found

def implementation : Implementation (Option R) Empty where
  toMachine := machine K
  initial A t := decorate (compileRoot A t) fun i => (SourceForkRequests.lookup A t i).map K.seed
  decoration A t _ := .core (fun i a => mask a ((SourceForkRequests.lookup A t i).map K.seed))
  initialWF A t closed := by
    change (decorate _ _).wellFormedB _ _ = true
    rw [decorate_wf]
    exact compileRoot_wellFormed A t closed

theorem total : EnabledTotal (implementation K) := by
  rintro _ _ _ _ _ (⟨a,p⟩ | ⟨_,m⟩) (⟨b,n⟩ | ⟨_,m⟩) active <;> try exact nomatch m
  obtain ⟨rhs,found⟩ := Option.isSome_iff_exists.mp
    (nativeRhs_total a b active.2.2.2.1 active.2.2.2.2.1 (K.decidePair p n))
  simp [implementation,machine,rule,found]

/-- Native history is used only to state the representation invariant. -/
def advance (old : Nat → Option R) (f : Frame) (id : Nat) : Option R :=
  if id < f.before.nextId then
    if id = f.positiveId ∨ id = f.negativeId then none else old id
  else newborn K f.action (old f.positiveId) (old f.negativeId) (id - f.before.nextId)

def history (input : Nat → Option SourceForkRequests.Request) : List Frame → Nat → Option R
  | [] => fun i => (input i).map K.seed
  | f :: past => advance K (history input past) f

def input (r : RefState) (i : Nat) :=
  (SourcePlacementRecovery.fork? r i).bind SourceForkRequests.fromOrigin

def records (r : RefState) := history K (input r) r.past
def decode (r : RefState) := decorate r.net (records K r)
def oracle : Oracle := fun r i j => K.decidePair (records K r i) (records K r j)

def eraseNode : Node R → Tag
  | .core a _ => a
  | .manager _ m => nomatch m

theorem erase_decode (r : RefState) : (decode K r).mapLabels eraseNode = r.net := by
  cases r with | mk net fs =>
    cases net
    simp [decode,decorate,Net.mapLabels,eraseNode,List.map_map,Function.comp_def]

theorem init_eq (ct : t.Closed) : decode K (refInit A t) = (implementation K).initial A t := by
  have base : input (refInit A t) = SourceForkRequests.lookup A t := by
    funext i
    rw [input,SourcePlacementRecovery.fork_of_steps (o := fun _ _ _ => false) ct (.nil (s := refInit A t)) i]
    rfl
  change decorate _ (history K (input (refInit A t)) []) = _
  rw [base]; rfl

private theorem alloc (g : Net Tag) (rec : Nat → Option R) : (decorate g rec).nextId = g.nextId := by
  obtain ⟨ns,ws⟩ := g
  induction ns with
  | nil => rfl
  | cons head tail ih => exact congrArg (max (head.1+1)) ih

private theorem newborn_mask (a b : Tag) (d : Bool) (p n : Option R) :
    newborn K (actionOf a b d) (mask a p) (mask b n) = newborn K (actionOf a b d) p n := by
  funext slot
  by_cases ha : a = .dupPos <;> by_cases hb : b = .dupNeg <;>
    simp [newborn,actionOf,mask,ha,hb]

private theorem keys (a b : Tag) (p n : Option R) :
    let x := K.decidePair (mask a p) (mask b n)
    let y := K.decidePair p n
    nativeRhs x a b = nativeRhs y a b ∧ actionOf a b x = actionOf a b y := by
  dsimp only
  by_cases both : a = .dupPos ∧ b = .dupNeg
  · obtain ⟨rfl,rfl⟩ := both
    simp [mask]
  · refine ⟨?_,by simp [actionOf,both]⟩
    cases K.decidePair (mask a p) (mask b n) <;> cases K.decidePair p n <;>
      simp [oracle_irrelevant_off_fans a b both]

private theorem resident {g : Net Tag} {rec : Nat → Option R}
    (mem : (i,.core a p) ∈ (decorate g rec).nodes) : (i,a) ∈ g.nodes ∧ p = mask a (rec i) := by
  obtain ⟨⟨j,b⟩,live,eq⟩ := List.mem_map.mp mem
  cases eq
  exact ⟨live,rfl⟩

private def successor (o : Oracle) (r : RefState) (i j : Nat) (a b : Tag) (rhs : Net Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b rhs,frameOf o r i j a b :: r.past⟩

private theorem successor_eq (active : ActiveAt nativeSignature r.net i j a b)
    (found : nativeRhs (o r i j) a b = some rhs) :
    let old := records K r
    let f := frameOf o r i j a b
    decode K (successor o r i j a b rhs) = contract (cellSignature _ Empty) (decode K r) i j
      (.core a (mask a (old i))) (.core b (mask b (old j)))
      (decorate rhs (newborn K f.action (mask a (old i)) (mask b (old j)))) := by
  intro old f
  let u := successor o r i j a b rhs
  have step : RefFire o r f u := .fire active found
  have common := RefState.initialNet_steps (Steps.cons ⟨f,step⟩ .nil)
  have base : input u = input r := by
    funext n
    simp only [input,SourcePlacementRecovery.fork?,SourcePlacementRecovery.placement,RefState.source?,common]
  have update : records K u = advance K old f := by
    simp only [records,base]; rfl
  change decorate u.net (records K u) = _
  rw [update]
  simp only [u,successor,decode,contract,alloc]
  simp only [decorate,Net.mk.injEq]
  refine ⟨?_,rfl⟩
  simp only [List.map_append,List.filter_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    rintro ⟨id,tag⟩ mem
    obtain ⟨live,away⟩ := List.mem_filter.mp mem
    obtain ⟨l,rr⟩ := Bool.and_eq_true_iff.mp away
    have small := Net.lt_nextId_of_mem live
    simp [advance,old,f,frameOf,small,bne_iff_ne.mp l,bne_iff_ne.mp rr]
  · apply List.map_congr_left
    rintro ⟨slot,tag⟩ mem
    have fresh : ¬ r.net.nextId + slot < r.net.nextId := by omega
    simp [advance,f,frameOf,fresh,newborn_mask,old]

theorem occurrence (step : RefFire (oracle K) r f u) :
    ∃ a b patch, ActiveAt (cellSignature _ Empty) (decode K r) f.positiveId f.negativeId a b ∧
      (machine K).rule a b = some patch ∧ patch.commit = some f.action ∧
      contract (cellSignature _ Empty) (decode K r) f.positiveId f.negativeId a b patch.rhs = decode K u := by
  cases step with
  | @fire i j a b rhs active found =>
    let old := records K r
    have ⟨rk,ak⟩ := keys K a b (old i) (old j)
    have lifted : ActiveAt (cellSignature _ Empty) (decode K r) i j
        (.core a (mask a (old i))) (.core b (mask b (old j))) :=
      ⟨active.1,List.mem_map.mpr ⟨_,active.2.1,rfl⟩,List.mem_map.mpr ⟨_,active.2.2.1,rfl⟩,active.2.2.2⟩
    let action := actionOf a b (oracle K r i j)
    let patch : Patch (Option R) Empty :=
      ⟨decorate rhs (newborn K action (mask a (old i)) (mask b (old j))),some action⟩
    have chosen : (machine K).rule (.core a (mask a (old i))) (.core b (mask b (old j))) = some patch := by
      change rule K (.core a (mask a (old i))) (.core b (mask b (old j))) = _
      simp [rule,rk.trans found,ak,patch,action,oracle,old]
    exact ⟨_,_,patch,lifted,chosen,rfl,(successor_eq K active found).symm⟩

theorem native_step (step : RefFire (oracle K) r f u) :
    Fire (machine K) (graphOf (decode K r)) (charge f) (graphOf (decode K u)) := by
  obtain ⟨_,_,_,live,chosen,paid,target⟩ := occurrence K step
  simpa only [target,paid,noManagers,charge] using Fire.fire live chosen

theorem native_trace (path : Trace (RefFire (oracle K)) fs r u) :
    Trace (Fire (machine K)) (fs.map charge) (graphOf (decode K r)) (graphOf (decode K u)) := by
  induction path with
  | nil => exact .nil
  | cons edge _ ih => exact .cons (native_step K edge) ih

/-- Lift a quotient firing to the chosen well-formed raw net and invert its
    local patch. Equality covers the complete successor and its charge. -/
theorem physical_step (wf : r.net.WellFormed nativeSignature [.neg])
    (step : Fire (machine K) (graphOf (decode K r)) c h) :
    ∃ f u, RefFire (oracle K) r f u ∧ c = charge f ∧ graphOf (decode K u) = h := by
  have dwf : (decode K r).WellFormed (cellSignature _ Empty) [.neg] := by
    change (decorate _ _).wellFormedB _ _ = true
    rw [decorate_wf]; exact wf
  obtain ⟨_,raw,rep⟩ := RepresentativeLift.lift_step (.of_wellFormed dwf) step
  cases raw with
  | @fire i j p n patch live selected =>
    cases p with
    | manager _ m => exact nomatch m
    | core a p =>
      cases n with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨pa,rfl⟩ := resident live.2.1
        obtain ⟨nb,rfl⟩ := resident live.2.2.1
        have active : ActiveAt nativeSignature r.net i j a b := ⟨live.1,pa,nb,live.2.2.2⟩
        obtain ⟨rhs,found,eq⟩ := Option.bind_eq_some_iff.mp selected
        cases eq
        have ⟨rk,ak⟩ := keys K a b (records K r i) (records K r j)
        have native : nativeRhs (oracle K r i j) a b = some rhs := rk.symm.trans found
        refine ⟨_,_,RefFire.fire active native,?_,?_⟩
        · simp only [charge,frameOf,noManagers,oracle,ak]
        · change graphOf (decode K (successor (oracle K) r i j a b rhs)) = h
          rw [successor_eq K active native]
          simpa only [frameOf,oracle,ak] using rep

theorem physical_trace (wf : r.net.WellFormed nativeSignature [.neg])
    (path : Trace (Fire (machine K)) cs (graphOf (decode K r)) h) :
    ∃ fs u, Trace (RefFire (oracle K)) fs r u ∧ cs = fs.map charge ∧ graphOf (decode K u) = h := by
  generalize rep : graphOf (decode K r) = g at path
  induction path generalizing r with
  | nil => exact ⟨[],_,.nil,rfl,rep⟩
  | cons edge _ ih =>
    obtain ⟨f,u,step,paid,after_⟩ := physical_step K wf (rep ▸ edge)
    obtain ⟨fs,v,tail,charges,finish⟩ := ih (FixedReference.wellFormed wf step) after_
    exact ⟨f::fs,v,.cons step tail,by simp [paid,charges],finish⟩

theorem terminal (wf : r.net.WellFormed nativeSignature [.neg]) (halt : Terminal (RefStep (oracle K)) r) :
    Terminal (PhysStep (machine K)) (graphOf (decode K r)) := by
  rintro h ⟨c,edge⟩
  obtain ⟨f,u,step,_⟩ := physical_step K wf edge
  exact halt u ⟨f,step⟩

private theorem live_trace {B : Implementation α Empty} {g : Live B}
    (path : Trace (Fire B.toMachine) cs g.val h) :
    ∃ z : Live B, z.val = h ∧ Trace (LiveFire B) cs g z := by
  generalize same : g.val = raw at path
  induction path generalizing g with
  | nil => exact ⟨g,same,.nil⟩
  | cons edge _ ih =>
    obtain ⟨next,eq,one⟩ := live_admits (s := g) (same ▸ edge)
    obtain ⟨z,out,rest⟩ := ih eq
    exact ⟨z,out,.cons one rest⟩

/-- The exact native frames yield a reachable physical terminal graph
    and charge the very same interactions on the way to it. -/
theorem physical_halt (ct : t.Closed) (path : Trace (RefFire (oracle K)) fs (refInit A t) r)
    (stop : Terminal (RefStep (oracle K)) r) :
    ∃ h, h.val = graphOf (decode K r) ∧ Trace (LiveFire (implementation K)) (fs.map charge) (start _ A t ct) h ∧
      Terminal (RunStep (implementation K)) h := by
  have projected := native_trace K path
  rw [init_eq K ct] at projected
  obtain ⟨h,rep,tr⟩ := live_trace (B := implementation K) (g := start _ A t ct) projected
  have stop' := terminal K (reference_compiled_wellFormed ct path.steps) stop
  refine ⟨h,rep,tr,?_⟩
  rintro z ⟨c,fire⟩
  exact stop' z.val ⟨c,rep ▸ fire⟩

/-- A single native halt fixes the complete physical endpoint and work for
    every maximal schedule of the compiled source. -/
theorem maximal (ct : t.Closed) (path : Trace (RefFire (oracle K)) fs (refInit A t) r)
    (stop : Terminal (RefStep (oracle K)) r)
    (run : Schedule.MaximalRun (RunStep (implementation K)) (start _ A t ct) out) :
    ∃ h, out = some (fs.length,h) ∧ h.val = graphOf (decode K r) ∧
      ∀ {cs}, Trace (LiveFire (implementation K)) cs (start _ A t ct) h →
        Cost.work (managerCount ((implementation K).initial A t)) cs = fs.length := by
  obtain ⟨h,rep,tr,ht⟩ := physical_halt K ct path stop
  have unique := PhysicalSquare.maximal tr.steps ht run
  refine ⟨h,by simpa only [List.length_map] using unique,rep,?_⟩
  intro cs other
  have same := PhysicalSquare.maximal other.steps ht (.finite tr.steps ht)
  have len := congrArg Prod.fst (Option.some.inj same)
  rw [noManagers,(emptyManager_class (implementation K)).work_eq_length other]
  simpa only [List.length_map] using len.symm

end S8S10.PortOrigin.LocalFanPatch
