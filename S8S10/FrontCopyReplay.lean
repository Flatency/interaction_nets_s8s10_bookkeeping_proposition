import S8S10.FrontCopyMachine
import S8S10.FrontCopySeed
import S8S10.ContractWellFormed
import S8S10.LineageWaiting

namespace S8S10.PortOrigin.FrontCopyReplay

open GroupedRequestMachine (Node Record decorate erase init)
open GroupedRequestOrigins (decision)
open FrontCopyMachine (machine rule newborn)
open GroupedReferenceProjection (charge)

abbrev Labels := Nat → Tag → Record

/-- A reverse-chronological native frame names the two parents and, by
    its recorded action, the patch. No physical records enter this fold. -/
def advance (old : Labels) (f : Frame) : Labels := fun id tag =>
  if id < f.before.nextId then
    if id = f.positiveId ∨ id = f.negativeId then none else old id tag
  else do
    let a := f.action.positive
    let b := f.action.negative
    let rhs ← nativeRhs (f.action.pairing.getD false) a b
    newborn a b (old f.positiveId a) (old f.negativeId b) rhs (id - f.before.nextId)

def history (base : Labels) : List Frame → Labels
  | [] => base
  | f::fs => advance (history base fs) f

def records (r : RefState) := history (FrontCopySeed.seed r) r.past
def decode (r : RefState) := decorate r.net (records r)
def oracle : Oracle := fun r i j =>
  (decision .dupPos .dupNeg (records r i .dupPos) (records r j .dupNeg)).getD false

theorem decode_initial (A : Placement) (closed : t.Closed) : decode (refInit A t) = init A t := by
  simp only [decode,records,FrontCopySeed.seed_eq (r := refInit A t) rfl closed]
  rfl

private theorem resident {g : Net Tag} {labels : Labels}
    (mem : (n,.core a p) ∈ (decorate g labels).nodes) : (n,a) ∈ g.nodes ∧ labels n a = p := by
  obtain ⟨⟨i,b⟩,live,eq⟩ := List.mem_map.mp mem
  cases eq
  exact ⟨live,rfl⟩

private theorem redecorate {g : Net Node} {labels : Labels}
    (known : ∀ i a p, (i,.core a p) ∈ g.nodes → labels i a = p) : decorate (erase g) labels = g := by
  cases g with
  | mk ns ws =>
    simp only [decorate,erase,Net.mapLabels,List.map_map,Net.mk.injEq,and_true]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    rintro ⟨i,c⟩ mem
    cases c with
    | manager _ m => exact nomatch m
    | core a p => exact Prod.ext rfl (congrArg (Cell.core a) (known i a p mem))

private theorem physical_shape (r : RefState) (i j : Nat) (a b : Tag)
    (found : rule (.core a (records r i a)) (.core b (records r j b)) = some patch) :
    ∃ rhs, nativeRhs (oracle r i j) a b = some rhs ∧
      patch = ⟨decorate rhs (fun slot _ => newborn a b (records r i a) (records r j b) rhs slot),
        some (actionOf a b (oracle r i j))⟩ := by
  obtain ⟨bit,choice,more⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨rhs,actual,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  by_cases both : a = .dupPos ∧ b = .dupNeg
  · obtain ⟨rfl,rfl⟩ := both
    have same : oracle r i j = bit := by simp [oracle,choice]
    exact ⟨rhs,same ▸ actual,by rw [same]⟩
  · have same : nativeRhs (oracle r i j) a b = nativeRhs bit a b := by
      cases oracle r i j <;> cases bit <;> simp [oracle_irrelevant_off_fans a b both]
    exact ⟨rhs,same.trans actual,by simp [actionOf,both]⟩

def successor (r : RefState) (i j : Nat) (a b : Tag) (rhs : Net Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b rhs,frameOf oracle r i j a b :: r.past⟩

/-- Reconstructing after a contraction gives the actual records on all
    surviving and newborn nodes, not just equality of the two fan keys. -/
theorem decode_successor (r : RefState) (i j : Nat) (a b : Tag)
    (actual : nativeRhs (oracle r i j) a b = some rhs) :
    decode (successor r i j a b rhs) = contract (cellSignature Record Empty) (decode r) i j
      (.core a (records r i a)) (.core b (records r j b))
      (decorate rhs (fun slot _ => newborn a b (records r i a) (records r j b) rhs slot)) := by
  let u := successor r i j a b rhs
  let next := contract (cellSignature Record Empty) (decode r) i j
    (.core a (records r i a)) (.core b (records r j b))
    (decorate rhs (fun slot _ => newborn a b (records r i a) (records r j b) rhs slot))
  have bare : erase next = u.net := by simp [next,u,successor,GroupedReferenceProjection.erase_contract,decode]
  change decorate u.net (records u) = next
  rw [← bare]
  apply redecorate
  have base : FrontCopySeed.seed u = FrontCopySeed.seed r := FrontCopySeed.seed_congr rfl
  have updated : records u = advance (records r) (frameOf oracle r i j a b) := by
    simp only [records,base]; rfl
  have alloc : (decode r).nextId = r.net.nextId := by
    rw [← GroupedReferenceProjection.erase_next,decode,GroupedRequestMachine.erase_decorate]
  intro k tag rec mem
  rw [updated]
  change (k,.core tag rec) ∈ (decode r).nodes.filter _ ++ (rhs.nodes.map _).map _ at mem
  rcases List.mem_append.mp mem with kept | fresh
  · obtain ⟨old,ok⟩ := List.mem_filter.mp kept
    change (k != i && k != j) = true at ok
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    have small := Net.lt_nextId_of_mem (resident old).1
    simpa [advance,frameOf,small,bne_iff_ne.mp left,bne_iff_ne.mp right] using (resident old).2
  · rw [List.map_map] at fresh
    obtain ⟨⟨slot,t⟩,_,eq⟩ := List.mem_map.mp fresh
    cases eq
    have beyond : ¬ r.net.nextId + slot < r.net.nextId := by omega
    simp only [advance,frameOf,alloc,if_neg beyond]
    change ((nativeRhs ((actionOf a b (oracle r i j)).pairing.getD false) a b).bind _) = _
    rw [Lineage.actual_patch,actual]
    simp [actionOf]

private theorem native_active (h : ActiveAt (cellSignature Record Empty) (decode r) i j (.core a p) (.core b n)) :
    ActiveAt nativeSignature r.net i j a b := ⟨h.1,(resident h.2.1).1,(resident h.2.2.1).1,h.2.2.2⟩

private theorem decorated_active (h : ActiveAt nativeSignature r.net i j a b) :
    ActiveAt (cellSignature Record Empty) (decode r) i j (.core a (records r i a)) (.core b (records r j b)) :=
  ⟨h.1,List.mem_map.mpr ⟨_,h.2.1,rfl⟩,List.mem_map.mpr ⟨_,h.2.2.1,rfl⟩,h.2.2.2⟩

theorem physical_step {r : RefState} (wf : (decode r).WellFormed (cellSignature Record Empty) [.neg])
    (step : Fire machine (graphOf (decode r)) c h) :
    ∃ f u, RefFire oracle r f u ∧ c = charge f ∧ graphOf (decode u) = h := by
  obtain ⟨raw,fire,rep⟩ := RepresentativeLift.lift_step (.of_wellFormed wf) step
  cases fire with
  | @fire i j pa nb patch live selected =>
    cases pa with
    | manager _ m => exact nomatch m
    | core a p => cases nb with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain rfl := (resident live.2.1).2.symm
        obtain rfl := (resident live.2.2.1).2.symm
        obtain ⟨rhs,native,rfl⟩ := physical_shape r i j a b selected
        refine ⟨_,successor r i j a b rhs,.fire (native_active live) native,?_,?_⟩
        · simp [charge,frameOf,noManagers]
        · rwa [decode_successor r i j a b native]

/-- The selected physical patch is at the exact principals recorded in the
    native frame. This also recovers the charged action and the successor. -/
theorem native_occurrence {r : RefState} (step : RefFire oracle r f u)
    (all : ∀ i j a b, ActiveAt (cellSignature Record Empty) (decode r) i j a b →
      ∃ patch, rule a b = some patch) :
    ∃ a b patch, ActiveAt (cellSignature Record Empty) (decode r) f.positiveId f.negativeId a b ∧
      rule a b = some patch ∧ patch.commit = some f.action ∧
      decode u = contract (cellSignature Record Empty) (decode r) f.positiveId f.negativeId a b patch.rhs := by
  cases step with
  | @fire i j a b rhs live native =>
    have pair := decorated_active live
    obtain ⟨patch,found⟩ := all _ _ _ _ pair
    obtain ⟨rhs',hit,eq⟩ := physical_shape r i j a b found
    cases Option.some.inj (native.symm.trans hit)
    cases eq
    exact ⟨_,_,_,pair,found,rfl,decode_successor r i j a b native⟩

theorem native_step {r : RefState} (step : RefFire oracle r f u)
    (all : ∀ i j a b, ActiveAt (cellSignature Record Empty) (decode r) i j a b →
      ∃ patch, rule a b = some patch) :
    Fire machine (graphOf (decode r)) (charge f) (graphOf (decode u)) := by
  obtain ⟨a,b,patch,live,hit,action,target⟩ := native_occurrence step all
  rw [target]
  simpa only [action,noManagers,charge] using Fire.fire (B := machine) live hit

end S8S10.PortOrigin.FrontCopyReplay
