import S8S10.LampingResidualOrigins
import S8S10.ProducerBindingTransport

namespace S8S10.PortOrigin.LampingContactTransport

open SocketCausality (Tree extract resolve)
open SpreadCopyOrigins (OriginAt)
open ProducerBindingTransport (Same key)
open Schedule (Steps)
open HistoryOracle (LiveFan)

/-- Follow the successive RHS slots along the positive ancestor of a node.
    A consumed cell can spend the next slot only at its own contraction. -/
private def follow (g : Net Tag) (leaf : SocketCausality.Object) (slots : List Nat) :
    List Frame → Option (Nat × List Nat)
  | [] => (resolve g leaf).map fun x => (x.1,slots)
  | f :: fs => do
    let (id,rest) ← follow g leaf slots fs
    if id = f.positiveId then
      let slot :: tail := rest | none
      return (f.before.nextId + slot,tail)
    else if id = f.negativeId then none else return (id,rest)

private def route : Tree → SocketCausality.Object × List Nat
  | .input leaf => (leaf,[])
  | .output _ slot pos _ => ((route pos).1,(route pos).2 ++ [slot])

private theorem follow_extract {id : Nat} (hit : extract g fs id tag = some tree) (tail : List Nat) :
    follow g (route tree).1 ((route tree).2 ++ tail) fs = some (id,tail) := by
  induction fs generalizing id tag tree tail with
  | nil =>
    obtain ⟨name,rfl,_,index⟩ := SocketCausality.base_input hit
    simp [follow,route,index]
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨away,earlier⟩ := SocketCausality.old_input old hit
      simp [follow,ih earlier tail,away.1,away.2]
    · obtain ⟨_,x,_,_,_,left,_,rfl⟩ := SocketCausality.born old hit
      have found := ih left ((id - f.before.nextId) :: tail)
      simp [follow,route,List.append_assoc,found,Nat.add_sub_of_le (Nat.le_of_not_gt old)]

/-- A successful ordered producer name denotes at most one principal pair
    in a given prefix, even when another birth reuses an allocation number. -/
theorem key_injective (l : key r p n = some k) (h : key r a b = some k) : p = a ∧ n = b := by
  obtain ⟨lp,ln⟩ := ProducerBindingTransport.key_iff.mp l
  obtain ⟨rp,rn⟩ := ProducerBindingTransport.key_iff.mp h
  exact ⟨(Prod.mk.inj (Option.some.inj ((follow_extract lp []).symm.trans (follow_extract rp [])))).1,
    (Prod.mk.inj (Option.some.inj ((follow_extract ln []).symm.trans (follow_extract rn [])))).1⟩

private def untouched (id : Nat) (fs : List Frame) := fs.all fun f =>
  decide (id < f.before.nextId ∧ id ≠ f.positiveId ∧ id ≠ f.negativeId)

private theorem seed_kept {id : Nat} (ok : untouched id fs = true) :
    extract g fs id tag = extract g [] id tag := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨⟨old,lp,rp⟩,tail⟩ : (id < f.before.nextId ∧ id ≠ f.positiveId ∧ id ≠ f.negativeId) ∧
      untouched id fs = true := by simpa [untouched] using ok
    simp [extract,old,lp,rp,guard,ih tail]

/-- Check a direct birth from two still-live initial nodes. Source names
    for these two leaves can be verified once for a whole set of schedules. -/
def directBirth (act : Action) (slot l r : Nat) : List Frame → Nat → Bool
  | [],_ => false
  | f :: fs,id =>
    if id < f.before.nextId then decide (id ≠ f.positiveId ∧ id ≠ f.negativeId) && directBirth act slot l r fs id
    else decide (f.action = act ∧ id - f.before.nextId = slot ∧ f.positiveId = l ∧ f.negativeId = r) &&
      untouched l fs && untouched r fs

theorem direct_name {id : Nat}
    (lp : extract g [] l act.positive = some left) (rp : extract g [] r act.negative = some right)
    (patch : nativeRhs (act.pairing.getD false) act.positive act.negative = some rhs)
    (out : rhs.nodes.lookup slot = some tag) (hit : directBirth act slot l r fs id = true) :
    extract g fs id tag = some (.output act slot left right) := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨⟨a,b⟩,tail⟩ : (id ≠ f.positiveId ∧ id ≠ f.negativeId) ∧ directBirth act slot l r fs id = true := by
        simpa [directBirth,old] using hit
      simp [extract,old,a,b,guard,ih tail]
    · simp only [directBirth,if_neg old,Bool.and_eq_true,decide_eq_true_eq] at hit
      obtain ⟨⟨⟨action,idx,pa,na⟩,keepP⟩,keepN⟩ := hit
      simp only [extract,if_neg old,idx]
      change ((nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative).bind _) = _
      simp [patch,out,action,pa,na,seed_kept keepP,seed_kept keepN,lp,rp,guard]

/-- Evaluate the same native birth tree used to identify the contact.
    The input fork table is recovered once from the compilation. -/
private def spread (g : Net Tag) (seed : Nat → Tag → Option OriginAt) : Tree → Tag → Option OriginAt
  | .input name,_ => (resolve g name).bind fun (id,tag) => seed id tag
  | .output a slot pos neg,tag =>
    if a.positive = .lam ∧ a.negative = .dupNeg then do
      let .object obj ← spread g seed pos .lam | none
      let id ← (spread g seed neg .dupNeg).bind OriginAt.request
      SpreadCopyOrigins.output obj id tag slot
    else if a.positive = .lapp ∧ a.negative = .dupNeg then do
      let id ← (spread g seed neg .dupNeg).bind OriginAt.request
      SpreadCopyOrigins.lappOutput id tag slot
    else none

private theorem spread_extract {id : Nat} (hit : extract g fs id tag = some tree) :
    SpreadCopyOrigins.history seed fs id tag = spread g seed tree tag := by
  induction fs generalizing id tag tree with
  | nil =>
    obtain ⟨name,rfl,_,index⟩ := SocketCausality.base_input hit
    simp [SpreadCopyOrigins.history,spread,index]
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨away,earlier⟩ := SocketCausality.old_input old hit
      simpa [SpreadCopyOrigins.history,old,away.1,away.2] using ih earlier
    · obtain ⟨_,_,_,_,_,left,right,rfl⟩ := SocketCausality.born old hit
      have hl := ih left
      have hr := ih right
      simp only [SpreadCopyOrigins.history,if_neg old,spread]
      split <;> rename_i cond
      · simp only [cond.1,cond.2] at hl hr
        rw [hl,hr]
        cases spread g seed _ .lam with
        | none => rfl
        | some x => cases x <;> rfl
      · split
        · rename_i types
          simp only [types.2] at hr
          rw [hr]
        · rfl

def origin (A : Placement) (t : Term) :=
  let g := compileRoot A t
  spread g (SpreadCopyOrigins.initial g t (Compiler.CompiledForks.rootLookup A t))

theorem origin_of_name {id : Nat} (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : SocketCausality.atNode r id tag = some tree) :
    SpreadCopyOrigins.atNode r id tag = origin A t tree tag := by
  simp only [SocketCausality.atNode,RefState.initialNet_of_steps pre] at hit
  simp only [SpreadCopyOrigins.atNode,RefState.source_of_steps ct pre,RefState.initialNet_of_steps pre,
    funext (SourcePlacementRecovery.fork_of_steps ct pre)]
  exact spread_extract hit

private theorem components (ct : t.Closed) (l : Steps (RefStep o) k (refInit A t) r)
    (h : Steps (RefStep o') j (refInit A t) u) (same : Same r p n u a b) :
    SpreadCopyOrigins.atNode r p .dupPos = SpreadCopyOrigins.atNode u a .dupPos ∧
    SpreadCopyOrigins.atNode r n .dupNeg = SpreadCopyOrigins.atNode u b .dupNeg := by
  obtain ⟨_,left,right⟩ := same
  obtain ⟨lp,ln⟩ := ProducerBindingTransport.key_iff.mp left
  obtain ⟨rp,rn⟩ := ProducerBindingTransport.key_iff.mp right
  exact ⟨(origin_of_name ct l lp).trans (origin_of_name ct h rp).symm,
    (origin_of_name ct l ln).trans (origin_of_name ct h rn).symm⟩

theorem pins (ct : t.Closed) (l : Steps (RefStep o) k (refInit A t) r)
    (h : Steps (RefStep o') j (refInit A t) u) (same : Same r p n u a b) :
    LampingForkIncidence.pin r p .dupPos = LampingForkIncidence.pin u a .dupPos ∧
    LampingForkIncidence.pin r n .dupNeg = LampingForkIncidence.pin u b .dupNeg := by
  obtain ⟨hp,hn⟩ := components ct l h same
  constructor <;> funext i <;> simp only [LampingForkIncidence.pin,hp,hn,
    funext (SourcePlacementRecovery.fork_of_steps ct l),funext (SourcePlacementRecovery.fork_of_steps ct h)]

/-- Move the physical event and permute its source residual history independently.
    Both unsuccessful and successful variable/binder queries are preserved. -/
theorem cells {xs ys : Lamping.Lambda.ParallelHistory (LampingProjection.encode v.erase) dst}
    (perm : Lamping.Lambda.PermEq xs ys)
    (ct : t.Closed) (l : Steps (RefStep o) k (refInit A t) r)
    (h : Steps (RefStep o') j (refInit A t) u) (same : Same r p n u a b) :
    LampingResidualOrigins.Cell s v (xs.derivation.paths.map LampingProjection.address) r p n =
    LampingResidualOrigins.Cell s v (ys.derivation.paths.map LampingProjection.address) u a b := by
  obtain ⟨px,nx⟩ := pins ct l h same
  rw [LampingResidualOrigins.cell_permutation perm]
  funext i j var owner
  simp only [LampingResidualOrigins.Cell,px,nx]

/-- The two native lookups locate the very same source cut, copied binder
    and compiler forks. No source address is supplied by the caller. -/
theorem locate (ct : t.Closed) (l : Steps (RefStep o) k (refInit A t) r)
    (h : Steps (RefStep o') j (refInit A t) u) (lr : LiveFan r p n) (lu : LiveFan u a b)
    (same : Same r p n u a b) :
    SpreadCopyMeeting.locate r p n = SpreadCopyMeeting.locate u a b ∧
    SpreadCopyCrossing.locate r p n = SpreadCopyCrossing.locate u a b := by
  obtain ⟨hp,hn⟩ := components ct l h same
  constructor <;> simp only [SpreadCopyMeeting.locate,SpreadCopyCrossing.locate,RefState.source_of_steps ct l,
    RefState.source_of_steps ct h,RefState.initialNet_of_steps l,RefState.initialNet_of_steps h,
    funext (SourcePlacementRecovery.fork_of_steps ct l),funext (SourcePlacementRecovery.fork_of_steps ct h),
    lr,lu,true_and,hp,hn]

/-- The same Lamping graph and the same source event certify both physical
    histories. Each graph checks every candidate binder at all four sockets. -/
theorem realized (ct : t.Closed) (l : Steps (RefStep o) k (refInit A t) r)
    (h : Steps (RefStep o') j (refInit A t) u) (same : Same r p n u a b) :
    LampingForkIncidence.Realized t r p n cut owner body arg d ↔
    LampingForkIncidence.Realized t u a b cut owner body arg d := by
  obtain ⟨px,nx⟩ := pins ct l h same
  simp only [LampingForkIncidence.Realized,PreservesBinding,LampingForkIncidence.Occupied,
    LampingForkIncidence.Cell,px,nx]

theorem explains (ct : t.Closed) (l : Steps (RefStep o) k (refInit A t) r)
    (h : Steps (RefStep o') j (refInit A t) u) (lr : LiveFan r p n) (lu : LiveFan u a b)
    (same : Same r p n u a b) :
    LampingForkIncidence.Explains t r p n d ↔ LampingForkIncidence.Explains t u a b d := by
  obtain ⟨meeting,crossing⟩ := locate ct l h lr lu same
  simp only [LampingForkIncidence.Explains,meeting,crossing,realized ct l h same]

theorem reference_query (ct : t.Closed) (l : Steps (RefStep o) k (refInit A t) r)
    (h : Steps (RefStep o') j (refInit A t) u) (lr : LiveFan r p n) (lu : LiveFan u a b)
    (same : Same r p n u a b) :
    SpreadCopyPairingSpec.query ann comm r p n = SpreadCopyPairingSpec.query ann' comm' u a b := by
  apply Option.ext
  intro d
  rw [LampingForkIncidence.reference_query_iff ct l,LampingForkIncidence.reference_query_iff ct h]
  exact explains ct l h lr lu same

end S8S10.PortOrigin.LampingContactTransport
