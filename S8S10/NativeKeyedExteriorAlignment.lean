import S8S10.NativeKeyedExteriorRead
import S8S10.NativeKeyedOwnerTransport
import S8S10.NativeKeyedObservedKeys

namespace S8S10.PortOrigin.NativeKeyedExteriorAlignment
open NativeBalancedFanRead (rawMove rawRead)
open NativeKeyedBetaLeaf (ReadSafe)
open NativeKeyedExteriorRead (Uninspected)
open NativeKeyedOwnerTransport (Aligned)
open NativeKeyedObservedKeys (headKeys observed)
open NativeKeyedBetaScopeDemand (queried)

/-- Exact finite cursor transport, including the actual successor stack
and positive-key observations. Only the first entrance may be rerouted. -/
def Preserved [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K)
    (h : Net Tag) (nextKey : Nat → Tag → K) :
    Nat → FanContext.Context K → Endpoint → Endpoint → Prop
  | 0,_,_,_ => True
  | k+1,ctx,e,q => headKeys g key e = headKeys h nextKey q ∧
    rawMove g key e ctx = rawMove h nextKey q ctx ∧
    let (v,next) := rawMove g key e ctx
    match v with
    | .abstraction n => Preserved g key h nextKey k next (.port n 2) (.port n 2)
    | .application f a => Preserved g key h nextKey k next f f ∧ Preserved g key h nextKey k next a a
    | .follow p => Preserved g key h nextKey k next p p
    | _ => True

private theorem seen [DecidableEq K] {key : Nat → Tag → K}
    (hit : rawRead g key (k+1) env ctx e = some t) :
    ∃ n s tag, Readback.mate g e = some (.port n s) ∧ Readback.label g n = some tag := by
  have used : (rawMove g key e ctx).1 ≠ .stuck := by
    intro h
    obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    rw [mv] at h
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,mv,h] at hit
    contradiction
  cases mate : Readback.mate g e with
  | none => exact (used (by simp [rawMove,mate])).elim
  | some ep => cases ep with
    | pin => exact (used (by simp [rawMove,mate])).elim
    | port n s => cases lab : Readback.label g n with
      | some tag => exact ⟨n,s,tag,rfl,lab⟩
      | none => exact (used (by simp [rawMove,mate,lab,NativeBalancedFanRead.action,
          NativeOrdinaryComponentRead.classify])).elim

/-- Strengthen #26's retained-wire argument to the entire finite cursor
tree. A real seam may replace the first entry; every recursive entry and
owner is retained by the old support, not by a post-read premise. -/
theorem contract_preserved [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j a b)
    (valid : ValidRHS nativeSignature a b rhs)
    (keys : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (safe : ReadSafe g key i j fuel ctx e)
    (hit : rawRead g key fuel env ctx e = some t)
    (head : ∀ n s, g.HasWire e (.port n s) →
      (contract nativeSignature g i j a b rhs).HasWire e' (.port n s)) :
    Preserved g key (contract nativeSignature g i j a b rhs) nextKey fuel ctx e e' := by
  have rg := FanNativeWires.Regular.of_wellFormed wf
  have rh := FanNativeWires.Regular.of_wellFormed (contract_wellFormed wf live valid)
  induction fuel generalizing env ctx e e' t with
  | zero => trivial
  | succ k ih =>
    obtain ⟨n,s,tag,mate,label⟩ := seen hit
    have outside := safe.1 n s mate
    have node := PassiveReadNormal.label_live label
    have newMate := ReadbackSockets.mate_of_wire rh (head n s (PassiveReadNormal.mate_wire mate))
    have newLabel := ReadbackSockets.label_of_mem rh (contract_retains_node node outside.1 outside.2)
    have same : rawMove (contract nativeSignature g i j a b rhs) nextKey e' ctx = rawMove g key e ctx := by
      simp only [rawMove,newMate,newLabel,mate,label,Option.map_some,←keys n tag node outside.1 outside.2]
    refine ⟨?_,same.symm,?_⟩
    · cases s with
      | zero =>
        simp only [headKeys,mate,newMate,label,newLabel]
        cases tag <;> first | rfl | simp only [keys n _ node outside.1 outside.2]
      | succ s => simp only [headKeys,mate,newMate]
    · have child {q env' ctx' v} (ok : q.away i j ∧ ReadSafe g key i j k ctx' q)
          (read : rawRead g key k env' ctx' q = some v) :
          Preserved g key (contract nativeSignature g i j a b rhs) nextKey k ctx' q q := by
        apply ih ok.2 read
        intro m slot wire
        cases k with
        | zero => contradiction
        | succ k =>
          have away := ok.2.1 m slot (ReadbackSockets.mate_of_wire rg wire)
          exact wire.elim (fun w => .inl (contract_retains_wire w ok.1 away))
            (fun w => .inr (contract_retains_wire w away ok.1))
      obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v <;> simp only [rawRead,NativeBalancedFanRead.decode.eq_2,mv] at hit <;>
        simp only [ReadSafe,mv] at safe <;> simp only [mv]
      case abstraction =>
        obtain ⟨b,old,_⟩ := Option.map_eq_some_iff.mp hit
        exact child safe.2 old
      case application =>
        obtain ⟨f,fn,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨a,arg,_⟩ := Option.map_eq_some_iff.mp rest
        exact ⟨child safe.2.1 fn,child safe.2.2 arg⟩
      case follow => exact child safe.2 hit

/-- Any actual native firing outside the inspected old nodes preserves
all moves, stacks, and observed key support. Root entry exclusion is local. -/
theorem fire_preserved (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f u)
    (safe : Uninspected r.net (NativeRetainedFanNames.labelKey r)
      f.positiveId f.negativeId fuel ctx e)
    (entry : e.away f.positiveId f.negativeId)
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx e = some t) :
    Preserved r.net (NativeRetainedFanNames.labelKey r) u.net (NativeRetainedFanNames.labelKey u)
      fuel ctx e e := by
  have keys := NativeRetainedFanNames.retained_labelKeys fire
  have support := NativeKeyedExteriorRead.safe_of_uninspected safe
  cases fire with
  | @fire i j a b rhs active rule =>
    apply contract_preserved wf active (nativeRhs_valid _ _ _ _ rule) keys support hit
    intro n s wire
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      have outside := support.1 n s (ReadbackSockets.mate_of_wire (.of_wellFormed wf) wire)
      exact wire.elim (fun w => .inl (contract_retains_wire w entry outside))
        (fun w => .inr (contract_retains_wire w outside entry))

/-- Transfer the RELATION between the two old operand observations,
not merely their decoded terms. The owner map is unchanged. -/
theorem aligned_transfer [DecidableEq K] {key nextKey : Nat → Tag → K}
    (left : Preserved g key h nextKey fuel ctx e e')
    (right : Preserved g key h nextKey fuel other q q')
    (paired : Aligned (rawMove g key) (rawMove g key) ownerMap fuel ctx other e q) :
    Aligned (rawMove h nextKey) (rawMove h nextKey) ownerMap fuel ctx other e' q' := by
  induction fuel generalizing ctx other e e' q q' with
  | zero => trivial
  | succ k ih =>
    obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    obtain ⟨w,out,mw⟩ : ∃ w out, rawMove g key q other = (w,out) := ⟨_,_,rfl⟩
    have post := left.2.1.symm.trans mv
    have post' := right.2.1.symm.trans mw
    have lc := left.2.2
    have rc := right.2.2
    cases v <;> cases w <;> simp only [Aligned,mv,mw] at paired <;> try contradiction
    all_goals simp only [mv] at lc; simp only [mw] at rc; simp only [Aligned,post,post']
    case abstraction.abstraction => exact ⟨paired.1,ih lc rc paired.2⟩
    case application.application => exact ⟨ih lc.1 rc.1 paired.1,ih lc.2 rc.2 paired.2⟩
    case follow.follow => exact ih lc rc paired
    all_goals exact paired

/-- Exact ordered support, including repeats, is preserved. -/
theorem support_eq [DecidableEq K] {key nextKey : Nat → Tag → K}
    (proof : Preserved g key h nextKey fuel ctx e e') :
    observed h nextKey fuel ctx e' = observed g key fuel ctx e ∧
      queried (rawMove h nextKey) fuel ctx e' = queried (rawMove g key) fuel ctx e := by
  induction fuel generalizing ctx e e' with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    have post := proof.2.1.symm.trans mv
    have kids := proof.2.2
    cases v <;> simp only [mv] at kids
    all_goals simp only [observed,queried,mv,post,←proof.1]
    case stuck | binder => trivial
    case abstraction | follow =>
      obtain ⟨keys,owners⟩ := ih kids
      simp only [keys,owners,and_self]
    case application =>
      obtain ⟨fk,fo⟩ := ih kids.1
      obtain ⟨ak,ao⟩ := ih kids.2
      simp only [fk,fo,ak,ao,and_self]


/-- The established beta operand safety check implies the minimal exterior
node exclusion; its additional child-entry clauses can be forgotten. -/
theorem uninspected_of_safe [DecidableEq K] {key : Nat → Tag → K}
    (safe : ReadSafe g key i j fuel ctx e) : Uninspected g key i j fuel ctx e := by
  induction fuel generalizing ctx e with
  | zero => trivial
  | succ k ih =>
    refine ⟨safe.1,?_⟩
    have kids := safe.2
    cases mv : (rawMove g key e ctx).1 <;> simp only [mv] at kids ⊢
    case abstraction | follow => exact ih kids.2
    case application => exact ⟨ih kids.1.2,ih kids.2.2⟩
    all_goals trivial

/-- Cross-stack compatibility transports the old exclusion check; the
physical mate test itself does not depend on the incoming stack. -/
theorem uninspected_transfer [DecidableEq K] {key : Nat → Tag → K}
    (same : NativeKeyedBetaBody.Compatible (rawMove g key) fuel ctx other e)
    (safe : Uninspected g key i j fuel ctx e) : Uninspected g key i j fuel other e := by
  induction fuel generalizing ctx other e with
  | zero => trivial
  | succ k ih =>
    refine ⟨safe.1,?_⟩
    obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    have otherStep : rawMove g key e other = (v,(rawMove g key e other).2) :=
      Prod.ext (by simpa only [mv] using same.1.symm) rfl
    have kids := safe.2
    have comp := same.2
    cases v <;> simp only [mv] at kids comp <;> rw [otherStep] <;> dsimp only
    case abstraction | follow => exact ih comp kids
    case application => exact ⟨ih comp.1 kids.1,ih comp.2 kids.2⟩
    all_goals trivial

/-- Both operand supports are old checks. Actual installation derives
post alignment; only ONE old successful read is needed. -/
theorem fire_aligned (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f u)
    (injective : Function.Injective ownerMap)
    (paired : Aligned (rawMove r.net (NativeRetainedFanNames.labelKey r))
      (rawMove r.net (NativeRetainedFanNames.labelKey r)) ownerMap fuel ctx other e q)
    (left : Uninspected r.net (NativeRetainedFanNames.labelKey r) f.positiveId f.negativeId fuel ctx e)
    (right : Uninspected r.net (NativeRetainedFanNames.labelKey r) f.positiveId f.negativeId fuel other q)
    (le : e.away f.positiveId f.negativeId) (re : q.away f.positiveId f.negativeId)
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx e = some t) :
    Aligned (rawMove u.net (NativeRetainedFanNames.labelKey u))
      (rawMove u.net (NativeRetainedFanNames.labelKey u)) ownerMap fuel ctx other e q :=
  aligned_transfer (fire_preserved wf fire left le old)
    (fire_preserved wf fire right re (NativeKeyedOwnerTransport.read_transfer injective paired old)) paired

end S8S10.PortOrigin.NativeKeyedExteriorAlignment
