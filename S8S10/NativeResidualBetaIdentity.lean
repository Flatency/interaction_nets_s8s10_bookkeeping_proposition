import S8S10.IdentityBetaContext
import S8S10.NativeOrdinaryView
import S8S10.PassiveReadNormal
import S8S10.AffineBeta

namespace S8S10.PortOrigin.NativeResidualBeta

open DemandTransparentRead (readAt view ReadsAt)
open NativeOrdinaryComponentRead (classify native_view)
open FanNativeWires (Regular)
open Schedule (Steps)

/-- Read the pre-net and contract each visit to the selected physical identity
    application. The count records its occurrences in the unfolded syntax. -/
def developAt (g : Net Tag) (app : Nat) : Nat → List Nat → Endpoint → Option (Term × Nat)
  | 0,_,_ => none
  | k+1,env,sink =>
    match view g sink with
    | .stuck => none
    | .binder n => (env.finIdxOf? n).map fun i => (.var i.val,0)
    | .abstraction n => (developAt g app k (n :: env) (.port n 2)).map fun (b,c) => (.lam b,c)
    | .follow e => developAt g app k env e
    | .application fn arg =>
      if fn = .port app 0 then
        (developAt g app k env arg).map fun (a,c) => (a,c+1)
      else do
        let (f,n) ← developAt g app k env fn
        let (a,m) ← developAt g app k env arg
        return (.app f a,n+m)

private theorem context (C : Term → Term) (lift : ∀ {a b}, a.Beta b → (C a).Beta (C b))
    (h : Steps Term.Beta n a b) : Steps Term.Beta n (C a) (C b) := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons (lift first) ih

theorem append_steps (left : Steps Term.Beta n a b) (right : Steps Term.Beta m b c) :
    Steps Term.Beta (n + m) a c := by
  induction left with
  | nil => simpa only [Nat.zero_add] using right
  | cons first _ ih => simpa only [Nat.succ_add] using Steps.cons first (ih right)

theorem reduces (h : Steps Term.Beta n a b) : a.Reduces b := by
  induction h with
  | nil => exact .refl _
  | cons edge _ ih => exact .step edge ih

private theorem head_view (reg : Regular g) (wire : g.HasWire s (.port n k)) (node : (n,t) ∈ g.nodes) :
    view g s = classify (some t) n k := by
  simp only [native_view,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg node]

private theorem seen_wire (hit : readAt g (fuel+1) env s = some v) :
    ∃ n k t, g.HasWire s (.port n k) ∧ (n,t) ∈ g.nodes := by
  have used : view g s ≠ .stuck := by intro eq; simp [readAt,eq] at hit
  rw [native_view] at used
  cases mate : Readback.mate g s with
  | none => exact (used (by rw [mate])).elim
  | some e =>
    cases e with
    | pin => exact (used (by rw [mate])).elim
    | port n k =>
      cases tag : Readback.label g n with
      | none => exact (used (by simp only [mate,tag]; cases k <;> rfl)).elim
      | some t => exact ⟨n,k,t,PassiveReadNormal.mate_wire mate,PassiveReadNormal.label_live tag⟩

private inductive Cursor (g : Net Tag) (i j : Nat) : Endpoint → Endpoint → Prop where
  | keep (away : e.away i j) : Cursor g i j e e
  | argument (result : g.HasWire (.port j 2) out) (away : out.away i j) : Cursor g i j (.port j 1) out

private def Children (i j : Nat) : Readback.View → Prop
  | .abstraction n => (Endpoint.port n 2).away i j
  | .application f a => f.away i j ∧ a.away i j ∧ f ≠ .port j 0
  | .follow next => next.away i j
  | _ => True

private theorem children (hi : n ≠ i) (hj : n ≠ j) (t k) : Children i j (classify (some t) n k) := by
  cases t <;> rcases k with _|_|_|k <;> simp [classify,Children,Endpoint.away,hi,hj]

private theorem outside_lam (reg : Regular g) (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2)) (cur : Cursor g i j e e')
    (wire : g.HasWire e (.port n k)) : n ≠ i := by
  rintro rfl
  have width := FanNativeWires.slot_of_wire reg live.2.1 wire.symm
  change k ≤ 2 at width
  have outside (r : Nat) (x : r = n ∨ r = j) (slot : Nat) (ne : Endpoint.port r slot ≠ .port j 1) :
      e ≠ .port r slot := by
    intro eq
    cases cur with
    | keep away =>
      subst e
      exact x.elim away.1 away.2
    | argument => exact ne eq.symm
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact outside j (.inr rfl) 0 (by simp) (unique_mate reg.unique wire.symm live.2.2.2.2.2)
  · exact outside n (.inl rfl) 2 (by simp) (unique_mate reg.unique wire.symm body)
  · exact outside n (.inl rfl) 1 (by simp [live.1]) (unique_mate reg.unique wire.symm body.symm)

private theorem move_wire (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2)) (cur : Cursor g i j e e')
    (wire : g.HasWire e (.port n k)) (hi : n ≠ i) (hj : n ≠ j) :
    (IdentityBetaContext.after g i j).HasWire e' (.port n k) := by
  cases cur with
  | keep ok =>
    exact wire.elim (fun w => .inl (contract_retains_wire w ok ⟨hi,hj⟩))
      (fun w => .inr (contract_retains_wire w ⟨hi,hj⟩ ok))
  | argument res ok => exact (IdentityBetaContext.splice wf live body wire res ⟨hi,hj⟩ ok).symm

private theorem entering (reg : Regular g) (cur : Cursor g i j e e') (wire : g.HasWire e (.port j 2)) :
    Cursor g i j (.port j 1) e' := by
  cases cur with
  | keep away => exact .argument wire.symm away
  | argument previous away =>
    have eq := unique_mate reg.unique previous wire.symm
    rw [eq] at away
    exact (away.2 rfl).elim

private theorem identity_read (reg : Regular g) (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2)) (env : List Nat) :
    ReadsAt g env (.port j 0) (.lam (.var 0)) := by
  have fn := head_view reg live.2.2.2.2.2.symm live.2.1
  have var_ := head_view reg body.symm live.2.1
  refine ⟨2,?_⟩
  simp [readAt,fn,var_,classify]
  exact List.finIdxOf?_eq_some_iff.mpr ⟨rfl,by simp⟩

private theorem develop (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2)) (cur : Cursor g i j e e')
    (hit : readAt g fuel env e = some v) :
    ∃ w count, developAt g j fuel env e = some (w,count) ∧ Steps Term.Beta count v w ∧
      readAt (IdentityBetaContext.after g i j) fuel env e' = some w := by
  have rg := Regular.of_wellFormed wf
  have rh := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  induction fuel generalizing e e' env v with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨n,slot,t,wire,node⟩ := seen_wire hit
    have old := head_view rg wire node
    have hi := outside_lam rg live body cur wire
    by_cases hj : n = j
    · subst n
      obtain rfl := rg.tag_eq live.2.2.1 node
      rcases slot with _|_|_|slot <;> simp only [readAt,old,classify] at hit <;> try contradiction
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      obtain rfl := ReadsAt.unique (show ReadsAt _ _ _ fn from ⟨k,left⟩) (identity_read rg live body env)
      obtain ⟨w,c,num,steps,got⟩ := ih (entering rg cur wire) right
      refine ⟨w,c+1,by simp [developAt,old,classify,num],.cons (.contract (.var 0) arg) steps,?_⟩
      exact DemandTransparentRead.readAt_mono got (Nat.le_succ _)
    · have same := (head_view rh (move_wire wf live body cur wire hi hj) (contract_retains_node node hi hj)).trans old.symm
      have kept := old ▸ children hi hj t slot
      cases layer : view g e with
      | stuck => simp [readAt,layer] at hit
      | binder name =>
        simp only [readAt,layer,same] at hit ⊢
        obtain ⟨idx,found,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact ⟨_,0,by simp [developAt,layer,found],.nil,by simp [found]⟩
      | abstraction name =>
        simp only [readAt,layer,same] at hit ⊢
        rw [layer] at kept
        obtain ⟨b,yes,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨w,c,d,steps,got⟩ := ih (.keep (e := .port name 2) kept) yes
        exact ⟨.lam w,c,by simp [developAt,layer,d],context Term.lam Term.Beta.body steps,by simp [got]⟩
      | application fn arg =>
        simp only [readAt,layer,same] at hit ⊢
        simp only [layer,Children] at kept
        obtain ⟨f,left,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨a,right,rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨f',n,uf,df,rf⟩ := ih (.keep kept.1) left
        obtain ⟨a',m,ua,da,ra⟩ := ih (.keep kept.2.1) right
        refine ⟨.app f' a',n+m,by simp [developAt,layer,kept.2.2,uf,ua],?_,by simp [rf,ra]⟩
        exact append_steps (context (.app · a) Term.Beta.fn df) (context (.app f') Term.Beta.arg da)
      | follow next =>
        simp only [readAt,layer,same] at hit ⊢
        rw [layer] at kept
        obtain ⟨w,c,d,steps,got⟩ := ih (.keep (e := next) kept) hit
        exact ⟨w,c,by simpa only [developAt,layer] using d,steps,got⟩

/-- In any well-formed residual, a direct identity beta contracts every
    visible occurrence of its APP. Demand and negative-fan paths can revisit
    that APP. The successful pre-read determines the reduct and exact source
    beta count, and the post-net reads it with the original fuel. -/
theorem identity_at (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩) (body : r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (away : e.away f.positiveId f.negativeId) (read : readAt r.net k env e = some v) :
    ∃ w count, developAt r.net f.negativeId k env e = some (w,count) ∧ Steps Term.Beta count v w ∧
      readAt s.net k env e = some w := by
  cases fire with
  | @fire i j a b rhs active rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    exact develop wf active body (.keep away) read

private theorem same_size (left : readAt g k env e = some t) (right : readAt g l other e = some s) :
    t.treeSize = s.treeSize := by
  induction k generalizing l env e t s other with
  | zero => contradiction
  | succ k ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      cases layer : view g e <;> simp only [readAt,layer] at left right
      case stuck => contradiction
      case binder =>
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp right
        rfl
      case abstraction =>
        obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨_,b,rfl⟩ := Option.map_eq_some_iff.mp right
        exact congrArg (· + 1) (ih a b)
      case application =>
        obtain ⟨_,f,rest⟩ := Option.bind_eq_some_iff.mp left
        obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨_,f',rest⟩ := Option.bind_eq_some_iff.mp right
        obtain ⟨_,a',rfl⟩ := Option.map_eq_some_iff.mp rest
        simp only [Term.treeSize,ih f f',ih a a']
      case follow => exact ih left right

private theorem argument_port (reg : Regular g) (hit : readAt g (k+1) env e = some v)
    (layer : view g e = .application (.port j 0) arg) : arg = .port j 1 := by
  obtain ⟨n,slot,t,w,m⟩ := seen_wire hit
  rw [head_view reg w m] at layer
  cases t <;> rcases slot with _|_|_|slot <;> simp [classify] at layer
  exact layer.1 ▸ layer.2.symm

private theorem under_argument (reg : Regular g)
    (limit : ∀ k env v, readAt g k env (.port j 1) = some v → budget ≤ v.treeSize)
    (hit : readAt g fuel env e = some v) (small : v.treeSize ≤ budget) :
    developAt g j fuel env e = some (v,0) := by
  induction fuel generalizing env e v with
  | zero => contradiction
  | succ k ih =>
    cases layer : view g e with
    | stuck => simp [readAt,layer] at hit
    | binder n =>
      simp only [readAt,layer] at hit
      obtain ⟨i,index,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp [developAt,layer,index]
    | abstraction n =>
      simp only [readAt,layer] at hit
      obtain ⟨b,yes,rfl⟩ := Option.map_eq_some_iff.mp hit
      change b.treeSize+1 ≤ budget at small
      simp [developAt,layer,ih yes (by omega)]
    | follow next =>
      simp only [readAt,layer] at hit
      simpa only [developAt,layer] using ih hit small
    | application fn arg =>
      have original := hit
      simp only [readAt,layer] at hit
      obtain ⟨f,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨a,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      change f.treeSize + a.treeSize + 1 ≤ budget at small
      by_cases target : fn = .port j 0
      · subst fn
        have addr := argument_port reg original layer
        have bad := limit _ _ _ (addr ▸ right)
        omega
      · simp [developAt,layer,target,ih left (by omega),ih right (by omega)]

/-- Read directly from the old argument port and the post-beta result neighbor.
    A finite argument can never contain its own enclosing application: such a
    visit would make that same argument a proper subtree of itself. The whole
    open operand therefore survives with the same indices, fuel and value. -/
theorem identity_argument (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩) (body : r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (result : r.net.HasWire (.port f.negativeId 2) out) (away : out.away f.positiveId f.negativeId)
    (read : readAt r.net k env (.port f.negativeId 1) = some v) : readAt s.net k env out = some v := by
  cases fire with
  | @fire i j a b rhs active rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    obtain ⟨w,n,computed,_,got⟩ := develop wf active body (.argument result away) read
    have noVisit := under_argument (.of_wellFormed wf) (fun _ _ _ h => Nat.le_of_eq (same_size read h)) read (Nat.le_refl _)
    cases Option.some.inj (computed.symm.trans noVisit)
    exact got

end S8S10.PortOrigin.NativeResidualBeta
