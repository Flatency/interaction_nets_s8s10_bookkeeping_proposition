import S8S10.NativeBetaScopeHistory

/-! A physical non-direct beta develops all visible occurrences of its APP
in a successful old read. The old-reader count may be zero or exceed one.
All body support and argument safety facts are inferred, not stipulated.
-/
namespace S8S10.PortOrigin.NativeBetaReadableDevelopment
open DemandTransparentRead (readAt view ReadsAt)
open NativeBetaBodySubstitution
open NativeBetaSupportInference
open NativeBetaScopeHistory
open Schedule (Steps Trace)

/-- Contract each encountered occurrence, using only the old read. At a
selected APP its body and operand are read ordinarily, not recursively
contracted: finite-read support excludes nested occurrences of that APP. -/
def developAt (g : Net Tag) (j : Nat) : Nat → List Nat → Endpoint → Option (Term × Nat)
  | 0,_,_ => none
  | k+1,env,e => match view g e with
    | .stuck => none
    | .binder n => (env.finIdxOf? n).map fun ix => (.var ix.val,0)
    | .abstraction n => (developAt g j k (n :: env) (.port n 2)).map fun (b,c) => (.lam b,c)
    | .follow q => developAt g j k env q
    | .application f a =>
      if f = .port j 0 ∧ a = .port j 1 then do
        let fn ← readAt g k env f
        let arg ← readAt g k env a
        match fn with
        | .lam b => some (b.instantiate arg,1)
        | _ => none
      else do
        let (fn,n) ← developAt g j k env f
        let (arg,m) ← developAt g j k env a
        return (.app fn arg,n+m)

private theorem ordinary_head (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : readAt g (k+1) env e = some t) (fresh : i ∉ env) (away : e.away i j)
    (notApp : view g e ≠ .application (.port j 0) (.port j 1)) : headKept g i j e = true := by
  obtain ⟨n,s,tag,mate,label⟩ := read_seen hit
  by_cases ni : n = i
  · subst n
    have lam := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.1
    rw [lam] at label
    cases label
    rcases s with _|_|s
    · have eq := unique_mate (ContractWirePath.ends_unique wf) (PassiveReadNormal.mate_wire mate).symm live.2.2.2.2.2
      subst e
      exact (away.2 rfl).elim
    · have layer : view g e = .binder i := by simp only [view,Readback.view,mate,lam]; rfl
      simp only [readAt,layer] at hit
      obtain ⟨idx,index,_⟩ := Option.map_eq_some_iff.mp hit
      have old : env.idxOf? i = some idx.val := by rw [List.idxOf?_eq_map_finIdxOf?_val,index]; rfl
      exact (fresh (List.isSome_idxOf?.mp (by simp [old]))).elim
    · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,lam]; rfl
      simp [readAt,layer] at hit
  · by_cases nj : n = j
    · subst n
      have app := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.2.1
      rw [app] at label
      cases label
      rcases s with _|_|_|s
      · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,app]; rfl
        simp [readAt,layer] at hit
      · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,app]; rfl
        simp [readAt,layer] at hit
      · exact (notApp (by simp only [view,Readback.view,mate,app]; rfl)).elim
      · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,app]; rfl
        simp [readAt,layer] at hit
    · simp [headKept,mate,label,ni,nj]

private theorem selected_wire (hit : readAt g (k+1) env e = some t)
    (layer : view g e = .application (.port j 0) (.port j 1)) : g.HasWire e (.port j 2) := by
  obtain ⟨n,s,tag,mate,label⟩ := read_seen hit
  cases tag <;> rcases s with _|_|_|s <;>
    simp only [view,Readback.view,mate,label] at layer <;> cases layer
  exact PassiveReadNormal.mate_wire mate

private theorem keep_view (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : readAt g (k+1) env e = some t) (kept : headKept g i j e = true) (away : e.away i j) :
    view (IdentityBetaContext.after g i j) e = view g e := by
  apply retained_view wf live kept
  intro n s wire
  have nodeAway := (headKept_iff hit).mp kept n s (ReadbackSockets.mate_of_wire (.of_wellFormed wf) wire)
  exact wire.elim (fun mem => .inl (contract_retains_wire mem away nodeAway))
    (fun mem => .inr (contract_retains_wire mem nodeAway away))

private theorem context (C : Term → Term) (lift : ∀ {a b}, a.Beta b → (C a).Beta (C b))
    (h : Steps Term.Beta n a b) : Steps Term.Beta n (C a) (C b) := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons (lift first) ih

private theorem append_steps (left : Steps Term.Beta n a b) (right : Steps Term.Beta m b c) :
    Steps Term.Beta (n+m) a c := by
  induction left with
  | nil => simpa only [Nat.zero_add] using right
  | cons first _ ih => simpa only [Nat.succ_add] using Steps.cons first (ih right)

private theorem app_read (layer : view g e = .application f a)
    (left : ReadsAt g env f t) (right : ReadsAt g env a u) : ReadsAt g env e (.app t u) := by
  obtain ⟨k,hk⟩ := left
  obtain ⟨l,hl⟩ := right
  exact ⟨max k l+1,by simp only [readAt,layer,
    DemandTransparentRead.readAt_mono hk (Nat.le_max_left k l),
    DemandTransparentRead.readAt_mono hl (Nat.le_max_right k l),Option.bind_some,Option.map_some]⟩

/-- The finite successful old read supplies every support fact and the
number of unfolded logical contractions. This is a readable-prestate
result, not a claim about intervals where the observer returns none. -/
theorem develop (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (nonidentity : ¬ g.HasWire (.port i 1) (.port i 2))
    (hit : readAt g fuel env e = some t) (history : Ancestors g env t.treeSize)
    (fresh : i ∉ env) (away : e.away i j) :
    ∃ w count, developAt g j fuel env e = some (w,count) ∧
      Steps Term.Beta count t w ∧ ReadsAt (IdentityBetaContext.after g i j) env e w := by
  induction fuel generalizing env e t with
  | zero => contradiction
  | succ k ih =>
    have keep (notApp : view g e ≠ .application (.port j 0) (.port j 1)) :=
      ordinary_head wf live hit fresh away notApp
    have original := hit
    cases layer : view g e <;> simp only [readAt,layer] at hit
    case stuck => contradiction
    case binder n =>
      have kept := keep (by simp [layer])
      have moved := keep_view wf live original kept away
      obtain ⟨idx,index,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨.var idx.val,0,by simp [developAt,layer,index],.nil,
        1,by simp only [readAt,moved,layer,index,Option.map_some]⟩
    case abstraction n =>
      have kept := keep (by simp [layer])
      have moved := keep_view wf live original kept away
      have child : (Endpoint.port n 2).away i j := by simpa [layer] using children_away kept
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      have hist := (history.mono (by change b.treeSize ≤ b.treeSize+1; omega)).push read
      have no : i ∉ n :: env := by simp only [List.mem_cons,not_or]; exact ⟨Ne.symm child.1,fresh⟩
      obtain ⟨b',c,computed,steps,l,post⟩ := ih read hist no child
      refine ⟨.lam b',c,by simp only [developAt,layer,computed,Option.map_some],context Term.lam Term.Beta.body steps,?_⟩
      exact ⟨l+1,by simp only [readAt,moved,layer,post,Option.map_some]⟩
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      by_cases selected : f = .port j 0 ∧ a = .port j 1
      · obtain ⟨rfl,rfl⟩ := selected
        cases k with
        | zero => contradiction
        | succ k =>
          have fnRead := left
          simp only [readAt,active_view wf live] at left
          obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp left
          have hist : Ancestors g (i :: env) b.treeSize :=
            (history.mono (by simp only [Term.treeSize]; omega)).push body
          have post := window wf live nonidentity body right hist fresh (selected_wire original layer).symm away
          refine ⟨b.instantiate arg,1,?_,.cons (Term.Beta.contract b arg) .nil,post⟩
          simp [developAt,layer,fnRead,right]
      · have kept := keep (by simpa [layer] using selected)
        have moved := keep_view wf live original kept away
        have child : f.away i j ∧ a.away i j := by simpa [layer] using children_away kept
        have hf : fn.treeSize ≤ (fn.app arg).treeSize := by simp only [Term.treeSize]; omega
        have ha : arg.treeSize ≤ (fn.app arg).treeSize := by simp only [Term.treeSize]; omega
        obtain ⟨fn',n,cf,sf,rf⟩ := ih left (history.mono hf) fresh child.1
        obtain ⟨arg',m,ca,sa,ra⟩ := ih right (history.mono ha) fresh child.2
        refine ⟨.app fn' arg',n+m,?_,?_,app_read (moved.trans layer) rf ra⟩
        · simp [developAt,layer,selected,cf,ca]
        · exact append_steps (context (.app · arg) Term.Beta.fn sf)
            (context (.app fn') Term.Beta.arg sa)
    case follow q =>
      have kept := keep (by simp [layer])
      have moved := keep_view wf live original kept away
      have child : q.away i j := by simpa [layer] using children_away kept
      obtain ⟨w,c,computed,steps,l,post⟩ := ih hit history fresh child
      exact ⟨w,c,by simpa only [developAt,layer] using computed,steps,
        l+1,by simpa only [readAt,moved,layer] using post⟩

/-- One physical non-direct beta can mean zero, one, or multiple logical
betas. No compiled-history or Boolean support premise is needed here. -/
theorem root_develop (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (nonidentity : ¬ g.HasWire (.port i 1) (.port i 2))
    (hit : readAt g fuel [] (.pin 0) = some t) :
    ∃ w count, developAt g j fuel [] (.pin 0) = some (w,count) ∧
      Steps Term.Beta count t w ∧ DemandTransparentRead.ReadsRoot (IdentityBetaContext.after g i j) w :=
  develop wf live nonidentity hit Ancestors.nil (by simp) trivial

/-- Exact RefFire adapter, still conditional on a readable old root. -/
theorem fire (wf : r.net.WellFormed nativeSignature bd) (step : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (old : DemandTransparentRead.ReadsRoot r.net t) :
    ∃ count w, Steps Term.Beta count t w ∧ DemandTransparentRead.ReadsRoot s.net w := by
  cases step with
  | @fire i j a b rhs active rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    obtain ⟨k,hit⟩ := old
    obtain ⟨w,count,_,steps,read⟩ := root_develop wf active nonidentity hit
    exact ⟨count,w,steps,read⟩

/-- Structurally restricted reachable traces: each frame is a non-direct
LAM×APP beta; source counts are summed, never set to physical trace length. -/
theorem trace (wf : r.net.WellFormed nativeSignature bd) (run : Trace (RefFire o) fs r s)
    (only : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩ ∧
      ¬ f.before.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (old : DemandTransparentRead.ReadsRoot r.net t) :
    ∃ count w, Steps Term.Beta count t w ∧ DemandTransparentRead.ReadsRoot s.net w := by
  induction run generalizing t with
  | nil => exact ⟨0,t,.nil,old⟩
  | @cons r f u fs s one _ ih =>
    have graph : f.before = r.net := by cases one; rfl
    have allowed :=  only f (.head _)
    obtain ⟨n,v,steps,next⟩ := fire wf one allowed.1 (by simpa [graph] using allowed.2) old
    obtain ⟨m,w,more,last⟩ := ih (one.wellFormed wf) (fun a mem => only a (.tail _ mem)) next
    exact ⟨n+m,w,append_steps steps more,last⟩

/-- An unbounded class of compiled, reachable traces with inferred support.
Its structural frame condition has no old/target readback certificate. -/
theorem compiled_trace (closed : t.Closed) (run : Trace (RefFire o) fs (refInit A t) s)
    (only : ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩ ∧
      ¬ f.before.HasWire (.port f.positiveId 1) (.port f.positiveId 2)) :
    ∃ count w, Steps Term.Beta count t w ∧ DemandTransparentRead.ReadsRoot s.net w :=
  trace (compileRoot_wellFormed A t closed) run only
    ⟨_,DemandTransparentRead.compile_at_bound A closed⟩

/-- A finite structural frame check: only beta actions, excluding the old
one-wire identity body. It does not inspect support or any target reading. -/
def nonDirectFrames (fs : List Frame) : Bool := fs.all fun f =>
  f.action == ⟨.lam,.app,none⟩ &&
    !((f.before.wires.contains (.port f.positiveId 1,.port f.positiveId 2)) ||
      (f.before.wires.contains (.port f.positiveId 2,.port f.positiveId 1)))

theorem nonDirectFrames_iff : nonDirectFrames fs = true ↔
    ∀ f ∈ fs, f.action = ⟨.lam,.app,none⟩ ∧
      ¬ f.before.HasWire (.port f.positiveId 1) (.port f.positiveId 2) := by
  simp [nonDirectFrames,List.all_eq_true,Net.HasWire]

/-- Executably checked reachable class, with no readable-state or support
certificate supplied by the caller. Compiler reading initializes induction. -/
theorem compiled_frames (closed : t.Closed) (run : Trace (RefFire o) fs (refInit A t) s)
    (accepted : nonDirectFrames fs = true) :
    ∃ count w, Steps Term.Beta count t w ∧ DemandTransparentRead.ReadsRoot s.net w :=
  compiled_trace closed run (nonDirectFrames_iff.mp accepted)

end S8S10.PortOrigin.NativeBetaReadableDevelopment
