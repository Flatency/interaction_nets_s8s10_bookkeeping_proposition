import S8S10.LampingReadingSpec
import S8S10.LampingFrozenCompleteness
import S8S10.LazyIdentitySpine
import S8S10.FrozenGarbage

namespace S8S10.FrozenHeadSchedule

open FrozenHeadBeta
open FanNativeWires (Regular)
open ContractWire ContractWire.Connectivity ContractWirePath
open Schedule (Trace Steps Terminal MaximalRun)
open PortOrigin.LampingReadingSpec (PermittedFire)

private theorem first_site (closed : (source b x).Closed)
    (pair : ActiveAt nativeSignature (initial b x).net i j a d) :
    i = 1 ∧ j = 0 ∧ a = .lapp ∧ d = .nfrcNeg := by
  obtain ⟨rfl,rfl⟩ := FrozenGarbage.active_demand closed pair
  have reg := Regular.of_wellFormed (compileRoot_wellFormed allLAPP _ closed)
  have head := rotation_active b x
  obtain ⟨rfl,_⟩ := Endpoint.port.inj (unique_mate reg.unique pair.2.2.2.2.2.symm head.2.2.2.2.2.symm)
  exact ⟨rfl,rfl,reg.tag_eq pair.2.1 head.2.1,rfl⟩

private abbrev rot (g : Net Tag) := LazyIdentitySpine.rotate g 1 0

/-- Attach an old exterior wire to the APP or NFRC port selected by the rotation. -/
theorem rotation_wire (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g i j .lapp .nfrcNeg) (edge : g.HasWire e v)
    (old : oldEnd i j 2 e = some (.outer e)) (socket : oldEnd i j 2 v = some (.socket k))
    (plug : (Endpoint.pin k,Endpoint.port n slot) ∈ LazyIdentitySpine.patch.wires)
    (away : e ≠ .port (g.nextId+n) slot) :
    (LazyIdentitySpine.rotate g i j).HasWire e (.port (g.nextId+n) slot) := by
  have rule : nativeRhs false .lapp .nfrcNeg = some LazyIdentitySpine.patch := rfl
  apply (hasWire_iff wf live (nativeRhs_valid _ _ _ _ rule) ..).mpr
  refine ⟨away,?_⟩
  let links := staged nativeSignature g i j .lapp LazyIdentitySpine.patch
  change oldEnd i j (nativeSignature.aux .lapp).length e = _ at old
  change oldEnd i j (nativeSignature.aux .lapp).length v = _ at socket
  have oldLeg : Walk links (.outer e) (.socket k) := by
    rcases edge with w | w
    · exact .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,w,by simp [both,old,socket]⟩))
    · exact Walk.symm (.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,w,by simp [both,old,socket]⟩)))
  exact oldLeg.trans (.edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (u,v) =>
    (newEnd g.nextId u,newEnd g.nextId v)) plug)))

theorem initial_pin (b x : Term) : ((Endpoint.pin 0),.port 0 1) ∈ (initial b x).net.wires :=
  List.mem_reverse.mpr ((Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0)
    ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ (source b x)).wires (by decide))

private theorem old_mate {g : Net Tag} (wf : g.WellFormed nativeSignature boundary) (node : (i,a) ∈ g.nodes) :
    ∃ e, g.HasWire (.port i 0) e := by
  have used : .port i 0 ∈ FanNativeWires.ends g.wires := by
    apply (ContractInventory.declared_ends wf).mem_iff.mpr
    rw [ContractInventory.keys]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,node,
      List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩⟩)
  obtain ⟨⟨u,v⟩,edge,loc⟩ := List.mem_flatMap.mp used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at loc
  rcases loc with rfl | rfl
  · exact ⟨_,.inl edge⟩
  · exact ⟨_,.inr edge⟩

private theorem second_site (closed : (source b x).Closed)
    (pair : ActiveAt nativeSignature (rotated b x).net i j a d) :
    i = 2 ∧ j = base b x ∧ a = .lam ∧ d = .app := by
  let g := (initial b x).net
  have wf : g.WellFormed nativeSignature [.neg] := compileRoot_wellFormed _ _ closed
  have head := rotation_active b x
  have beta := beta_active closed
  have reg := Regular.of_wellFormed wf
  have reg' := Regular.of_wellFormed (((two_firings (fun _ _ _ => false) closed).1).wellFormed wf)
  have finish (eq : i = 2) : i = 2 ∧ j = base b x ∧ a = .lam ∧ d = .app := by
    subst i
    obtain ⟨rfl,_⟩ := Endpoint.port.inj (unique_mate reg'.unique pair.2.2.2.2.2 beta.2.2.2.2.2)
    exact And.intro rfl (And.intro rfl (And.intro (reg'.tag_eq pair.2.1 beta.2.1) (reg'.tag_eq pair.2.2.1 beta.2.2.1)))
  apply finish
  have members := FanExchangeGraph.contract_member.mp pair.2.1
  rcases members with ⟨old,i1,i0⟩ | ⟨k,fresh,_⟩
  · change (i,a) ∈ g.nodes at old
    obtain ⟨e,w⟩ := old_mate wf old
    have keep {e : Endpoint} (w : g.HasWire (.port i 0) e) (ok : e.away 1 0) :
        e = .port j 0 := by
      have reach : (rot g).HasWire (.port i 0) e :=
        w.elim (fun m => .inl (contract_retains_wire m ⟨i1,i0⟩ ok))
          (fun m => .inr (contract_retains_wire m ok ⟨i1,i0⟩))
      exact unique_mate reg'.unique reach pair.2.2.2.2.2
    cases e with
    | pin k => cases keep w trivial
    | port n s =>
      by_cases root : n = 0
      · subst n
        have lim := FanNativeWires.slot_of_wire reg head.2.2.1 w.symm
        change s ≤ 1 at lim
        have pin : g.HasWire (.pin 0) (.port 0 1) := .inl (initial_pin b x)
        rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
        · exact False.elim (i1 (Endpoint.port.inj (unique_mate reg.unique w.symm head.2.2.2.2.2.symm)).1)
        · cases unique_mate reg.unique w.symm pin.symm
      · by_cases app : n = 1
        · subst n
          have lim := FanNativeWires.slot_of_wire reg head.2.1 w.symm
          change s ≤ 2 at lim
          rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
          · exact False.elim (i0 (Endpoint.port.inj (unique_mate reg.unique w.symm head.2.2.2.2.2)).1)
          · have aux := rotation_wire (n := 0) (slot := 1) wf head w (by simp [oldEnd,i1,i0]) rfl (by decide) (by simp)
            cases unique_mate reg'.unique aux pair.2.2.2.2.2
          · have fn := rotation_wire (n := 0) (slot := 0) wf head w (by simp [oldEnd,i1,i0]) rfl (by decide)
              (by simpa using Nat.ne_of_lt (g.lt_nextId_of_mem old))
            exact (Endpoint.port.inj (unique_mate reg'.unique fn.symm beta.2.2.2.2.2.symm)).1
        · obtain ⟨_,rfl⟩ := Endpoint.port.inj (keep w ⟨app,root⟩)
          exact False.elim ((FrozenGarbage.frozen_principal_wire _ w).elim i0 root)
  · change (k,a) ∈ [(0,Tag.app),(1,Tag.nfrcNeg)] at fresh
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at fresh
    rcases fresh with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases pair.2.2.2.1

/-- A prescribed first edge includes its exact label and the entire next state. -/
def Forced (E : S → L → S → Prop) (r : S) (event : L) (next : S) : Prop :=
  ∀ f u, E r f u ↔ f = event ∧ u = next

private theorem forced_fire {o : Oracle} (known : RefFire o r f u)
    (only : ∀ i j a d, ActiveAt nativeSignature r.net i j a d →
      i = f.positiveId ∧ j = f.negativeId ∧ a = f.action.positive ∧ d = f.action.negative) :
    Forced (RefFire o) r f u := by
  intro label next
  constructor
  · intro edge
    cases known with
    | @fire i j a d rhs active rule =>
      cases edge with
      | @fire k l t s other live patch =>
        obtain ⟨rfl,rfl,rfl,rfl⟩ := only _ _ _ _ live
        cases Option.some.inj (rule.symm.trans patch)
        exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact known

theorem reference (o : Oracle) (closed : (source b x).Closed) :
    Forced (RefFire o) (initial b x) (rotationEvent b x) (rotated b x) ∧
    Forced (RefFire o) (rotated b x) (betaEvent b x) (afterBeta b x) :=
  ⟨forced_fire (two_firings o closed).1 (fun _ _ _ _ => first_site closed),
   forced_fire (two_firings o closed).2 (fun _ _ _ _ => second_site closed)⟩

private theorem permitted_forced (raw : ∀ o, Forced (RefFire o) r f u) (ordinary : f.action.pairing = none) :
    Forced (PermittedFire t) r f u := by
  intro label z
  constructor
  · rintro ⟨⟨o,edge⟩,_⟩
    exact (raw o label z).mp edge
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨_,(raw (fun _ _ _ => false) label z).mpr ⟨rfl,rfl⟩⟩,by simp [ordinary]⟩

theorem permitted (closed : (source b x).Closed) :
    Forced (PermittedFire (source b x)) (initial b x) (rotationEvent b x) (rotated b x) ∧
    Forced (PermittedFire (source b x)) (rotated b x) (betaEvent b x) (afterBeta b x) :=
  ⟨permitted_forced (fun o => (reference o closed).1) rfl,
   permitted_forced (fun o => (reference o closed).2) rfl⟩

theorem Forced.trace (one : Forced E s f u) (two : Forced E u g v) :
    Trace E labels s z ↔ (labels = [] ∧ z = s) ∨ (labels = [f] ∧ z = u) ∨
      ∃ tail, labels = f :: g :: tail ∧ Trace E tail v z := by
  constructor
  · intro run
    cases run with
    | nil => exact Or.inl ⟨rfl,rfl⟩
    | cons first rest =>
      obtain ⟨rfl,rfl⟩ := (one _ _).mp first
      cases rest with
      | nil => exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      | cons second suffix =>
        obtain ⟨rfl,rfl⟩ := (two _ _).mp second
        exact Or.inr (Or.inr ⟨_,rfl,suffix⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨tail,rfl,suffix⟩)
    · exact .nil
    · exact .cons ((one _ _).mpr ⟨rfl,rfl⟩) .nil
    · exact .cons ((one _ _).mpr ⟨rfl,rfl⟩) (.cons ((two _ _).mpr ⟨rfl,rfl⟩) suffix)

private theorem Forced.next (one : Forced E s f u) (z) : Schedule.Unlabelled E s z ↔ z = u := by
  constructor
  · rintro ⟨_,edge⟩
    exact ((one _ _).mp edge).2
  · rintro rfl
    exact ⟨_,(one _ _).mpr ⟨rfl,rfl⟩⟩

theorem Forced.two_steps_iff (one : Forced E s f u) (two : Forced E u g v) :
    Steps (Schedule.Unlabelled E) 2 s z ↔ z = v := by
  constructor
  · intro run
    cases run with
    | cons first rest =>
      obtain rfl := (one.next _).mp first
      cases rest with
      | cons second tail =>
        obtain rfl := (two.next _).mp second
        cases tail
        rfl
  · rintro rfl
    exact .cons ((one.next _).mpr rfl) (.cons ((two.next _).mpr rfl) .nil)

/-- Every finite maximal outcome retains the endpoint including its history.
    Infinite sequences lose only their two forced initial steps. -/
theorem Forced.maximal {E : S → L → S → Prop} (one : Forced E s f u) (two : Forced E u g v) :
    MaximalRun (Schedule.Unlabelled E) s out ↔
      ∃ rest, out = rest.map (fun end_ : Nat × S => (end_.1 + 2,end_.2)) ∧
        MaximalRun (Schedule.Unlabelled E) v rest := by
  have a := (one.next _).mpr rfl
  have b := (two.next _).mpr rfl
  constructor
  · intro maximal
    cases maximal with
    | finite path halt =>
      cases path with
      | nil => exact False.elim (halt _ a)
      | cons fire tail =>
        obtain rfl := (one.next _).mp fire
        cases tail with
        | nil => exact False.elim (halt _ b)
        | cons edge rest =>
          obtain rfl := (two.next _).mp edge
          exact ⟨_,rfl,.finite rest halt⟩
    | infinite h =>
      obtain ⟨states,init,edges⟩ := h
      have s1 := (one.next _).mp (init ▸ edges 0)
      have s2 := (two.next _).mp (s1 ▸ edges 1)
      exact ⟨none,rfl,.infinite ⟨fun n => states (n+2),s2,fun n => edges (n+2)⟩⟩
  · rintro ⟨rest,rfl,run⟩
    cases run with
    | finite path halt => exact .finite (.cons a (.cons b path)) halt
    | infinite h =>
      obtain ⟨states,init,edges⟩ := h
      let seq : Nat → S | 0 => s | 1 => u | n+2 => states n
      refine .infinite ⟨seq,rfl,?_⟩
      intro i
      match i with
      | 0 => exact a
      | 1 => change Schedule.Unlabelled E u (states 0); rwa [init]
      | n+2 => exact edges n

open PortOrigin.LampingFrozenCompleteness (Halts ExpansionClosed)

theorem root_halts_iff (closed : (source b x).Closed) :
    Halts o (initial b x) ↔ Halts o (afterBeta b x) := by
  obtain ⟨one,two⟩ := reference o closed
  constructor
  · rintro ⟨k,r,path,halt⟩
    obtain ⟨out,eq,run⟩ := (one.maximal two).mp (.finite path halt)
    cases run with
    | finite tail stop => exact ⟨_,_,tail,stop⟩
    | infinite _ => cases eq
  · rintro ⟨k,r,path,halt⟩
    exact ⟨k+2,r,.cons ((one.next _).mpr rfl) (.cons ((two.next _).mpr rfl) path),halt⟩

/-- For every root contraction the only remaining expansion obligation is
    to transfer termination from the fresh compilation to the logged residual. -/
theorem root_expansion_iff (o : Oracle) (closed : (source b x).Closed) :
    (Halts o (refInit allLAPP (b.instantiate x)) → Halts o (initial b x)) ↔
    (Halts o (refInit allLAPP (b.instantiate x)) → Halts o (afterBeta b x)) := by
  rw [root_halts_iff closed]

/-- Split the completeness clause of the public reference contract at the
    root. The first obligation uses the actual state with both events in its
    log. The second covers leftmost steps strictly inside a source context. -/
theorem expansion_iff (o : Oracle) : ExpansionClosed o ↔
    (∀ {b x}, (source b x).Closed → Halts o (refInit allLAPP (b.instantiate x)) → Halts o (afterBeta b x)) ∧
    (∀ {t u : Term}, t.Closed → (∀ b x, t ≠ source b x) → t.nextBeta = some u →
      Halts o (refInit allLAPP u) → Halts o (refInit allLAPP t)) := by
  constructor
  · intro expands
    exact ⟨fun closed => (root_expansion_iff o closed).mp (expands closed rfl),
      fun closed _ cut => expands closed cut⟩
  · rintro ⟨atRoot,inside⟩ t u closed cut
    by_cases root : ∃ b x, t = source b x
    · obtain ⟨b,x,rfl⟩ := root
      have eq : b.instantiate x = u := Option.some.inj cut
      subst u
      exact (root_expansion_iff o closed).mpr (atRoot closed)
    · exact inside closed (fun b x h => root ⟨b,x,h⟩) cut

end S8S10.FrozenHeadSchedule
