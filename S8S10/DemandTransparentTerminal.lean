import S8S10.DemandTransparentRead
import S8S10.DemandTerminal
import S8S10.ContractWellFormed

namespace S8S10.DemandTransparentTerminal

open DemandTransparentRead (readAt)
open DemandPhase (Coloring)
open PassiveReadNormal (mate_wire label_live)

private inductive Shape (g : Net Tag) (e : Endpoint) : Readback.View → Prop where
  | stuck : Shape g e .stuck
  | binder (live : (n,.lam) ∈ g.nodes) (w : g.HasWire e (.port n 1)) : Shape g e (.binder n)
  | lam (live : (n,.lam) ∈ g.nodes) (w : g.HasWire e (.port n 0)) : Shape g e (.abstraction n)
  | app (live : (n,.app) ∈ g.nodes) (w : g.HasWire e (.port n 2)) :
      Shape g e (.application (.port n 0) (.port n 1))
  | lapp (live : (n,.lapp) ∈ g.nodes) (w : g.HasWire e (.port n 0)) :
      Shape g e (.application (.port n 2) (.port n 1))
  | fan (live : (n,.dupNeg) ∈ g.nodes) (w : g.HasWire e (.port n j)) : Shape g e (.follow (.port n 0))

private theorem ordinary_shape (g : Net Tag) (e : Endpoint) : Shape g e (Readback.view g e) := by
  unfold Readback.view
  cases w : Readback.mate g e with
  | none => exact .stuck
  | some ep => cases ep with
    | pin => exact .stuck
    | port n j =>
      have wire := mate_wire w
      dsimp only
      cases h : Readback.label g n with
      | none => exact .stuck
      | some t =>
        have live := label_live h
        rcases j with _ | j
        · cases t <;> first | exact .stuck | exact .lam live wire | exact .lapp live wire
        rcases j with _ | j
        · cases t <;> first | exact .stuck | exact .binder live wire | exact .fan live wire
        rcases j with _ | j
        · cases t <;> first | exact .stuck | exact .app live wire | exact .fan live wire
        · cases t <;> exact .stuck

private inductive Demand (g : Net Tag) (n : Nat) : Prop where
  | pos (live : (n,.nfrcPos) ∈ g.nodes)
  | neg (live : (n,.nfrcNeg) ∈ g.nodes)

private inductive Across (g : Net Tag) (e : Endpoint) : Readback.View → Prop where
  | stuck : Across g e .stuck
  | aux (tag : Demand g n) (wire : g.HasWire e (.port n 1)) : Across g e (.follow (.port n 0))
  | principal (tag : Demand g n) (wire : g.HasWire e (.port n 0)) : Across g e (.follow (.port n 1))

private theorem demand_shape (off : ∀ n, (n,.frc) ∉ g.nodes) (h : Readback.view g e = .stuck) :
    Across g e (DemandTransparentRead.view g e) := by
  simp only [DemandTransparentRead.view,h]
  cases w : Readback.mate g e with
  | none => exact .stuck
  | some ep => cases ep with
    | pin => exact .stuck
    | port n j =>
      have wire := mate_wire w
      cases j with
      | succ j => cases j with
        | succ j => exact .stuck
        | zero =>
          dsimp only
          cases tag : Readback.label g n with
          | none => exact .stuck
          | some t =>
            have live := label_live tag
            cases t <;> first | exact .stuck | exact .aux (.pos live) wire | exact .aux (.neg live) wire |
              exact (off n live).elim
      | zero =>
        dsimp only
        cases tag : Readback.label g n with
        | none => exact .stuck
        | some t =>
          have live := label_live tag
          cases t <;> first | exact .stuck | exact .principal (.pos live) wire | exact .principal (.neg live) wire |
            exact (off n live).elim

private theorem along (c : Coloring g) (w : g.HasWire u v) : c.color u = c.color v :=
  w.elim (c.wires _ _) (fun h => (c.wires _ _ h).symm)

private theorem Demand.colors (d : Demand g n) (c : Coloring g) :
    c.color (.port n 0) = false ∧ c.color (.port n 1) = true := by
  cases d with
  | pos live => exact ⟨c.ports _ _ live 0,c.ports _ _ live 1⟩
  | neg live => exact ⟨c.ports _ _ live 0,c.ports _ _ live 1⟩

def HotEnv (c : Coloring g) (env : List Nat) := ∀ n ∈ env, c.color (.port n 1) = true

/-- A cold principal cannot head a successful syntax read. An APP or a negative
    fan only continues the search at another cold principal, and each binder
    available to lexical lookup is hot. -/
private theorem cold (c : Coloring g) (passive : ∀ i j, ¬g.HasWire (.port i 0) (.port j 0))
    (off : ∀ n, (n,.frc) ∉ g.nodes) (frozen : c.color (.port i 0) = false) (envHot : HotEnv c env)
    (hit : readAt g k env (.port i 0) = some v) : False := by
  induction k generalizing i env v with
  | zero => contradiction
  | succ k ih =>
    generalize eq : Endpoint.port i 0 = e at hit
    have ent {j} (w : g.HasWire e (.port j 0)) : False := passive i j (eq ▸ w)
    have state {x} (w : g.HasWire e x) : c.color x = false := (along c w).symm.trans (eq ▸ frozen)
    have sh := ordinary_shape g e
    cases h : Readback.view g e <;> rw [h] at sh
    case stuck =>
      have across := demand_shape off h
      cases hv : DemandTransparentRead.view g e <;> rw [hv] at across <;> simp only [readAt,hv] at hit
      all_goals cases across <;> try contradiction
      case aux tag wire => exact Bool.false_ne_true ((state wire).symm.trans (tag.colors c).2)
      case principal tag wire => exact ent wire
    case binder n =>
      simp only [readAt,DemandTransparentRead.view,h] at hit
      cases sh with
      | binder _ wire =>
        obtain ⟨index,found,_⟩ := Option.map_eq_some_iff.mp hit
        have mem : n ∈ env := (List.finIdxOf?_eq_some_iff.mp found).1 ▸ List.getElem_mem ..
        exact Bool.false_ne_true ((state wire).symm.trans (envHot n mem))
    case abstraction => cases sh with | lam _ w => exact ent w
    case application =>
      simp only [readAt,DemandTransparentRead.view,h] at hit
      obtain ⟨_,fn,_⟩ := Option.bind_eq_some_iff.mp hit
      cases sh with
      | app live w => exact ih ((c.ports _ _ live 0).trans ((c.ports _ _ live 2).symm.trans (state w))) envHot fn
      | lapp _ w => exact ent w
    case follow =>
      simp only [readAt,DemandTransparentRead.view,h] at hit
      cases sh with
      | @fan n j live w => exact ih ((c.ports _ _ live 0).trans ((c.ports _ _ live j).symm.trans (state w))) envHot hit

theorem ordinary_of_hot (c : Coloring g) (passive : ∀ i j, ¬g.HasWire (.port i 0) (.port j 0))
    (off : ∀ n, (n,.frc) ∉ g.nodes) (hot : c.color e = true) (envHot : HotEnv c env)
    (hit : readAt g k env e = some v) : Readback.readAt g k env e = some v := by
  induction k generalizing e env v with
  | zero => contradiction
  | succ k ih =>
    have state {x} (w : g.HasWire e x) := (along c w).symm.trans hot
    have sh := ordinary_shape g e
    cases h : Readback.view g e <;> rw [h] at sh <;> simp only [Readback.readAt,h]
    case stuck =>
      have across := demand_shape off h
      cases hv : DemandTransparentRead.view g e <;> rw [hv] at across <;> simp only [readAt,hv] at hit
      all_goals cases across <;> try contradiction
      case aux tag wire => exact (cold c passive off (tag.colors c).1 envHot hit).elim
      case principal tag wire => exact (Bool.false_ne_true ((tag.colors c).1.symm.trans (state wire))).elim
    case binder => simpa [readAt,DemandTransparentRead.view,h] using hit
    case abstraction n =>
      simp only [readAt,DemandTransparentRead.view,h] at hit
      obtain ⟨_,body,rfl⟩ := Option.map_eq_some_iff.mp hit
      cases sh with
      | lam live w =>
        have node := (c.ports _ _ live 0).symm.trans (state w)
        apply Option.map_eq_some_iff.mpr
        refine ⟨_,ih ((c.ports _ _ live 2).trans node) ?_ body,rfl⟩
        intro j mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact (c.ports _ _ live 1).trans node
        · exact envHot j mem
    case application =>
      simp only [readAt,DemandTransparentRead.view,h] at hit
      obtain ⟨_,fn,tail⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,arg,rfl⟩ := Option.map_eq_some_iff.mp tail
      cases sh with
      | app live w =>
        have node := (c.ports _ _ live 2).symm.trans (state w)
        simp [ih ((c.ports _ _ live 0).trans node) envHot fn,ih ((c.ports _ _ live 1).trans node) envHot arg]
      | lapp live w =>
        have frozen := (c.ports _ _ live 0).trans (c.allowed _ _ live rfl)
        exact (Bool.false_ne_true (frozen.symm.trans (state w))).elim
    case follow =>
      simp only [readAt,DemandTransparentRead.view,h] at hit
      cases sh with
      | @fan n j live w => exact ih ((c.ports _ _ live 0).trans ((c.ports _ _ live j).symm.trans (state w))) envHot hit

private theorem principal_live {g : Net Tag} (found : (g.portList nativeSignature boundary).lookup (.port i 0) = some p) :
    ∃ t, (i,t) ∈ g.nodes ∧ t.principal = p := by
  have mem : (Endpoint.port i 0,p) ∈ g.portList nativeSignature boundary := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp found
    rw [eq]
    simp
  rcases List.mem_append.mp mem with pin | port
  · obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp pin
    cases eq
  · obtain ⟨⟨j,t⟩,live,entry⟩ := List.mem_flatMap.mp port
    obtain ⟨⟨s,k⟩,slot,eq⟩ := List.mem_map.mp entry
    cases eq
    exact ⟨t,live,Option.some.inj (List.mem_zipIdx_iff_getElem?.mp slot)⟩

theorem passive_of_terminal (wf : g.WellFormed nativeSignature boundary)
    (stop : NoActivePair nativeSignature g) (i j : Nat) : ¬g.HasWire (.port i 0) (.port j 0) := by
  have directed (i j : Nat) (edge : (Endpoint.port i 0,.port j 0) ∈ g.wires) : False := by
    have polar := wf
    simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true] at polar
    have signed := List.all_eq_true.mp polar.2 _ edge
    let ports := g.portList nativeSignature boundary
    change (match ports.lookup (.port i 0),ports.lookup (.port j 0) with
      | some a,some b => a.flip == b | _,_ => false) = true at signed
    cases pi : ports.lookup (.port i 0) with
    | none => simp [pi] at signed
    | some p =>
      cases qj : ports.lookup (.port j 0) with
      | none => simp [qj] at signed
      | some q =>
        have opposite : p.flip = q := by simpa [pi,qj] using signed
        have ne : i ≠ j := by
          rintro rfl
          have eq := Option.some.inj (pi.symm.trans qj)
          have fixed := opposite.trans eq.symm
          cases p <;> cases fixed
        obtain ⟨a,la,pa⟩ := principal_live pi
        obtain ⟨b,lb,pb⟩ := principal_live qj
        subst q
        cases p with
        | pos => exact stop _ _ _ _ ⟨ne,la,lb,pa,pb,Or.inl edge⟩
        | neg => exact stop _ _ _ _ ⟨ne.symm,lb,la,pb,pa,Or.inr edge⟩
  exact fun wire => wire.elim (directed i j) (directed j i)

open Compiler

private theorem emit_no_frc (A : Placement) (t : Term) (path : List Branch) (sink : Endpoint)
    (s : Builder) (n : Nat) (old : (n,Tag.frc) ∉ s.nodes) : (n,.frc) ∉ (emit A path sink s t).1.nodes := by
  induction t generalizing path sink s with
  | var => exact old
  | lam b ih =>
    have tree (q : BinderUsePartition.Tree Endpoint) : (n,Tag.frc) ∉ q.nodes := by
      induction q <;> simp_all [BinderUsePartition.Tree.nodes]
    let base := (s.cell .lam).link sink (.port s.next 0)
    let body := emit A (path ++ [.body]) (.port s.next 2) base b
    have core : (n,.frc) ∉ body.1.nodes := ih _ _ base (by simpa [base,Builder.link,Builder.cell] using old)
    have layout := (BinderUsePartition.build_layout id body.1 (.port s.next 1) (binderSinks body.2)).2.1
    simp only [List.map_id] at layout
    change (n,.frc) ∉ (bindTree body.1 (.port s.next 1) (binderSinks body.2)).nodes
    rw [layout]
    exact fun h => (List.mem_append.mp h).elim (tree _) core
  | app f a hf ha =>
    apply ha
    apply hf
    cases choose : A path <;> simpa [Builder.link,Builder.cell,choose] using old

theorem compile_no_frc (A : Placement) (t : Term) (n : Nat) : (n,.frc) ∉ (compileRoot A t).nodes :=
  fun h => emit_no_frc A t [] (.port 0 0) ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ n
    (by simp) (List.mem_reverse.mp h)

private theorem preserves_no_frc (run : Schedule.Steps (RefStep o) k s r)
    (off : ∀ n, (n,.frc) ∉ s.net.nodes) : ∀ n, (n,.frc) ∉ r.net.nodes := by
  induction run with
  | nil => exact off
  | @cons s _ _ _ edge _ ih =>
    apply ih
    obtain ⟨_,fire⟩ := edge
    cases fire with
    | @fire i j a b rhs active rule =>
      have left : a ≠ .frc := fun eq => off i (eq ▸ active.2.1)
      have right : b ≠ .frc := fun eq => off j (eq ▸ active.2.2.1)
      have table (bit : Bool) : (nativeRhs bit a b).all (fun h => h.nodes.all fun row => row.2 != .frc) := by
        cases a <;> cases b <;> cases bit <;> first | decide +kernel | contradiction
      have checked := table (o s i j)
      rw [rule] at checked
      intro n hit
      rcases List.mem_append.mp hit with old | new
      · exact off n (List.mem_filter.mp old).1
      · obtain ⟨⟨offset,t⟩,born,eq⟩ := List.mem_map.mp new
        cases eq
        have clean := List.all_eq_true.mp checked _ born
        contradiction

/-- The compiler creates no FRC. Subsequent native steps can copy an FRC
    only if one was already present in the contracted pair. -/
theorem reachable_no_frc (run : Schedule.Steps (RefStep o) k (refInit A t) r) (n : Nat) :
    (n,.frc) ∉ r.net.nodes :=
  preserves_no_frc run (compile_no_frc A t) n

/-- On every stopped reference run from a closed compilation, both readers
    agree at each depth, even on failure and for inputs with sharing. -/
theorem terminal_at_fuel (closed : t.Closed) (run : Schedule.Steps (RefStep o) k (refInit A t) r)
    (stop : Schedule.Terminal (RefStep o) r) (fuel : Nat) :
    readAt r.net fuel [] (.pin 0) = Readback.readAt r.net fuel [] (.pin 0) := by
  obtain ⟨c⟩ := DemandPhase.reachable closed run
  have passive := passive_of_terminal (reference_compiled_wellFormed closed run) ((ref_terminal_iff o r).mp stop)
  apply Option.ext
  intro v
  exact ⟨ordinary_of_hot c passive (reachable_no_frc run) c.pin (by simp [HotEnv]),DemandTransparentRead.of_ordinary⟩

theorem terminal_iff (closed : t.Closed) (run : Schedule.Steps (RefStep o) k (refInit A t) r)
    (stop : Schedule.Terminal (RefStep o) r) :
    DemandTransparentRead.ReadsRoot r.net v ↔ S8S10.ReadsRoot r.net v := by
  simp only [DemandTransparentRead.ReadsRoot,DemandTransparentRead.ReadsAt,S8S10.ReadsRoot,terminal_at_fuel closed run stop]

end S8S10.DemandTransparentTerminal
