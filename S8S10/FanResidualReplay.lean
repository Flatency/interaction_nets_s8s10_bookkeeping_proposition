import S8S10.LineageSquare
import S8S10.FanChainTrace

namespace S8S10.PortOrigin.FanResidualReplay

open Lineage (Input Supported history)
open Lineage.Orders (Site)
open FanChainTrace (Event Routed Path)

def nameSite (σ : Nat → Nat) (s : Site) : Site := {s with p := σ s.p, n := σ s.n}
def nameCell (σ : Nat → Nat) (c : FanChainTrace.Cell) : FanChainTrace.Cell := {c with id := σ c.id}

/-- A native firing in the fragment. The COMM decision has a source witness
    on the given run; the λ rule only needs its two active principals. -/
structure Enabled (I : Input) (r : RefState) (s : Site) : Prop where
  active : ActiveAt nativeSignature r.net s.p s.n s.a s.b
  neg : s.b = .dupNeg
  rule : (s.a = .dupPos ∧ Lineage.answer I r s.p s.n = some false) ∨ s.a = .lam

theorem Enabled.ready (h : Enabled I r s) : s.Ready I r := by
  refine ⟨h.active,?_⟩
  intro fan
  rcases h.rule with ⟨_,eq⟩ | lam
  · exact ⟨_,eq⟩
  · have := fan.1
    simp [lam] at this

theorem Enabled.patch (h : Enabled I r s) :
    nativeRhs false s.a .dupNeg = some (s.rhs I r) := by
  have sel := s.selected h.ready
  rcases h.rule with ⟨_,resolved⟩ | lam
  · simpa only [Lineage.oracle,resolved,Option.getD_some,h.neg] using sel
  · rw [lam,h.neg] at sel
    rw [lam]
    cases Lineage.oracle I r s.p s.n <;> exact sel

def LabelsMatch (I : Input) (σ : Nat → Nat) (r t : RefState) : Prop :=
  ∀ {n tag}, (n,tag) ∈ r.net.nodes → (history I r.past).lookup n = (history I t.past).lookup (σ n)

theorem Enabled.other (h : Enabled I r s) (labels : LabelsMatch I σ r t)
    (active : ActiveAt nativeSignature t.net (σ s.p) (σ s.n) s.a s.b) :
    Enabled I t (nameSite σ s) := by
  have ans : Lineage.answer I r s.p s.n = Lineage.answer I t (σ s.p) (σ s.n) := by
    simp only [Lineage.answer,Lineage.requestsAt,labels h.active.2.1,labels h.active.2.2.1]
  refine ⟨active,h.neg,?_⟩
  rcases h.rule with ⟨pos,found⟩ | lam
  · exact .inl ⟨pos,ans ▸ found⟩
  · exact .inr lam

theorem Enabled.action (h : Enabled I r s) :
    (s.frame I r).action = actionOf s.a s.b false := by
  rcases h.rule with ⟨_,decided⟩ | lam
  · simp [Site.frame,frameOf,Lineage.oracle,decided]
  · simp [Site.frame,frameOf,actionOf,lam]

theorem patch_agree (h : Enabled I r s) (h' : Enabled I t (nameSite σ s)) :
    s.rhs I r = (nameSite σ s).rhs I t :=
  Option.some.inj (h.patch.symm.trans h'.patch)

theorem action_agree (h : Enabled I r s) (h' : Enabled I t (nameSite σ s)) :
    (s.frame I r).action = ((nameSite σ s).frame I t).action :=
  h.action.trans h'.action.symm

/-- Transport all old and newborn labels through one replayed interaction.
    For newborns the same two input labels and the same RHS socket determine
    the result, including the case where the local label is absent. -/
theorem labels_step (h : Enabled I r s) (h' : Enabled I t (nameSite σ s))
    (inj : ∀ {a b}, σ a = σ b → a = b)
    (members : ∀ {id tag}, (id,tag) ∈ r.net.nodes → (σ id,tag) ∈ t.net.nodes)
    (fresh : ∀ k, σ (r.net.nextId+k) = t.net.nextId+k)
    (sr : Supported I r) (st : Supported I t) (old : LabelsMatch I σ r t) :
    LabelsMatch I σ (s.after I r) ((nameSite σ s).after I t) := by
  intro id tag mem
  rcases List.mem_append.mp mem with retained | born
  · obtain ⟨existsIn,filter⟩ := List.mem_filter.mp retained
    change (id != s.p && id != s.n) = true at filter
    obtain ⟨hp,hn⟩ := (by simpa using filter : id ≠ s.p ∧ id ≠ s.n)
    exact (Lineage.history_after_other (s.fire h.ready) existsIn hp hn).trans
      ((old existsIn).trans (Lineage.history_after_other ((nameSite σ s).fire h'.ready)
        (members existsIn) (fun he => hp (inj he)) (fun he => hn (inj he))).symm)
  · obtain ⟨⟨k,ty⟩,inside,he⟩ := List.mem_map.mp born
    cases he
    rw [fresh]
    have selected {v : Site} {w : RefState} (ready : v.Ready I w) :
        nativeRhs ((v.frame I w).action.pairing.getD false) (v.frame I w).action.positive
          (v.frame I w).action.negative = some (v.rhs I w) :=
      (Lineage.actual_patch ..).trans (v.selected ready)
    have l := Lineage.Square.birth_lookup (s.fire h.ready) sr (selected h.ready) inside
    have rhs := patch_agree h h'
    have r' := Lineage.Square.birth_lookup ((nameSite σ s).fire h'.ready) st (selected h'.ready)
      (rhs ▸ inside)
    rw [← rhs] at r'
    exact l.trans ((Lineage.Square.newborn_congr k (old h.active.2.1) (old h.active.2.2.1)
      (action_agree h h')).trans r'.symm)

/-- Finite schedules are snoc-indexed so a path can be inspected at its
    last frame. No stopping or normalization property is required. -/
inductive Run (I : Input) (initial : RefState) : List Site → RefState → Prop where
  | nil : Run I initial [] initial
  | snoc (pre : Run I initial sites r) (on : Enabled I r s) :
      Run I initial (sites ++ [s]) (s.after I r)

theorem Run.actual (run : Run I a sites b) : Schedule.Steps (RefStep (Lineage.oracle I)) sites.length a b := by
  induction run with
  | nil => exact .nil
  | snoc _ on ih => simpa using ih.snoc ⟨_, Site.fire on.ready⟩

end S8S10.PortOrigin.FanResidualReplay
