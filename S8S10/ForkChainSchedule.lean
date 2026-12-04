import S8S10.ForkChainMeeting
import S8S10.ContractWirePath

namespace S8S10.PortOrigin.ForkChainSchedule

open CompilerForkPath (first linked)
open Compiler.CompiledForks (rootLookup)
open ForkChainMeeting (Meeting locate table)

/-- In a well-formed binder tree, the initial fork and the chronological
    branch bits determine each visited address, including the terminal fork. -/
theorem path_unique {g : Net Tag} (wf : g.WellFormed nativeSignature boundary)
    (left : linked g fork xs leaf = true) (right : linked g fork ys other = true)
    (anchor : first xs leaf = first ys other) (bits : xs.map Prod.snd = ys.map Prod.snd) :
    xs = ys ∧ leaf = other := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, anchor⟩
    | cons => simp at bits
  | cons x xs ih =>
    cases ys with
    | nil => simp at bits
    | cons y ys =>
      obtain ⟨n, branch⟩ := x
      obtain ⟨k, otherBranch⟩ := y
      change n = k at anchor
      subst k
      obtain ⟨rfl, restBits⟩ := List.cons.inj bits
      obtain ⟨le, lt⟩ := Bool.and_eq_true_iff.mp left
      obtain ⟨re, rt⟩ := Bool.and_eq_true_iff.mp right
      obtain ⟨_, _, _, _, lw, _, _⟩ := CompilerForkPath.edge_spec le
      obtain ⟨_, _, _, _, rw, _, _⟩ := CompilerForkPath.edge_spec re
      have same := unique_mate (ContractWirePath.ends_unique wf) lw rw
      obtain ⟨rfl, eq⟩ := ih lt rt (Endpoint.port.inj same).1 restBits
      exact ⟨rfl, eq⟩

/-- Two independently recognized meetings on the same compilation have the
    identical terminal lexical descriptor at the same cut and branch path. -/
theorem same_fork (closed : t.Closed)
    (left : Schedule.Steps (RefStep o₁) k₁ (refInit A t) r₁)
    (right : Schedule.Steps (RefStep o₂) k₂ (refInit A t) r₂)
    (hit₁ : locate r₁ p₁ n₁ = some m₁) (hit₂ : locate r₂ p₂ n₂ = some m₂)
    (cut : m₁.cut = m₂.cut) (bits : m₁.branches.map Prod.snd = m₂.branches.map Prod.snd) :
    m₁.branches = m₂.branches ∧ m₁.birth.negativeId = m₂.birth.negativeId ∧ m₁.fork = m₂.fork := by
  have a₁ := ForkChainMeeting.root_anchor closed left hit₁
  have a₂ := ForkChainMeeting.root_anchor closed right hit₂
  rw [cut] at a₁
  obtain ⟨_, _, _, at₁, _, _, path₁, _⟩ := ForkChainMeeting.located closed left hit₁
  obtain ⟨_, _, _, at₂, _, _, path₂, _⟩ := ForkChainMeeting.located closed right hit₂
  obtain ⟨chain, ids⟩ := path_unique (compileRoot_wellFormed A t closed) path₁ path₂
    (Option.some.inj (a₁.symm.trans a₂)) bits
  rw [ids] at at₁
  exact ⟨chain, ids, Option.some.inj (at₁.symm.trans at₂)⟩

/-- Both native schedules and both source developments may differ. For an
    intact occurrence at the same lexical cut and branch path, the four
    ordered source wire lists agree without preselecting a fork descriptor. -/
theorem source_wires (closed : t.Closed)
    (left : Schedule.Steps (RefStep o₁) k₁ (refInit A t) r₁)
    (right : Schedule.Steps (RefStep o₂) k₂ (refInit A t) r₂)
    (hit₁ : locate r₁ p₁ n₁ = some m₁) (hit₂ : locate r₂ p₂ n₂ = some m₂)
    (cut : m₁.cut = m₂.cut) (bits : m₁.branches.map Prod.snd = m₂.branches.map Prod.snd)
    (legal₁ : FiniteSourceHistory.run (FiniteSourceHistory.initial t) moves₁ = some late₁)
    (intact₁ : RepeatedLocalHistory.subtree late₁ actual₁ =
      RepeatedLocalHistory.subtree (FiniteSourceHistory.initial t) m₁.cut)
    (legal₂ : FiniteSourceHistory.run (FiniteSourceHistory.initial t) moves₂ = some late₂)
    (intact₂ : RepeatedLocalHistory.subtree late₂ actual₂ =
      RepeatedLocalHistory.subtree (FiniteSourceHistory.initial t) m₂.cut) :
    table r₁ p₁ n₁ m₁ (moves₁ ++ [actual₁]) (IdentityForkSourceTable.refs actual₁ m₁.fork moves₁.length) =
      table r₂ p₂ n₂ m₂ (moves₂ ++ [actual₂]) (IdentityForkSourceTable.refs actual₂ m₂.fork moves₂.length) := by
  obtain ⟨_, _, fork⟩ := same_fork closed left right hit₁ hit₂ cut bits
  rw [ForkChainMeeting.source_wires closed left hit₁ legal₁ intact₁,
    ForkChainMeeting.source_wires closed right hit₂ legal₂ intact₂, cut, fork]

end S8S10.PortOrigin.ForkChainSchedule
