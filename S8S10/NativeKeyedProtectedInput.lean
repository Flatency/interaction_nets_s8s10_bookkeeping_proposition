import S8S10.NativeKeyedBirthFreeHistory

/-! Track uniqueness of one actual input fork even when the native prefix
contains further copies and COMM on other producer keys. -/
namespace S8S10.PortOrigin.NativeKeyedProtectedInput
open LampingReadbackConstruction (ForkKey fork)
open NativeRetainedFanNames (labelKey record)
open TotalProducerHistory (Tree)

/-- Only negative nodes with the selected semantic name are compared. -/
def UniqueRequest (r : RefState) (name : ForkKey) : Prop :=
  ∀ {i j}, (i,.dupNeg) ∈ r.net.nodes → (j,.dupNeg) ∈ r.net.nodes →
    labelKey r i .dupNeg = some name → labelKey r j .dupNeg = some name → i = j

/-- The selected input fork has not participated in this physical step.
Other keys and non-fan controls are unrestricted. -/
def DisjointStep (r : RefState) (f : Frame) (name : ForkKey) : Prop :=
  labelKey r f.positiveId f.action.positive ≠ some name ∧
    labelKey r f.negativeId f.action.negative ≠ some name

private theorem output_not_input {a : Action} {left right : Tree CompiledSiteNames.Name}
    (pair : ∀ d, a.pairing = some d → a.positive = .dupPos ∧ a.negative = .dupNeg)
    (p : a.positive = .dupPos → (fork left).map Prod.fst ≠ some (.input site))
    (n : a.negative = .dupNeg → (fork right).map Prod.fst ≠ some (.input site)) :
    (fork (.output a slot left right)).map Prod.fst ≠ some (.input site) := by
  cases pat : a.pairing with
  | none =>
    by_cases pos : a.positive = .dupPos
    · have keep := p pos
      simp only [fork,pat,pos,if_true]
      cases named : fork left <;> simp_all
    · by_cases neg : a.negative = .dupNeg
      · have keep := n neg
        simp only [fork,pat,pos,neg,if_pos]
        cases named : fork right <;> simp_all
      · simp [fork,pat,pos,neg]
  | some bit =>
    obtain ⟨hp,hn⟩ := pair bit pat
    cases bit
    · have keepP := p hp
      have keepN := n hn
      simp only [fork,pat]
      cases l : fork left with
      | none => simp
      | some pKey =>
        cases r : fork right with
        | none => simp
        | some nKey =>
          obtain ⟨px,pf⟩ := pKey
          obtain ⟨nx,nf⟩ := nKey
          simp only [l,r,Option.map_some,ne_eq,Option.some.injEq] at keepP keepN
          rcases slot with _|_|_|_|slot <;> cases nf <;>
            simp [keepP,keepN]
    · simp [fork,pat]

private theorem pairing_tags (hit : (actionOf a b bit).pairing = some d) :
    a = .dupPos ∧ b = .dupNeg := by
  cases a <;> cases b <;> simp_all [actionOf]

private theorem patch_lookup (rule : nativeRhs d a b = some k) (mem : (slot,tag) ∈ k.nodes) :
    k.nodes.lookup slot = some tag := by
  have all : (nativeRhs d a b).all (fun h => h.nodes.all fun v => h.nodes.lookup v.1 == some v.2) = true := by
    cases d <;> cases a <;> cases b <;> decide +kernel
  rw [rule] at all
  exact beq_iff_eq.mp (List.all_eq_true.mp all _ mem)

/-- The real patch's produced negative fronts cannot acquire an untouched
input name. COMM can form a different compound key; it cannot turn a
compound key into an unrelated input constructor. -/
theorem retained_of_disjoint (records : NativeKeyedFanControl.Recorded r)
    (edge : RefFire o r f s) (disjoint : DisjointStep r f (.input name))
    (node : (m,.dupNeg) ∈ s.net.nodes)
    (matchKey : labelKey s m .dupNeg = some (.input name)) :
    (m,.dupNeg) ∈ r.net.nodes ∧ labelKey r m .dupNeg = some (.input name) := by
  cases edge with
  | @fire p n a b rhs live selected =>
    let f := frameOf o r p n a b
    rcases FanExchangeGraph.contract_member.mp node with ⟨old,hp,hn⟩|⟨slot,born,eq⟩
    · have back := NativeRetainedFanNames.labelKey_survives (o := o) (.fire live selected) old hp hn
      exact ⟨old,back.symm.trans matchKey⟩
    · subst m
      obtain ⟨pos,hp⟩ := records live.2.1
      obtain ⟨neg,hn⟩ := records live.2.2.1
      have patch : TotalProducerHistory.rhs f.action = some rhs := (Lineage.actual_patch a b _).trans selected
      have recordedOut := NativeKeyedFanControl.record_output (o := o) (.fire live selected) hp hn patch
        (patch_lookup selected born)
      have posAvoid : f.action.positive = .dupPos → (fork pos).map Prod.fst ≠ some (.input name) := by
        intro known
        change a = .dupPos at known
        subst a
        exact fun bad => disjoint.1 (by
          simpa [labelKey,NativeRetainedFanNames.key,LampingReadbackConstruction.nativeFan,frameOf,actionOf,hp] using bad)
      have negAvoid : f.action.negative = .dupNeg → (fork neg).map Prod.fst ≠ some (.input name) := by
        intro known
        change b = .dupNeg at known
        subst b
        exact fun bad => disjoint.2 (by
          simpa [labelKey,NativeRetainedFanNames.key,LampingReadbackConstruction.nativeFan,frameOf,actionOf,hn] using bad)
      have impossible := output_not_input (slot := slot)
        (a := f.action) (fun _ eq => pairing_tags eq) posAvoid negAvoid
      change ((record ⟨contract nativeSignature r.net p n a b rhs,f::r.past⟩
        (f.before.nextId+slot) .dupNeg).bind fork).map Prod.fst = some (.input name) at matchKey
      rw [recordedOut] at matchKey
      have has : (fork (.output f.action slot pos neg)).map Prod.fst = some (.input name) := matchKey
      exact (impossible has).elim

theorem preserve (old : UniqueRequest r (.input name))
    (records : NativeKeyedFanControl.Recorded r)
    (edge : RefFire o r f s) (disjoint : DisjointStep r f (.input name)) :
    UniqueRequest s (.input name) := by
  intro i j left right lkey rkey
  obtain ⟨oldL,keyL⟩ := retained_of_disjoint records edge disjoint left lkey
  obtain ⟨oldR,keyR⟩ := retained_of_disjoint records edge disjoint right rkey
  exact old oldL oldR keyL keyR

open Schedule (Trace)

inductive Avoids (name : ForkKey) : {fs : List Frame} → {r s : RefState} →
    Trace (RefFire o) fs r s → Prop where
  | nil : Avoids name (.nil (s := r))
  | cons {edge : RefFire o r f u} {rest : Trace (RefFire o) fs u s}
      (disjoint : DisjointStep r f name) (tail : Avoids name rest) :
      Avoids name (.cons edge rest)

theorem compiled (closed : source.Closed)
    (run : Trace (RefFire o) fs (refInit A source) s) (avoid : Avoids (.input name) run) :
    UniqueRequest s (.input name) := by
  have go {pf fs r s} (pre : Trace (RefFire o) pf (refInit A source) r)
      (segment : Trace (RefFire o) fs r s) (avoid : Avoids (.input name) segment)
      (old : UniqueRequest r (.input name)) : UniqueRequest s (.input name) := by
    induction avoid generalizing pf with
    | nil => exact old
    | @cons r f u fs s edge rest disjoint tail ih =>
      exact ih (pre.append (.cons edge .nil))
        (preserve old (NativeKeyedFanControl.compiled_recorded closed pre.steps) edge disjoint)
  have initial : UniqueRequest (refInit A source) (.input name) := by
    intro i j left right lkey rkey
    exact NativeKeyedInputFanHistory.unique closed (show Schedule.Steps (RefStep o) 0
      (refInit A source) (refInit A source) from .nil)
      (NativeKeyedInputFanHistory.initial o closed) left right lkey rkey
  intro i j left right lkey rkey
  exact go .nil run avoid initial left right lkey rkey

/-- Earlier copies/COMM on unrelated names no longer obstruct the
whole selected frontier. This isolates the remaining history premise to
the one input request that will be copied at this body. -/
theorem frontier (closed : source.Closed)
    (pre : Schedule.Trace (RefFire o) fs (refInit A source) r)
    (avoid : Avoids (.input input) pre)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (request : labelKey r f.negativeId .dupNeg = some (.input input))
    (app : (appId,.app) ∈ r.net.nodes)
    (outerBody : r.net.HasWire (.port f.positiveId 2) (.port appId 2))
    (use : r.net.HasWire (.port j 1) (.port f.positiveId 1))
    (away : (Endpoint.port j 1).away f.positiveId f.negativeId)
    (live : ActiveAt nativeSignature s.net i j .lam .app)
    (old : NativeBalancedFanRead.rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t)
    (syntaxAt : ∀ {env other q},
      NativeKeyedSyntaxFrontier.BeforeSelection s.net (labelKey s) j [] ctx (.pin 0) env other q →
      Readback.mate s.net q = some (.port j 2) →
      ∃ w, Compiler.SyntaxAt s.net (i::env) (.port i 2) w) :
    NativeKeyedUseFrontier.Residual s.net (labelKey s) i j fuel [] ctx (.pin 0) := by
  have unq : UniqueRequest r (.input input) := compiled closed pre avoid
  have participant : (f.negativeId,.dupNeg) ∈ r.net.nodes := by
    cases step with
    | @fire p n pos neg rhs oldPair selected =>
      obtain rfl := rule.2
      exact oldPair.2.2.1
  have barrier := NativeKeyedInputFanHistory.app_fronts_of_sole closed pre step rule
    (fun _ node hit => unq node participant hit request) app outerBody
  exact NativeKeyedSyntaxFrontier.frontier_of_barrier closed pre step rule request
    barrier use away live old syntaxAt

end S8S10.PortOrigin.NativeKeyedProtectedInput
