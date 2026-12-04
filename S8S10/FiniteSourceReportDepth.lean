import S8S10.CompleteKeyLampingStandard
import S8S10.FiniteScheduleEnumeration
import S8S10.NativeUniformBudget

namespace S8S10.PortOrigin.FiniteSourceReportDepth

open Schedule (Trace)
open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract Halt)
open CompleteKeyLampingStandard (EndsAtNeeded)
open ReachableSourceReference (Determined closedInputs FrozenHalt ExpansionClosed)
open SourceTableSemantics (Fires Justifies)
open SourceDecisionView (Site)

/-- Restrict only the length of source evidence for individual contacts.
    The native trace, data, terminal criterion and observations are unchanged. -/
def bounded (D : Reports) (n : Nat) : Reports := fun t g k xs w => xs.length ≤ n ∧ D t g k xs w

private theorem read_iff : reader (bounded D n) t r p q xs w ↔ xs.length ≤ n ∧ reader D t r p q xs w := by
  constructor
  · rintro ⟨k,id,le,report⟩; exact ⟨le,k,id,report⟩
  · rintro ⟨le,k,id,report⟩; exact ⟨k,id,le,report⟩

private theorem choose_mono (le : i ≤ j) (hit : Justifies (reader (bounded D i)) t r p n b) :
    Justifies (reader (bounded D j)) t r p n b := by
  obtain ⟨xs,w,read,pick⟩ := hit
  obtain ⟨sz,orig⟩ := read_iff.mp read
  exact ⟨xs,w,read_iff.mpr ⟨Nat.le_trans sz le,orig⟩,pick⟩

private theorem choose_iff : Justifies (reader D) t r p n b ↔ ∃ i, Justifies (reader (bounded D i)) t r p n b := by
  constructor
  · rintro ⟨xs,w,read,pick⟩; exact ⟨xs.length,xs,w,read_iff.mpr ⟨Nat.le_refl _,read⟩,pick⟩
  · rintro ⟨i,xs,w,read,pick⟩; exact ⟨xs,w,(read_iff.mp read).2,pick⟩

theorem trace_mono (le : i ≤ j) : Trace (Fires (reader (bounded D i)) t) fs r z →
    Trace (Fires (reader (bounded D j)) t) fs r z :=
  SourceTableSemantics.mono_trace (fun seen => (read_iff.mp seen).elim (fun sz old => read_iff.mpr ⟨Nat.le_trans sz le,old⟩))

theorem forget : Trace (Fires (reader (bounded D n)) t) fs r z → Trace (Fires (reader D) t) fs r z :=
  SourceTableSemantics.mono_trace (fun seen => (read_iff.mp seen).2)

theorem trace_iff : Trace (Fires (reader D) t) fs r z ↔ ∃ n, Trace (Fires (reader (bounded D n)) t) fs r z := by
  constructor
  · intro path
    induction path with
    | nil => exact ⟨0,.nil⟩
    | @cons r f u fs z e _ ih =>
      obtain ⟨n,tail⟩ := ih
      cases atFan : f.action.pairing with
      | none => exact ⟨n,.cons ⟨e.1,fun b h => by simp [atFan] at h⟩ tail⟩
      | some d =>
        obtain ⟨i,origin⟩ := choose_iff.mp (e.2 d atFan)
        refine ⟨max i n,.cons ⟨e.1,?_⟩ (trace_mono (Nat.le_max_right ..) tail)⟩
        intro b h
        cases Option.some.inj (atFan.symm.trans h)
        exact choose_mono (Nat.le_max_left ..) origin
  · exact fun ⟨_,h⟩ => forget h

private abbrev Prefix := List Frame × RefState

private def successors (r : RefState) : List (Frame × RefState) :=
  [false,true].flatMap fun d => (First.moves r.net).map fun m =>
    let o : Oracle := fun _ _ _ => d
    (frameOf o r m.i m.j m.a m.b,NativeCoverageTree.next o r m)

private theorem mem_successors (e : Fires R t r f u) : (f,u) ∈ successors r := by
  obtain ⟨b,step⟩ := e.1
  obtain ⟨m,in_,eq,finish⟩ := FiniteScheduleEnumeration.fire_iff.mp step
  apply List.mem_flatMap.mpr
  exact ⟨b,by cases b <;> simp,List.mem_map.mpr ⟨m,in_,by simp [eq,finish]⟩⟩

private def prefixes (r : RefState) : Nat → List Prefix
  | 0 => [([],r)]
  | h+1 => ([],r) :: (successors r).flatMap (fun (f,u) => (prefixes u h).map (fun (fs,z) => (f::fs,z)))

private theorem member (path : Trace (Fires R t) fs r z) (size : fs.length ≤ h) : (fs,z) ∈ prefixes r h := by
  induction h generalizing r fs with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (Nat.le_zero.mp size)
    cases empty; cases path; exact .head _
  | succ h ih =>
    cases path with
    | nil => exact .head _
    | @cons _ f u tail _ edge rest =>
      exact .tail _ (List.mem_flatMap.mpr ⟨(f,u),mem_successors edge,List.mem_map.mpr
        ⟨(tail,z),ih rest (Nat.le_of_succ_le_succ size),rfl⟩⟩)

/-- One source depth reproduces every frame and endpoint up to a fixed
    native horizon. The enumeration includes both possible fan steps, so
    the theorem applies even to partial or inconsistent reference relations. -/
theorem horizon (D : Reports) (t : Term) (r : RefState) (h : Nat) : ∃ n, ∀ {fs z}, fs.length ≤ h →
    (Trace (Fires (reader D) t) fs r z ↔ Trace (Fires (reader (bounded D n)) t) fs r z) := by
  let ok := fun (p : Prefix) n => Trace (Fires (reader D) t) p.1 r p.2 →
    Trace (Fires (reader (bounded D n)) t) p.1 r p.2
  have each (p : Prefix) (_ : p ∈ prefixes r h) : ∃ n, ok p n := by
    by_cases path : Trace (Fires (reader D) t) p.1 r p.2
    · obtain ⟨n,all_⟩ := trace_iff.mp path
      exact ⟨n,fun _ => all_⟩
    · exact ⟨0,fun h => (path h).elim⟩
  obtain ⟨n,bound⟩ := NativeUniformBudget.finite_budget _ ok (fun _ _ _ le yes path => trace_mono le (yes path)) each
  exact ⟨n,fun sz => ⟨fun path => bound _ (member path sz) path,forget⟩⟩

theorem halt_iff : Halt D A t fs z ↔ ∃ n, Halt (bounded D n) A t fs z := by
  constructor
  · rintro ⟨path,stop⟩; obtain ⟨n,short⟩ := trace_iff.mp path; exact ⟨n,short,stop⟩
  · rintro ⟨n,path,stop⟩; exact ⟨forget path,stop⟩

/-- Stop with the very same native net and root answer. The upstream
    needed evaluator is used only as the external check on that answer. -/
theorem terminal_iff : EndsAtNeeded D obs ↔ ∀ n, EndsAtNeeded (bounded D n) obs := by
  constructor
  · intro ok n A t fs z ct small; exact ok ct (halt_iff.mpr ⟨n,small⟩)
  · intro at_ A t fs z ct large
    obtain ⟨n,small⟩ := halt_iff.mp large
    exact at_ n ct small

private theorem frozen_iff : FrozenHalt (reader D) t ↔ ∃ n, FrozenHalt (reader (bounded D n)) t := by
  constructor
  · rintro ⟨fs,z,path,stop⟩; obtain ⟨n,short⟩ := trace_iff.mp path; exact ⟨n,fs,z,short,stop⟩
  · rintro ⟨n,fs,z,path,stop⟩; exact ⟨fs,z,forget path,stop⟩

def Backwards (D : Reports) := ∀ n {t u : Term}, t.Closed → t.nextBeta = some u →
  FrozenHalt (reader (bounded D n)) u → ∃ m, n ≤ m ∧ FrozenHalt (reader (bounded D m)) t

theorem expansion_iff : ExpansionClosed (reader D) ↔ Backwards D := by
  constructor
  · intro ok n t u ct step suffix_
    obtain ⟨m,fs,z,path,stop⟩ := frozen_iff.mp (ok ct step (frozen_iff.mpr ⟨n,suffix_⟩))
    exact ⟨max m n,Nat.le_max_right ..,fs,z,trace_mono (Nat.le_max_left ..) path,stop⟩
  · intro more t u ct step suffix_
    obtain ⟨n,small⟩ := frozen_iff.mp suffix_
    obtain ⟨m,_,large⟩ := more n ct step small
    exact frozen_iff.mpr ⟨m,large⟩

/-- A waiting site at a bounded stage may get its first answer later.
    Competing answers, if any, would coexist at a single finite stage. -/
structure Decisions (D : Reports) : Prop where
  covers : ∀ n (s : Site (reader (bounded D n)) closedInputs), ∃ m b, n ≤ m ∧
    Justifies (reader (bounded D m)) s.term s.state s.positive s.negative b
  consistent : ∀ n (s : Site (reader (bounded D n)) closedInputs) a b, s.allows a → s.allows b → a = b

private def atDepth {P : SourceDecisionView.Inputs} (s : Site R P) (pre : Trace (Fires S s.term) s.frames
    (refInit s.placement s.term) s.state) : Site S P :=
  ⟨s.placement,s.term,s.allowed,s.frames,s.state,s.positive,s.negative,pre,s.live⟩

theorem decisions_iff : Determined (reader D) closedInputs ↔ Decisions D := by
  constructor
  · intro fixed
    constructor
    · intro n s
      obtain ⟨d,law⟩ := fixed (atDepth s (forget s.path))
      obtain ⟨m,hit⟩ := choose_iff.mp ((law d).mpr rfl)
      exact ⟨max m n,d,Nat.le_max_right ..,choose_mono (Nat.le_max_left ..) hit⟩
    · intro n s a b one two
      obtain ⟨_,law⟩ := fixed (atDepth s (forget s.path))
      exact ((law a).mp (choose_iff.mpr ⟨n,one⟩)).symm.trans ((law b).mp (choose_iff.mpr ⟨n,two⟩))
  · intro stages s
    obtain ⟨n,pre⟩ := trace_iff.mp s.path
    obtain ⟨m,d,le,origin⟩ := stages.covers n (atDepth s pre)
    change Justifies (reader (bounded D m)) s.term s.state s.positive s.negative d at origin
    refine ⟨d,fun b => ⟨?_,fun same => same ▸ choose_iff.mpr ⟨m,origin⟩⟩⟩
    intro choice
    obtain ⟨k,hit⟩ := choose_iff.mp choice
    let stage := max m k
    have path := trace_mono (j := stage) (Nat.le_trans le (Nat.le_max_left ..)) pre
    exact stages.consistent stage (atDepth s path) d b
      (choose_mono (Nat.le_max_left ..) origin) (choose_mono (Nat.le_max_right ..) hit)

/-- Exact public reference contract in terms of finite source-history
    depths. This offers no cost or computability bound on a BK machine. -/
theorem contract_iff (D : Reports) (obs : ReferenceObservation) :
    Contract D obs ↔ Decisions D ∧ (∀ n, EndsAtNeeded (bounded D n) obs) ∧ Backwards D := by
  rw [CompleteKeyLampingStandard.contract_iff,decisions_iff,terminal_iff,expansion_iff]

end S8S10.PortOrigin.FiniteSourceReportDepth
