import S8S10.OmegaSimultaneousAlias

namespace S8S10.PortOrigin.LastCopyDecision

open ResidualRequests (Descriptor)
open GroupedRequestOrigins (History Label)
open GroupedRequestMachine (Record)
open Source (Addr)
open FrontCopyFanHistory (compareRequests)
open Schedule (Trace)
open OmegaSimultaneousAlias (Pair frontier frames)

/-- Test the original position of the first variable in a use group. -/
def argument (uses : List Addr) := (uses.head?.bind List.getLast?) == some .arg

def lastCopy : History → Bool
  | .source _ => false
  | .copy _ uses _ => argument uses

/-- The cut and its two branch flags are static. Only the flag of the most
    recent copying branch changes at run time. -/
structure Request where
  cut : Addr
  left : Bool
  right : Bool
  recent : Bool
  deriving DecidableEq

def seed (q : SourceForkRequests.Request) : Request :=
  ⟨q.cut,argument q.left,argument q.right,false⟩

def project (d : Descriptor) : Request := { seed d.base with recent := lastCopy d.owner }

def physical (rec : Record) : Option Request := (rec.bind Label.request).map fun q =>
  ⟨q.cut,argument q.uses.first,argument q.uses.second,lastCopy q.owner⟩

def born (outer inner : Request) : Nat → Option Request
  | 0 => some {inner with recent := outer.left}
  | 1 => some {inner with recent := outer.right}
  | 2 | 3 => some outer
  | _ => none

theorem comm_outputs (p n : Descriptor) (k : Nat) :
    (FrontCopyFanHistory.born p n k).map project = born (project p) (project n) k := by
  cases k with | zero => rfl | succ k =>
    cases k with | zero => rfl | succ k =>
      cases k with | zero => rfl | succ k => cases k <;> rfl

/-- Replay only the surviving records and the two consumed principals.
    The allocation interval locates RHS slots in the native presentation. -/
def advance (old : Nat → Option Request) (f : Frame) (id : Nat) : Option Request :=
  if id < f.before.nextId then
    if id = f.positiveId ∨ id = f.negativeId then none else old id
  else match f.action.pairing with
    | some true => none
    | some false => do born (← old f.positiveId) (← old f.negativeId) (id - f.before.nextId)
    | none =>
      if f.action.positive = .dupPos then old f.positiveId
      else if f.action.negative = .dupNeg then old f.negativeId else none

theorem advance_project (old : Nat → Option Descriptor) (f : Frame) (id : Nat) :
    (FrontCopyFanHistory.advance old f id).map project =
      advance (fun i => (old i).map project) f id := by
  by_cases kept : id < f.before.nextId
  · by_cases used : id = f.positiveId ∨ id = f.negativeId <;>
      simp [advance,FrontCopyFanHistory.advance,kept,used]
  · cases pairing : f.action.pairing with
    | none =>
      have same (i) : ((old i).map Descriptor.asFront).map project = (old i).map project := by
        cases old i <;> rfl
      by_cases pos : f.action.positive = .dupPos <;> by_cases neg : f.action.negative = .dupNeg <;>
        simp only [advance,FrontCopyFanHistory.advance,kept,pairing,pos,neg,if_true,if_false,same,Option.map_none]
    | some b =>
      cases b with
      | true => simp [advance,FrontCopyFanHistory.advance,kept,pairing]
      | false =>
        cases x : old f.positiveId <;> cases y : old f.negativeId <;>
          simp [advance,FrontCopyFanHistory.advance,kept,pairing,x,y,comm_outputs]

def history (input : Nat → Option SourceForkRequests.Request) : List Frame → Nat → Option Request
  | [] => fun i => (input i).map seed
  | f :: past => advance (history input past) f

theorem history_project (input : Nat → Option SourceForkRequests.Request) (fs : List Frame) (id : Nat) :
    (FrontCopyFanHistory.history input fs id).map project = history input fs id := by
  induction fs generalizing id with
  | nil => cases h : input id <;> simp [FrontCopyFanHistory.history,history,h,project,seed,lastCopy,Descriptor.initial]
  | cons f fs ih => simp only [FrontCopyFanHistory.history,history,advance_project,ih]

def atFan (r : RefState) := history
  (fun i => (SourcePlacementRecovery.fork? r i).bind SourceForkRequests.fromOrigin) r.past

theorem atFan_project (r : RefState) (i : Nat) :
    (FrontCopyFanHistory.requestAt r i).map project = atFan r i := history_project ..

/-- For any closed compilation and any native oracle, this local record
    agrees with projection of the actual fan label. No coverage premise. -/
theorem stored {id : Nat} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (mem : (id,tag) ∈ r.net.nodes) (fan : SoleFanAncestry.Fan tag) :
    physical (FrontCopyReplay.records r id tag) = atFan r id := by
  obtain ⟨d,found,rep⟩ := FrontCopyFanHistory.represents ct pre mem fan
  have proj := atFan_project r id
  rw [found] at proj
  simpa only [physical,ResidualCommPatch.stored rep,Option.map_some] using proj

def decision (p n : Option Request) := match p,n with
  | some x,some y => x.cut == y.cut && x.recent == y.recent
  | _,_ => false

def oracle : Oracle := fun r p n => decision (atFan r p) (atFan r n)

/-- Equality of the full request keys always survives this compression.
    Only a full-key COMM can be changed into an ANN. -/
theorem keeps_ann (full : compareRequests r p n = true) : oracle r p n = true := by
  unfold compareRequests FrontCopyFanHistory.keyAt at full
  rw [oracle,←atFan_project,←atFan_project]
  cases pos : FrontCopyFanHistory.requestAt r p <;> cases neg : FrontCopyFanHistory.requestAt r n <;>
    simp [pos,neg] at full
  obtain ⟨owner,cut⟩ := full
  simp [decision,project,seed,owner,cut]

def recordPair : SourceDecisionView.View (Option Request × Option Request) :=
  fun r p n => (atFan r p,atFan r n)

/-- For a compatible reader, all ANN obligations follow from request-key
    compression. For trace equality it remains to cover waiting pairs and
    to separate only those pairs that have a source witness for COMM. -/
theorem exact_iff_comm {R : SourceTableSemantics.Reader} {P : SourceDecisionView.Inputs}
    (ok : SourceTableSemantics.Compatible R) (closed : ∀ {A t}, P A t → t.Closed) :
    SourceDecisionView.Exact R P recordPair (fun (p,n) => decision p n) ↔
      SourceDecisionView.Covered R P ∧ ∀ s : SourceDecisionView.Site R P,
        s.allows false → oracle s.state s.positive s.negative = false := by
  constructor
  · intro exact_
    exact ⟨fun s => ⟨_,(exact_ s _).mpr rfl⟩,fun s => (exact_ s false).mp⟩
  · rintro ⟨cover,separate⟩ s b
    have agrees (d) (why : s.allows d) : oracle s.state s.positive s.negative = d := by
      cases d with
      | false => exact separate s why
      | true =>
        obtain ⟨xs,rows,read,pick⟩ := why
        have pre := ((SourceTableSemantics.explained_iff ok (closed s.allowed)
          (.nil (s := refInit s.placement s.term))).mp s.path).1.steps
        exact keeps_ann (ok.agrees (closed s.allowed) pre read pick)
    refine ⟨agrees b,fun chosen => ?_⟩
    obtain ⟨d,why⟩ := cover s
    exact (agrees d why).symm.trans chosen ▸ why

private def lookup : SourcePrefixReplay.Lookup := fun r p n => some (oracle r p n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefix_choices : SourcePrefixReplay.accepts lookup [] frames = true := by decide +kernel

theorem prefix_run : Trace (RefFire oracle) frames (refInit allLAPP ReferenceExamples.omega) frontier := by
  have ct : ReferenceExamples.omega.Closed := by
    simp [ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  have native := ((SourceReadMachine.trace_iff ct (.nil (s := refInit allLAPP ReferenceExamples.omega))).mp
    OmegaSimultaneousAlias.strict_prefix).1
  exact (SourcePrefixReplay.accepts_iff native).mp prefix_choices oracle

set_option maxRecDepth 100000 in
theorem frontier_choice (c : Pair) : oracle frontier c.move.i c.move.j = c.ann := by
  cases c <;> decide +kernel

theorem matches_source (c : Pair) : ∃ rows, SourceBindingAgreement.Read ReferenceExamples.omega
    frontier c.move.i c.move.j (List.replicate c.sourceDepth []) rows ∧
    ∀ b, PreservesBinding (BindingChoice.binding rows) b ↔ b = oracle frontier c.move.i c.move.j := by
  obtain ⟨rows,src,sel⟩ := OmegaSimultaneousAlias.window c
  exact ⟨rows,src,frontier_choice c ▸ ((BindingChoice.select_eq_some_iff ..).mp sel).2⟩

end S8S10.PortOrigin.LastCopyDecision
