import S8S10.FiniteBooleanConstraints
import S8S10.LampingReferenceTraces

namespace S8S10.PortOrigin.FiniteReferenceSites

open FiniteBooleanConstraints (Batches)
open Schedule (Steps Terminal)

abbrev Site := RefState × Nat × Nat
abbrev Assignment := Site → Bool
def oracle (f : Assignment) : Oracle := fun r p n => f (r,p,n)

private def image (xs : Batches α) (f : α → β) (onto : Function.Surjective f) : Batches β where
  atDepth n := (xs.atDepth n).map f
  covers b := by
    obtain ⟨a,rfl⟩ := onto b
    obtain ⟨n,h⟩ := xs.covers a
    exact ⟨n,fun m le => List.mem_map_of_mem (f := f) (h m le)⟩

private def pairs (xs : Batches α) (ys : Batches β) : Batches (α × β) where
  atDepth n := (xs.atDepth n).flatMap fun x => (ys.atDepth n).map (x,·)
  covers := by
    rintro ⟨x,y⟩
    obtain ⟨i,hi⟩ := xs.covers x
    obtain ⟨j,hj⟩ := ys.covers y
    exact ⟨max i j,fun n le => List.mem_flatMap.mpr ⟨x,hi n (by omega),List.mem_map.mpr ⟨y,hj n (by omega),rfl⟩⟩⟩

private def words (letters : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: letters.flatMap fun a => (words letters n).map (a :: ·)

private theorem word_mem (size : xs.length ≤ n) (included : xs ⊆ letters) : xs ∈ words letters n := by
  induction n generalizing xs with
  | zero =>
    cases xs <;> simp_all [words]
  | succ n ih =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons x xs =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,included List.mem_cons_self,List.mem_map.mpr
        ⟨xs,ih (by simpa using size) (fun _ e => included (List.mem_cons_of_mem _ e)),rfl⟩⟩)

private def lists (xs : Batches α) : Batches (List α) where
  atDepth n := words (xs.atDepth n) n
  covers ws := by
    obtain ⟨k,h⟩ := xs.together ws
    exact ⟨max k ws.length,fun n le => word_mem (by omega) (fun _ mem => h n (by omega) _ mem)⟩

private def naturals : Batches Nat := ⟨fun n => List.range (n+1),fun i => ⟨i,fun _ h => List.mem_range.mpr (by omega)⟩⟩

private def tags : Batches Tag :=
  ⟨fun _ => [.lam,.app,.lapp,.frc,.nfrcNeg,.nfrcPos,.eraNeg,.eraPos,.dupNeg,.dupPos],
   fun t => ⟨0,fun _ _ => by cases t <;> simp⟩⟩

private def endpoints : Batches Endpoint where
  atDepth n := ((naturals.atDepth n).map .pin) ++ (((pairs naturals naturals).atDepth n).map fun (i,j) => .port i j)
  covers
    | .pin i => by
      obtain ⟨k,h⟩ := naturals.covers i
      exact ⟨k,fun n le => List.mem_append_left _ (List.mem_map.mpr ⟨i,h n le,rfl⟩)⟩
    | .port i j => by
      obtain ⟨k,h⟩ := (pairs naturals naturals).covers (i,j)
      exact ⟨k,fun n le => List.mem_append_right _ (List.mem_map.mpr ⟨(i,j),h n le,rfl⟩)⟩

private def graphs := image (pairs (lists (pairs naturals tags)) (lists (pairs endpoints endpoints)))
  (fun (ns,ws) => (⟨ns,ws⟩ : Net Tag)) (fun ⟨ns,ws⟩ => ⟨(ns,ws),rfl⟩)

private def bits : Batches (Option Bool) :=
  ⟨fun _ => [none,some false,some true],fun b => ⟨0,fun _ _ => by cases b with
    | none => simp
    | some b => cases b <;> simp⟩⟩

private def actions := image (pairs tags (pairs tags bits))
  (fun (a,b,d) => (⟨a,b,d⟩ : Action)) (fun ⟨a,b,d⟩ => ⟨(a,b,d),rfl⟩)

private def frames := image (pairs graphs (pairs naturals (pairs naturals actions)))
  (fun (g,i,j,a) => (⟨g,i,j,a⟩ : Frame)) (fun ⟨g,i,j,a⟩ => ⟨(g,i,j,a),rfl⟩)

/-- Countability is used only in the compactness proof. No reference query
    on a hardware run enumerates graphs, histories, or schedules. -/
def batches : Batches Site := pairs
  (image (pairs graphs (lists frames)) (fun (g,fs) => (⟨g,fs⟩ : RefState)) (fun ⟨g,fs⟩ => ⟨(g,fs),rfl⟩))
  (pairs naturals naturals)

private def constant (d : Bool) : Oracle := fun _ _ _ => d

private def questions (r : RefState) : List Site := (First.moves r.net).filterMap fun m =>
  if m.a = .dupPos ∧ m.b = .dupNeg then some (r,m.i,m.j) else none

private def successors (r : RefState) := (First.moves r.net).flatMap fun m =>
  (if m.a = .dupPos ∧ m.b = .dupNeg then [false,true] else [false]).map fun d =>
    NativeCoverageTree.next (constant d) r m

/-- Only fan/fan questions are recorded. Every structural step consumes
    one depth unit, including those in disconnected garbage. -/
def sites : Nat → RefState → List Site
  | 0,_ => []
  | k+1,r => questions r ++ (successors r).flatMap (sites k)

private theorem next_eq (bit : o r m.i m.j = q r m.i m.j) :
    NativeCoverageTree.next o r m = NativeCoverageTree.next q r m := by
  simp only [NativeCoverageTree.next,frameOf,bit]

private theorem next_plain (off : ¬ (m.a = .dupPos ∧ m.b = .dupNeg)) :
    NativeCoverageTree.next o r m = NativeCoverageTree.next (constant false) r m := by
  cases bit : o r m.i m.j <;>
    simp [NativeCoverageTree.next,frameOf,actionOf,off,constant,bit,oracle_irrelevant_off_fans _ _ off]

private theorem current : (s,p,n) ∈ questions r ↔ s = r ∧ HistoryOracle.LiveFan r p n := by
  constructor
  · intro mem
    obtain ⟨⟨i,j,a,b⟩,live,hit⟩ := List.mem_filterMap.mp mem
    split at hit <;> try contradiction
    next fan =>
      obtain ⟨rfl,rfl⟩ := fan
      cases hit
      exact ⟨rfl,(First.mem_moves ..).mp live⟩
  · rintro ⟨rfl,live⟩
    exact List.mem_filterMap.mpr ⟨⟨p,n,.dupPos,.dupNeg⟩,(First.mem_moves ..).mpr live,rfl⟩

private theorem children : v ∈ successors r ↔ Schedule.Unlabelled LampingReferenceTraces.AnyFire r v := by
  constructor
  · intro mem
    obtain ⟨m,live,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    exact ⟨_,constant d,NativeCoverageTree.next_fire live⟩
  · rintro ⟨label,o,fire⟩
    obtain ⟨m,live,rfl⟩ := NativeCoverageTree.step_iff.mp (show RefStep o r v from ⟨label,fire⟩)
    apply List.mem_flatMap.mpr
    refine ⟨m,live,List.mem_map.mpr ?_⟩
    by_cases fan : m.a = .dupPos ∧ m.b = .dupNeg
    · exact ⟨o r m.i m.j,by cases o r m.i m.j <;> simp [fan],(next_eq (q := constant (o r m.i m.j)) rfl).symm⟩
    · exact ⟨false,by simp [fan],(next_plain fan).symm⟩

/-- Along one raw trace, complete histories strictly grow. The choices
    made on that trace can therefore be replayed by one history-dependent
    oracle. Additional identifications of sites may prevent such replay. -/
theorem realize (raw : Schedule.Trace LampingReferenceTraces.AnyFire fs r z) :
    ∃ o, Schedule.Trace (RefFire o) fs r z := by
  induction raw with
  | nil => exact ⟨constant false,.nil⟩
  | @cons r f u fs z head tail ih =>
    obtain ⟨first,edge⟩ := head
    obtain ⟨later,rest⟩ := ih
    let o : Oracle := fun s i j => if s.past.length = r.past.length then first s i j else later s i j
    have begin_ : RefFire o r f u := by
      apply LampingReadingSpec.switch_at edge
      intro d bit
      have before : f.before = r.net := by cases edge; rfl
      let c : SourceHistoryJoin.Contact := ⟨r,f.positiveId,f.negativeId,d⟩
      have mem : c ∈ TraceSourceJoin.contacts r.past [f] := by simp [c,TraceSourceJoin.contacts,bit,before]
      simpa [o,c] using (TraceContactCommit.realized (.cons edge .nil) c mem).2
    refine ⟨o,.cons begin_ ?_⟩
    apply (LampingReferenceTraces.replay_iff tail).mpr
    intro c mem
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil rest c mem
    obtain ⟨gs,path,_⟩ := pre.labels
    have hist := congrArg List.length (FixedReference.past_of_trace path)
    have start : u.past = f :: r.past := by cases edge; rfl
    simp only [start,List.length_append,List.length_reverse,List.length_cons] at hist
    simpa [o,show c.state.past.length ≠ r.past.length by omega] using (TraceContactCommit.realized rest c mem).2

/-- Exact support as a set of potential queries: the raw prefix exposing
    the pair has length strictly less than the supplied budget. -/
theorem mem_sites_iff : (s,p,n) ∈ sites k r ↔ ∃ j < k,
    Steps (Schedule.Unlabelled LampingReferenceTraces.AnyFire) j r s ∧ HistoryOracle.LiveFan s p n := by
  induction k generalizing r with
  | zero => simp [sites]
  | succ k ih =>
    rw [sites,List.mem_append,List.mem_flatMap,current]
    constructor
    · rintro (⟨rfl,live⟩ | ⟨v,child,mem⟩)
      · exact ⟨0,by omega,.nil,live⟩
      · obtain ⟨j,lt,pre,live⟩ := ih.mp mem
        exact ⟨j+1,by omega,.cons (children.mp child) pre,live⟩
    · rintro ⟨j,lt,pre,live⟩
      cases pre with
      | nil => exact .inl ⟨rfl,live⟩
      | cons edge tail => exact .inr ⟨_,children.mpr edge,ih.mpr ⟨_,by omega,tail,live⟩⟩

theorem mem_sites_iff_oracle : (s,p,n) ∈ sites k r ↔ ∃ o j, j < k ∧
    Steps (RefStep o) j r s ∧ HistoryOracle.LiveFan s p n := by
  rw [mem_sites_iff]
  constructor
  · rintro ⟨j,lt,pre,live⟩
    obtain ⟨fs,tr,len⟩ := pre.labels
    obtain ⟨o,replay⟩ := realize tr
    exact ⟨o,j,lt,len ▸ replay.steps,live⟩
  · rintro ⟨o,j,lt,pre,live⟩
    obtain ⟨fs,tr,len⟩ := pre.labels
    exact ⟨j,lt,len ▸ (LampingReferenceTraces.forget tr).steps,live⟩

/-- The exact reached state includes the complete native history and garbage.
    A bounded positive obligation thus has finite support even for a reader
    which uses the history or distinguishes different presentations. -/
theorem transport {f h : Assignment} (path : Steps (RefStep (oracle f)) n r z) (le : n ≤ k)
    (agree : ∀ s ∈ sites k r, f s = h s) : Steps (RefStep (oracle h)) n r z := by
  induction path generalizing k with
  | nil => exact .nil
  | @cons r v j z fire _ ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨m,mem,rfl⟩ := NativeCoverageTree.step_iff.mp fire
      have first : NativeCoverageTree.next (oracle f) r m = NativeCoverageTree.next (oracle h) r m := by
        by_cases fan : m.a = .dupPos ∧ m.b = .dupNeg
        · have enabled := (First.mem_moves ..).mp mem
          rw [fan.1,fan.2] at enabled
          exact next_eq (agree _ (List.mem_append_left _ (current.mpr ⟨rfl,enabled⟩)))
        · exact (next_plain fan).trans (next_plain fan).symm
      refine .cons (NativeCoverageTree.step_iff.mpr ⟨m,mem,first.symm⟩) (ih (by omega : j ≤ k) ?_)
      intro s inTail
      have child := children.mpr (show Schedule.Unlabelled LampingReferenceTraces.AnyFire r _ from
        ⟨_,oracle f,NativeCoverageTree.next_fire mem⟩)
      exact agree s (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,child,inTail⟩))

end S8S10.PortOrigin.FiniteReferenceSites
