import S8S10.LampingPrefixMeaning
import S8S10.LampingCommonCut
import S8S10.LampingPrefixSearch
import S8S10.OnePrincipalCorrespondence
import S8S10.ProducerScheduleCoverage

namespace S8S10.PortOrigin.LampingContactAudit

open Lamping
open LampingPrefixObservation (stage observe)
open LampingPrefixMeaning (Certified Fits)
open ProducerBindingTransport (key)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace Terminal)

private def agrees (t : Term) (g : Net Tag) (pair : ProducerBindingTransport.Key) (d : Bool)
    (qs : List Lambda.Path) (_ : Development.Marked) :=
  (stage t g pair qs).all (fun st => decide (Fits (st.cells g pair) d))

/-- The source script supplies the witness. The audit verifies all other
    source prefixes, including ones beyond its pruning depth. -/
def check (t : Term) (g : Net Tag) (pair : ProducerBindingTransport.Key) (ps : List Lambda.Path)
    (fuel : Nat) : Option Bool := do
  let d ← (LampingPrefixObservation.observe t g pair ps).bind BindingChoice.select
  let words ← LampingPrefixSearch.requests g pair
  guard (LampingPrefixSearch.audit words (agrees t g pair d) fuel [] (FiniteSourceHistory.initial t))
  return d

theorem certified {past : Lambda.ParallelHistory (LampingProjection.encode t) mid}
    (whole : Lambda.CompleteDerivation past) (base : r.initialNet = g) (named : key r p n = some pair)
    (ok : check t g pair past.derivation.paths fuel = some d) : Certified t r p n d := by
  obtain ⟨bit,witness,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨words,req,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨xs,table,pick⟩ := Option.bind_eq_some_iff.mp witness
  obtain ⟨st,found,rfl⟩ := Option.map_eq_some_iff.mp table
  refine ⟨⟨_,_,⟨_,named,_,past,st,whole,base ▸ found,rfl,rfl⟩,base ▸ pick⟩,?_⟩
  rintro ys marks ⟨other,lookup,_,prior,s,_,hit,rfl,_⟩
  cases Option.some.inj (named.symm.trans lookup)
  rw [base] at hit ⊢
  obtain ⟨ran,_,_,events⟩ := LampingPrefixObservation.stage_inputs hit
  have yes : LampingPrefixSearch.audit words (agrees t g pair d) fuel [] (FiniteSourceHistory.initial t) = true := by
    apply Classical.byContradiction
    intro h
    simp [h,guard] at pass
  simpa [agrees,hit] using LampingPrefixSearch.all_prefixes req yes ran events

/-- The list restricts only the search for one positive certificate.
    The consistency audit in each branch still ranges over all histories. -/
def search (t : Term) (g : Net Tag) (pair : ProducerBindingTransport.Key) (fuel : Nat) (scripts : List (List Lambda.Path)) :=
  scripts.findSome? fun ps => check t g pair ps fuel

def Legal (t : Term) (ps : List Lambda.Path) : Prop :=
  ∃ mid, ∃ past : Lambda.ParallelHistory (LampingProjection.encode t) mid, Lambda.CompleteDerivation past ∧ past.derivation.paths = ps

theorem search_sound (legal : ∀ ps ∈ scripts, Legal t ps) (base : r.initialNet = g) (named : key r p n = some pair)
    (ok : search t g pair fuel scripts = some d) : Certified t r p n d := by
  obtain ⟨ps,mem,hit⟩ := List.exists_of_findSome?_eq_some ok
  obtain ⟨_,past,whole,rfl⟩ := legal ps mem
  exact certified whole base named hit

/-- A missing producer request rules out every finite Lamping table for
    this decoder, independently of the source history or search budget. -/
theorem no_table_of_missing (named : key r p n = some pair)
    (missing : LampingPrefixSearch.requests r.initialNet pair = none) :
    ¬ ∃ xs, LampingPrefixMeaning.ReferenceTable t r p n xs := by
  rintro ⟨_,other,lookup,_,_,_,_,read⟩
  cases Option.some.inj (lookup.symm.trans named)
  obtain ⟨_,p,u,q,z,events,_⟩ := read
  obtain ⟨words,found,_⟩ := LampingPrefixSearch.event_words events
  rw [missing] at found
  contradiction

def checkTraceWith (lookup : Net Tag → ProducerBindingTransport.Key → Option Bool) (fs : List Frame) : Bool :=
  (TraceSourceJoin.contacts [] fs).all fun c => ((key c.state c.positive c.negative).bind (lookup c.state.initialNet)) == some c.answer

/-- A lookup on the initial wiring and the two producer trees transports
    from one halted trace to every live contact on every schedule. -/
theorem all_live (ct : t.Closed) (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z)
    (checked : checkTraceWith lookup fs = true)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    ∃ pair, key r p n = some pair ∧ lookup r.initialNet pair = some (compareRequests r p n) := by
  have named (c) (mem : c ∈ TraceSourceJoin.contacts [] fs) : (key c.state c.positive c.negative).isSome = true := by
    obtain ⟨pair,name,_⟩ := Option.bind_eq_some_iff.mp (beq_iff_eq.mp (List.all_eq_true.mp checked c mem))
    exact Option.isSome_iff_exists.mpr ⟨_,name⟩
  obtain ⟨c,mem,pair,oldName,newName⟩ := ProducerScheduleCoverage.matches_live ct full halt named pre live
  obtain ⟨_,old⟩ := TraceSourceJoin.reached (.nil (s := refInit A t)) full c mem
  obtain ⟨active,bit⟩ := TraceContactCommit.realized full c mem
  have equal := (OnePrincipalCorrespondence.waiting (side := .pos) ct pre old live active
    (ProducerBindingTransport.key_iff.mp newName).1 (ProducerBindingTransport.key_iff.mp oldName).1).2.trans bit
  refine ⟨_,newName,?_⟩
  have found := beq_iff_eq.mp (List.all_eq_true.mp checked c mem)
  have initEq := (RefState.initialNet_of_steps old).trans (RefState.initialNet_of_steps pre).symm
  simpa only [oldName,Option.bind_some,initEq,equal] using found

def checkTrace (t : Term) (fuel : Nat) (scripts : List (List Lambda.Path)) :=
  checkTraceWith (fun g pair => search t g pair fuel scripts)

theorem checkTrace_sound (ct : t.Closed) (legal : ∀ ps ∈ scripts, Legal t ps) (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z) (ok : checkTrace t fuel scripts fs = true)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    Certified t r p n (compareRequests r p n) := by
  obtain ⟨pair,named,pass⟩ := all_live ct full halt ok pre live
  exact search_sound legal rfl named pass

/-- Read the shared initial cut when no pair of producer requests was recovered. -/
def common (t : Term) (g : Net Tag) (pair : ProducerBindingTransport.Key) :=
  if (LampingPrefixSearch.requests g pair).isNone then LampingCommonCut.query t g pair else none

/-- Complete the remaining meaning at sites for which the two-event
    decoder has no request and the four sockets identify one initial cut. -/
def supplement (remaining : Paired) : Paired := fun r p n =>
  match r.source?.bind (fun t => (key r p n).bind (common t r.initialNet)) with
  | some bit => bit = true
  | none => remaining r p n

def lookup (t : Term) (fuel : Nat) (scripts : List (List Lambda.Path)) (g : Net Tag) (pair : ProducerBindingTransport.Key) :=
  common t g pair <|> search t g pair fuel scripts

theorem without_table (ct : t.Closed) (pre : Steps (RefStep base) k (refInit A t) r)
    (named : key r p n = some pair) (noTable : ¬ ∃ xs, LampingPrefixMeaning.ReferenceTable t r p n xs)
    (noCut : LampingCommonCut.query t r.initialNet pair = none) :
    LampingPrefixMeaning.meaning (supplement remaining) r p n ↔ remaining r p n := by
  have absent (d : Bool) : ¬ Certified t r p n d := by
    intro cert
    obtain ⟨⟨xs,seen,_⟩,_⟩ := (LampingPrefixMeaning.certified_iff_reference ct).mp cert
    exact noTable ⟨xs,seen⟩
  simp [LampingPrefixMeaning.meaning,supplement,RefState.source_of_steps ct pre,named,common,noCut,absent]

/-- If neither earlier decoder can observe this contact, its public meaning
    reduces to the interpretation supplied for the outstanding sites. -/
theorem uncovered (ct : t.Closed) (pre : Steps (RefStep base) k (refInit A t) r)
    (named : key r p n = some pair) (missing : LampingPrefixSearch.requests r.initialNet pair = none)
    (noCut : LampingCommonCut.query t r.initialNet pair = none) :
    LampingPrefixMeaning.meaning (supplement remaining) r p n ↔ remaining r p n :=
  without_table ct pre named (no_table_of_missing named missing) noCut

theorem determined (ct : t.Closed) (pre : Steps (RefStep base) k (refInit A t) r)
    (legal : ∀ ps ∈ scripts, Legal t ps) (named : key r p n = some pair)
    (hit : lookup t fuel scripts r.initialNet pair = some d) :
    LampingPrefixMeaning.meaning (supplement remaining) r p n ↔ d = true := by
  cases found : common t r.initialNet pair with
  | none =>
    have fromHistory : search t r.initialNet pair fuel scripts = some d := by simpa [lookup,found] using hit
    exact LampingPrefixMeaning.at_certified ct pre (search_sound legal rfl named fromHistory)
  | some b =>
    have eq : b = d := by simpa [lookup,found] using hit
    have missing : LampingPrefixSearch.requests r.initialNet pair = none := by
      cases req : LampingPrefixSearch.requests r.initialNet pair with
      | none => rfl
      | some ws => simp [common,req] at found
    have off (e : Bool) : ¬ Certified t r p n e := by
      intro cert
      obtain ⟨⟨xs,seen,_⟩,_⟩ := (LampingPrefixMeaning.certified_iff_reference ct).mp cert
      exact no_table_of_missing named missing ⟨xs,seen⟩
    simp [LampingPrefixMeaning.meaning,RefState.source_of_steps ct pre,off,supplement,named,found,eq]

theorem combined_traces (ct : t.Closed) (legal : ∀ ps ∈ scripts, Legal t ps)
    (full : Trace (RefFire compareRequests) fs (refInit A t) z) (halt : Terminal (RefStep compareRequests) z)
    (checked : checkTraceWith (lookup t fuel scripts) fs = true)
    (ans : Answers (LampingPrefixMeaning.meaning (supplement remaining)) o) :
    Trace (RefFire o) frames (refInit A t) r ↔ Trace (RefFire compareRequests) frames (refInit A t) r := by
  apply (OracleTransport.AgreeOnRuns.trace_iff (LampingPrefixMeaning.answers_agree ans) ct .nil).trans
  apply LampingPrefixMeaning.traces_at_input _ (.nil (s := refInit A t))
  intro k s p n pre live
  obtain ⟨pair,named,hit⟩ := all_live ct full halt checked pre live
  have iff := determined (remaining := remaining) ct pre legal named hit
  classical
  simp [LampingPrefixMeaning.oracle,iff]

/-- A single halted observation transfers to every maximal schedule when
    source certificates cover the live fans and a visible refinement gives
    the base reference its diamond on physical states. -/
theorem maximal_of_traces {B : Implementation R M} {read : Observer R M}
    (sim : Refinement base B read obs) (visible : ∀ {g h c}, LiveFire B g c h → c.commit.isSome)
    (ct : t.Closed) (traces : ∀ {fs r}, Trace (RefFire o) fs (refInit A t) r → Trace (RefFire base) fs (refInit A t) r)
    (known : Steps (RefStep base) m (refInit A t) z) (stop : Terminal (RefStep base) z)
    (run : Schedule.MaximalRun (RefStep o) (refInit A t) out) :
    ∃ u, out = some (m,u) ∧ ∀ w, obs.denotes u w ↔ obs.denotes z w := by
  have transfer {k r} (path : Steps (RefStep o) k (refInit A t) r) : Steps (RefStep base) k (refInit A t) r := by
    obtain ⟨fs,tr,rfl⟩ := path.labels
    exact (traces tr).steps
  have init := sim.initial A t ct
  obtain ⟨g,phys,rel⟩ := sim.replay_length visible init known
  have halted := sim.coupled_halt visible rel stop
  cases run with
  | infinite seq =>
    obtain ⟨_,over⟩ := seq.prefixOfLength (m+1)
    obtain ⟨_,over',_⟩ := sim.replay_length visible init (transfer over)
    obtain ⟨_,tooLong,_⟩ := Schedule.completePrefix sim.diamond phys halted over'
    omega
  | finite path end_ =>
    obtain ⟨h,phys',rel'⟩ := sim.replay_length visible init (transfer path)
    have halted' := sim.coupled_halt visible rel' ((ref_terminal_iff base _).mpr ((ref_terminal_iff o _).mp end_))
    obtain ⟨rfl,rfl⟩ := (Schedule.randomDescent sim.diamond phys halted).1 phys' halted'
    exact ⟨_,rfl,fun w => (sim.observe rel' halted' w).symm.trans (sim.observe rel halted w)⟩

end S8S10.PortOrigin.LampingContactAudit
