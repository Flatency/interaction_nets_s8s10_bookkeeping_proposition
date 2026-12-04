import S8S10.LampingLinearPrefix
import S8S10.SourceHistoryPrefix

namespace S8S10.PortOrigin.LampingRebasedHistory

open Lamping
open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (run initial step Reach redexAddresses)
open LampingProjection (address direction encode)
open SourceMarkWords (words code)
open LampingLinearPrefix (short environment)
open LampingPrefixObservation (Stage stageAt)
open SourceMarkSubstitution (lift)
open ProducerBindingTransport (Key)

/-- Forget earlier copy words only if the entire marked source can be
    recovered. The split is an address in the history, not a beta strategy. -/
def resume (t : Term) (pre post : List Lambda.Path) (g : Net Tag) (key : Key) : Option Stage := do
  let raw ← run (initial t) (pre.map address)
  guard (lift (environment raw) (short raw) == raw)
  let s ← run (short raw) (post.map address)
  stageAt t g key (pre ++ post) s

def AtContact (t : Term) (r : RefState) (p n : Nat) (xs : LampingPrefixObservation.Cells (Addr × Addr)) : Prop :=
  ∃ key pre post st, ProducerBindingTransport.key r p n = some key ∧
    LampingContactAudit.Legal t (pre ++ post) ∧ resume t pre post r.initialNet key = some st ∧ st.cells r.initialNet key = xs

private theorem restore_fixed {s : Marked} (fixed : short s = s) : lift (environment s) (short s) = s := by
  have env (old : Addr) : environment s old = ⟨old,[]⟩ := by
    cases pos : LampingResidualSockets.locate s old with
    | none => simp [environment,pos]
    | some q =>
      obtain ⟨m,found,orig⟩ := Option.map_eq_some_iff.mp (LampingResidualSockets.locate_spec pos).1
      have eq := congrArg (fun u => RepeatedSource.markAt u q) fixed
      simp only [short,SourceMarkSubstitution.at_path,found,Option.map_some,Option.some.injEq] at eq
      simp only [environment,pos,Option.bind_some,found,Option.getD_some]
      exact orig ▸ eq.symm
  have ident (u : Marked) : lift (environment s) (short u) = short u := by
    induction u <;> simp_all [lift,short,IdentityOperandMarks.mapMarks,SourceMarkSubstitution.expand]
  exact (ident s).trans fixed

theorem empty_split (t : Term) :
    resume t [] post g key = LampingPrefixObservation.stage t g key post := by
  have initialStamp : initial t = CompiledForkBeta.stamp [] t := by
    simpa [RepeatedLocalHistory.subtree,Source.subtermAt] using CompiledForkBeta.initial_subtree t []
  have fixedStamp (b : Addr) (u : Term) : short (CompiledForkBeta.stamp b u) = CompiledForkBeta.stamp b u := by
    induction u generalizing b <;> simp_all [CompiledForkBeta.stamp,short,IdentityOperandMarks.mapMarks]
  have fixed : short (initial t) = initial t := initialStamp ▸ fixedStamp [] t
  have restored := restore_fixed fixed
  rw [fixed] at restored
  simp [resume,LampingPrefixObservation.stage,run,fixed,restored,guard]

theorem same_contact (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep q) h (refInit A t) s) (same : ProducerBindingTransport.Same r p n s a b) :
    AtContact t r p n = AtContact t s a b := by
  obtain ⟨key,first,second⟩ := same
  funext xs
  simp only [AtContact,first,second,RefState.initialNet_of_steps left,RefState.initialNet_of_steps right]

theorem resume_spec (found : resume t pre post g key = some st) :
    ∃ raw s, run (initial t) (pre.map address) = some raw ∧
      lift (environment raw) (short raw) = raw ∧ run (short raw) (post.map address) = some s ∧
      run (initial t) ((pre ++ post).map address) = some (lift (environment raw) s) ∧
      stageAt t g key (pre ++ post) s = some st := by
  obtain ⟨raw,head,rest⟩ := Option.bind_eq_some_iff.mp found
  by_cases eq : lift (environment raw) (short raw) = raw
  · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨s,tail,stage⟩ := Option.bind_eq_some_iff.mp rest
    refine ⟨raw,s,head,eq,tail,?_,stage⟩
    rw [List.map_append,FiniteSourceHistory.run_append,head,Option.bind_some]
    exact (congrArg (fun a => run a (post.map address)) eq.symm).trans
      (by rw [SourceMarkSubstitution.run_eq,tail]; rfl)
  · simp [eq,guard,bind,failure] at rest

theorem graph (ct : t.Closed) (legal : LampingContactAudit.Legal t (pre ++ post))
    (found : resume t pre post g key = some st) :
    ∃ raw s p u q z xs ys, ∃ target : AG.ActualNet (AG.Boundary (encode t)),
      run (initial t) ((pre ++ post).map address) = some (lift (environment raw) s) ∧
      LampingJoinedPorts.events g s key = some ((p,u),(q,z)) ∧
      step (lift (environment raw) s) p = some (lift (environment raw) u) ∧
      step (lift (environment raw) s) q = some (lift (environment raw) z) ∧
      AG.GraphReachable (AG.ActualNet.initial (encode t)) target ∧
      ∀ i j v b, (∃ ws, st.cells g key i j = some ws ∧ (v,b) ∈ ws) ↔
        (∃ edges, LampingBindingCursor.LexicalLoop target.net (.inl ()) v b edges) ∧
        LampingRootFanBindings.AdmittedByPorts g key s u z xs ys i j v b := by
  obtain ⟨raw,s,_,_,_,full,stage⟩ := resume_spec found
  obtain ⟨p,u,q,z,xs,ys,target,ev,left,right,reach,_,rows⟩ := LampingLinearPrefix.stage_graph ct legal full stage
  exact ⟨raw,s,p,u,q,z,xs,ys,target,full,ev,left,right,reach,rows⟩

/-- An object's original address is the last letter of its word. Copying
    can prepend words but cannot restore an extinct object origin. -/
def alive (s : Marked) (origin : Addr) : Bool :=
  (words s).any fun w => w.getLast? == some origin

private theorem last_part {xs : List (List α)} (h : xs.flatten.getLast? = some v) :
    ∃ w ∈ xs, w.getLast? = some v := by
  induction xs with
  | nil => contradiction
  | cons w ws ih =>
    simp only [List.flatten_cons,List.getLast?_append] at h
    cases tail : ws.flatten.getLast? with
    | none => exact ⟨w,.head _,by simpa [tail] using h⟩
    | some q =>
      have eq : q = v := by simpa [tail] using h
      obtain ⟨other,mem,last⟩ := ih (eq ▸ tail)
      exact ⟨other,.tail _ mem,last⟩

theorem alive_before (path : Reach s u) (later : alive u origin = true) : alive s origin = true := by
  obtain ⟨w,member,h⟩ := List.any_eq_true.mp later
  obtain ⟨parts,_,old,eq⟩ := SourceMarkWords.factors path member
  obtain ⟨part,mem,last⟩ := last_part (eq ▸ beq_iff_eq.mp h)
  exact List.any_eq_true.mpr ⟨part,old _ mem,beq_iff_eq.mpr last⟩

private theorem short_alive (s : Marked) : alive (short s) origin = alive s origin := by
  induction s with
  | var => simp [short,IdentityOperandMarks.mapMarks,alive,words,code]
  | lam m b ih =>
    simpa [short,IdentityOperandMarks.mapMarks,alive,words,code] using
      congrArg ((m.origin == origin) || ·) ih
  | app m f a hf ha =>
    simpa [short,IdentityOperandMarks.mapMarks,alive,words,code] using
      congrArg ((m.origin == origin) || ·)
        (show (alive (short f) origin || alive (short a) origin) = (alive f origin || alive a origin) by rw [hf,ha])

private theorem stage_word (owner : LampingProducerPorts.movingBinder g key.1 = some m)
    (hit : stageAt t g key moves s = some st) : code m ∈ words s := by
  obtain ⟨⟨⟨p,u⟩,⟨q,z⟩⟩,ev,_⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨left,pos,_⟩ := Option.bind_eq_some_iff.mp ev
  obtain ⟨other,key',found⟩ := Option.bind_eq_some_iff.mp pos
  cases Option.some.inj (owner.symm.trans key')
  obtain ⟨mark,atMark,eq⟩ := Option.map_eq_some_iff.mp (LampingProducerPorts.binderEvent_source found).1
  exact eq ▸ SourceMarkWords.word_mem atMark

private def anchor (m : Development.Mark) := m.copies.headD m.origin

private theorem split_alive (ran : Reach (short raw) s) (present : code m ∈ words s) :
    alive raw (anchor m) = true := by
  have member : anchor m ∈ code m := by cases h : m.copies <;> simp [anchor,code,h]
  obtain ⟨parts,_,old,eq⟩ := SourceMarkWords.factors ran present
  obtain ⟨w,inParts,atom⟩ := List.mem_flatten.mp (eq ▸ member)
  have singleton (r : Marked) : ∀ v ∈ words (short r), ∃ a, v = [a] := by
    induction r with
    | var => simp [short,IdentityOperandMarks.mapMarks,words,code]
    | lam m b ih =>
      simpa [short,IdentityOperandMarks.mapMarks,words,code] using ih
    | app m f a hf ha =>
      intro v mv
      simp only [short,IdentityOperandMarks.mapMarks,words,List.mem_cons,List.mem_append] at mv
      rcases mv with rfl | h | h
      · exact ⟨_,rfl⟩
      · exact hf _ h
      · exact ha _ h
  obtain ⟨a,rfl⟩ := singleton raw w (old w inParts)
  rw [← short_alive]
  exact List.any_eq_true.mpr ⟨[a],old _ inParts,by simp_all⟩

/-- A finite certificate checks every viable child. Fuel exhaustion with
    any unchecked child fails. Soundness quantifies all finite histories. -/
private def walk (origin : Addr) (accept : List Lambda.Path → Marked → Bool) :
    Nat → List Lambda.Path → Marked → Bool
  | 0,ps,s => !alive s origin || (accept ps s && (redexAddresses s).isEmpty)
  | k+1,ps,s => !alive s origin || (accept ps s && (redexAddresses s).all fun p =>
      (step s p).any fun u => walk origin accept k (ps ++ [p.map direction]) u)

private theorem walk_sound (ok : walk origin accept fuel prior s = true)
    (ran : run s (ps.map address) = some u) (present : alive u origin = true) :
    accept (prior ++ ps) u = true := by
  induction fuel generalizing s ps prior with
  | zero =>
    have before := alive_before (FiniteSourceHistory.reach_of_run ran) present
    simp only [walk,before,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.isEmpty_iff] at ok
    cases ps with
    | nil => cases ran; simpa using ok.1
    | cons p ps =>
      obtain ⟨v,head,_⟩ := Option.bind_eq_some_iff.mp ran
      have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,head⟩
      simp [ok.2] at mem
  | succ k ih =>
    have before := alive_before (FiniteSourceHistory.reach_of_run ran) present
    simp only [walk,before,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at ok
    cases ps with
    | nil => cases ran; simpa using ok.1
    | cons p ps =>
      obtain ⟨v,head,tail⟩ := Option.bind_eq_some_iff.mp ran
      have child := ok.2 _ (FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,head⟩)
      simp only [head,Option.any_some,LampingPrefixSearch.roundtrip] at child
      simpa using ih child tail

private def auditUnless (t : Term) (g : Net Tag) (key : Key) (fuel : Nat)
    (skip : Marked → Bool) (accept : List Lambda.Path → Stage → Bool) : Bool :=
  letI (s : Marked) : Decidable (SourceMarkWords.Free (words s)) := by
    unfold SourceMarkWords.Free SourceMarkWords.Independent; infer_instance
  (LampingProducerPorts.movingBinder g key.1).any fun owner => (LampingPrefixSearch.requests g key).any fun req =>
    walk (anchor owner) (fun pre raw =>
      skip raw || !(lift (environment raw) (short raw) == raw) ||
      (decide (SourceMarkWords.Free (words (short raw))) &&
        LampingPrefixSearch.audit req (fun post s => (stageAt t g key (pre ++ post) s).all (accept (pre ++ post))) fuel [] (short raw)))
      fuel [] (initial t)

private theorem checked_split (ok : auditUnless t g key fuel skip accept = true)
    (preRan : run (initial t) (pre.map address) = some raw)
    (restore : lift (environment raw) (short raw) = raw)
    (postRan : run (short raw) (post.map address) = some s)
    (stage : stageAt t g key (pre ++ post) s = some st) : skip raw = true ∨ accept (pre ++ post) st = true := by
  obtain ⟨m,owner⟩ := Option.isSome_iff_exists.mp (show (LampingProducerPorts.movingBinder g key.1).isSome by
    cases e : LampingProducerPorts.movingBinder g key.1 <;> simp_all [auditUnless])
  obtain ⟨pair,ev,_⟩ := Option.bind_eq_some_iff.mp stage
  obtain ⟨needed,req,_⟩ := LampingPrefixSearch.event_words ev
  simp only [auditUnless,owner,req,Option.any_some] at ok
  have rawAlive := split_alive (FiniteSourceHistory.reach_of_run postRan) (stage_word owner stage)
  have check := walk_sound ok preRan rawAlive
  by_cases bypass : skip raw = true
  · exact .inl bypass
  simp [restore,bypass] at check
  have seen := LampingPrefixSearch.from_state req check.1 check.2 postRan ev
  exact .inr (by simpa [stage] using seen)

def auditHistory (t : Term) (g : Net Tag) (key : Key) (fuel : Nat) (accept : List Lambda.Path → Stage → Bool) :=
  auditUnless t g key fuel (fun _ => false) accept

theorem all_histories (ok : auditHistory t g key fuel accept = true)
    (hit : resume t pre post g key = some st) : accept (pre ++ post) st = true := by
  obtain ⟨_,_,head,restore,tail,_,stage⟩ := resume_spec hit
  exact (checked_split ok head restore tail stage).resolve_left Bool.noConfusion

def audit (t : Term) (g : Net Tag) (key : Key) (fuel : Nat) (accept : Stage → Bool) :=
  auditHistory t g key fuel (fun _ => accept)

theorem all_splits (ok : audit t g key fuel accept = true)
    (hit : resume t pre post g key = some st) : accept st = true := by
  exact all_histories (accept := fun _ => accept) ok hit

/-- Exclude encounters after every split that changed a source word.
    Previously proved results on unre-based histories then apply verbatim,
    including parents, even if concrete residual addresses change. -/
def onlyOriginal (t : Term) (g : Net Tag) (key : Key) (fuel : Nat) :=
  auditUnless t g key fuel (fun raw => short raw == raw) (fun _ _ => false)

theorem original_stage (ok : onlyOriginal t g key fuel = true)
    (hit : resume t pre post g key = some st) :
    LampingPrefixObservation.stage t g key (pre ++ post) = some st := by
  obtain ⟨_,_,head,restore,tail,_,stage⟩ := resume_spec hit
  have unchanged := beq_iff_eq.mp ((checked_split ok head restore tail stage).resolve_right Bool.noConfusion)
  rw [unchanged] at tail
  simpa [LampingPrefixObservation.stage,List.map_append,FiniteSourceHistory.run_append,head,tail] using stage

theorem original_contacts (name : ProducerBindingTransport.key r p n = some key)
    (checked : onlyOriginal t r.initialNet key fuel = true) :
    AtContact t r p n xs ↔ ∃ marks, LampingPrefixObservation.AtContact t r p n xs marks := by
  constructor
  · rintro ⟨_,pre,post,st,id,⟨_,past,whole,paths⟩,hit,rows⟩
    cases Option.some.inj (name.symm.trans id)
    exact ⟨_,key,name,_,past,st,whole,paths ▸ original_stage checked hit,rows,rfl⟩
  · rintro ⟨_,_,id,_,past,st,whole,hit,rows,_⟩
    exact ⟨_,[],past.derivation.paths,st,id,⟨_,past,whole,rfl⟩,by rwa [empty_split],rows⟩

end S8S10.PortOrigin.LampingRebasedHistory
