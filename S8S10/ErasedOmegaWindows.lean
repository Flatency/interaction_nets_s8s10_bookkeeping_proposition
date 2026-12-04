import S8S10.ErasedOmegaCertificate
import S8S10.OmegaPrefixReplay
import S8S10.FanBindingPrefix
import S8S10.ForkOperandReplay

namespace S8S10.PortOrigin.ErasedOmegaWindows

open ErasedOmegaCertificate (source closed)
open FrontCopyFanHistory (compareRequests)
open FiniteSourceHistory (initial run step)
open FanBindingSearch (Witness)
open Source (Addr)
open Schedule (Steps)

def placement : Placement := fun p => p == [.arg] || p == [.arg,.fn,.body]
def state (k : Nat) := Nat.repeat (ReferenceDriver.tick compareRequests) k (refInit placement source)

inductive Contact | comm | firstAnn | secondAnn deriving DecidableEq, Repr

def Contact.depth : Contact → Nat | .comm => 18 | .firstAnn => 19 | .secondAnn => 20
def Contact.pos : Contact → Nat | .comm => 29 | .firstAnn => 46 | .secondAnn => 45
def Contact.neg : Contact → Nat | .comm => 26 | .firstAnn => 37 | .secondAnn => 38
def Contact.bit : Contact → Bool | .comm => false | .firstAnn | .secondAnn => true
abbrev Contact.atState (c : Contact) := state c.depth

theorem reached (c : Contact) : Steps (RefStep compareRequests) c.depth (refInit placement source) c.atState := by
  obtain ⟨k,path⟩ := ReferenceDriver.repeat_prefix compareRequests c.depth (refInit placement source)
  obtain ⟨fs,tr,len⟩ := path.labels
  have hist := congrArg List.length (FixedReference.past_of_trace tr)
  have number : c.atState.past.length = c.depth := by cases c <;> decide +kernel
  have length : c.atState.past.length = k := by simpa [refInit,len] using hist
  have eq : c.depth = k := number.symm.trans length
  exact eq.symm ▸ path

private theorem input (c : Contact) : c.atState.source? = some source := RefState.source_of_steps closed (reached c)

def inArgument : List Addr := [[.arg]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem argument_window (c : Contact) : Witness c.atState c.pos c.neg inArgument c.bit := by
  cases c <;> simp only [Contact.bit,Witness] <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem old_misses (c : Contact) :
    ForkOperandReplay.base OmegaPrefixReplay.observers c.atState c.pos c.neg = none ∧
      FanBindingSearch.answer c.atState c.pos c.neg 0 = none := by cases c <;> decide +kernel

/-- Only one beta inside the discarded argument is needed by all three
    contacts; no earlier public, operand or child-fork lookup selected them. -/
theorem budget (c : Contact) (k : Nat) :
    SourcePrefixReplay.bounded (ForkOperandReplay.base OmegaPrefixReplay.observers) k
      c.atState c.pos c.neg = some c.bit ↔ 1 ≤ k := by
  simp only [SourcePrefixReplay.bounded,(old_misses c).1]
  cases k with
  | zero => simp [(old_misses c).2]
  | succ k => exact ⟨fun _ => Nat.succ_le_succ (Nat.zero_le _),fun le =>
      FanBindingSearch.answer_iff.mpr ⟨inArgument,le,argument_window c⟩⟩

private def erased := (step (initial source) []).get (by decide)

private theorem root_legal (legal : run (initial source) ([] :: more) = some u) : more = [] := by
  have tail : run erased more = some u := legal
  have len := SourceExhaustion.length_of_check (accept := fun _ => true)
    (by decide : FiniteSourceHistory.check _ 0 erased = true) tail
  simpa using len

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem erased_probe (c : Contact) : FanBindingPrefix.probe c.atState c.pos c.neg erased = none := by
  cases c <;> decide +kernel

/-- Once the source contracts the root, its marked result is already normal.
    No extension of that decision supplies either type of window. -/
theorem root_first_misses (c : Contact) (more : List Addr) (b : Bool) :
    ¬ Witness c.atState c.pos c.neg ([] :: more) b := by
  intro witness
  obtain ⟨_,legal,_⟩ := (FanBindingSearch.witness_iff (input c)).mp witness
  obtain rfl := root_legal legal
  have ok : run (initial source) [[]] = some erased := rfl
  have yes := (FanBindingPrefix.probe_iff (input c) ok).mpr witness
  simp [erased_probe] at yes

/-- Every witnessing history must first contract Ω inside the argument. -/
theorem first_move {c : Contact} (w : Witness c.atState c.pos c.neg xs b) :
    ∃ more, xs = [.arg] :: more := by
  cases xs with
  | nil =>
    have yes := FanBindingSearch.answer_iff.mpr ⟨[],Nat.le_refl 0,w⟩
    simp [(old_misses c).2] at yes
  | cons p ps =>
    obtain ⟨s,legal,_⟩ := (FanBindingSearch.witness_iff (input c)).mp w
    change (step (initial source) p).bind (fun u => run u ps) = some s at legal
    obtain ⟨u,fire,_⟩ := Option.bind_eq_some_iff.mp legal
    have mem : p ∈ FiniteSourceHistory.redexAddresses (initial source) :=
      FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,fire⟩
    have choices : FiniteSourceHistory.redexAddresses (initial source) = [[],[.arg]] := by decide
    rw [choices] at mem
    rcases List.mem_cons.mp mem with rfl | other
    · exact (root_first_misses c ps b w).elim
    · exact ⟨ps,by rw [List.mem_singleton.mp other]⟩

/-- All three physically different windows are retained on the same two-step
    legal history. Its last step erases the argument and all live windows. -/
theorem saved_on_way_to_identity :
    ∃ z, run (initial source) (inArgument ++ [[]]) = some z ∧ z.erase = ReferenceExamples.idTerm ∧
      ∀ c : Contact, FanBindingPrefix.probe c.atState c.pos c.neg z = none ∧
        FanBindingPrefix.observe c.atState c.pos c.neg (inArgument ++ [[]]) = some (some c.bit) := by
  refine ⟨erased,rfl,rfl,fun c => ⟨erased_probe c,(FanBindingPrefix.observe_iff (input c)).mpr ?_⟩⟩
  exact ⟨⟨_,rfl⟩,inArgument,[[]],rfl,argument_window c⟩

private theorem at_pair (c : Contact) :
    HistoryOracle.LiveFan c.atState c.pos c.neg ∧ compareRequests c.atState c.pos c.neg = c.bit := by
  cases c with
  | comm => exact DynamicBinderSpec.agreement closed (reached .comm) ⟨_,false,argument_window .comm⟩
  | firstAnn => exact FanBindingSearch.agreement closed (reached .firstAnn) ⟨_,argument_window .firstAnn⟩
  | secondAnn => exact FanBindingSearch.agreement closed (reached .secondAnn) ⟨_,argument_window .secondAnn⟩

/-- The marked source window forces the native bit and the public reference
    at this reachable pair, for every choice of observers and fallback. -/
theorem crossing (c : Contact) (v : PublicPrefixReplay.Observers) (rem : Paired) :
    HistoryOracle.LiveFan c.atState c.pos c.neg ∧ compareRequests c.atState c.pos c.neg = c.bit ∧
      ForkOperandReplay.reference v rem c.atState c.pos c.neg = c.bit ∧
      NestedSpreadReplay.Crosses c.atState c.pos c.neg c.bit (fun _ => ForkOperandReplay.reference v rem) := by
  obtain ⟨live,bit⟩ := at_pair c
  have support := FanBindingSearch.support_iff.mpr ⟨inArgument,argument_window c⟩
  have same : ForkOperandReplay.reference v rem c.atState c.pos c.neg = c.bit := by
    rw [ForkOperandReplay.at_fan v rem closed (reached c) live]
    cases old : ForkOperandReplay.base v c.atState c.pos c.neg with
    | none => simp [SourcePrefixReplay.semantic,old,support]
    | some b =>
      have actual := ForkOperandReplay.semantic_sound v closed (reached c) live
        (show SourcePrefixReplay.semantic (ForkOperandReplay.base v) c.atState c.pos c.neg = some b by
          simp [SourcePrefixReplay.semantic,old])
      simp [SourcePrefixReplay.semantic,old,actual.symm.trans bit]
  exact ⟨live,bit,same,NestedSpreadReplay.cross_of_answer closed (reached c) live bit (fun _ => same)⟩

private theorem frame_head {r u : RefState} (edge : RefFire o r f u) :
    u.past.head? = some f := by cases edge; rfl

private def entry (f : Frame) := (f.positiveId,f.negativeId,f.action.pairing)

/-- The driver actually takes these three pairs in succession. Each public
    reference fires the same frame and reaches the same immediate state. -/
theorem scheduled (c : Contact) : ∃ f,
    RefFire compareRequests c.atState f (state (c.depth+1)) ∧
    (f.positiveId,f.negativeId) = (c.pos,c.neg) ∧ f.action.pairing = some c.bit ∧
    ∀ v rem, RefFire (ForkOperandReplay.reference v rem) c.atState f (state (c.depth+1)) := by
  cases found : ReferenceDriver.next compareRequests c.atState with
  | none => exact ((ref_terminal_iff ..).mp (ReferenceDriver.next_none.mp found) _ _ _ _ (at_pair c).1).elim
  | some u =>
    have last : state (c.depth+1) = u := by
      change (ReferenceDriver.next compareRequests c.atState).getD c.atState = u
      simp [found]
    obtain ⟨f,edge⟩ := ReferenceDriver.next_step found
    rw [← last] at edge
    have data : (state (c.depth+1)).past.head?.map entry = some (c.pos,c.neg,some c.bit) := by
      cases c <;> decide +kernel
    simp only [frame_head edge,Option.map_some,Option.some.injEq,entry,Prod.mk.injEq] at data
    refine ⟨f,edge,Prod.ext data.1 data.2.1,data.2.2,fun v rem => SourcePrefixReplay.switch_step edge ?_⟩
    intro b charged
    rw [data.1,data.2.1,(crossing c v rem).2.2.1]
    exact Option.some.inj (data.2.2.symm.trans charged)

end S8S10.PortOrigin.ErasedOmegaWindows
