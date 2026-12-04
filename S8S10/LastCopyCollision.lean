import S8S10.LastCopyDecision
import S8S10.SourceReadAdequacy

namespace S8S10.PortOrigin.LastCopyCollision

open ReferenceExamples (dupTerm)
open Schedule (Trace Steps Terminal MaximalRun)
open FrontCopyFanHistory (compareRequests)
open SourceBindingAgreement (Read)
open GroupedRequestOrigins (History)
open SourceDecisionView (Inputs Site Collision)
open LastCopyDecision (Request recordPair)

/-- (λx. x (λy. x)) D with D = λu. u u. -/
def source : Term := .app (.lam (.app (.var 0) (.lam (.var 1)))) dupTerm
theorem closed : source.Closed := by simp [source,dupTerm,Term.Closed,Term.Scoped]
abbrev seed := refInit allLAPP source
def state (k : Nat) := Nat.repeat (ReferenceDriver.tick compareRequests) k seed

theorem reached (k : Nat) : Trace (RefFire compareRequests) (state k).past.reverse seed (state k) := by
  obtain ⟨_,path⟩ := ReferenceDriver.repeat_prefix compareRequests k seed
  obtain ⟨fs,tr,_⟩ := path.labels
  have hist : (state k).past = fs.reverse ++ [] := FixedReference.past_of_trace tr
  simpa [hist] using tr

inductive Meeting | crossing | operand deriving DecidableEq
def Meeting.depth : Meeting → Nat | .crossing => 13 | .operand => 17
def Meeting.p : Meeting → Nat | .crossing => 32 | .operand => 46
def Meeting.n : Meeting → Nat | .crossing => 25 | .operand => 39
def Meeting.ann : Meeting → Bool | .crossing => false | .operand => true
abbrev Meeting.net (m : Meeting) := state m.depth

set_option maxRecDepth 100000

theorem live (m : Meeting) : HistoryOracle.LiveFan m.net m.p m.n := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  cases m <;> decide +kernel

theorem strict (m : Meeting) : Trace (SourceReadMachine.Fires source) m.net.past.reverse seed m.net := by
  apply (SourceReadMachine.trace_iff closed (.nil (s := seed))).mpr
  exact ⟨reached _,1,by cases m <;> decide +kernel⟩

/-- The same single root substitution supplies both sets of four cells.
    Each contact is located using its own native producers. -/
theorem window (m : Meeting) : ∃ rows, Read source m.net m.p m.n [[]] rows ∧
    BindingChoice.select rows = some m.ann := by
  apply (SourceBindingAgreement.read_iff (RefState.source_of_steps closed (reached m.depth).steps)).mpr
  apply Or.inl
  cases m <;> simp only [Meeting.ann,FanBindingSearch.Witness] <;> decide +kernel

/-- Both principals at the crossing descend from the argument lambda.
    The two copies were inserted at the function occurrence of x and at
    the occurrence under λy. These original use paths differ, and both
    give the same value to the candidate's argument-position test. -/
def owner (use : Source.Addr) : History := .copy (.source [.fn]) [use] (.source [.arg])
def cut : Source.Addr := [.arg,.body,.arg]
def record : Request := ⟨cut,false,true,false⟩

theorem dynamic_keys :
    FrontCopyFanHistory.keyAt (state 13) 32 = some (owner [.fn,.body,.fn],cut) ∧
    FrontCopyFanHistory.keyAt (state 13) 25 = some (owner [.fn,.body,.arg,.body],cut) ∧
    owner [.fn,.body,.fn] ≠ owner [.fn,.body,.arg,.body] := by decide +kernel

theorem keys (m : Meeting) : recordPair m.net m.p m.n = (some record,some record) := by
  cases m <;> decide +kernel

theorem old_reaches : Trace (RefFire LastCopyDecision.oracle) (state 13).past.reverse seed (state 13) := by
  let q : SourcePrefixReplay.Lookup := fun r p n => some (LastCopyDecision.oracle r p n)
  have yes : SourcePrefixReplay.accepts q [] (state 13).past.reverse = true := by decide +kernel
  exact (SourcePrefixReplay.accepts_iff (reached 13)).mp yes LastCopyDecision.oracle

theorem wrong_patch : ∃ rows, Read source (state 13) 32 25 [[]] rows ∧
    (∀ b, PreservesBinding (BindingChoice.binding rows) b ↔ b = false) ∧
    LastCopyDecision.oracle (state 13) 32 25 = true := by
  obtain ⟨rows,src,bit⟩ := window .crossing
  exact ⟨rows,src,((BindingChoice.select_eq_some_iff ..).mp bit).2,by decide +kernel⟩

variable {R : SourceTableSemantics.Reader} {P : Inputs}

private def site (inc : StaticDecisionTraces.Extends R) (admits : P allLAPP source) (m : Meeting) : Site R P :=
  ⟨allLAPP,source,admits,_,m.net,m.p,m.n,
    SourceTableSemantics.mono_trace (P := Read) inc (strict m),live m⟩

private theorem allows (inc : StaticDecisionTraces.Extends R) (admits : P allLAPP source) (m : Meeting) :
    (site inc admits m).allows m.ann := by
  obtain ⟨rows,read,sel⟩ := window m
  exact ⟨_,rows,inc read,sel⟩

/-- Changing the decision function while keeping the record projection
    cannot repair both sites, even with both static branch flags exposed. -/
def collision (inc : StaticDecisionTraces.Extends R) (admits : P allLAPP source) :
    Collision R P recordPair := by
  refine ⟨site inc admits .operand,site inc admits .crossing,?_,
    allows inc admits .operand,allows inc admits .crossing⟩
  simpa only [Site.key,site] using (keys .operand).trans (keys .crossing).symm

theorem full : Trace (SourceReadMachine.Fires source) (state 31).past.reverse seed (state 31) := by
  apply (SourceReadMachine.trace_iff closed (.nil (s := seed))).mpr
  exact ⟨reached 31,1,by decide +kernel⟩

/-- Full request histories, including all erasure steps, have a common
    physical endpoint in 31 interactions under every maximal schedule. -/
theorem all_schedules :
    let B := FrontCopyMachine.implementation
    let initial := start B allLAPP source closed
    source.NormalFormOf dupTerm ∧ ∃ h,
      (∀ out, MaximalRun (RunStep B) initial out → out = some (31,h)) ∧
      (∀ v, AmbientCopySpec.physical h.val v ↔ source.NormalFormOf v) ∧
      ∀ cs, Trace (LiveFire B) cs initial h → Cost.work 0 cs = 31 := by
  have check : AmbientResultCertificate.verify (state 31) 0 [[],[],[]] = some dupTerm := by decide +kernel
  obtain ⟨stop,read,nf⟩ := (AmbientResultCertificate.exists_verify_iff closed (reached 31).steps).mp
    ⟨0,[[],[],[]],check⟩
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨h,physical,rel⟩ := sim.replay_length FrontCopyMachine.commit_visible
    (sim.initial allLAPP source closed) (reached 31).steps
  have halt := sim.coupled_halt FrontCopyMachine.commit_visible rel stop
  have value := (sim.observe rel halt dupTerm).2 read
  have len : (state 31).past.reverse.length = 31 := by decide +kernel
  refine ⟨nf,h,fun out path => len ▸ PhysicalSquare.maximal physical halt path,fun v => ?_,fun cs tr => ?_⟩
  · exact ⟨fun obs => AmbientCopySpec.unique value obs ▸ nf,fun hv => nf.unique hv ▸ value⟩
  · have eq := PhysicalSquare.maximal physical halt (.finite tr.steps halt)
    exact (FrontCopyMachine.no_managers.work_eq_length tr).trans ((Prod.mk.inj (Option.some.inj eq)).1.trans len)

end S8S10.PortOrigin.LastCopyCollision
