import S8S10.SourceDecisionView
import S8S10.RepeatedStaticChoices
import S8S10.StaticForkAlias

namespace S8S10.PortOrigin.StaticDecisionTraces

open SourceDecisionView (Inputs Site View Exact Sound Collision)
open SourceTableSemantics (Reader Fires)
open Schedule (Trace)
open ErasedOmegaWindows (Contact)

abbrev Key := Option (Source.Addr × Source.Addr)

/-- Only the original binder and fork cut at each of the two actual
    FrontCopy principal records are visible to the decision procedure. -/
def staticPair : View (Key × Key) := fun r p n =>
  (RepeatedStaticChoices.view (FrontCopyReplay.records r p .dupPos),
   RepeatedStaticChoices.view (FrontCopyReplay.records r n .dupNeg))

def choose (keys : Key × Key) :=
  RepeatedStaticChoices.sameBinder (keys.1.map Prod.fst) (keys.2.map Prod.fst)

def input (A : Placement) (t : Term) : Inputs := fun B u => B = A ∧ u = t

theorem repeated : Exact ExtendedSourceMachine.Read (input RepeatedTrace.placement RepeatedSource.source)
    staticPair choose := by
  rintro ⟨A,t,⟨rfl,rfl⟩,fs,r,p,n,pre,live⟩ b
  exact (RepeatedStaticChoices.strict_choice pre live).2 b |>.trans eq_comm

theorem repeated_traces (fs u) :
    Trace (RefFire (SourceDecisionView.oracle staticPair choose)) fs RepeatedTrace.initial u ↔
      Trace (ExtendedSourceMachine.Fires RepeatedSource.source) fs RepeatedTrace.initial u :=
  SourceDecisionView.exact_iff_traces.mp repeated ⟨rfl,rfl⟩ fs u

abbrev Extends (R : Reader) := ∀ {t r p n xs rows}, SourceBindingAgreement.Read t r p n xs rows →
  R t r p n xs rows

variable {P : Inputs} {R : Reader}

private def site (extends_ : Extends R) (inputOk : P ErasedOmegaWindows.placement ErasedOmegaCertificate.source)
    (c : Contact) : Site R P :=
  ⟨_,_,inputOk,_,c.atState,c.pos,c.neg,
    SourceTableSemantics.mono_trace (P := SourceBindingAgreement.Read) extends_ (StaticForkAlias.strict_prefix c),
    StaticForkAlias.live c⟩

private theorem justified (extends_ : Extends R)
    (inputOk : P ErasedOmegaWindows.placement ErasedOmegaCertificate.source) (c : Contact) :
    (site extends_ inputOk c).allows c.bit := by
  obtain ⟨rows,read,selected⟩ := StaticForkAlias.window c
  exact ⟨_,rows,extends_ read,selected⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical_keys (c : Contact) : staticPair c.atState c.pos c.neg =
    (some StaticForkAlias.sharedKey,some StaticForkAlias.sharedKey) := by
  cases c <;> decide +kernel

/-- The same two positive witnesses survive every extension of the source
    reader and every widening of the input class. -/
def collision (extends_ : Extends R) (inputOk : P ErasedOmegaWindows.placement ErasedOmegaCertificate.source) :
    Collision R P staticPair := by
  refine ⟨site extends_ inputOk .firstAnn,site extends_ inputOk .comm,?_,
    justified extends_ inputOk .firstAnn,justified extends_ inputOk .comm⟩
  simpa only [Site.key,site] using (physical_keys .firstAnn).trans (physical_keys .comm).symm

theorem no_static_choice (extends_ : Extends R) (coherent : SourceTableReference.Coherent R)
    (inputOk : P ErasedOmegaWindows.placement ErasedOmegaCertificate.source) (d : Key × Key → Bool) :
    ¬ Sound R P staticPair d := fun ok =>
  (collision extends_ inputOk).no_exact d ((SourceDecisionView.sound_iff_exact coherent).mp ok)

private abbrev endpoint := Contact.secondAnn.atState
private abbrev prefixFrames := endpoint.past.reverse
private def recorded (c : SourceHistoryJoin.Contact) :=
  (staticPair c.state c.positive c.negative,c.answer)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem present (b : Bool) :
    ((some StaticForkAlias.sharedKey,some StaticForkAlias.sharedKey),b) ∈
      (TraceSourceJoin.contacts [] prefixFrames).map recorded := by cases b <;> decide +kernel

/-- One fixed strict twenty-frame prefix defeats all static decoders.
    The failing schedule does not depend on which decoder is tested. -/
theorem missed_prefix (extends_ : Extends R) :
    let start := refInit ErasedOmegaWindows.placement ErasedOmegaCertificate.source
    prefixFrames.length = 20 ∧ Trace (Fires R ErasedOmegaCertificate.source) prefixFrames start endpoint ∧
      ∀ d, ¬ Trace (RefFire (SourceDecisionView.oracle staticPair d)) prefixFrames start endpoint := by
  refine ⟨by decide +kernel,
    SourceTableSemantics.mono_trace (P := SourceBindingAgreement.Read) extends_ (StaticForkAlias.strict_prefix .secondAnn),?_⟩
  intro d path
  have forces (b : Bool) : d (some StaticForkAlias.sharedKey,some StaticForkAlias.sharedKey) = b := by
    obtain ⟨c,mem,eq⟩ := List.mem_map.mp (present b)
    obtain ⟨keys,bit⟩ := Prod.mk.inj eq
    exact (congrArg d keys).symm.trans ((TraceContactCommit.realized path c mem).2.trans bit)
  exact Bool.noConfusion ((forces false).symm.trans (forces true))

end S8S10.PortOrigin.StaticDecisionTraces
