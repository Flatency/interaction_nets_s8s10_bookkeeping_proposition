import S8S10.BilateralSiblingBinding
import S8S10.OmegaPrefixReplay

namespace S8S10.PortOrigin.BilateralSiblingBindingSource

open BilateralSiblingBinding (OriginAt Site)
open Source (Addr)
open SocketCausality (Tree feasible groups resolve)
open ProducerBindingTransport (key)
open FrozenSocketOrigins (locate)
open GroupedRequestOrigins (Request History)
open Development (Mark Marked)
open FiniteSourceHistory (initial run)

structure Inputs where
  caller : Addr
  callerCut : Addr
  object : Addr
  objectCut : Addr
  side : Bool

def Inputs.site (z : Inputs) : Site := ⟨.input (.lambda z.object),.input (.fork z.caller z.callerCut),
  .input (.fork z.object z.objectCut),z.side⟩

private theorem resolved (ok : feasible g (.input name) tag = true) : ∃ id, resolve g name = some (id,tag) := by
  obtain ⟨⟨id,tag⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp ok)
  exact ⟨id,hit⟩

private theorem oldFork (input : Readback.graphInput? (graphOf g) = some t)
    (ok : feasible g (.input (.fork own cut)) .dupNeg = true) :
    ∃ q : Request, locate g (.input (.fork own cut)) = some (.object (.splitter q)) ∧ q.owner = .source own ∧
      ∀ i, groups g (.input (.fork own cut)) i = some (q.uses.get i) := by
  obtain ⟨id,rr⟩ := resolved ok
  obtain ⟨d,q,hit,owner,root,loc⟩ := FirstForkNative.request input rr
  obtain ⟨d',got,hq,_,arms⟩ := GroupedRequestMachine.rootRequest_lexical root
  cases Option.some.inj (hit.symm.trans got)
  refine ⟨q,loc,hq.trans (congrArg History.source owner),fun i => ?_⟩
  rw [(arms i).1]
  change (do
    let (n,_) ← resolve g (.fork own cut)
    let orig ← (Readback.graphInput? (graphOf g)).bind fun t => Compiler.CompiledForks.rootLookup (SourcePlacementRecovery.fromGraph g) t n
    return GroupedRequestMachine.absoluteUses orig i) = _
  simp [rr,input,hit]

/-- A live pair with these named producers needs no externally given
    lambda origin or splitter history. The actual extracted tree resolves
    all three input objects; only the size of the outer fork arms is tested. -/
theorem Inputs.origins (z : Inputs) (ct : t.Closed) (pre : Schedule.Steps (RefStep o) len (refInit A t) r)
    (named : key r p n = some z.site.key) (v : Bool → Addr)
    (arms : ∀ i, groups r.initialNet z.site.moving i = some [v i]) :
    ∃ a : OriginAt r.initialNet z.site,
      a.left = ⟨z.object,[v z.side]⟩ ∧ a.right = ⟨z.object,[v (!z.side)]⟩ ∧
      ∀ i, groups r.initialNet z.site.splitter i = some (a.fork.uses.get i) := by
  have fn := SocketCausality.feasible_of_extract (ProducerBindingTransport.key_iff.mp named).2
  have g1 := DynamicBinderAncestry.inputs fn
  have g2 := DynamicBinderAncestry.inputs g1.1
  have input := RefState.source_of_steps ct pre
  obtain ⟨id,lam⟩ := resolved g2.1
  obtain ⟨q,qAt,qo,qs⟩ := oldFork input g2.2
  obtain ⟨f,fAt,fo,fs⟩ := oldFork input g1.2
  have use (i : Bool) : q.uses.get i = [v i] := Option.some.inj ((qs i).symm.trans (arms i))
  have mk (i : Bool) : (q.through i (.source z.object)).marks = [⟨z.object,[v i]⟩] := by
    rw [GroupedRequestOrigins.through_marks_single q i (by rw [qo]; rfl) (show (q.copyBase (.source z.object)).marks = [_] from rfl),use]
    rfl
  refine ⟨⟨.source z.object,q,f,_,?_,qAt,rfl,fAt,fo,_,_,mk _,mk _⟩,rfl,rfl,fs⟩
  change locate r.initialNet (.input (.lambda z.object)) = _
  rw [locate,lam]
  rfl

def vmark (origin : Addr) (binder : Mark) : Mark := ⟨origin,binder.copies⟩
def body (m b : Mark) (v w : Addr) : Marked := .app m (.var (vmark v b) 0) (.var (vmark w b) 0)
def redex (a l r left right : Mark) (v w : Addr) : Marked :=
  .app a (.lam left (body l left v w)) (.lam right (body r right v w))

/-- A direct source-syntax test for the binary case. The four marked
    variables may occur in a redex below arbitrary applications and
    lambdas after an arbitrary legal history. Their owners are proved
    by the resulting window. -/
theorem window (a : OriginAt g d) (ct : t.Closed) (ran : run (initial t) ps = some s)
    (arms : a.fork.uses = ⟨[v],[w]⟩)
    (source : RepeatedLocalHistory.subtree s cut = some (redex ap l r a.left a.right v w)) :
    Nonempty (BinderSocketBirth.Window a.pins s cut) := by
  apply (BinderBirthLamping.geometry_iff ct ran).mp
  refine ⟨⟨ap,body l a.left v w,.lam a.right (body r a.right v w),source,⟨[],_,rfl,rfl⟩,?_,?_⟩⟩
  · intro m mem
    change m ∈ a.fork.uses.first.map (fun u => vmark u a.left) ++ a.fork.uses.second.map (fun u => vmark u a.left) at mem
    simp only [arms,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨[.fn],rfl,rfl⟩
    · exact ⟨[.arg],rfl,rfl⟩
  · intro x mem
    change x ∈ a.fork.uses.first.map (fun u => vmark u a.right) ++ a.fork.uses.second.map (fun u => vmark u a.right) at mem
    simp only [arms,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨[.body,.fn],0,rfl,rfl⟩
    · exact ⟨[.body,.arg],0,rfl,rfl⟩

/-- The native assumptions are an actual producer key and the two original
    group lookups. The source assumption is the marked redex displayed
    above. No assumed origin, window, binding answer or ANN/COMM bit. -/
theorem at_pair (z : Inputs) (ct : t.Closed) (pre : Schedule.Steps (RefStep o) len (refInit A t) r)
    (named : key r p n = some z.site.key) (uses : Bool → Addr)
    (outer : ∀ i, groups r.initialNet z.site.moving i = some [uses i])
    (inner : ∀ i, groups r.initialNet z.site.splitter i = some [if i then w else v])
    (ran : run (initial t) ps = some s)
    (source : RepeatedLocalHistory.subtree s cut = some
      (redex ap ml mr ⟨z.object,[uses z.side]⟩ ⟨z.object,[uses (!z.side)]⟩ v w)) (b : Bool) :
    SourceTableSemantics.Justifies (SourceReportSchedules.reader GeneralPortReference.meaning) t r p n b ↔ b = false := by
  obtain ⟨a,hl,hr,arms⟩ := z.origins ct pre named uses outer
  have ar : a.fork.uses = ⟨[v],[w]⟩ := by
    have one : a.fork.uses.first = [v] := Option.some.inj ((arms false).symm.trans (inner false))
    have two : a.fork.uses.second = [w] := Option.some.inj ((arms true).symm.trans (inner true))
    exact (show a.fork.uses = ⟨a.fork.uses.first,a.fork.uses.second⟩ from rfl).trans (by rw [one,two])
  rw [SharedInputGraphSpec.named _ named]
  apply a.combined ct (RefState.source_of_steps ct pre) ran
  apply window a ct ran ar
  simpa only [hl,hr] using source

namespace Omega

open ReferenceExamples (omega)

def site : Inputs := ⟨[.fn],[.fn,.body,.arg],[.arg],[.arg,.body,.arg],false⟩
def use (b : Bool) : Addr := [.fn,.body,if b then .arg else .fn]
def member (b : Bool) : Addr := [.arg,.body,if b then .arg else .fn]
abbrev stop := OmegaPrefixReplay.conservative 11
def marked (b : Bool) : Mark := ⟨[.arg,.body],[use b]⟩
def snapshot : Marked := redex ⟨[.fn,.body],[]⟩ (marked false) (marked true)
  ⟨[.arg],[use false]⟩ ⟨[.arg],[use true]⟩ (member false) (member true)

set_option maxRecDepth 100000
set_option maxHeartbeats 1200000

/-- After one root contraction the two marked doublers are both present.
    The generic origin and binding theorem now classifies the actual negative
    COMM row using those marks, before any further source reduction. -/
theorem actual (b : Bool) :
    SourceTableSemantics.Justifies (SourceReportSchedules.reader GeneralPortReference.meaning) omega stop 26 23 b ↔ b = false := by
  have ct : omega.Closed := by simp [ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  apply at_pair (r := stop) site ct (OmegaPrefixReplay.conservative_trace 11).steps (by decide +kernel) use
    (by intro i; cases i <;> decide +kernel) (v := member false) (w := member true)
    (by intro i; cases i <;> decide +kernel) (ps := [[]]) (s := snapshot) (by decide +kernel)
    (cut := []) (ap := ⟨[.fn,.body],[]⟩) (ml := marked false) (mr := marked true) rfl

end Omega

end S8S10.PortOrigin.BilateralSiblingBindingSource
