import S8S10.SourceTableSemantics
import S8S10.FrontCopyPrefixRead

namespace S8S10.PortOrigin.SourceTableReference

open Schedule (Trace Steps Terminal)
open FrontCopyFanHistory (compareRequests)
open SourceTableSemantics (Reader Compatible Justifies Fires)
open SourcePrefixReplay (Lookup completeWith)
open TraceSourceJoin (contacts)
open HistoryOracle (LiveFan)

/-- A mathematical reference query. Both choices are tested against the
    source. Ambiguity and lack of evidence are both left undetermined. -/
noncomputable def answer (R : Reader) : Lookup := fun r p n => open Classical in do
  let t ← r.source?
  let ann := decide (Justifies R t r p n true)
  let comm := decide (Justifies R t r p n false)
  match ann, comm with
  | true, false => some true
  | false, true => some false
  | _, _ => none

theorem answer_iff (src : r.source? = some t) :
    answer R r p n = some b ↔ Justifies R t r p n b ∧ ¬ Justifies R t r p n (!b) := by
  classical
  cases b <;> by_cases ann : Justifies R t r p n true <;> by_cases comm : Justifies R t r p n false <;>
    simp [answer,src,ann,comm]

/-- The source-defined ANN predicate used by the public specification. -/
def paired (R : Reader) : Paired := fun r p n => ∃ t, r.source? = some t ∧ Justifies R t r p n true

theorem reachable_answer (ok : Compatible R) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    answer R r p n = some b ↔ Justifies R t r p n b := by
  rw [answer_iff (RefState.source_of_steps ct pre)]
  refine ⟨And.left,fun one => ⟨one,?_⟩⟩
  rintro ⟨ys,two,other,sel'⟩
  obtain ⟨xs,rows,read,sel⟩ := one
  have contra := (ok.agrees ct pre read sel).symm.trans (ok.agrees ct pre other sel')
  cases b <;> contradiction

def Coherent (R : Reader) : Prop := ∀ {t r p n a b},
  LiveFan r p n → Justifies R t r p n a → Justifies R t r p n b → a = b

def Covered (R : Reader) (A : Placement) (t : Term) : Prop := ∀ {fs r p n},
  Trace (Fires R t) fs (refInit A t) r → LiveFan r p n → ∃ b, Justifies R t r p n b

private theorem chosen (consistent : Coherent R) (src : r.source? = some t)
    (live : LiveFan r p n) (h : Justifies R t r p n b) : answer R r p n = some b := by
  apply (answer_iff src).mpr
  exact ⟨h,fun other => by have eq := consistent live h other; cases b <;> contradiction⟩

private theorem replay (consistent : Coherent R) (src : r.source? = some t)
    (path : Trace (Fires R t) fs r u) (fallback : Oracle) :
    Trace (RefFire (completeWith (answer R) fallback)) fs r u := by
  induction path with
  | nil => exact .nil
  | cons edge _ ih =>
    obtain ⟨_,native⟩ := edge.1
    have nextSrc := (congrArg (fun g => Readback.graphInput? (graphOf g)) native.initialNet_eq).trans src
    refine .cons (SourcePrefixReplay.switch_step native ?_) (ih nextSrc)
    intro b fan
    simp [completeWith,chosen consistent src (SourcePrefixReplay.fan_active native fan) (edge.2 b fan)]

/-- Strict evidence characterizes exactly those finite schedules that are
    legal under *every* completion of the mathematical reference, including
    its two opposite constant defaults. No terminal is needed. -/
theorem every_completion_iff (consistent : Coherent R) (ct : t.Closed) :
    (∀ fallback, Trace (RefFire (completeWith (answer R) fallback)) fs (refInit A t) u) ↔
      Trace (Fires R t) fs (refInit A t) u := by
  constructor
  · intro all
    have path := all (fun _ _ _ => false)
    have checked := (SourcePrefixReplay.accepts_iff path).mpr all
    apply SourceTableSemantics.realize path
    intro c mem
    exact ((answer_iff (TraceSourceJoin.source_at ct .nil path c mem)).mp
      ((TraceSourceJoin.accepts_iff_contacts ..).mp checked c mem)).1
  · intro strict
    exact replay consistent (Readback.graphInput_compile A ct) strict

theorem recorded (edge : RefFire o r f u) (h : f.action.pairing = some b) :
    o r f.positiveId f.negativeId = b := by
  cases edge with
  | fire active rule =>
    simp only [frameOf,actionOf] at h ⊢
    split at h <;> cases h <;> rfl

/-- Coverage is needed only along already justified prefixes. When present,
    no completion can first leave those prefixes by taking an unsupported
    fan step. The proof is independent of a candidate implementation. -/
theorem of_completion (consistent : Coherent R) (cover : Covered R A t)
    (pre : Trace (Fires R t) hs (refInit A t) r) (src : r.source? = some t)
    (suffix : Trace (RefFire (completeWith (answer R) fallback)) fs r u) : Trace (Fires R t) fs r u := by
  induction suffix generalizing hs with
  | nil => exact .nil
  | cons edge _ ih =>
    have strict := SourceTableSemantics.of_justified edge (R := R) (t := t) (by
      intro b bit
      have live := SourcePrefixReplay.fan_active edge bit
      obtain ⟨d,why⟩ := cover pre live
      have found := chosen consistent src live why
      have eq := recorded edge bit
      have same : d = b := by simpa only [completeWith,found,Option.getD_some] using eq
      exact same ▸ why)
    exact .cons strict (ih (pre.append (.cons strict .nil))
      ((congrArg (fun g => Readback.graphInput? (graphOf g)) edge.initialNet_eq).trans src))

theorem completion_iff (consistent : Coherent R) (cover : Covered R A t) (ct : t.Closed) :
    Trace (RefFire (completeWith (answer R) fallback)) fs (refInit A t) u ↔
      Trace (Fires R t) fs (refInit A t) u :=
  ⟨of_completion consistent cover .nil (Readback.graphInput_compile A ct),
    fun strict => replay (r := refInit A t) consistent (Readback.graphInput_compile A ct) strict fallback⟩

/-- On a covered source the public predicate recovers exactly the ANN
    witnesses; the complement is backed by an actual COMM witness. -/
theorem answers (consistent : Coherent R) (coverage : ∀ {t}, t.Closed → ∀ A, Covered R A t)
    (fallback : Oracle) : Answers (paired R) (completeWith (answer R) fallback) := by
  intro r p n A t k ct pre live
  obtain ⟨fs,path,_⟩ := pre.labels
  have src := RefState.source_of_steps ct pre
  obtain ⟨b,why⟩ := coverage ct A ((completion_iff consistent (coverage ct A) ct).mp path) live
  have found := chosen consistent src live why
  simp only [completeWith,found,Option.getD_some,paired,src,Option.some.injEq,exists_eq_left']
  exact ⟨fun eq => eq ▸ why,fun ann => consistent live why ann⟩

/-- One checked halted execution supplies a source witness at *every*
    reachable waiting pair. The donor's full table and its script move
    together. No global source search algorithm is required. -/
theorem witness_of_halt (ok : Compatible R) (ct : t.Closed)
    (full : Trace (Fires R t) fs (refInit A t) z) (halt : ReferenceCertificate.stopped z.net = true)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : LiveFan r p n) :
    ∃ c ∈ contacts [] fs, ∃ xs rows, R t c.state c.positive c.negative xs rows ∧ R t r p n xs rows ∧
      BindingChoice.select rows = some (compareRequests r p n) := by
  obtain ⟨path,expl⟩ := (SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp full
  have named (c) (mem : c ∈ contacts [] fs) : (ProducerScheduleCoverage.name c).isSome = true := by
    obtain ⟨_,here⟩ := TraceSourceJoin.reached .nil path c mem
    obtain ⟨_,_,read,select⟩ := expl c mem
    exact ok.named ct here read select
  obtain ⟨c,member,_,l,h⟩ := ProducerScheduleCoverage.matches_live ct path
    ((ReferenceCertificate.stopped_iff compareRequests z).mp halt) named pre live
  obtain ⟨_,here⟩ := TraceSourceJoin.reached .nil path c member
  obtain ⟨clive,_⟩ := TraceContactCommit.realized path c member
  obtain ⟨xs,rows,read,sel⟩ := expl c member
  have ⟨pi,ni⟩ := ProducerBindingTransport.key_iff.mp l
  have ⟨pj,nj⟩ := ProducerBindingTransport.key_iff.mp h
  have moved := ok.transport ct here pre clive live (pi.trans pj.symm) (ni.trans nj.symm) read
  exact ⟨c,member,xs,rows,read,moved,sel.trans (congrArg some (ok.agrees ct pre moved sel)).symm⟩

theorem covered_of_halt (ok : Compatible R) (ct : t.Closed)
    (full : Trace (Fires R t) fs (refInit A t) z) (halt : ReferenceCertificate.stopped z.net = true) :
    Covered R A t := by
  intro hs r p n path live
  have pre := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp path).1.steps
  obtain ⟨_,_,xs,rows,_,read,pick⟩ := witness_of_halt ok ct full halt pre live
  exact ⟨_,xs,rows,read,pick⟩

/-- If a completed run supplies all tables, every independently scheduled
    physical prefix after any justified history reads the same terminal or
    partial root as its strict reference endpoint. -/
theorem physical_prefix (ok : Compatible R) (ct : t.Closed)
    (done_ : Trace (Fires R t) fs (refInit A t) z) (halt : ReferenceCertificate.stopped z.net = true)
    (before : Trace (Fires R t) hs (refInit A t) r)
    (actual : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode r)) target) :
    ∃ gs u, Trace (Fires R t) gs r u ∧ cs = gs.map GroupedReferenceProjection.charge ∧
      (∀ fuel, FrontCopyTerminal.atFuel u fuel = GroupedKeyedObservation.atFuel target fuel) ∧
      ∀ v, FrontCopyTerminal.fanObservation.denotes u v ↔ RetainedRoot.physical target v := by
  have pre := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp before).1.steps
  obtain ⟨gs,u,native,cost,_,fuel,root⟩ := FrontCopyPrefixRead.lift ct pre actual
  refine ⟨gs,u,SourceTableSemantics.realize native ?_,cost,fuel,root⟩
  intro c mem
  obtain ⟨_,here⟩ := TraceSourceJoin.reached pre native c mem
  obtain ⟨live,eq⟩ := TraceContactCommit.realized native c mem
  obtain ⟨_,_,xs,rows,_,read,sel⟩ := witness_of_halt ok ct done_ halt here live
  exact ⟨xs,rows,read,sel.trans (congrArg some eq)⟩

end S8S10.PortOrigin.SourceTableReference
