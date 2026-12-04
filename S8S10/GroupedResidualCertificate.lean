import S8S10.ConfirmedCoverageGap

namespace S8S10.PortOrigin.GroupedResidualCertificate

open SourceReportSchedules (Reports reader Selects)
open ProducerBindingTransport (key Key)
open GroupedSelfLive (src place nf)
open GroupedSelfConsequences (seed last frames)
open TraceSourceJoin (contacts)
open TerminalReportTables (Decisions policy)
open Schedule (Trace Steps MaximalRun Unlabelled)
open LampingReferenceTraces (AnyFire)
open SourceTableSemantics (Fires)

set_option maxRecDepth 100000

def entry (c : SourceHistoryJoin.Contact) := (key c.state c.positive c.negative,c.answer)

/-- A raw sequence may use a different oracle at every step. Exact answers
    at its finitely many contacts suffice to put it under one producer policy. -/
theorem of_entries {D : Reports} (raw : Trace AnyFire fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net)
    (ok : ∀ e ∈ (contacts [] fs).map entry, ∃ k, e.1 = some k ∧ ∀ b, Selects D t (compileRoot A t) k b ↔ b = e.2) :
    Decisions D A t fs z := by
  classical
  have answers := fun c mem => ok (entry c) (List.mem_map_of_mem mem)
  refine ⟨⟨ProducerPolicySchedules.oracle (policy D A t),(LampingReferenceTraces.replay_iff raw).mpr ?_⟩,halt,answers⟩
  intro c mem
  obtain ⟨k,named,choice⟩ := answers c mem
  obtain ⟨p,n⟩ := ProducerBindingTransport.key_iff.mp named
  simp only [ProducerPolicySchedules.oracle,p,n,policy,SourceReportSchedules.choose]
  change ∀ b, Selects D t (compileRoot A t) k b ↔ b = c.answer at choice
  cases bit : c.answer with
  | false => exact decide_eq_false (fun alt => Bool.noConfusion (((choice true).mp alt).trans bit))
  | true => exact decide_eq_true ((choice true).mpr bit.symm)

private theorem forget {R} (path : Trace (Fires R t) xs r z) : Trace AnyFire xs r z := by
  induction path with
  | nil => exact .nil
  | cons edge _ ih =>
    obtain ⟨b,step⟩ := edge.1
    exact .cons ⟨_,step⟩ ih

theorem raw : Trace AnyFire (frames false) seed (last false) := by
  apply (forget (GroupedSelfLive.legal (reader LocalCutHistory.combined))).append
  obtain ⟨b,e⟩ := (GroupedSelfLive.fire false).1
  exact .cons ⟨_,e⟩ (LampingReferenceTraces.forget (GroupedSelfConsequences.native_tail false))

theorem entries : (contacts [] (frames false)).map entry =
    [(some GroupedSelfLive.pair,false),(some (GroupedSelfBlocked.pair false),true),
      (some (GroupedSelfBlocked.pair true),true)] := by decide +kernel

def Choices (D : Reports) : Prop :=
  (∀ d, Selects D src seed.net GroupedSelfLive.pair d ↔ d = false) ∧
   ∀ b d, Selects D src seed.net (GroupedSelfBlocked.pair b) d ↔ d = true

/-- Both directions refer to full report families, with no requirement that
    all histories have the same marks or that the term has a normal form. -/
theorem certificate_iff (D : Reports) : Decisions D place src (frames false) (last false) ↔ Choices D := by
  constructor
  · intro cert
    have atEntry {k d} (mem : (some k,d) ∈ (contacts [] (frames false)).map entry) :
        ∀ b, Selects D src seed.net k b ↔ b = d := by
      obtain ⟨c,member,eq⟩ := List.mem_map.mp mem
      obtain ⟨l,named,ok⟩ := cert.choices c member
      have matchKey := congrArg Prod.fst eq
      change key c.state c.positive c.negative = some k at matchKey
      cases Option.some.inj (named.symm.trans matchKey)
      have bit : c.answer = d := congrArg Prod.snd eq
      simpa only [← bit] using ok
    exact ⟨atEntry (by rw [entries]; simp),fun b => atEntry (by cases b <;> rw [entries] <;> simp)⟩
  · rintro ⟨outer,inner⟩
    apply of_entries raw (GroupedSelfConsequences.terminal false)
    intro e mem
    rw [entries] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨_,rfl,outer⟩
    · exact ⟨_,rfl,inner false⟩
    · exact ⟨_,rfl,inner true⟩

/-- The finite certificate covers all maximal interleavings for this
    placement, including schedules that expose both children together. -/
theorem maximal (ok : Choices D) (run : MaximalRun (Unlabelled (Fires (reader D) src)) seed out) :
    ∃ z, out = some (37,z) ∧ Readback.graphRoot? (graphOf z.net) = some nf ∧
      ∀ v, ResidualRequestReadback.observation.denotes z v ↔ v = nf := by
  obtain ⟨z,fin,graph⟩ := ((certificate_iff D).mpr ok).maximal GroupedSelfLive.closed run
  have len := GroupedSelfConsequences.comm_native.2.1
  have rd := (congrArg Readback.graphRoot? graph).trans GroupedSelfConsequences.comm_native.2.2.2.2
  refine ⟨z,len ▸ fin,rd,fun v => ?_⟩
  change RetainedRoot.atRoot (graphOf z.net) _ v ↔ v = nf
  simp [RetainedRoot.atRoot,rd,eq_comm]

end S8S10.PortOrigin.GroupedResidualCertificate
