import S8S10.ProducerScheduleCoverage
import S8S10.CoreObservation

namespace S8S10.PortOrigin.ProducerPolicySchedules

open Schedule (Trace Steps Terminal MaximalRun)
open ProducerHistoryMachine (Record Node labels decorate newborn)
open ProducerEventDiamond (Edge Formed)
open ProducerScheduleCoverage (events)
open SocketCausality (Tree atNode)

/-- A mathematical policy on the two resident producer trees. A missing
    tree remains explicit on its own side. -/
abbrev Policy := Option Tree → Option Tree → Bool

def oracle (choose : Policy) : Oracle := fun r p n => choose (atNode r p .dupPos) (atNode r n .dupNeg)

theorem same_answer (same : ProducerBindingTransport.Same r p n s a b) :
    oracle choose r p n = oracle choose s a b := by
  obtain ⟨k,l,h⟩ := same
  obtain ⟨lp,ln⟩ := ProducerBindingTransport.key_iff.mp l
  obtain ⟨rp,rn⟩ := ProducerBindingTransport.key_iff.mp h
  simp [oracle,lp,ln,rp,rn]

private def bit (choose : Policy) (a b : Tag) (p n : Record) :=
  if a = .dupPos ∧ b = .dupNeg then choose p.2 n.2 else false

private def rule (choose : Policy) : Node → Node → Option (Patch Record Empty)
  | .core a p,.core b n => do
    let d := bit choose a b p n
    let rhs ← nativeRhs d a b
    let action := actionOf a b d
    return ⟨decorate rhs (fun slot _ => newborn a b p n rhs action slot),some action⟩
  | .manager _ m,_ => nomatch m
  | _,.manager _ m => nomatch m

/-- A proof-side graph carrying the producer trees lets us use the existing
    interaction diamond. It makes no assertion on the storage cost of trees. -/
def machine (choose : Policy) : Machine Record Empty where
  rule := rule choose
  typed := by
    rintro (⟨a,p⟩ | ⟨_,m⟩) (⟨b,n⟩ | ⟨_,m⟩) patch hit <;> try exact nomatch m
    obtain ⟨rhs,found,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    change (decorate rhs _).wellFormedB _ (rhsBoundary nativeSignature a b) = true
    rw [ProducerHistoryMachine.decorate_wf]
    exact nativeRhs_valid _ _ _ _ found

private theorem normalized (choose : Policy) :
    bit choose a b (labels r i a) (labels r j b) = (actionOf a b (oracle choose r i j)).pairing.getD false := by
  by_cases both : a = .dupPos ∧ b = .dupNeg
  · obtain ⟨rfl,rfl⟩ := both; rfl
  · simp [bit,actionOf,both]

private theorem detailed_step (fire : RefFire (oracle choose) r f u) :
    Edge (machine choose) (graphOf (ProducerHistoryMachine.decode r))
      ⟨.core f.action.positive (labels r f.positiveId f.action.positive),
       .core f.action.negative (labels r f.negativeId f.action.negative),GroupedReferenceProjection.charge f⟩
      (graphOf (ProducerHistoryMachine.decode u)) := by
  cases fire with
  | @fire i j a b rhs live found =>
    let f := frameOf (oracle choose) r i j a b
    let p := labels r i a
    let n := labels r j b
    let d := bit choose a b p n
    have patch : nativeRhs d a b = some rhs := (normalized choose ▸ Lineage.actual_patch a b (oracle choose r i j)).trans found
    have action : actionOf a b d = f.action := by
      rw [show d = _ from normalized choose]
      by_cases both : a = .dupPos ∧ b = .dupNeg <;> simp [f,frameOf,actionOf,both]
    let output : Patch Record Empty := ⟨decorate rhs (fun slot _ => newborn a b p n rhs f.action slot),some f.action⟩
    have localRule : (machine choose).rule (.core a p) (.core b n) = some output := by
      change rule choose (.core a p) (.core b n) = _
      simp [rule,show nativeRhs (bit choose a b p n) a b = some rhs from patch,
        show actionOf a b (bit choose a b p n) = f.action from action,output]
    have enabled : ActiveAt (cellSignature Record Empty) (ProducerHistoryMachine.decode r) i j (.core a p) (.core b n) :=
      ⟨live.1,ProducerHistoryMachine.resident_iff.mpr ⟨live.2.1,rfl⟩,
        ProducerHistoryMachine.resident_iff.mpr ⟨live.2.2.1,rfl⟩,live.2.2.2⟩
    rw [ProducerHistoryMachine.decode_successor live found]
    simpa only [GroupedReferenceProjection.charge,output,noManagers] using Edge.fire enabled localRule

theorem detailed (path : Trace (RefFire (oracle choose)) fs r u) :
    Trace (Edge (machine choose)) (events r.past fs) (graphOf (ProducerHistoryMachine.decode r)) (graphOf (ProducerHistoryMachine.decode u)) := by
  induction path with
  | nil => exact .nil
  | @cons r f v fs u edge _ ih =>
    have net : f.before = r.net := by cases edge; rfl
    have past : v.past = f :: r.past := by cases edge; rfl
    simp only [events,net,← past]
    exact .cons (detailed_step edge) ih

private theorem formed (wf : r.net.WellFormed nativeSignature [.neg]) : Formed [.neg] (graphOf (ProducerHistoryMachine.decode r)) := by
  refine ⟨_,rfl,?_⟩
  change (decorate r.net _).wellFormedB _ _ = true
  rwa [ProducerHistoryMachine.decorate_wf]

private theorem stopped (wf : r.net.WellFormed nativeSignature [.neg]) (halt : Terminal (RefStep (oracle choose)) r) :
    Terminal (PhysStep (machine choose)) (graphOf (ProducerHistoryMachine.decode r)) := by
  rintro h ⟨c,edge⟩
  have good : (ProducerHistoryMachine.decode r).WellFormed (cellSignature Record Empty) [.neg] := by
    change (decorate r.net _).wellFormedB _ _ = true
    rwa [ProducerHistoryMachine.decorate_wf]
  obtain ⟨_,raw,_⟩ := RepresentativeLift.lift_step (.of_wellFormed good) edge
  cases raw with
  | @fire i j p n patch active hit =>
    cases p with
    | manager _ m => exact nomatch m
    | core a p =>
      cases n with
      | manager _ m => exact nomatch m
      | core b n =>
        exact (ref_terminal_iff _ _).mp halt i j a b ⟨active.1,
          (ProducerHistoryMachine.resident_iff.mp active.2.1).1,(ProducerHistoryMachine.resident_iff.mp active.2.2.1).1,active.2.2.2⟩

private theorem erase (r : RefState) :
    Graph.mapLabels Cell.coreTag (graphOf (ProducerHistoryMachine.decode r)) = graphOf r.net := by
  change graphOf ((ProducerHistoryMachine.decode r).mapLabels Cell.coreTag) = _
  cases r with
  | mk net hist =>
    cases net with
    | mk ns ws => simp [ProducerHistoryMachine.decode,decorate,Net.mapLabels,List.map_map,Function.comp_def,Cell.coreTag,graphOf]

private theorem length_events (past fs : List Frame) : (events past fs).length = fs.length := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih => simp [events,ih]

open ProducerScheduleCoverage (project project_trace name contacts_append)
open ProducerBindingTransport (key Same)
open TraceSourceJoin (contacts)

/-- Every observed producer pair on a prefix of any schedule occurs in a
    fixed complete schedule. No names are required for the other contacts. -/
theorem matches_named (ct : t.Closed) (full : Trace (RefFire (oracle choose)) fs (refInit A t) z)
    (halt : Terminal (RefStep (oracle choose)) z)
    (pre : Steps (RefStep (oracle choose)) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) (named : key r p n = some pair) :
    ∃ c ∈ contacts [] fs, Same c.state c.positive c.negative r p n := by
  obtain ⟨ps,path,_⟩ := pre.labels
  let m : PortOrigin.Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  let f := frameOf (oracle choose) r p n .dupPos .dupNeg
  have edge : RefFire (oracle choose) r f (NativeCoverageTree.next (oracle choose) r m) :=
    NativeCoverageTree.next_fire (m := m) ((First.mem_moves ..).mpr live)
  have extend := path.append (Trace.cons edge .nil)
  obtain ⟨tail,_,perm⟩ := ProducerEventDiamond.machine_prefix
    (formed (r := refInit A t) (compileRoot_wellFormed A t ct)) (detailed full)
    (stopped (reference_compiled_wellFormed ct full.steps) halt) (detailed extend)
  have names : ((contacts [] fs).map name).Perm ((contacts [] (ps ++ [f])).map name ++ tail.filterMap project) := by
    simpa only [List.filterMap_append,project_trace full,project_trace extend] using (perm.filterMap project)
  have hist : ps.reverse = r.past := by simpa [refInit] using (FixedReference.past_of_trace path).symm
  have mem : key r p n ∈ (contacts [] (ps ++ [f])).map name := by
    simp [contacts_append,contacts,hist,f,frameOf,actionOf,name]
  obtain ⟨c,member,eq⟩ := List.mem_map.mp (names.mem_iff.mpr (List.mem_append_left _ mem))
  exact ⟨c,member,pair,eq.trans named,named⟩

/-- If one interleaving finishes, every maximal one has the same number
    of structural steps and the same entire uncoloured graph up to presentation.
    No lambda normalization premise or total producer-name lookup is needed. -/
theorem all_schedules (ct : t.Closed) (path : Steps (RefStep (oracle choose)) k (refInit A t) z)
    (halt : Terminal (RefStep (oracle choose)) z) (run : MaximalRun (RefStep (oracle choose)) (refInit A t) out) :
    ∃ u, out = some (k,u) ∧ graphOf (ProducerHistoryMachine.decode u) = graphOf (ProducerHistoryMachine.decode z) ∧ graphOf u.net = graphOf z.net := by
  obtain ⟨fs,tr,rfl⟩ := path.labels
  have wf := formed (r := refInit A t) (compileRoot_wellFormed A t ct)
  have full := detailed tr
  have stop := stopped (reference_compiled_wellFormed ct path) halt
  cases run with
  | finite pre otherStop =>
    obtain ⟨ps,other,rfl⟩ := pre.labels
    obtain ⟨eq,perm⟩ := ProducerEventDiamond.machine_completed wf (detailed other) full
      (stopped (reference_compiled_wellFormed ct pre) otherStop) stop
    have len := perm.length_eq
    simp only [length_events] at len
    exact ⟨_,by rw [len],eq,by simpa only [erase] using congrArg (Graph.mapLabels Cell.coreTag) eq⟩
  | infinite inf =>
    obtain ⟨u,pre⟩ := inf.prefixOfLength (fs.length+1)
    obtain ⟨ps,other,len⟩ := pre.labels
    obtain ⟨rest,_,perm⟩ := ProducerEventDiamond.machine_prefix wf full stop (detailed other)
    have bound := perm.length_eq
    simp only [length_events,List.length_append] at bound
    omega

end S8S10.PortOrigin.ProducerPolicySchedules
