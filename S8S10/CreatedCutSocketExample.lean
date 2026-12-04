import S8S10.OpenLampingSockets
import S8S10.LampingBindingContract
import S8S10.LocalTerminalDriver

namespace S8S10.PortOrigin.CreatedCutSocketExample

open Lamping
open Source (Addr)
open LastCopyEagerContact (Contact)
open LampingProjection (encode direction)
open FiniteSourceHistory (initial step)
open ProducerBindingTransport (key)
open FrontCopyFanHistory (compareRequests)
open LampingResidualSocketMeaning (Observed Certified)

/-- ((λk.k) F) W, where F W is the closed open-binding example. -/
def term : Term := .app (.app Source.idTerm (.lam (.lam (.app (.app (.var 1) (.var 0)) (.var 1))))) Source.wTerm

private abbrev place := OpenLampingSockets.place
private abbrev seed := refInit place term
theorem closed : term.Closed := (no_unresolved_iff_closed place _).mp (by decide +kernel)

/-- F moved from the function position to the identity's argument. The
    source locations in W are unchanged. -/
private def inserted (p : Addr) : Addr := [.fn,Branch.arg] ++ p.drop 1
private def outer : SocketCausality.Tree := .input (.fork (inserted Source.originalU) (inserted (Source.outerSite true)))
private def births := OpenLampingSockets.birthsWithOuter outer
def name (c : Contact) : ProducerBindingTransport.Key := (births.pos c,births.neg c)

private def pins (c : Contact) : LampingCommonCut.Ports :=
  let pin (i : Bool) := {OpenLampingSockets.port c i with uses := [inserted (Source.outerSite i)]}
  let sides : Branches PropagatedSocket.Socket := ⟨pin false,pin true⟩
  ⟨sides,sides⟩

private def script : List Lambda.Path := [[.fn]]
private def middle := (step (initial term) [.fn]).get (by decide)

theorem identity_prefix : LampingContactAudit.Legal term [[.fn]] := by
  have beta := LampingProjection.beta_at (show step (initial term) [.fn] = some middle from (Option.some_get _).symm)
  rw [FiniteSourceHistory.initial_erase] at beta
  exact ⟨_,.single (Lambda.singleContraction beta),.step (.nil _) (LampingProjection.initial_family beta),rfl⟩

private theorem legal : LampingContactAudit.Legal term script := identity_prefix

def rows (c : Contact) (i j : Bool) : Option (List PropagatedSocket.Wire) :=
  some (if i = j then OpenLampingSockets.bindings c i else [])

private theorem sockets (c : Contact) : LampingCommonCut.ports seed.net (name c) = some (pins c) := by
  cases c <;> decide +kernel

private theorem picked (c : Contact) : BindingChoice.select (rows c) = some true := by cases c <;> decide +kernel

private theorem first_rows (c : Contact) : LampingResidualSockets.observe term (pins c) script = some (rows c) := by
  let result := LampingResidualSockets.observe term (pins c) script
  have present : result.isSome = true := by cases c <;> decide +kernel
  obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp present
  suffices xs = rows c by rw [← this]; exact found
  funext i j
  have exactCell : result.bind (fun xs => xs i j) = rows c i j := by
    cases c <;> cases i <;> cases j <;> decide +kernel
  simpa only [found,Option.bind_some] using exactCell

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem consistent (c : Contact) : LampingResidualSocketMeaning.audit (pins c) true 7 term = true := by
  cases c <;> decide +kernel

theorem source_certificate (c : Contact) :
    Observed term seed.net (name c) (rows c) ∧ Certified term seed.net (name c) true := by
  exact ⟨⟨_,sockets c,_,legal,first_rows c⟩,LampingResidualSocketMeaning.certify (sockets c) legal
    (by rw [first_rows]; exact picked c) (consistent c)⟩

/-- If the inner beta fires as well, the APP return still observes two
    bindings per diagonal cell. They now point to the copied enclosing y. -/
private def laterBindings (i : Bool) : List PropagatedSocket.Wire :=
  let y := Source.copyY i
  [(y ++ [.body,.fn,.body],y),(y ++ [.body,.arg,.body],y)]

private def laterRows (i j : Bool) : Option (List PropagatedSocket.Wire) :=
  some (if i = j then laterBindings i else [])

theorem later_return :
    Observed term seed.net (name .bodyReturn) laterRows ∧
      rows .bodyReturn false false ≠ laterRows false false ∧ BindingChoice.select laterRows = some true := by
  let first := LampingProjection.beta_at (show step (initial term) [.fn] = some middle from (Option.some_get _).symm)
  have beta : Lambda.BetaAt (encode term) [.fn] (encode middle.erase) := by
    simpa only [FiniteSourceHistory.initial_erase] using first
  let afterInner := (step middle Source.innerRedex).get (by decide +kernel)
  have inner := LampingProjection.beta_at (show step middle Source.innerRedex = some afterInner from (Option.some_get _).symm)
  let past := Lambda.ParallelHistory.single (Lambda.singleContraction beta)
  have fam : LampingProjection.familyAt (encode term) past.derivation.paths (Source.innerRedex.map direction) =
      some [Source.innerRedex.map direction] := by
    change LampingProjection.familyAt (encode term) [[.fn]] _ = _
    decide +kernel
  let moves : List Lambda.Path := [[.fn],Source.innerRedex.map direction]
  have valid : LampingContactAudit.Legal term moves :=
    ⟨_,past.append (.single (Lambda.singleContraction inner)),.step (.step (.nil _) (LampingProjection.initial_family beta))
      (LampingProjection.whole_of_familyAt past ⟨_,inner.redex⟩ fam (Lambda.singleContraction inner)),rfl⟩
  let result := LampingResidualSockets.observe term (pins .bodyReturn) moves
  have existsRows : result.isSome = true := by decide +kernel
  obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp existsRows
  have eq : xs = laterRows := by
    funext i j
    have h : result.bind (fun xs => xs i j) = laterRows i j := by cases i <;> cases j <;> decide +kernel
    simpa only [found,Option.bind_some] using h
  exact ⟨⟨_,sockets _,moves,valid,found.trans (congrArg some eq)⟩,by decide +kernel,by decide +kernel⟩

theorem occurs (c : Contact) : ∃ k r p n, Schedule.Steps (RefStep compareRequests) k seed r ∧
    HistoryOracle.LiveFan r p n ∧ key r p n = some (name c) := by
  let atStep (k : Nat) := Nat.repeat (ReferenceDriver.tick compareRequests) k seed
  cases c with
  | bodyReturn =>
    obtain ⟨k,h⟩ := ReferenceDriver.repeat_prefix compareRequests 15 seed
    exact ⟨k,atStep 15,46,38,h,by decide +kernel,by decide +kernel⟩
  | argument =>
    obtain ⟨k,h⟩ := ReferenceDriver.repeat_prefix compareRequests 16 seed
    exact ⟨k,atStep 16,42,45,h,by decide +kernel,by decide +kernel⟩

theorem initial_gap (c : Contact) : LampingPrefixSearch.requests seed.net (name c) = none ∧
    LampingCommonCut.query term seed.net (name c) = none := by cases c <;> decide +kernel

/-- The earlier public interpretation genuinely left both sites free. Every
    exposing schedule now gets ANN from the source, for every fallback. -/
theorem determined (c : Contact) (pre : Schedule.Steps (RefStep o) k seed r) (named : key r p n = some (name c)) :
    (LampingPrefixMeaning.meaning (LampingContactAudit.supplement remaining) r p n ↔ remaining r p n) ∧
      LampingResidualSocketMeaning.meaning remaining r p n := by
  have base : r.initialNet = seed.net := RefState.initialNet_of_steps pre
  obtain ⟨gap,old⟩ := initial_gap c
  exact ⟨LampingContactAudit.uncovered closed pre named (base ▸ gap) (base ▸ old),
    (LampingResidualSocketMeaning.at_gap closed pre named (base ▸ gap) (base ▸ old)
      (base ▸ (source_certificate c).2)).mpr rfl⟩

theorem oracle_answer (ans : Answers (LampingResidualSocketMeaning.meaning remaining) o)
    (pre : Schedule.Steps (RefStep o) k seed r) (live : HistoryOracle.LiveFan r p n)
    (named : key r p n = some (name c)) : o r p n = true :=
  (ans closed pre live).mpr (determined c pre named).2

/-- The two other producer pairs on the concrete trace. Both request the
    original F before its transport through the identity. -/
def otherName (last : Bool) : ProducerBindingTransport.Key :=
  let y : SocketCausality.Tree := .input (.lambda Source.originalY)
  let argFront := SocketCausality.Tree.output (actionOf .lapp .dupNeg false) 2 (.input (.application Source.innerRedex))
    (DynamicBinderAncestry.lamOut 3 y outer)
  if last then (DynamicBinderAncestry.lamOut 2 y outer,DynamicBinderAncestry.lamOut 3 (.input (.lambda Source.originalZ)) argFront)
  else (DynamicBinderAncestry.lamOut 2 births.object births.request,births.fork)

theorem other_occurs (last : Bool) : ∃ k r p n, Schedule.Steps (RefStep compareRequests) k seed r ∧
    HistoryOracle.LiveFan r p n ∧ key r p n = some (otherName last) := by
  let atStep (k : Nat) := Nat.repeat (ReferenceDriver.tick compareRequests) k seed
  cases last with
  | false =>
    obtain ⟨k,h⟩ := ReferenceDriver.repeat_prefix compareRequests 13 seed
    exact ⟨k,atStep 13,37,13,h,by decide +kernel,by decide +kernel⟩
  | true =>
    obtain ⟨k,h⟩ := ReferenceDriver.repeat_prefix compareRequests 20 seed
    exact ⟨k,atStep 20,27,48,h,by decide +kernel,by decide +kernel⟩

private def originalF : Development.Mark := ⟨[.fn,.arg],[]⟩
private def transportedF : Development.Mark := ⟨originalF.origin,[[.fn,.fn,.body]]⟩

theorem moved_binder :
    LampingResidualSockets.locate middle originalF.origin = some [.fn] ∧
    RepeatedSource.markAt middle [.fn] = some transportedF ∧
    (LampingProducerPorts.binderEvent middle transportedF).map Prod.fst = some [] := by decide +kernel

private theorem old_binder_absent : LampingPrefixSearch.audit []
    (fun _ s => (LampingProducerPorts.binderEvent s originalF).isNone) 7 [] (initial term) = true := by
  decide +kernel

theorem missing_evidence (pre : Schedule.Steps (RefStep o) k seed r) (named : key r p n = some (otherName last)) :
    LampingCommonCut.ports r.initialNet (otherName last) = none ∧
    ¬ ∃ xs, LampingPrefixMeaning.ReferenceTable term r p n xs := by
  have base : r.initialNet = seed.net := RefState.initialNet_of_steps pre
  have pos : LampingProducerPorts.movingBinder seed.net (otherName last).1 = some originalF := by
    cases last <;> decide +kernel
  have off : LampingCommonCut.ports seed.net (otherName last) = none := by cases last <;> decide +kernel
  refine ⟨base ▸ off,?_⟩
  rintro ⟨_,pair,found,_,past,s,_,ran,p',u,q,z,events,_⟩
  cases Option.some.inj (found.symm.trans named)
  obtain ⟨_,left,_⟩ := Option.bind_eq_some_iff.mp events
  have lost := LampingPrefixSearch.all_runs old_binder_absent ran
  simp only [base,LampingProducerPorts.event,pos,Option.bind_some] at left
  simp [left] at lost

theorem still_open (pre : Schedule.Steps (RefStep o) k seed r) (named : key r p n = some (otherName last)) :
    LampingResidualSocketMeaning.meaning remaining r p n ↔ remaining r p n := by
  obtain ⟨pins,tables⟩ := missing_evidence pre named
  exact LampingResidualSocketMeaning.no_sockets closed pre named pins tables

set_option maxRecDepth 100000 in
/-- Exhaust all live contacts on arbitrary schedules of the comparison
    reference. The two source-certificate conclusions used here hold for
    any oracle that exposes the corresponding name. -/
theorem all_contacts (pre : Schedule.Steps (RefStep compareRequests) k seed r) (live : HistoryOracle.LiveFan r p n) :
    (∃ c, key r p n = some (name c) ∧ LampingBindingContract.verdict term r p n = some true) ∨
    (∃ last, key r p n = some (otherName last) ∧ LampingBindingContract.verdict term r p n = none) := by
  let result := ReferenceDriver.finish? compareRequests 60 seed
  let z := result.get (by decide +kernel)
  have found : result = some z := (Option.some_get _).symm
  let cs := TraceSourceJoin.contacts [] z.past.reverse
  let read (c : SourceHistoryJoin.Contact) := key c.state c.positive c.negative
  have names : cs.map read = [some (otherName false),some (name .bodyReturn),some (name .argument),some (otherName true)] := by
    decide +kernel
  have casesOf (c) (mem : c ∈ cs) := names ▸ List.mem_map_of_mem (f := read) mem
  have resolved (c) (mem : c ∈ cs) : (read c).isSome = true := by
    have h := casesOf c mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with eq | eq | eq | eq <;> rw [eq] <;> rfl
  obtain ⟨c,member,pair,old,named⟩ := ProducerScheduleCoverage.matches_live closed (LocalTerminalDriver.frames found)
    (ReferenceDriver.sound found).2 resolved pre live
  change read c = some pair at old
  have h := casesOf c member
  simp only [old,List.mem_cons,List.not_mem_nil,or_false,Option.some.injEq] at h
  have ann (c) (id : key r p n = some (name c)) : LampingBindingContract.verdict term r p n = some true :=
    (LampingBindingContract.fixed_iff closed pre).mpr (fun rem => ⟨fun _ => rfl,fun _ => (determined (remaining := rem) c pre id).2⟩)
  have gap (b) (id : key r p n = some (otherName b)) := (LampingBindingContract.unresolved_iff closed pre).mpr
    (fun rem => still_open (remaining := rem) pre id)
  rcases h with rfl | rfl | rfl | rfl
  · exact .inr ⟨_,named,gap _ named⟩
  · exact .inl ⟨_,named,ann _ named⟩
  · exact .inl ⟨_,named,ann _ named⟩
  · exact .inr ⟨_,named,gap _ named⟩

end S8S10.PortOrigin.CreatedCutSocketExample
