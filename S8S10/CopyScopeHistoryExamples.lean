import S8S10.CopyScopeReplay

namespace S8S10.PortOrigin.CopyScopeHistoryExamples

open CopyScopeReplay (frames sites native siteDepth)
open CopyScopeHistory (pins reader)
open ThreeCallsIncidence (place identity)
open ThreeCallSourceHistories (wrapped inner scope table)
open TraceSourceJoin (contacts)
open Schedule (Trace)
open SourceTableSemantics (Fires)
open Development (Mark)
open Source (Addr)

private def lookup (e deep : Bool) :=
  (sites wrapped (place e) 13).find? fun c => siteDepth wrapped c == some (deep.toNat,scope inner deep)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem present (e deep : Bool) : (lookup e deep).isSome = true := by
  cases e <;> cases deep <;> decide +kernel

private def wrappedSite (e deep : Bool) := (lookup e deep).get (present e deep)

private theorem reading_at {c : SourceHistoryJoin.Contact} {t : Term} {d : Nat} {w : SubdividedSourcePorts.Scope}
    (loc : siteDepth t c = some (d,w)) (xs out) : reader t c.state c.positive c.negative xs out ↔
      CopyScopeHistory.developed (pins w) t xs out := by
  obtain ⟨k,id_,where_⟩ := Option.bind_eq_some_iff.mp loc
  constructor
  · rintro ⟨q,id',z,v,ok,dev⟩
    cases Option.some.inj (id'.symm.trans id_)
    cases Option.some.inj (ok.symm.trans where_)
    exact dev
  · exact fun dev => ⟨_,id_,_,_,where_,dev⟩

private theorem source_at (e deep : Bool) :
    let c := wrappedSite e deep
    c ∈ sites wrapped (place e) 13 ∧
      ∀ xs out, reader wrapped c.state c.positive c.negative xs out ↔
        CopyScopeHistory.developed (pins (scope inner deep)) wrapped xs out := by
  let c := wrappedSite e deep
  have h : lookup e deep = some c := (Option.some_get _).symm
  change (sites wrapped (place e) 13).find? (fun c => siteDepth wrapped c == some (deep.toNat,scope inner deep)) = some c at h
  have test := List.find?_some (p := fun c => siteDepth wrapped c == some (deep.toNat,scope inner deep)) h
  have loc : siteDepth wrapped c = some (deep.toNat,scope inner deep) := beq_iff_eq.mp test
  exact ⟨List.mem_of_find?_eq_some h,reading_at (c := c) loc⟩

theorem wrapped_closed : wrapped.Closed := by
  simp [wrapped,ThreeCallsIncidence.term,identity,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

/-- On the same actual fan reconstructed after any admitted finite prefix,
    there are two distinct source histories with different cut positions.
    Every admitted source exposure, including these, gives the same table. -/
theorem relocated (e : Bool) (other : Trace (Fires reader wrapped) ys (refInit (place e) wrapped) u) :
    ∃ gs z, Trace (Fires reader wrapped) gs u z ∧ gs.length ≤ (frames wrapped (place e) 13).length ∧
      ∀ d, ∃ c ∈ contacts [] (ys ++ gs),
        ProducerBindingTransport.Same (wrappedSite e d).state (wrappedSite e d).positive (wrappedSite e d).negative
          c.state c.positive c.negative ∧ c.answer = false ∧
        reader wrapped c.state c.positive c.negative [inner] (table inner d) ∧
        reader wrapped c.state c.positive c.negative [[],[]] (table inner d) ∧
        ∀ xs out, reader wrapped c.state c.positive c.negative xs out → out = table inner d := by
  have path := native wrapped (place e) 13
  obtain ⟨gs,z,tail,len,all⟩ := SourceReportSchedules.match_contacts (s := refInit (place e) wrapped)
    CopyScopeHistory.consistent (compileRoot_wellFormed _ _ wrapped_closed) path other
  refine ⟨gs,z,tail,len,fun d => ?_⟩
  obtain ⟨hit,read⟩ := source_at e d
  obtain ⟨c,atC,same,bit,tables⟩ := all _ hit
  have law xs out := (Iff.of_eq (congrFun (congrFun tables xs) out)).trans (read xs out)
  obtain ⟨x,y⟩ := ThreeCallSourceHistories.two_histories d
  have comm : BindingChoice.select (table inner d) = some false := by cases d <;> decide +kernel
  refine ⟨c,atC,same,?_,(law _ _).mpr x,(law _ _).mpr y,fun xs out h => CopyScopeHistory.value ((law xs out).mp h)⟩
  obtain ⟨xs,out,report,pick⟩ := SourceReportSchedules.explained path _ hit
  have sameTable := CopyScopeHistory.value ((read xs out).mp report)
  exact bit.trans (Option.some.inj ((sameTable ▸ pick).symm.trans comm))

/-- Although both commitments are COMM, their source tables distinguish
    the two occurrences in a single extended trace. -/
theorem separate (e : Bool) (other : Trace (Fires reader wrapped) ys (refInit (place e) wrapped) u) :
    ∃ gs z, Trace (Fires reader wrapped) gs u z ∧
      ∃ a ∈ contacts [] (ys ++ gs), ∃ b ∈ contacts [] (ys ++ gs), a ≠ b ∧
        a.answer = false ∧ b.answer = false ∧
        ∀ d, ∀ xs out, let c := if d then b else a
          reader wrapped c.state c.positive c.negative xs out → out = table inner d := by
  obtain ⟨gs,z,path,_,both⟩ := relocated e other
  obtain ⟨a,ina,_,bitA,reportA,_,left⟩ := both false
  obtain ⟨b,inb,_,bitB,_,_,right⟩ := both true
  refine ⟨gs,z,path,a,ina,b,inb,?_,bitA,bitB,?_⟩
  · rintro rfl
    have diff : (table inner false true false).map List.length ≠ (table inner true true false).map List.length := by decide
    exact diff (congrArg (fun (out : FanJointWitness.Cells) => (out true false).map List.length) (right _ _ reportA))
  · intro d
    cases d
    · exact left
    · exact right

def body : Nat → Term
  | 0 => identity
  | n+1 => .app (.var 0) (body n)
def five := Term.app (.lam (body 5)) ReferenceExamples.dupTerm

/-- A genuine depth-two residual on both placements of a five-call input.
    Its parents were not produced by the initial lambda copy alone. -/
private def isDeep (c : SourceHistoryJoin.Contact) :=
  (siteDepth five c).any fun (dep,w) => dep == 2 && w.rows.first.length == 1 && w.rows.second.length == 1 &&
    w.columns.first.length == 1 && w.columns.second.length == 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem deep_checked (e : Bool) : ((sites five (place e) 16).find? isDeep).isSome = true := by
  cases e <;> decide +kernel

theorem deep (e : Bool) :
    ∃ c ∈ sites five (place e) 16, ∃ w, siteDepth five c = some (2,w) ∧
      w.rows.first.length = 1 ∧ w.rows.second.length = 1 ∧ w.columns.first.length = 1 ∧ w.columns.second.length = 1 := by
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp (deep_checked e)
  have ok := List.find?_some h
  cases site : siteDepth five c with
  | none => simp [isDeep,site] at ok
  | some q =>
    obtain ⟨d,w⟩ := q
    simp only [isDeep,site,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨rfl,a⟩,b⟩,l⟩,r⟩ := ok
    exact ⟨c,List.mem_of_find?_eq_some h,w,site,a,b,l,r⟩

/-- All three remaining pairs on this accepted all-APP prefix fail before
    source-script selection. The native graph is still active. -/
def stopped := CopyScopeReplay.endpoint ThreeCallsIncidence.term (place true) 12

set_option maxRecDepth 100000 in
theorem stopped_length : (frames ThreeCallsIncidence.term (place true) 12).length = 12 := by decide +kernel

private def missing (m : PortOrigin.Trace.Move) : Bool :=
  m.a == .dupPos && m.b == .dupNeg &&
    ((ProducerBindingTransport.key stopped m.i m.j).bind fun k =>
      RecursiveCopyScope.locate ThreeCallsIncidence.term stopped.initialNet k.1 k.2).isNone

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_check : (First.moves stopped.net).length = 3 ∧ (First.moves stopped.net).all missing = true := by
  decide +kernel

theorem remaining_gap :
    (First.moves stopped.net).length = 3 ∧
    ∀ m ∈ First.moves stopped.net, HistoryOracle.LiveFan stopped m.i m.j ∧
      ∀ xs out, ¬ reader ThreeCallsIncidence.term stopped m.i m.j xs out := by
  refine ⟨gap_check.1,fun m mem => ?_⟩
  have ok := List.all_eq_true.mp gap_check.2 m mem
  simp only [missing,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
  have active := (First.mem_moves _ _).mp mem
  rw [ok.1.1,ok.1.2] at active
  refine ⟨active,?_⟩
  rintro xs out ⟨k,id_,d,w,loc,_⟩
  simpa [id_,loc] using ok.2

theorem no_total_reference (o : Oracle) :
    ¬ ReachableSourceReference.Represents reader ReachableSourceReference.closedInputs o := by
  intro rep
  have nonempty : (First.moves stopped.net) ≠ [] := by
    intro eq
    simpa [eq] using remaining_gap.1
  let m := (First.moves stopped.net).head nonempty
  obtain ⟨live,noReport⟩ := remaining_gap.2 m (List.head_mem nonempty)
  let s : SourceDecisionView.Site reader ReachableSourceReference.closedInputs :=
    ⟨place true,ThreeCallsIncidence.term,ThreeCallsIncidence.closed,_,stopped,m.i,m.j,native _ _ 12,live⟩
  obtain ⟨ps,rows,yes,_⟩ := (ReachableSourceReference.represents_iff.mp rep s _).mpr rfl
  exact noReport ps rows yes

end S8S10.PortOrigin.CopyScopeHistoryExamples
