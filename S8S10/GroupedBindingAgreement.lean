import S8S10.SourceBindingAgreement
import S8S10.GroupedForkRead

namespace S8S10.PortOrigin.GroupedBindingAgreement

open SocketCausality (Tree atNode groups)
open DynamicBinderAncestry (Derives lamOut commOut)
open DynamicBinderPorts (Fork Label)
open SourceBindingAgreement (Read)
open Development (Mark)
open Source (Addr)

private theorem front_parents (proof : Derives g tree label) (front : label = .front m f) :
    ∃ obj req k, tree = lamOut 2 obj req ∧ Derives g obj (.object m) ∧ Derives g req (.negative k f) := by
  cases proof <;> try contradiction
  case binder obj k req => cases front; exact ⟨_,_,k,rfl,obj,req⟩
  case copyFork _ k _ i => cases k <;> contradiction

private theorem originalFork (proof : Derives g (.input (.fork owner cut)) label) :
    ∃ l r, groups g (.input (.fork owner cut)) false = some [l] ∧
      groups g (.input (.fork owner cut)) true = some [r] ∧
      label = .fork ⟨⟨owner,[]⟩,⟨⟨l,[]⟩,⟨r,[]⟩⟩⟩ := by
  cases proof with | fork hl hr => exact ⟨_,_,hl,hr,rfl⟩

/-- A lexical fork at the negative principal excludes the frozen-application
    and copied-identity observers by its birth shape. -/
theorem excludes_ann (neg : atNode r n .dupNeg = some (.input (.fork owner cut))) :
    FrozenFanContact.locate r p n = none ∧ GeneralIdentityBindings.locate r p n = none := by
  constructor
  · cases h : FrozenFanContact.locate r p n with
    | none => rfl
    | some d =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,found,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨s,birth,_⟩ := Option.bind_eq_some_iff.mp rest
      cases (Option.some.inj (neg.symm.trans found)).trans (FrozenFanContact.births_exact birth).2
  · cases h : GeneralIdentityBindings.locate r p n with
    | none => rfl
    | some d =>
      obtain ⟨_,x,y,_,right,_⟩ := GeneralIdentityBindings.locate_iff.mp h
      cases Option.some.inj (neg.symm.trans right)

theorem child_disjoint {start : Tree} (pos : atNode r p .dupPos =
    some (ForkChildWindow.follow start ((arm,parent) :: chain)))
    (neg : atNode r n .dupNeg = some (.input (.fork owner cut))) :
    ¬ Read t r p n moves rows := by
  rintro ⟨d,site,w⟩
  obtain ⟨frozen,identity⟩ := excludes_ann (p := p) neg
  cases d with
  | frozen _ => exact Option.noConfusion (frozen.symm.trans site)
  | identity _ => exact Option.noConfusion (identity.symm.trans site)
  | dynamic d =>
    obtain ⟨_,found,der⟩ := (DynamicBinderMeeting.locate_iff.mp site).positive
    obtain ⟨x,y,k,shape,_,_⟩ := front_parents der rfl
    have bad := (Option.some.inj (pos.symm.trans found)).trans shape
    cases (Tree.output.inj bad).1

private theorem input_request (h : Derives g (.input (.fork owner cut)) (.negative k f)) (i : Bool) :
    ∃ a, groups g (.input (.fork owner cut)) i = some [a] ∧ f.uses.get i = ⟨a,[]⟩ := by
  obtain ⟨l,r,hl,hr,eq⟩ := originalFork h
  cases k with
  | true => contradiction
  | false =>
    obtain rfl := Label.fork.inj eq
    cases i <;> exact ⟨_,by assumption,rfl⟩

private theorem relative_single {id : Nat} (atTree : atNode s id tag = some tree)
    (one : groups s.initialNet tree i = some [a]) (h : ForkChildWindow.relative s id tag owner i = some arm) :
    ∃ v, arm = [v] ∧ a = owner ++ .body :: v := by
  let body : Addr := owner ++ [.body]
  by_cases pref : (owner ++ [Branch.body]).isPrefixOf a = true
  · obtain ⟨v,hv⟩ := List.isPrefixOf_iff_prefix.mp pref
    refine ⟨v,?_,by simpa [body] using hv.symm⟩
    subst a

    simpa [ForkChildWindow.relative,atTree,one,List.mapM,List.mapM.loop,guard] using h.symm
  · have off := mt List.isPrefixOf_iff_prefix.mpr pref
    simp [ForkChildWindow.relative,atTree,one,List.mapM,List.mapM.loop,off,guard,failure] at h

/-- A dynamic interpretation of the two original forks forces both groups
    on each side to contain precisely one absolute variable occurrence. -/
theorem root_axes {rows cols : Bool → List Addr} (dynamic : DynamicBinderMeeting.locate s p n = some d)
    (pos : atNode s p .dupPos =
      some (lamOut 2 (.input (.lambda owner)) (.input (.fork outer split))))
    (neg : atNode s n .dupNeg = some (.input (.fork owner pivot)))
    (row : ∀ i, ForkChildWindow.relative s p .dupPos outer i = some (rows i))
    (col : ∀ i, ForkChildWindow.relative s n .dupNeg owner i = some (cols i)) :
    d.target = ⟨owner,[]⟩ ∧ ∀ i,
      (∃ v, rows i = [v] ∧ d.rows.uses.get i = ⟨outer ++ .body :: v,[]⟩) ∧
      (∃ x, cols i = [x] ∧ d.cols.uses.get i = ⟨owner ++ .body :: x,[]⟩) := by
  obtain ⟨_,hpos,pDer⟩ := (DynamicBinderMeeting.locate_iff.mp dynamic).positive
  obtain ⟨_,hneg,nDer⟩ := (DynamicBinderMeeting.locate_iff.mp dynamic).negative
  obtain ⟨obj,req,k,shape,lDer,rDer⟩ := front_parents pDer rfl
  have tree := Tree.output.inj ((Option.some.inj (pos.symm.trans hpos)).trans shape)
  obtain rfl := tree.2.2.1.symm
  obtain rfl := tree.2.2.2.symm
  cases Option.some.inj (hneg.symm.trans neg)
  have getTarget {o : Mark} (der : Derives s.initialNet (.input (.lambda owner)) (.object o)) : o = ⟨owner,[]⟩ := by cases der; rfl
  have target := getTarget lDer
  refine ⟨target,fun i => ?_⟩
  obtain ⟨a,lon,la⟩ := input_request rDer i
  have frontGroup : groups s.initialNet (lamOut 2 (.input (.lambda owner)) (.input (.fork outer split))) i =
      some [a] := by cases i <;> exact lon
  obtain ⟨v,hv,va⟩ := relative_single pos frontGroup (row i)
  obtain ⟨b,ron,rb⟩ := input_request (k := false) nDer i
  obtain ⟨x,hx,xb⟩ := relative_single neg ron (col i)
  exact ⟨⟨v,hv,va ▸ la⟩,x,hx,xb ▸ rb⟩

/-- Exact agreement on an overlapping root, for independently chosen source
    scripts. Both the occurrence and its lexical owner's dynamic mark agree. -/
theorem overlap (old : Read t s p n xs one) (grouped : GroupedForkRead.Read t s p n ys two) : one = two := by
  obtain ⟨m,loc,rfl⟩ := GroupedForkRead.value grouped
  have neg := loc.negative
  change atNode s n .dupNeg = some (.input (.fork _ _)) at neg
  have left := loc.positive
  cases parents : m.parents with
  | cons head tail =>
    obtain ⟨b,f⟩ := head
    simp only [ForkChildReference.Proposal.positive,ForkChildReference.Proposal.chain,parents,List.map_cons] at left
    exact (child_disjoint left neg old).elim
  | nil =>
    simp only [ForkChildReference.Proposal.positive,ForkChildReference.Proposal.chain,parents,List.map_nil,
      ForkChildWindow.follow,ForkChildReference.Fork.tree] at left
    obtain ⟨site,located,snap⟩ := old
    obtain ⟨frozen,identity⟩ := excludes_ann (p := p) neg
    cases site with
    | frozen _ => exact Option.noConfusion (frozen.symm.trans located)
    | identity _ => exact Option.noConfusion (identity.symm.trans located)
    | dynamic d =>
      obtain ⟨target,axes⟩ := root_axes located left neg (fun i => (loc.ports i).1) (fun j => (loc.ports j).2)
      cases snap with
      | dynamic path visible =>
        funext i j
        obtain ⟨v,rows,use⟩ := (axes i).1
        obtain ⟨x,cols,leaf⟩ := (axes j).2
        simp [DynamicBinderContact.cells (FiniteSourceHistory.reach_of_run path) visible,DynamicBinderContact.ports,
          GroupedForkRead.cells,rows,cols,SourceEventCells.pairs,GroupedForkRead.wire,GroupedForkRead.useMark,
          GroupedForkRead.leafMark,GroupedForkRead.lambdaMark,use,leaf,target]

open IdentitySiblingCorrespondence (binders)
open HistoryOracle (LiveFan)

private theorem union_at (left : Read t r p n xs one ∨ GroupedForkRead.Read t r p n xs one)
    (right : Read t r p n ys two ∨ GroupedForkRead.Read t r p n ys two) (live : LiveFan r p n) :
    (∀ i j, binders (one i j) = binders (two i j)) ∧ BindingChoice.select one = BindingChoice.select two := by
  have equal (h : one = two) := And.intro (fun (i j : Bool) => congrArg (fun rows : FanJointWitness.Cells =>
    binders (rows i j)) h) (congrArg BindingChoice.select h)
  rcases left with l | l <;> rcases right with h | h
  · exact ⟨SourceBindingAgreement.agreement rfl live live rfl rfl l h,
      SourceBindingAgreement.same_choice rfl live live rfl rfl l h⟩
  · exact equal (overlap l h)
  · exact equal (overlap h l).symm
  · exact equal (GroupedForkRead.agreement l h)

/-- Different legal source scripts at a corresponding contact yield the same
    ordered list of binder marks in all four cells, regardless of which
    observer produced either table. Empty lists retain their coordinates. -/
theorem agreement (base : r.initialNet = u.initialNet) (left : LiveFan r p n) (right : LiveFan u a b)
    (pos : atNode r p .dupPos = atNode u a .dupPos) (neg : atNode r n .dupNeg = atNode u b .dupNeg)
    (l : Read t r p n xs one ∨ GroupedForkRead.Read t r p n xs one)
    (h : Read t u a b ys two ∨ GroupedForkRead.Read t u a b ys two) :
    (∀ i j, binders (one i j) = binders (two i j)) ∧ BindingChoice.select one = BindingChoice.select two := by
  exact union_at (l.imp ((SourceBindingAgreement.read_congr base left right pos neg).mp)
    ((GroupedForkRead.read_congr base left right pos neg).mp)) h right

/-- Native schedules may identify the contact by either single principal.
    Opposing histories and equality of the four binder lists are derived. -/
theorem one_principal (ct : t.Closed)
    (l : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit A t) r)
    (h : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) j (refInit A t) u)
    (left : LiveFan r p n) (right : LiveFan u a b)
    (first : OnePrincipalCorrespondence.fanPrincipal pol r p n = some tree)
    (second : OnePrincipalCorrespondence.fanPrincipal pol u a b = some tree)
    (read : Read t r p n xs one ∨ GroupedForkRead.Read t r p n xs one)
    (other : Read t u a b ys two ∨ GroupedForkRead.Read t u a b ys two) :
    (∀ i j, binders (one i j) = binders (two i j)) ∧ BindingChoice.select one = BindingChoice.select two := by
  obtain ⟨both,_⟩ := OnePrincipalCorrespondence.waiting ct l h left right first second
  exact agreement ((RefState.initialNet_steps l).trans (RefState.initialNet_steps h).symm)
    left right (both .pos) (both .neg) read other

section

open ReferenceExamples (omega dupTerm)
open SpreadCopyOmega (encounter)
open ForkChildReference (Proposal)

private def omegaFork (id : Nat) (h : (Compiler.CompiledForks.rootLookup (fun _ => true) omega id).isSome) :
    ForkChildReference.Fork := ⟨id,(Compiler.CompiledForks.rootLookup (fun _ => true) omega id).get h⟩

private def omegaRoot : Proposal := ⟨omegaFork 4 (by decide),omegaFork 7 (by decide),[],dupTerm⟩

private theorem omega_site : GroupedForkRead.Located encounter 10 7 omega omegaRoot := by
  constructor
  · unfold HistoryOracle.LiveFan ActiveAt Net.HasWire; decide +kernel
  · decide +kernel
  · rfl
  · rfl
  · intro e mem; cases mem
  all_goals first | rfl | decide +kernel | intro i; cases i <;> decide +kernel

/-- Both observers actually run on the original binder collision in Ω.
    They see identical ordered marked wires in the root beta successor
    and select COMM, although Ω has no beta normal form. -/
theorem omega_overlap :
    (∀ v, ¬ omega.NormalFormOf v) ∧ ∃ rows,
      Read omega encounter 10 7 [] rows ∧ GroupedForkRead.Read omega encounter 10 7 [] rows ∧
      BindingChoice.select rows = some false := by
  have closed : omega.Closed := by simp [omega,dupTerm,Term.Closed,Term.Scoped]
  have pre := SpreadCopyOmega.reached FrontCopyFanHistory.compareRequests
  have grouped := GroupedForkRead.read_initial (A := fun _ => true) closed pre omega_site
  have old : FanBindingSearch.Witness encounter 10 7 [] false := by
    change DynamicBinderMeeting.query encounter 10 7 [] = some false
    decide +kernel
  obtain ⟨rows,read,chosen⟩ := (SourceBindingAgreement.read_iff omega_site.source).mpr (.inl old)
  obtain rfl := overlap read grouped
  exact ⟨SpreadCopyOmega.no_nf,_,read,grouped,chosen⟩

end

end S8S10.PortOrigin.GroupedBindingAgreement
