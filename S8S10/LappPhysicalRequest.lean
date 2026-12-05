import S8S10.PublicFrontReportBoundary

namespace S8S10.PortOrigin.LappPhysicalRequest
open GroupedRequestOrigins (Request route)
open FrozenSocketOrigins (Origin Object locate birth)
open ResidualRequests (Descriptor history advance born)
open PublicCopiedSplitterGate (NativeLog)
variable {id : Nat}

private theorem lookup_mem {ns : List (Nat × Tag)} (h : ns.lookup i = some a) : (i,a) ∈ ns := by
  induction ns with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨j,b⟩ := x
    by_cases eq : i = j
    · subst j; simp only [List.lookup_cons,beq_self_eq_true,Option.some.injEq] at h
      subst b; exact .head _
    · have tail : xs.lookup i = some a := by simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using h
      exact .tail _ (ih tail)

private theorem action_rhs (a b : Tag) (bit : Bool) :
    nativeRhs ((actionOf a b bit).pairing.getD false) a b = nativeRhs bit a b := by
  by_cases both : a = .dupPos ∧ b = .dupNeg
  · obtain ⟨rfl,rfl⟩ := both; rfl
  · have off : (a == .dupPos && b == .dupNeg) = false := by simp_all
    simp only [actionOf,off,Bool.false_eq_true,if_false,Option.getD_none]
    cases bit with
    | false => rfl
    | true => exact oracle_irrelevant_off_fans a b both

/-- The original native wires, not the report's cell indices, fix front
arm order. COMM fronts are exactly columns 2 and 3. -/
private theorem front_table (a b : Tag) (bit : Bool) :
    (nativeRhs bit a b).all (fun rhs => rhs.nodes.all (fun (slot,_) =>
      (route rhs (a == .dupPos) (if a == .dupPos then b else a) slot).all
        (fun | .copy _ => true
             | .front _ bs => bs.first == false && bs.second == true &&
                (if a == .dupPos && b == .dupNeg then !bit && (slot == 2 || slot == 3) else true)))) = true := by
  cases a <;> cases b <;> cases bit <;> decide +kernel

private theorem front_birth (patch : nativeRhs bit a b = some rhs)
    (node : rhs.nodes.lookup slot = some tag)
    (found : birth (actionOf a b bit) slot l r = some (.front obj aux q)) :
    (a = .dupPos ∨ b = .dupNeg) ∧
    (if a == .dupPos then l else r).request = some q ∧
    (a = .dupPos ∧ b = .dupNeg → bit = false ∧ (slot = 2 ∨ slot = 3)) := by
  unfold birth at found
  dsimp only at found
  obtain ⟨_,guarded,found⟩ := Option.bind_eq_some_iff.mp found
  have side : a = .dupPos ∨ b = .dupNeg := by
    by_cases ha : a = .dupPos
    · exact .inl ha
    · by_cases hb : b = .dupNeg
      · exact .inr hb
      · simp [guard,actionOf,ha,hb] at guarded
  obtain ⟨moving,atMoving,found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> try contradiction
  obtain ⟨patch',native,found⟩ := Option.bind_eq_some_iff.mp found
  have rule : nativeRhs bit a b = some patch' := (action_rhs a b bit) ▸ native
  have eq := Option.some.inj (patch.symm.trans rule)
  subst patch'
  obtain ⟨way,routing,found⟩ := Option.bind_eq_some_iff.mp found
  cases way with
  | copy side =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp found
    cases eq
  | front atAux bs =>
    have all := front_table a b bit
    rw [patch] at all
    have check := List.all_eq_true.mp all (slot,tag) (lookup_mem node)
    dsimp only at check
    change route rhs (a == .dupPos) (if a == .dupPos then b else a) slot = _ at routing
    rw [routing] at check
    simp only [Option.all_some,Bool.and_eq_true,beq_iff_eq] at check
    obtain ⟨⟨first,second⟩,comm⟩ := check
    cases found
    have ordered : FrozenSocketOrigins.ordered moving bs = moving := by
      cases moving with | mk owner cut uses => cases uses; simp [FrozenSocketOrigins.ordered,first,second,Branches.get]
    refine ⟨side,?_,?_⟩
    · rw [ordered]; exact atMoving
    · rintro ⟨rfl,rfl⟩
      simpa using comm

private theorem no_positive_copy_table (a b : Tag) (bit : Bool) :
    (nativeRhs bit a b).all (fun rhs => rhs.nodes.all (fun (slot,tag) =>
      tag != .dupPos || (route rhs (a == .dupPos) (if a == .dupPos then b else a) slot).all
        (fun | .copy _ => false | .front _ _ => true))) = true := by
  cases a <;> cases b <;> cases bit <;> decide +kernel

private theorem splitter_negative (patch : nativeRhs bit a b = some rhs)
    (node : rhs.nodes.lookup slot = some tag) (fan : SoleFanAncestry.Fan tag)
    (found : birth (actionOf a b bit) slot l r = some (.object (.splitter q))) : tag = .dupNeg := by
  rcases fan with rfl | rfl
  · unfold birth at found
    dsimp only at found
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    split at found <;> try contradiction
    obtain ⟨rhs',native,found⟩ := Option.bind_eq_some_iff.mp found
    have rule : nativeRhs bit a b = some rhs' := (action_rhs a b bit) ▸ native
    have eq := Option.some.inj (patch.symm.trans rule)
    subst rhs'
    obtain ⟨way,routing,found⟩ := Option.bind_eq_some_iff.mp found
    cases way with
    | front => cases found
    | copy side =>
      have all := no_positive_copy_table a b bit
      rw [patch] at all
      have check := List.all_eq_true.mp all (slot,.dupPos) (lookup_mem node)
      change (route rhs (a == .dupPos) (if a == .dupPos then b else a) slot).all
        (fun | .copy _ => false | .front _ _ => true) = true at check
      change route rhs (a == .dupPos) (if a == .dupPos then b else a) slot = _ at routing
      rw [routing] at check
      cases check
  · rfl

private theorem copied_birth (outer inner : Request) (side : Bool) (parent : Origin)
    (moving : parent.request = some outer) :
    birth (actionOf .dupPos .dupNeg false) side.toNat parent (.object (.splitter inner)) =
      some (.object (.splitter {inner with owner := outer.through side inner.owner})) := by
  cases side <;>
    change (parent.request >>= fun outer => some (Origin.object (Object.splitter
      {inner with owner := outer.through _ inner.owner}))) = _ <;>
    rw [moving] <;> rfl


/-- Fold compatibility for the actual saved producer and residual history.
The sole input premise is a seed correspondence; no later arm equality is
assumed, and all subsequent branch order comes from the native RHS. -/
theorem history_request
    (seed : ∀ id tag tree origin d q, SoleFanAncestry.Fan tag →
      SocketCausality.extract g [] id tag = some tree → locate g tree = some origin →
      origin.request = some q → history base [] id = some d → q = d.physical)
    (shaped : NativeLog fs)
    (fan : SoleFanAncestry.Fan tag)
    (saved : SocketCausality.extract g fs id tag = some tree)
    (located : locate g tree = some origin) (rq : origin.request = some q)
    (request : history base fs id = some d) : q = d.physical := by
  induction fs generalizing id tag tree origin q d with
  | nil => exact seed _ _ _ _ _ _ fan saved located rq request
  | cons f fs ih =>
    have older : NativeLog fs := fun a h => shaped a (.tail _ h)
    by_cases old : id < f.before.nextId
    · obtain ⟨away,prior⟩ := SocketCausality.old_input old saved
      apply ih older fan prior located rq
      simpa only [history,advance,if_pos old,if_neg (not_or_intro away.1 away.2)] using request
    · obtain ⟨rhs,p,n,native,node,hp,hn,treeEq⟩ := SocketCausality.born old saved
      subst tree
      obtain ⟨pos,atPos,rest⟩ := Option.bind_eq_some_iff.mp located
      obtain ⟨neg,atNeg,found⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨a,b,bit,act⟩ := shaped f (.head _)
      have patch : nativeRhs bit a b = some rhs := by
        change nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative = some rhs at native
        rw [act] at native
        exact (action_rhs a b bit) ▸ native
      rw [act] at found hp hn
      cases origin with
      | object obj =>
        cases obj with
        | node => cases rq
        | splitter child =>
          cases rq
          have tagEq := splitter_negative patch node fan found
          subst tag
          obtain ⟨rfl,rfl,rfl,side,parent,slot,parentEq⟩ :=
            PublicCopiedSplitterGate.splitter_birth patch node found
          subst neg
          have pair : f.action.pairing = some false := by rw [act]; rfl
          simp only [history,advance,if_neg old,pair] at request
          obtain ⟨outer,left,rest⟩ := Option.bind_eq_some_iff.mp request
          obtain ⟨inner,right,newborn⟩ := Option.bind_eq_some_iff.mp rest
          have innerEq := ih older (.inr rfl) hn atNeg rfl right
          have nonfront := PublicCopiedSplitterGate.splitter_history older hn atNeg right
          have moving : ∃ q, pos.request = some q := by
            unfold birth at found
            obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
            obtain ⟨q,h,_⟩ := Option.bind_eq_some_iff.mp found
            exact ⟨q,h⟩
          obtain ⟨moving,atMoving⟩ := moving
          have outerEq := ih older (.inl rfl) hp atPos atMoving left
          rw [slot,copied_birth moving parent side pos atMoving] at found
          cases found
          rw [slot] at newborn
          have same : d = outer.copied inner side := by
            cases side <;> exact (Option.some.inj newborn).symm
          rw [same,innerEq,outerEq]
          simp only [Descriptor.copied,nonfront,Bool.false_eq_true,if_false]
          rfl
      | front obj aux moving =>
        cases rq
        obtain ⟨side,atMoving,columns⟩ := front_birth patch node found
        by_cases both : a = .dupPos ∧ b = .dupNeg
        · obtain ⟨bitEq,slot⟩ := columns both
          obtain ⟨rfl,rfl⟩ := both
          subst bit
          have pair : f.action.pairing = some false := by rw [act]; rfl
          simp only [history,advance,if_neg old,pair] at request
          obtain ⟨outer,left,rest⟩ := Option.bind_eq_some_iff.mp request
          obtain ⟨inner,_,newborn⟩ := Option.bind_eq_some_iff.mp rest
          have eq := ih older (.inl rfl) hp atPos atMoving left
          rcases slot with slot | slot <;> rw [slot] at newborn <;> cases newborn <;> exact eq
        · have pair : f.action.pairing = none := by
            rw [act]; simp [actionOf,show (a == .dupPos && b == .dupNeg) = false by simp_all]
          simp only [history,advance,if_neg old,pair] at request
          by_cases left : a = .dupPos
          · have fa : f.action.positive = .dupPos := by rw [act]; exact left
            rw [if_pos fa] at request
            obtain ⟨prior,atPrior,eq⟩ := Option.map_eq_some_iff.mp request
            cases eq
            exact (ih older (.inl left) hp atPos (by simpa [left] using atMoving) atPrior : _ = prior.physical)
          · have right := side.resolve_left left
            have fa : f.action.positive ≠ .dupPos := by rw [act]; exact left
            have fb : f.action.negative = .dupNeg := by rw [act]; exact right
            rw [if_neg fa,if_pos fb] at request
            obtain ⟨prior,atPrior,eq⟩ := Option.map_eq_some_iff.mp request
            cases eq
            exact (ih older (.inr right) hn atNeg (by simpa [left] using atMoving) atPrior : _ = prior.physical)

/-- At a resolved compiler seed, the old decoder and descriptor use the
same ordered compiler fork groups. The actual source read fixes the
placement recovery; no assumed source-site/ForkKey equality is used. -/
private theorem seed_request (input : Readback.graphInput? (graphOf g) = some t)
    (fan : SoleFanAncestry.Fan tag)
    (saved : SocketCausality.extract g [] id tag = some tree)
    (located : locate g tree = some origin) (rq : origin.request = some q)
    (request : history (SourceForkRequests.lookup (SourcePlacementRecovery.fromGraph g) t) [] id = some d) :
    q = d.physical := by
  obtain ⟨name,rfl,_,index⟩ := SocketCausality.base_input saved
  cases name with
  | lambda path =>
    rcases fan with rfl | rfl <;> simp [locate,index,guard,failure,Option.bind] at located
  | application path =>
    rcases fan with rfl | rfl <;> simp [locate,index,guard,failure,Option.bind] at located
  | fork owner divider =>
    have tagEq : tag = .dupNeg := by
      have h := located
      rw [locate,index] at h
      cases tag <;> simp_all [guard,failure,Option.bind]
    subst tag
    let A := SourcePlacementRecovery.fromGraph g
    have chk := index
    unfold SocketCausality.resolve at chk
    have yes := List.find?_some chk
    have ok := beq_iff_eq.mp yes
    change (do
      let _ ← Readback.graphInput? (graphOf g)
      let v ← (Readback.graphInput? (graphOf g)).bind (fun t => Compiler.CompiledForks.rootLookup A t id)
      return SocketCausality.Object.fork v.owner (← (GroupedRequestMachine.absoluteUses v true).head?)) =
        some (.fork owner divider) at ok
    rw [input] at ok
    change ((Compiler.CompiledForks.rootLookup A t id).bind fun v =>
      (GroupedRequestMachine.absoluteUses v true).head?.bind fun first =>
        some (SocketCausality.Object.fork v.owner first)) = some (.fork owner divider) at ok
    obtain ⟨v,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨first,head,last⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rfl,rfl⟩ := SocketCausality.Object.fork.inj (Option.some.inj last)
    have groups (i : Bool) : SocketCausality.groups g (.input (.fork v.owner first)) i =
        some (GroupedRequestMachine.absoluteUses v i) := by
      change (do
        let (n,_) ← SocketCausality.resolve g (.fork v.owner first)
        let d' ← (Readback.graphInput? (graphOf g)).bind (fun t => Compiler.CompiledForks.rootLookup A t n)
        return GroupedRequestMachine.absoluteUses d' i) = _
      simp [index,input,hit]
    have physical : GroupedRequestMachine.rootRequest A t id = some q := by
      simp only [locate,index,guard,
        SubdividedSourcePorts.original,groups] at located
      cases located
      cases rq
      cases ls : v.right.uses with
      | nil => simp [GroupedRequestMachine.absoluteUses,ls] at head
      | cons x xs =>
        have eq : v.owner ++ .body :: x.1 = first := by
          simpa [GroupedRequestMachine.absoluteUses,ls] using head
        simp [GroupedRequestMachine.rootRequest,hit,ls,eq]
    rw [SourceForkRequests.physical_request] at physical
    obtain ⟨base,atBase,eq⟩ := Option.map_eq_some_iff.mp request
    have phys : q = SourceForkRequests.toPhysical base := by
      rw [atBase] at physical
      exact (Option.some.inj physical).symm
    cases eq
    exact phys

/-- Actual retained native fan plus successful original source decoding:
the entire ordered request, including both use lists and dynamic owner,
is the physical descriptor recovered from that same compiled history. -/
theorem retained_request (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (live : (id,tag) ∈ r.net.nodes) (fan : SoleFanAncestry.Fan tag)
    (saved : SocketCausality.atNode r id tag = some tree)
    (located : locate r.initialNet tree = some origin) (rq : origin.request = some q) :
    ∃ d, ResidualRequests.requestAt r id = some d ∧ q = d.physical := by
  obtain ⟨_,_,d,_,_,request,_⟩ := NativeRetainedFanNames.resident closed pre live fan
  refine ⟨d,request,?_⟩
  have input : Readback.graphInput? (graphOf r.initialNet) = some t := RefState.source_of_steps closed pre
  apply history_request (g := r.initialNet) (base := SourceForkRequests.lookup (SourcePlacementRecovery.fromGraph r.initialNet) t)
    (fun _ _ _ _ _ _ => seed_request input) (PublicCopiedSplitterGate.compiled_log pre) fan saved located rq
  simpa only [ResidualRequests.requestAt,SourcePlacementRecovery.fork?,RefState.source_of_steps closed pre,
    Option.bind_some,SourcePlacementRecovery.placement,SourceForkRequests.lookup] using request

/-- The folded retained key has a deterministic descriptor interpretation.
This compares its physical request, not its full producer tree. -/
theorem key_request (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (live : (id,tag) ∈ r.net.nodes) (fan : SoleFanAncestry.Fan tag)
    (saved : SocketCausality.atNode r id tag = some tree)
    (located : locate r.initialNet tree = some origin) (rq : origin.request = some q) :
    (NativeRetainedFanNames.key r id tag).bind (fun name =>
      (name.request (SourcePlacementRecovery.placement r) t).map Descriptor.physical) = some q := by
  obtain ⟨d,request,rfl⟩ := retained_request closed pre live fan saved located rq
  obtain ⟨tr,name,e,vertex,decoded,actual,meaning⟩ :=
    LampingReadbackConstruction.live_level closed pre live fan
  cases Option.some.inj (request.symm.trans actual)
  have key : NativeRetainedFanNames.key r id tag = some name := by
    simp only [NativeRetainedFanNames.key,NativeRetainedFanNames.record,
      RefState.source_of_steps closed pre,Option.bind_some,vertex,decoded,Option.map_some]
  rw [key]
  simp only [Option.bind_some]
  obtain ⟨base,atBase,eq⟩ := Option.map_eq_some_iff.mp meaning
  rw [atBase]
  have physical := congrArg Descriptor.physical eq
  exact congrArg some physical

/-- Equal actual folded keys force equal ordered physical requests, even
though no equality of full producer trees is asserted or needed. -/
theorem same_key_requests (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (lp : (ip,Tag.dupPos) ∈ r.net.nodes) (ln : (jn,Tag.dupNeg) ∈ r.net.nodes)
    (sp : SocketCausality.atNode r ip .dupPos = some pt)
    (sn : SocketCausality.atNode r jn .dupNeg = some nt)
    (op : locate r.initialNet pt = some pos) (on : locate r.initialNet nt = some neg)
    (rp : pos.request = some p) (rn : neg.request = some q)
    (same : NativeRetainedFanNames.key r ip .dupPos = NativeRetainedFanNames.key r jn .dupNeg) : p = q := by
  have left := key_request closed pre lp (.inl rfl) sp op rp
  have right := key_request closed pre ln (.inr rfl) sn on rn
  rw [same] at left
  exact Option.some.inj (left.symm.trans right)

private theorem positive_arms (decoded : NativeBinderSocketRead.positive origin = some (bs,scope)) :
    ∃ q h, origin.request = some q ∧ ∀ i, bs.get i = (q.through i h).marks := by
  cases origin with
  | object => cases decoded
  | front obj aux q => cases obj with
    | node tag h =>
      cases tag <;> try cases decoded
      cases aux with
      | zero => cases decoded; exact ⟨q,h,rfl,fun i => by cases i <;> rfl⟩
      | succ => cases decoded
    | splitter f =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp decoded
      cases eq
      exact ⟨q,f.owner,rfl,fun i => by cases i <;> rfl⟩

private theorem negative_arms
    (decoded : NativeBinderSocketRead.negative t (.front (.node .lapp h) aux q) = some vars) :
    ∀ j, vars.get j = ((q.through j h).marks.map fun x =>
      (⟨x.origin ++ [if aux == 0 then .arg else .fn],x.copies⟩ : Development.Mark)) := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  intro j; cases j <;> rfl

/-- A selected original native-direct COMM table at an actual negative
LAPP front yields four real source bindings indexed by the two *actual*
physical descriptors. No ordering or descriptor agreement is a premise.
This is a necessary source constraint, not yet a COMM preservation gate. -/
theorem native_physical_cells (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (lp : (ip,Tag.dupPos) ∈ r.net.nodes) (ln : (jn,Tag.dupNeg) ∈ r.net.nodes)
    (sp : SocketCausality.atNode r ip .dupPos = some k.1)
    (sn : SocketCausality.atNode r jn .dupNeg = some k.2)
    (front : (ResidualRequests.requestAt r jn).map (·.front) = some true)
    (report : NativeBinderSocketRead.computed t r.initialNet k xs w)
    (select : BindingChoice.select w = some false) :
    ∃ dp dn bh vh aux, ∃ st : VariableHistorySearch.State,
      ResidualRequests.requestAt r ip = some dp ∧ ResidualRequests.requestAt r jn = some dn ∧
      aux < 2 ∧ VariableHistorySearch.Valid t xs st ∧
      (NativeRetainedFanNames.key r ip .dupPos = NativeRetainedFanNames.key r jn .dupNeg →
        dp.physical = dn.physical) ∧
      ∀ i j, ∃ b ∈ (dp.physical.through i bh).marks,
        ∃ x ∈ ((dn.physical.through j vh).marks.map fun z =>
          (⟨z.origin ++ [if aux == 0 then .arg else .fn],z.copies⟩ : Development.Mark)),
          VariablePortReference.owner st.term x = some b := by
  obtain ⟨_,a,st,decoded,geometry,valid,_,_,cells⟩ :=
    PublicFrontReportBoundary.native_witness closed pre ln sn front report select
  obtain ⟨vh,aux,q,atNeg,small,negative⟩ := geometry
  have decode := decoded
  obtain ⟨pos,atPos,rest⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨⟨bs,scope⟩,positive,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨vars,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨p,bh,rp,rows⟩ := positive_arms positive
  obtain ⟨dp,hp,ep⟩ := retained_request closed pre lp (.inl rfl) sp atPos rp
  obtain ⟨dn,hn,en⟩ := retained_request closed pre ln (.inr rfl) sn atNeg rfl
  refine ⟨dp,dn,bh,vh,aux,st,hp,hn,small,valid,?_,?_⟩
  · intro same
    exact ep.symm.trans ((same_key_requests closed pre lp ln sp sn atPos atNeg rp rfl same).trans en)
  · intro i j
    obtain ⟨b,hb,x,hx,_,owner⟩ := cells i j
    refine ⟨b,?_,x,?_,owner⟩
    · simpa only [rows,ep] using hb
    · simpa only [negative_arms negative,en] using hx

private theorem before_separator {a b : Source.Addr} {x y : List (Option Branch)}
    (p : a.map some ++ none :: x <+: b.map some ++ none :: y) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons e a ih =>
    cases b with
    | nil => simp at p
    | cons d b =>
      simp only [List.map_cons,List.cons_append,List.cons_prefix_cons,Option.some.injEq] at p
      rw [p.1,ih p.2]

private theorem pieces_start (xs : List Source.Addr) (a : Source.Addr) :
    ∃ tail, MarkedScopeOrder.pieces (xs ++ [a]) = none :: tail := by
  cases xs <;> simp [MarkedScopeOrder.pieces]

/-- Every completed copy coordinate shared in length by a binder and its
variable agrees along a marked lexical ancestor path. This is not a runtime
stack assumption, and the coordinate need not be the first one. -/
theorem owner_coordinate {k : Nat} (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some s)
    (bound : VariablePortReference.owner s v = some b)
    (left : b.copies[k]? = some u) (right : v.copies[k]? = some z) : u = z := by
  obtain ⟨vp,bp,hv,hb,lex⟩ := (VariablePortReference.owner_iff ran).mp bound
  obtain ⟨_,child,under,_,_⟩ := LexicalSubterm.binder_iff.mp lex
  have pref := (MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable
    (FiniteSourceHistory.reach_of_run ran)) hb hv).mpr
      (show bp <+: vp from ⟨.body :: child,under.symm⟩)
  change MarkedScopeOrder.pieces (b.copies ++ [b.origin]) <+:
    MarkedScopeOrder.pieces (v.copies ++ [v.origin]) at pref
  have compare (k : Nat) (as_ bs_ : List Source.Addr) (a b : Source.Addr)
      (pref : MarkedScopeOrder.pieces (as_ ++ [a]) <+: MarkedScopeOrder.pieces (bs_ ++ [b]))
      (left : as_[k]? = some u) (right : bs_[k]? = some z) : u = z := by
    induction k generalizing as_ bs_ with
    | zero =>
      cases as_ with
      | nil => cases left
      | cons x as_ =>
        cases bs_ with
        | nil => cases right
        | cons y bs_ =>
          cases left; cases right
          obtain ⟨l,hl⟩ := pieces_start as_ a
          obtain ⟨r,hr⟩ := pieces_start bs_ b
          change none :: (u.map some ++ MarkedScopeOrder.pieces (as_ ++ [a])) <+:
            none :: (z.map some ++ MarkedScopeOrder.pieces (bs_ ++ [b])) at pref
          rw [hl,hr] at pref
          exact before_separator (List.cons_prefix_cons.mp pref).2
    | succ k ih =>
      cases as_ with
      | nil => cases left
      | cons x as_ =>
        cases bs_ with
        | nil => cases right
        | cons y bs_ =>
          obtain ⟨l,hl⟩ := pieces_start as_ a
          obtain ⟨r,hr⟩ := pieces_start bs_ b
          change none :: (x.map some ++ MarkedScopeOrder.pieces (as_ ++ [a])) <+:
            none :: (y.map some ++ MarkedScopeOrder.pieces (bs_ ++ [b])) at pref
          have same : x = y := before_separator (by
            simpa only [hl,hr,List.cons_prefix_cons,true_and] using pref)
          subst y
          have tail : MarkedScopeOrder.pieces (as_ ++ [a]) <+: MarkedScopeOrder.pieces (bs_ ++ [b]) := by
            simpa only [List.cons_prefix_cons,true_and,List.prefix_append_right_inj] using pref
          exact ih as_ bs_ tail left right
  exact compare k b.copies v.copies b.origin v.origin pref left right

/-- Opposite physical source arms cannot bind across a legal source
history, even with different passive objects and arbitrarily deep owners.
The LAPP child changes only the origin address, not the copy coordinates. -/
theorem no_cross_owner (valid : ResidualRequests.Valid t d)
    (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some s)
    (lb : b ∈ (d.physical.through false bh).marks)
    (rv : v ∈ ((d.physical.through true vh).marks.map fun z =>
      (⟨z.origin ++ suffix,z.copies⟩ : Development.Mark))) :
    VariablePortReference.owner s v ≠ some b := by
  intro bound
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp rv
  obtain ⟨o,ho,u,hu,y,_,eq⟩ := (ResidualRequests.mem_copy ..).mp lb
  obtain ⟨p,hp,z,hz,y',_,eq'⟩ := (ResidualRequests.mem_copy ..).mp hx
  have left : b.copies[ResidualRequests.depth d.owner]? = some u := by
    rw [← eq]
    exact ResidualRequests.inserted_use o ho u y
  have right : x.copies[ResidualRequests.depth d.owner]? = some z := by
    rw [← eq']
    exact ResidualRequests.inserted_use p hp z y'
  have same := owner_coordinate ran bound left right
  exact valid.lexical.separate u hu (same.symm ▸ hz)

/-- The original native-direct front report itself forces distinct actual
keys. No Gate or equal-readback premise is used. Other report families
and negative LAM fronts are deliberately outside this theorem. -/
theorem native_distinct (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (lp : (ip,Tag.dupPos) ∈ r.net.nodes) (ln : (jn,Tag.dupNeg) ∈ r.net.nodes)
    (sp : SocketCausality.atNode r ip .dupPos = some k.1)
    (sn : SocketCausality.atNode r jn .dupNeg = some k.2)
    (front : (ResidualRequests.requestAt r jn).map (·.front) = some true)
    (report : NativeBinderSocketRead.computed t r.initialNet k xs w)
    (select : BindingChoice.select w = some false) :
    NativeRetainedFanNames.key r ip .dupPos ≠ NativeRetainedFanNames.key r jn .dupNeg := by
  intro same
  obtain ⟨dp,dn,bh,vh,aux,st,hp,_,_,valid,agree,cells⟩ :=
    native_physical_cells closed pre lp ln sp sn front report select
  have aligned := agree same
  obtain ⟨b,hb,x,hx,bound⟩ := cells false true
  rw [← aligned] at hx
  exact no_cross_owner (ResidualRequests.requestAt_valid closed pre hp) valid.ran hb hx bound

open SourceTableSemantics (Fires)
open PublicOriginalForkCommGate (reader)

/-- At an actually permitted original public contact, a selected original
native-direct report supplies the semantic gate. ANN is excluded by the
original confirmation union, and the front case uses native_distinct. -/
theorem public_native_gate (closed : t.Closed)
    (pre : Schedule.Trace (Fires reader t) fs (refInit A t) r)
    (edge : Fires reader t r f u)
    (positive : f.action.positive = .dupPos) (negative : f.action.negative = .dupNeg)
    (named : ProducerBindingTransport.key r f.positiveId f.negativeId = some k)
    (report : NativeBinderSocketRead.computed t r.initialNet k xs w)
    (select : BindingChoice.select w = some false) : NativeFanPublicTrace.Gate r f := by
  have raw : GeneralPortReference.raw t r.initialNet k xs w :=
    PublicFrontReportBoundary.raw_partition.mpr (.inl report)
  have cross := PositiveReportSupport.comm_off ⟨xs,w,raw,select⟩
  have comm := PublicOriginalForkCommGate.comm_of_raw_cross edge positive negative named cross
  obtain ⟨o,prior,fire⟩ := NativeFanPublicTrace.replay_edge pre edge
  have active : ActiveAt nativeSignature r.net f.positiveId f.negativeId .dupPos .dupNeg := by
    have active : ActiveAt nativeSignature r.net f.positiveId f.negativeId
        f.action.positive f.action.negative := by cases fire; assumption
    simpa only [positive,negative] using active
  refine .inr ⟨comm,?_⟩
  intro front
  exact native_distinct closed prior.steps active.2.1 active.2.2.1
    (ProducerBindingTransport.key_iff.mp named).1 (ProducerBindingTransport.key_iff.mp named).2
    front report select

/-- Whole-root finite keyed readback for the original native-direct public
COMM class, including inspected front=true LAPP consumers. Neither the
chosen bit nor the desired post-read is assumed from an oracle. -/
theorem public_native_root_equiv (closed : t.Closed)
    (pre : Schedule.Trace (Fires reader t) fs (refInit A t) r)
    (edge : Fires reader t r f u)
    (positive : f.action.positive = .dupPos) (negative : f.action.negative = .dupNeg)
    (named : ProducerBindingTransport.key r f.positiveId f.negativeId = some k)
    (report : NativeBinderSocketRead.computed t r.initialNet k xs w)
    (select : BindingChoice.select w = some false)
    (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    NativeCommReachableRoot.Reads r ctx term ↔ NativeCommReachableRoot.Reads u ctx term :=
  NativeFanPublicTrace.root_equiv_step closed pre
    ⟨edge,public_native_gate closed pre edge positive negative named report select⟩ ctx

end S8S10.PortOrigin.LappPhysicalRequest
