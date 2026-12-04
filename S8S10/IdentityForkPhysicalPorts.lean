import S8S10.IdentityForkRecognition
import S8S10.IdentityForkSourceTable
import S8S10.LambdaSiblingDecision
import S8S10.GroupedKeyedObservation

namespace S8S10.PortOrigin.IdentityForkPhysicalPorts

open GroupedRequestMachine (absoluteUses rootRequest)
open GroupedRequestOrigins (History Label Request)
open FrontCopyReplay (records)
open Schedule (Steps Trace)
open Compiler.CompiledForks (Origin)

private theorem lookup_mem {xs : List (α × β)} [BEq α] [LawfulBEq α]
    (h : xs.lookup i = some a) : (i,a) ∈ xs := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem location_tag {g : Net Tag} {site path : Source.Addr}
    (mem : (Location.lambda i,site) ∈ syntaxLocations g path sink t) :
    g.nodes.lookup i = some .lam := by
  induction t generalizing path sink with
  | var => simp [syntaxLocations] at mem
  | lam body ih =>
    simp only [syntaxLocations] at mem
    split at mem <;> try contradiction
    split at mem <;> try contradiction
    rcases List.mem_cons.mp mem with eq | rest
    · cases eq
      simpa using (by assumption : (g.nodes.lookup i == some .lam) = true)
    · exact ih rest
  | app fn arg fIH aIH =>
    simp only [syntaxLocations] at mem
    split at mem <;> try contradiction
    split at mem <;> try contradiction
    rcases List.mem_cons.mp mem with eq | rest
    · cases eq
    · exact (List.mem_append.mp rest).elim fIH aIH

private theorem lookup_filtered (ns : List (Nat × α)) (emit : Nat → α → Option β)
    (hit : ns.lookup i = some tag) (label : emit i tag = some value) :
    (ns.filterMap (fun (n,t) => (emit n t).map (n,·))).lookup i = some value := by
  induction ns with
  | nil => contradiction
  | cons h ns ih =>
    obtain ⟨j,t⟩ := h
    by_cases eq : i = j
    · subst j
      obtain rfl := Option.some.inj ((List.lookup_cons_self ..).symm.trans hit)
      simp [label]
    · have skip := beq_eq_false_iff_ne.mpr eq
      have rest := ih (by simpa [List.lookup_cons,skip] using hit)
      cases hx : emit j t <;> simp [hx,List.lookup_cons,skip,rest]

theorem seed_lam (location :
    (syntaxLocations (compileRoot A t) [] (.port 0 0) t).lookup (.lambda i) = some object) :
    (i,Tag.lam) ∈ (compileRoot A t).nodes ∧
    GroupedRequestMachine.seed A t i .lam = some (.syntax (.source object)) := by
  have tag := location_tag (lookup_mem location)
  refine ⟨lookup_mem tag,?_⟩
  let I := LocalRequestImplementation.input A t
  have label : (Lineage.inputLabels I).lookup i = some (.syntax ⟨object,[]⟩) := by
    apply lookup_filtered _ _ tag
    change ((syntaxLocations (compileRoot A t) [] (.port 0 0) t).lookup (.lambda i)).map _ = _
    simp [location]
  dsimp only [I] at label
  simp [GroupedRequestMachine.seed,label]

theorem records_next (edge : RefFire o r f u) :
    records u = FrontCopyReplay.advance (records r) f := by
  have base : FrontCopySeed.seed u = FrontCopySeed.seed r :=
    FrontCopySeed.seed_congr (RefState.initialNet_steps (Schedule.Steps.cons ⟨f,edge⟩ .nil))
  cases edge
  simp only [records,base,FrontCopyReplay.history]

theorem retained {id : Nat} (trace : Trace (RefFire o) fs s r)
    (live : (id,tag) ∈ s.net.nodes) (away : ∀ f ∈ fs, id ≠ f.positiveId ∧ id ≠ f.negativeId) :
    (id,tag) ∈ r.net.nodes ∧ records r id tag = records s id tag := by
  induction trace with
  | nil => exact ⟨live,rfl⟩
  | @cons u f mid fs r edge _ ih =>
    obtain ⟨left,right⟩ := away f (by simp)
    have next := records_next edge
    cases edge with
    | fire _ _ =>
      obtain ⟨kept,same⟩ := ih (contract_retains_node live left right)
        (fun e he => away e (.tail _ he))
      rw [next] at same
      simp only [frameOf] at left right
      exact ⟨kept,by simpa [FrontCopyReplay.advance,frameOf,Net.lt_nextId_of_mem live,left,right] using same⟩

private theorem front_ports {q : Request} {d : Origin} (owner : q.owner = .source d.owner)
    (groups : ∀ i, q.uses.get i = absoluteUses d i) (object : Source.Addr) (i : Bool) (side : LamSide) :
    Label.ports (some (.front q (some (.source object,side)))) i =
      some ((absoluteUses d i).map (IdentityGroupObservation.port object side)) := by
  change some ((History.copy q.owner (q.uses.get i) (.source object)).appliedPorts side) = _
  rw [owner,groups]
  simp [History.appliedPorts,History.marks]
  induction absoluteUses d i with
  | nil => rfl
  | cons x xs ih => simp [ih,IdentityGroupObservation.port]

/-- The four physical entries read the actual binder and body front records
    after the recognized delay. Each entry is the complete ordered list of
    lexical wires at that source cut. -/
theorem table_eq (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : IdentityForkRecognition.locate r p n = some (cut,d)) :
    GroupedPhysicalObservation.table (FrontCopyReplay.decode r) t (IdentityForkSourceTable.windows cut d) p n =
      IdentityForkSourceTable.defaultTable r cut d := by
  obtain ⟨fs,f,delay,s,u,start,spread,tail,lam,dup,rfl,rfl,fronts,parents,_,loc,fork,owner,redex⟩ :=
    IdentityForkRecognition.located closed pre hit
  have lexical := IdentityForkSourceTable.table_eq closed pre
    (IdentityForkSourceTable.default_extract closed pre fork owner redex)
  rw [IdentityForkSourceTable.defaultTable,lexical]
  obtain ⟨lamMem,lamSeed⟩ := seed_lam loc
  have fanMem := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,fork⟩)
  obtain ⟨q,req⟩ := Option.isSome_iff_exists.mp ((GroupedRequestMachine.rootRequest_domain ..).mpr fanMem)
  obtain ⟨origin,h,qo,_,uses⟩ := GroupedRequestMachine.rootRequest_lexical req
  cases Option.some.inj (h.symm.trans fork)
  have startSeed : records (refInit A t) = GroupedRequestMachine.seed A t := by
    rw [records,FrontCopySeed.seed_eq (r := refInit A t) rfl closed]
    rfl
  have obj := (retained start lamMem (fun e mem => ⟨(parents e mem).1,(parents e mem).2.1⟩)).2
  have fan := (retained start fanMem (fun e mem => (parents e mem).2.2)).2
  rw [startSeed,lamSeed] at obj
  rw [startSeed] at fan
  have fanRec : records s f.negativeId .dupNeg = some (.fork q) := by
    simpa [GroupedRequestMachine.seed,req] using fan
  have resultWF := reference_wellFormed pre (compileRoot_wellFormed A t closed)
  have ids : ((FrontCopyReplay.decode r).nodes.map Prod.fst).Nodup := by
    simpa [FrontCopyReplay.decode,GroupedRequestMachine.decorate,List.map_map,Function.comp_def] using
      ReachableNodeIds.of_wellFormed resultWF
  have update := records_next spread
  cases spread with
  | @fire i j a b rhs live patch =>
    change a = .lam at lam
    change b = .dupNeg at dup
    subst a
    subst b
    cases Option.some.inj ((IdentityNativeMeeting.native_patch _).symm.trans patch)
    simp only [frameOf] at obj fanRec
    let object := cut ++ [.arg]
    let objRecord := some (Label.syntax (.source object))
    have resident (slot : Nat) (tag : Tag) (side : LamSide)
        (member : (slot,tag) ∈ IdentityNativeMeeting.nativePatch.nodes)
        (born : GroupedRequestOrigins.localNewborn .lam .dupNeg objRecord (some (.fork q))
          IdentityNativeMeeting.nativePatch slot = some (.front q (some (.source object,side))))
        (away : ∀ e ∈ delay, s.net.nextId+slot ≠ e.positiveId ∧ s.net.nextId+slot ≠ e.negativeId) :
        (FrontCopyReplay.decode r).nodes.lookup (s.net.nextId+slot) =
          some (.core tag (some (.front q (some (.source object,side))))) := by
      obtain ⟨mem,same⟩ := retained tail
        (List.mem_append_right _ (List.mem_map.mpr ⟨(slot,tag),member,rfl⟩)) away
      apply (GroupedKeyedObservation.lookup_spec ids).mpr
      apply List.mem_map.mpr
      refine ⟨_,mem,?_⟩
      apply congrArg (fun rec => (s.net.nextId+slot,Cell.core tag rec))
      rw [same,update]
      have fresh : ¬ s.net.nextId+slot < s.net.nextId := by omega
      simpa [FrontCopyReplay.advance,frameOf,actionOf,fresh,FrontCopyMachine.newborn,
        obj,fanRec,IdentityNativeMeeting.native_patch,objRecord,object] using born
    have labels := IdentityNativeMeeting.front_labels (fan := some (.fork q)) (q := q) rfl objRecord
    have pos := resident 2 .dupPos .binder (by decide) labels.1
      (fun e mem => ⟨(fronts e mem).1,(fronts e mem).2.1⟩)
    have neg := resident 3 .dupNeg .body (by decide) labels.2 (fun e mem => (fronts e mem).2.2)
    funext x y
    unfold GroupedPhysicalObservation.table
    simp only [frameOf,pos,neg]
    change (do
      let ps ← Label.ports (some (.front q (some (.source object,.binder)))) x
      let ns ← Label.ports (some (.front q (some (.source object,.body)))) y
      SourceWindowBinding.readGroups t (IdentityForkSourceTable.windows cut d) ps ns) = _
    rw [front_ports qo (fun z => (uses z).1),front_ports qo (fun z => (uses z).1)]
    rfl

/-- Compare the physical sockets directly to the marks at the actual source
    event, including when the intact redex moved to a different address. -/
theorem relocated_table (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : IdentityForkRecognition.locate r p n = some (cut,d))
    (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial t) moves = some late)
    (intact : RepeatedLocalHistory.subtree late actual =
      RepeatedLocalHistory.subtree (FiniteSourceHistory.initial t) cut) :
    GroupedPhysicalObservation.table (FrontCopyReplay.decode r) t (IdentityForkSourceTable.windows cut d) p n =
      IdentityForkSourceTable.table r cut d (moves ++ [actual]) (IdentityForkSourceTable.refs actual d moves.length) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fork,owner,redex⟩ := IdentityForkRecognition.located closed pre hit
  exact (table_eq closed pre hit).trans
    (IdentityForkSourceTable.relocated_eq_default closed pre pre fork owner redex legal intact).symm

end S8S10.PortOrigin.IdentityForkPhysicalPorts
