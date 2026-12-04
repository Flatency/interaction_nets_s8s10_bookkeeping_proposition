import S8S10.LampingResidualOrigins
import S8S10.LampingSourceCopies
import S8S10.LexicalWireMarks
import Lamping.Lambda.ActualNodeLabelAncestry
import Lamping.Lambda.BetaIncidencePreimages
import Lamping.Lambda.BetaPreimageErasure

namespace S8S10.PortOrigin.LampingWirePreimages

open Lamping Lambda.Labelled
open LampingProjection (encode address direction)
open Development (Marked)
open FiniteSourceHistory (initial run)
open LampingResidualOrigins (originAt labelled wire atom)

/-- A lexical incidence in the labelled reduct. Both ends are syntax
    occurrences, even if several lambdas have the same source label. -/
def Binds (lab : LTerm) (v b : Lambda.Path) : Prop :=
  ∃ a c body q, lab.subterm v = some (.var a (Lambda.binderDepth q)) ∧
    lab.subterm b = some (.lam c body) ∧ v = b ++ .body :: q

theorem step_binds (step : StepAt site src dst)
    (redex : src.subterm site = some (.app β (.lam α body) arg))
    (leaf : BetaNodePreimage body arg site v oldV) (binder : BetaNodePreimage body arg site b oldB)
    (bound : Binds dst v b) : Binds src oldV oldB := by
  obtain ⟨a,c,inner,q,atV,atB,split⟩ := bound
  obtain ⟨oldB',c',inner',oldLam,jump,origin⟩ :=
    step.beta_variable_preimage_prefix redex leaf atB atV split
  cases origin.unique binder
  let parent : SyntaxIncidence.ProperPosition src := ⟨oldB,.inr ⟨_,_,oldLam⟩⟩
  have target := jump.target_of_no_edges rfl (vertex := some parent) (.inl rfl)
  rcases target with same | ⟨a',k,c'',body',rest,hv,hb,path,depth⟩
  · obtain ⟨old,found,tag⟩ := step.preimage_node_constructor redex leaf atV
    change oldV = oldB at same
    rw [same,oldLam] at found
    cases found
    contradiction
  · exact ⟨a',c'',body',rest,depth ▸ hv,hb,path⟩

/-- Pull back both ends separately through arbitrary nested, copying or
    erasing steps. A binding that survives pulls back to a binding. -/
theorem history_binds {src dst : LTerm} {h : History ps src dst}
    (leaf : BetaNodeHistoryPreimage h v oldV) (binder : BetaNodeHistoryPreimage h b oldB)
    (bound : Binds dst v b) : Binds src oldV oldB := by
  induction leaf generalizing b oldB with
  | nil => cases binder; exact bound
  | @one _ _ _ mid _ _ _ _ _ _ _ _ step _ redex origin _ ih =>
    cases binder with
    | @one _ _ _ mid' _ _ _ _ _ _ _ _ other _ redex' origin' tail' =>
      cases step.deterministic other
      cases Option.some.inj (redex.symm.trans redex')
      exact step_binds step redex origin origin' (ih tail' bound)

private theorem back (p : Source.Addr) : address (p.map direction) = p := by
  induction p with
  | nil => rfl
  | cons d p ih => cases d <;> exact congrArg (_ :: ·) ih

private theorem forth (p : Lambda.Path) : (address p).map direction = p := by
  induction p with
  | nil => rfl
  | cons d p ih => cases d <;> exact congrArg (_ :: ·) ih

private theorem depth (p : Source.Addr) : Lambda.binderDepth (p.map direction) = p.count .body := by
  induction p with
  | nil => rfl
  | cons d p ih => cases d <;> simp [direction,Lambda.binderDepth,ih]

private theorem lookup {lab : LTerm} (erase : lab.erase = encode t) (p : Source.Addr) :
    (lab.subterm (p.map direction)).map LTerm.erase = (Source.subtermAt t p).map encode := by
  rw [LTerm.erase_subterm,erase,LampingProjection.lookup]

theorem binds_iff (erase : lab.erase = encode t) :
    Binds lab (v.map direction) (b.map direction) ↔ Source.binderAt t v = some b := by
  constructor
  · rintro ⟨_,_,_,q,leaf,_,split⟩
    have atV := (lookup erase v).symm
    rw [leaf,Option.map_some] at atV
    obtain ⟨node,atNode,shape⟩ := Option.map_eq_some_iff.mp atV
    cases node <;> simp_all only [encode,LTerm.erase,reduceCtorEq,Lambda.Term.var.injEq]
    apply (LampingProjection.variable_owner atNode).mpr
    have append : address (b.map direction ++ .body :: q) = b ++ .body :: address q := by
      change (b.map direction ++ .body :: q).map LampingProjection.branch = _
      rw [List.map_append]; change address (b.map direction) ++ _ = _; rw [back]; rfl
    exact ⟨address q,(back v).symm.trans ((congrArg address split).trans append),
      by rw [← depth,forth]⟩
  · intro bound
    obtain ⟨body,q,split,lam,use⟩ := LexicalSubterm.binder_iff.mp bound
    have atV : Source.subtermAt t v = some (.var (q.count .body)) := by
      rw [split,LampingProjection.descend lam]; exact use
    obtain ⟨var,label,e⟩ := Option.map_eq_some_iff.mp ((lookup erase v).trans (by rw [atV]; rfl))
    obtain ⟨lam',picked,eq⟩ := Option.map_eq_some_iff.mp ((lookup erase b).trans (by rw [lam]; rfl))
    cases var <;> cases lam' <;> simp only [LTerm.erase,encode,reduceCtorEq,Lambda.Term.var.injEq,Lambda.Term.lam.injEq] at e eq
    exact ⟨_,_,_,q.map direction,by simpa [depth,e] using label,picked,by simp [split,List.map_append,direction]⟩

/-- Replaying the same beta addresses from different labels preserves
    the actual occurrence preimages. Neither set of labels need be INIT. -/
theorem reannotate {src dst : LTerm} {hist : History ps src dst}
    (old : BetaNodeHistoryPreimage hist v b) {otherSrc otherDst : LTerm}
    (other : History ps otherSrc otherDst) (same : src.erase = otherSrc.erase) :
    BetaNodeHistoryPreimage other v b := by
  induction old generalizing otherSrc otherDst with
  | nil => cases other; exact .nil _ _
  | @one site _ src mid _ body arg _ _ _ _ _ step _ redex origin _ ih =>
    cases other with
    | cons head tail =>
      obtain ⟨_,_,body',arg',redex',_⟩ := head.head_lookups
      have shapes : body.erase = body'.erase ∧ arg.erase = arg'.erase := by
        simpa only [← LTerm.erase_subterm,redex,redex',Option.map_some,LTerm.erase,Option.some.injEq,
          Lambda.Term.app.injEq,Lambda.Term.lam.injEq] using congrArg (fun t => Lambda.subtermAt t site) same
      exact .one (step := head) redex' (origin.reannotate shapes.1 shapes.2)
        (ih tail ((same ▸ step.betaAt).unique head.betaAt))

private theorem seed_erase (t : Term) : (labelled (initial t)).erase = encode t := by
  rw [LampingResidualOrigins.labelled_erase,FiniteSourceHistory.initial_erase]

/-- Equality with the coordinate returned by the marked replay, for
    any annotation of that same history. This includes INIT projections
    extracted from physical Lamping traces. -/
theorem coordinate (hist : History ps src dst) (start : src.erase = encode t)
    (ran : run (initial t) (ps.map address) = some image)
    (cur : dst.subterm p = some node) (trace : BetaNodeHistoryPreimage hist p q) :
    originAt image (address p) = some (address q) := by
  obtain ⟨lab,copy,endAt⟩ := lift_history hist.betaHistory (labelled (initial t)) ((seed_erase t).trans start.symm)
  have lifted := reannotate trace copy (start.trans (seed_erase t).symm)
  have bare : Lambda.subtermAt lab.erase p = some node.erase := by
    rw [endAt,← LTerm.erase_subterm,cur]; rfl
  rw [← LTerm.erase_subterm] at bare
  obtain ⟨here,atHere,_⟩ := Option.map_eq_some_iff.mp bare
  obtain ⟨before,atOld,last,_⟩ := lifted.lastAtom_constructor atHere
  have initialAt := lookup (seed_erase t) (address q)
  rw [forth,atOld,Option.map_some] at initialAt
  obtain ⟨s,found,_⟩ := Option.map_eq_some_iff.mp initialAt.symm
  have newAtom := LampingResidualOrigins.history_atoms copy ran (address p)
  have oldAtom := LampingResidualOrigins.history_atoms (History.nil (labelled (initial t))) rfl (address q)
  rw [forth,atHere] at newAtom
  rw [forth,atOld,LampingResidualOrigins.initial_origin found] at oldAtom
  have atoms : (originAt image (address p)).map atom = some (atom (address q)) :=
    newAtom.symm.trans (last.trans oldAtom)
  obtain ⟨old,found,eq⟩ := Option.map_eq_some_iff.mp atoms
  exact LampingResidualOrigins.atom_inj eq ▸ found

theorem coordinate_iff (hist : History ps src dst) (start : src.erase = encode t)
    (ran : run (initial t) (ps.map address) = some image) (cur : dst.subterm p = some node) :
    BetaNodeHistoryPreimage hist p q ↔ originAt image (address p) = some (address q) := by
  refine ⟨coordinate hist start ran cur,fun read => ?_⟩
  obtain ⟨old,_,_,trace⟩ := hist.node_preimage_from_lookup cur
  have eq := Option.some.inj ((coordinate hist start ran cur trace).symm.trans read)
  have same : old = q := by simpa only [forth] using congrArg (List.map direction) eq
  exact same ▸ trace

private theorem script_labels (ran : run (initial t) xs = some image) :
    ∃ lab, History (xs.map (List.map direction)) (initLabels (encode t)) lab ∧ lab.erase = encode image.erase := by
  obtain ⟨path,paths⟩ := LampingProjection.history_of_run ran
  have h := path.derivation.valid
  rw [paths,FiniteSourceHistory.initial_erase] at h
  exact lift_history h _ (erase_initLabels _)

theorem trace_wire {s : Marked} (hist : History ps src dst) (start : src.erase = encode s.erase)
    (endAt : dst.erase = encode u) (bound : Source.binderAt u v = some b) :
    ∃ var lam : Source.Addr × Development.Mark, wire s (ps.map address) v b = some (var,lam) ∧
      BetaNodeHistoryPreimage hist (v.map direction) (var.1.map direction) ∧
      BetaNodeHistoryPreimage hist (b.map direction) (lam.1.map direction) ∧
      Source.binderAt s.erase var.1 = some lam.1 := by
  have current := (binds_iff endAt).mpr bound
  obtain ⟨_,_,_,_,atV,atB,_⟩ := (show Binds _ _ _ from current)
  obtain ⟨pv,_,_,leaf⟩ := hist.node_preimage_from_lookup atV
  obtain ⟨pb,_,_,binder⟩ := hist.node_preimage_from_lookup atB
  have old : Source.binderAt s.erase (address pv) = some (address pb) := by
    apply (binds_iff start).mp
    simpa only [forth] using history_binds leaf binder current
  obtain ⟨mv,varRead⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total s old).1
  obtain ⟨mb,lamRead⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total s old).2
  obtain ⟨image,ran,term⟩ := LampingProjection.replay_history (s := initial s.erase) hist.betaHistory
    (by rw [FiniteSourceHistory.initial_erase,start])
  have eq := LampingProjection.encode_injective (term.trans endAt)
  have varOrigin := coordinate hist start ran atV leaf
  have lamOrigin := coordinate hist start ran atB binder
  rw [back] at varOrigin lamOrigin
  exact ⟨(address pv,mv),(address pb,mb),by simp [wire,ran,eq,bound,guard,LampingResidualOrigins.parent,
    varOrigin,lamOrigin,varRead,lamRead],by simpa only [forth] using leaf,by simpa only [forth] using binder,old⟩

/-- Both marked entries read by S8S10 come from independent upstream
    preimages. The earlier lambda binds the returned earlier variable.
    The wire reader itself only checks ownership at the end of the suffix. -/
theorem wire_binds (hit : wire s xs v b = some (oldV,oldB)) :
    Source.binderAt s.erase oldV.1 = some oldB.1 := by
  cases ran : run (initial s.erase) xs with
  | none => simp [wire,ran] at hit
  | some image =>
    by_cases bound : Source.binderAt image.erase v = some b
    · obtain ⟨_,hist,endAt⟩ := script_labels ran
      obtain ⟨a,c,found,_,_,old⟩ := trace_wire (s := s) hist (erase_initLabels _) endAt bound
      simp [List.map_map,Function.comp_def,back] at found
      cases Option.some.inj (found.symm.trans hit)
      exact old
    · simp [wire,ran,bound,guard,failure,bind] at hit

private theorem compose_nodes {a m z : LTerm} {h : History ps a m} {k : History qs m z}
    (first : BetaNodeHistoryPreimage h mid old) (last : BetaNodeHistoryPreimage k cur mid) :
    BetaNodeHistoryPreimage (h.append k) cur old := by
  induction first with
  | nil => exact last
  | @one _ _ _ _ _ _ _ _ _ _ _ _ step _ redex origin _ ih =>
    exact .one (step := step) redex origin (ih last)

/-- Reading a binding at an arbitrary checkpoint and tracing those two
    returned coordinates further agrees with a single read from the start.
    Each intermediate marking is allowed to have its own copy records. -/
theorem checkpoint {s m : Marked} (first : History ps a mid) (last : History qs mid z)
    (start : a.erase = encode s.erase) (checkpointTerm : mid.erase = encode m.erase)
    (endAt : z.erase = encode u) (bound : Source.binderAt u v = some b) :
    ∃ mv mb ov ob, wire m (qs.map address) v b = some (mv,mb) ∧
      wire s (ps.map address) mv.1 mb.1 = some (ov,ob) ∧
      wire s ((ps ++ qs).map address) v b = some (ov,ob) ∧
      Source.binderAt m.erase mv.1 = some mb.1 ∧ Source.binderAt s.erase ov.1 = some ob.1 := by
  obtain ⟨mv,mb,tail,vm,bm,middle⟩ := trace_wire last checkpointTerm endAt bound
  obtain ⟨ov,ob,head,vo,bo,old⟩ := trace_wire first start checkpointTerm middle
  obtain ⟨av,ab,whole,v',b',_⟩ := trace_wire (first.append last) start endAt bound
  have varEq : av.1 = ov.1 := by
    simpa only [back] using congrArg address (v'.unique (compose_nodes vo vm))
  have lamEq : ab.1 = ob.1 := by
    simpa only [back] using congrArg address (b'.unique (compose_nodes bo bm))
  have marks {cuts v b} {x y : Source.Addr × Development.Mark} (ok : wire s cuts v b = some (x,y)) :
      RepeatedSource.markAt s x.1 = some x.2 ∧ RepeatedSource.markAt s y.1 = some y.2 := by
    simp only [wire,LampingResidualOrigins.parent,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
    grind
  have a := marks whole
  have c := marks head
  have e : av = ov := Prod.ext varEq (Option.some.inj (a.1.symm.trans (varEq ▸ c.1)))
  have f : ab = ob := Prod.ext lamEq (Option.some.inj (a.2.symm.trans (lamEq ▸ c.2)))
  exact ⟨mv,mb,ov,ob,tail,head,e ▸ f ▸ whole,middle,old⟩

end S8S10.PortOrigin.LampingWirePreimages
