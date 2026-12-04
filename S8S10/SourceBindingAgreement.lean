import S8S10.IdentitySiblingCorrespondence
import S8S10.FanJointWitness

namespace S8S10.PortOrigin.SourceBindingAgreement

open DynamicBinderAncestry (Derives lamOut commOut)
open SocketCausality (Tree atNode)
open HistoryOracle (LiveFan)
open FanJointWitness (Cells)
open FiniteSourceHistory (run initial step reach_of_run)
open IdentitySiblingCorrespondence (binders)

/-- A lexical fork is either an input or a fork copied at a COMM. -/
private theorem fork_shape (h : Derives g tree l) (fork : l = .fork f) :
    (∃ a cut, tree = .input (.fork a cut)) ∨ ∃ i x y, tree = commOut i x y := by
  cases h <;> try contradiction
  case fork => exact .inl ⟨_,_,rfl⟩
  case copyFork => exact .inr ⟨_,_,_,rfl⟩

theorem identity_not_dynamic (hit : GeneralIdentityBindings.locate r p n = some d) :
    DynamicBinderMeeting.locate r p n = none := by
  obtain ⟨_,x,y,_,right,_⟩ := GeneralIdentityBindings.locate_iff.mp hit
  cases hd : DynamicBinderMeeting.locate r p n with
  | none => rfl
  | some e =>
    obtain ⟨z,hz,der⟩ := (DynamicBinderMeeting.locate_iff.mp hd).negative
    cases Option.some.inj (hz.symm.trans right)
    rcases fork_shape der rfl with ⟨_,_,bad⟩ | ⟨_,_,_,bad⟩ <;> cases bad

theorem identity_not_frozen (hit : GeneralIdentityBindings.locate r p n = some d) :
    FrozenFanContact.locate r p n = none := by
  obtain ⟨_,x,y,left,_,_⟩ := GeneralIdentityBindings.locate_iff.mp hit
  cases hf : FrozenFanContact.locate r p n with
  | none => rfl
  | some e =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨z,hz,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨s,born,_⟩ := Option.bind_eq_some_iff.mp rest
    have bad := (Option.some.inj (left.symm.trans hz)).trans (FrozenFanContact.births_exact born).1
    cases (Tree.output.inj bad).1

inductive Site where
  | dynamic (d : DynamicBinderContact.Description)
  | frozen (d : FrozenFanContact.Site)
  | identity (d : GeneralIdentityBindings.Description)

def Located (r : RefState) (p n : Nat) : Site → Prop
  | .dynamic d => DynamicBinderMeeting.locate r p n = some d
  | .frozen d => FrozenFanContact.locate r p n = some d
  | .identity d => GeneralIdentityBindings.locate r p n = some d

theorem site_unique {c d : Site} (l : Located r p n c) (h : Located r p n d) : c = d := by
  cases c <;> cases d <;> dsimp only [Located] at l h
  all_goals first
    | exact congrArg _ (Option.some.inj (l.symm.trans h))
    | exact False.elim (Option.noConfusion (h.symm.trans (identity_not_dynamic l)))
    | exact False.elim (Option.noConfusion (h.symm.trans (identity_not_frozen l)))
    | exact False.elim (Option.noConfusion (l.symm.trans (identity_not_dynamic h)))
    | exact False.elim (Option.noConfusion (l.symm.trans (identity_not_frozen h)))
    | exact False.elim (Option.noConfusion (h.symm.trans (FrozenFanContact.exclusive l)))
    | exact False.elim (Option.noConfusion (l.symm.trans (FrozenFanContact.exclusive h)))

theorem located_congr (base : r.initialNet = u.initialNet) (left : LiveFan r p n) (right : LiveFan u a b)
    (pos : atNode r p .dupPos = atNode u a .dupPos) (neg : atNode r n .dupNeg = atNode u b .dupNeg)
    (d : Site) : Located r p n d ↔ Located u a b d := by
  cases d with
  | dynamic d =>
    change DynamicBinderMeeting.locate r p n = some d ↔ DynamicBinderMeeting.locate u a b = some d
    rw [DynamicBinderMeeting.locate_iff,DynamicBinderMeeting.locate_iff]
    constructor
    · rintro ⟨_,⟨x,xh,xd⟩,⟨y,yh,yd⟩⟩
      exact ⟨right,⟨x,pos.symm.trans xh,base ▸ xd⟩,⟨y,neg.symm.trans yh,base ▸ yd⟩⟩
    · rintro ⟨_,⟨x,xh,xd⟩,⟨y,yh,yd⟩⟩
      exact ⟨left,⟨x,pos.trans xh,base.symm ▸ xd⟩,⟨y,neg.trans yh,base.symm ▸ yd⟩⟩
  | frozen d => simp only [Located,FrozenFanContact.locate,left,right,decide_true,base,pos,neg]
  | identity d => simp only [Located,GeneralIdentityBindings.locate,left,right,decide_true,base,pos,neg]

/-- Each successful observation uses an actual source script up to its
    beta pre-state. The identity table reads the successor of that beta. -/
inductive Snapshot (t : Term) (moves : List Source.Addr) : Site → Cells → Prop where
  | dynamic {d : DynamicBinderContact.Description}
      (path : run (initial t) moves = some s) (visible : d.Exposed s) : Snapshot t moves (.dynamic d) (d.cell s)
  | frozen {d : FrozenFanContact.Site}
      (path : run (initial t) moves = some s) (total : ∀ i j, (d.cell s i j).isSome = true) :
      Snapshot t moves (.frozen d) (d.cell s)
  | identity {d : GeneralIdentityBindings.Description}
      (path : run (initial t) moves = some s) (w : GeneralIdentityBindings.Window d s cut)
      (fire : step s cut = some u) : Snapshot t moves (.identity d) (w.cell u)

def Read (t : Term) (r : RefState) (p n : Nat) (moves : List Source.Addr) (table : Cells) : Prop :=
  ∃ d, Located r p n d ∧ Snapshot t moves d table

theorem read_congr (base : r.initialNet = u.initialNet) (left : LiveFan r p n) (right : LiveFan u a b)
    (pos : atNode r p .dupPos = atNode u a .dupPos) (neg : atNode r n .dupNeg = atNode u b .dupNeg) :
    Read t r p n xs table ↔ Read t u a b xs table := by
  simp only [Read,located_congr base left right pos neg]

theorem Read.dynamic {d : DynamicBinderContact.Description} (hit : DynamicBinderMeeting.locate r p n = some d)
    (path : run (initial t) ms = some s) (exp : d.Exposed s) : Read t r p n ms (d.cell s) :=
  ⟨.dynamic d,hit,.dynamic path exp⟩

theorem Read.frozen {d : FrozenFanContact.Site} (hit : FrozenFanContact.locate r p n = some d)
    (path : run (initial t) ms = some s) (total : ∀ i j, (d.cell s i j).isSome = true) : Read t r p n ms (d.cell s) :=
  ⟨.frozen d,hit,.frozen path total⟩

theorem Read.identity {d : GeneralIdentityBindings.Description} (hit : GeneralIdentityBindings.locate r p n = some d)
    (path : run (initial t) ms = some s) (w : GeneralIdentityBindings.Window d s cut)
    (fire : step s cut = some u) : Read t r p n ms (w.cell u) := ⟨.identity d,hit,.identity path w fire⟩

def Site.choice : Site → Bool
  | .dynamic _ => false
  | .frozen _ | .identity _ => true

theorem Snapshot.select (source : Snapshot t xs d table) :
    BindingChoice.select table = some d.choice := by
  cases source with
  | dynamic path visible => exact (DynamicBinderContact.answer_iff (reach_of_run path) _).mpr ⟨visible,rfl⟩
  | frozen _ total => exact FrozenFanContact.choice total
  | identity _ w fire => exact GeneralIdentityBindings.select w fire

theorem Read.total (read : Read t r p n xs table) : ∀ i j, (table i j).isSome = true := by
  obtain ⟨_,_,obs⟩ := read
  exact ((BindingChoice.select_eq_some_iff ..).mp obs.select).1

theorem Read.legal (read : Read t r p n xs table) : ∃ s, run (initial t) xs = some s := by
  obtain ⟨_,_,obs⟩ := read
  cases obs <;> exact ⟨_,by assumption⟩

/-- Preserve the order of the binder marks and all empty cells. -/
def binderTable (table : Cells) := fun i j => binders (table i j)

theorem Snapshot.agree (l : Snapshot t xs d one) (h : Snapshot t ys d two) (i j : Bool) :
    binders (one i j) = binders (two i j) := by
  cases l with
  | dynamic path vis =>
    cases h with
    | dynamic other seen => rw [DynamicBinderContact.cells (reach_of_run path) vis,DynamicBinderContact.cells (reach_of_run other) seen]
  | frozen path total =>
    cases h with
    | frozen other total' =>
      obtain ⟨left,hl⟩ := Option.isSome_iff_exists.mp (total i j)
      obtain ⟨right,hr⟩ := Option.isSome_iff_exists.mp (total' i j)
      rw [hl,hr,FrozenFanContact.cell_value hl,FrozenFanContact.cell_value hr]
  | identity path w fire =>
    cases h with
    | identity other v fired => exact IdentitySiblingCorrespondence.binder_cells w v fire fired i j

/-- Independently chosen legal scripts give the same ordered binder lists
    in all four cells, including each present empty cell. -/
theorem agreement (base : r.initialNet = u.initialNet) (left : LiveFan r p n) (right : LiveFan u a b)
    (pos : atNode r p .dupPos = atNode u a .dupPos) (neg : atNode r n .dupNeg = atNode u b .dupNeg)
    (l : Read t r p n xs one) (h : Read t u a b ys two) :
    ∀ i j, binders (one i j) = binders (two i j) := by
  obtain ⟨d,ld,f⟩ := l
  obtain ⟨e,le,g⟩ := h
  cases site_unique ((located_congr base left right pos neg d).mp ld) le
  exact f.agree g

theorem same_choice (base : r.initialNet = u.initialNet) (left : LiveFan r p n) (right : LiveFan u a b)
    (pos : atNode r p .dupPos = atNode u a .dupPos) (neg : atNode r n .dupNeg = atNode u b .dupNeg)
    (l : Read t r p n xs one) (h : Read t u a b ys two) :
    BindingChoice.select one = BindingChoice.select two := by
  obtain ⟨d,loc,f⟩ := (read_congr base left right pos neg).mp l
  obtain ⟨e,other,g⟩ := h
  cases site_unique loc other
  exact f.select.trans g.select.symm

theorem one_principal (ct : t.Closed)
    (l : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit A t) r)
    (h : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) j (refInit A t) u)
    (left : LiveFan r p n) (right : LiveFan u a b)
    (first : OnePrincipalCorrespondence.fanPrincipal pol r p n = some tree)
    (second : OnePrincipalCorrespondence.fanPrincipal pol u a b = some tree)
    (source : Read t r p n xs one) (other : Read t u a b ys two) :
    ∀ i j, binders (one i j) = binders (two i j) := by
  obtain ⟨both,_⟩ := OnePrincipalCorrespondence.waiting ct l h left right first second
  exact agreement ((RefState.initialNet_steps l).trans (RefState.initialNet_steps h).symm)
    left right (both .pos) (both .neg) source other

theorem read_iff (src : r.source? = some t) :
    (∃ table, Read t r p n moves table ∧ BindingChoice.select table = some bit) ↔
      FanBindingSearch.Witness r p n moves bit ∨ GeneralIdentityBindings.query r p n moves = some bit := by
  constructor
  · rintro ⟨table,⟨d,loc,read⟩,pick⟩
    cases read with
    | dynamic path vis =>
      obtain ⟨_,rfl⟩ := (DynamicBinderContact.answer_iff (reach_of_run path) _).mp pick
      exact .inl ((DynamicBinderMeeting.query_iff src).mpr ⟨⟨_,_,DynamicBinderMeeting.locate_iff.mp loc,path,vis⟩,rfl⟩)
    | frozen path total =>
      obtain rfl := Option.some.inj (pick.symm.trans (FrozenFanContact.choice total))
      dsimp only [Located] at loc
      exact .inl (show FrozenFanContact.query _ _ _ _ = _ by simp [FrozenFanContact.query,loc,src,path,pick])
    | identity path w fire =>
      obtain rfl := Option.some.inj (pick.symm.trans (GeneralIdentityBindings.select w fire))
      exact .inr ((GeneralIdentityBindings.query_iff src).mpr ⟨⟨_,_,_,loc,path,⟨w⟩⟩,rfl⟩)
  · rintro (wit | idHit)
    · cases bit with
      | false =>
        obtain ⟨⟨d,s,site,path,vis⟩,_⟩ := (DynamicBinderMeeting.query_iff src).mp wit
        exact ⟨_,.dynamic (DynamicBinderMeeting.locate_iff.mpr site) path vis,
          (DynamicBinderContact.answer_iff (reach_of_run path) d).mpr ⟨vis,rfl⟩⟩
      | true =>
        obtain ⟨d,loc,rest⟩ := Option.bind_eq_some_iff.mp wit
        obtain ⟨_,source,rest⟩ := Option.bind_eq_some_iff.mp rest
        cases Option.some.inj (src.symm.trans source)
        obtain ⟨s,path,pick⟩ := Option.bind_eq_some_iff.mp rest
        exact ⟨_,.frozen loc path ((BindingChoice.select_eq_some_iff ..).mp pick).1,pick⟩
    · obtain ⟨⟨d,s,cut,found,path,⟨w⟩⟩,rfl⟩ := (GeneralIdentityBindings.query_iff src).mp idHit
      obtain ⟨u,fire⟩ := CompiledForkBeta.step_here w.redex
      exact ⟨_,.identity found path w fire, GeneralIdentityBindings.select w fire⟩

end S8S10.PortOrigin.SourceBindingAgreement
