import S8S10.OldGroupedCutAgreement
import S8S10.CopiedNativeBinding

namespace S8S10.PortOrigin.OldNativeCutAgreement

open Development (Mark)
open Source (Addr)
open MarkedScopeOrder (path pieces)
open GroupedRequestOrigins (Request History)
open FrozenSocketOrigins (Origin locate)
open SocketCausality (Tree socket groups)
open LampingBinderCut (Window)
open SourceReportSchedules (Selects)

private theorem before_separator {a b : Addr} {x y : List (Option Branch)}
    (p : a.map some ++ none :: x <+: b.map some ++ none :: y) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons e a ih =>
    cases b with
    | nil => simp at p
    | cons d b =>
      simp only [List.map_cons,List.cons_append,List.cons_prefix_cons,Option.some.injEq] at p
      rw [p.1,ih p.2]

private theorem starts (m : Mark) (h : m.copies = a :: xs) :
    ∃ rest, path m = none :: (a.map some ++ none :: rest) := by
  cases xs <;> simp [path,pieces,SourceMarkWords.code,h]

/-- Lexical ownership at a reachable snapshot preserves the first copy
    address when both endpoint names have a copy history. -/
theorem owner_first (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) ps = some s)
    (bound : VariablePortReference.owner s v = some b)
    (left : b.copies = u :: us) (right : v.copies = z :: zs) : u = z := by
  obtain ⟨vp,bp,hv,hb,lex⟩ := (VariablePortReference.owner_iff ran).mp bound
  obtain ⟨_,child,under,_,_⟩ := LexicalSubterm.binder_iff.mp lex
  have pref := (MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable
    (FiniteSourceHistory.reach_of_run ran)) hb hv).mpr (show bp <+: vp from ⟨.body :: child,under.symm⟩)
  obtain ⟨_,lb⟩ := starts b left
  obtain ⟨_,rv⟩ := starts v right
  rw [lb,rv,List.cons_prefix_cons] at pref
  exact before_separator pref.2

private theorem through_head (q : Request) (original : q.owner = .source p) (h : History)
    (m : Mark) (member : m ∈ (q.through b h).marks) :
    ∃ u ∈ q.uses.get b, ∃ tail, m.copies = u :: tail := by
  change m ∈ q.owner.marks.flatMap (fun o => (q.uses.get b).flatMap fun pos =>
    (q.copyBase h).marks.map (Lineage.inserted ⟨pos,o.copies⟩)) at member
  rw [original] at member
  simp only [History.marks,List.flatMap_cons,List.flatMap_nil,List.append_nil] at member
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp member
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨u,hu,_,rfl⟩

private theorem ordinary_neg (found : LampingCommonCut.ports g k = some pins) (b : Bool) :
    socket g k.2 b = some (pins.neg.get b) := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,neg,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨_,n,h⟩ := Option.bind_eq_some_iff.mp neg
  obtain ⟨_,m,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  cases b <;> assumption

theorem neg_socket (win : LampingBinderCut.window g k = some w) (j : Bool) :
    socket g k.2 j = some (w.pins.neg.get j) := by
  unfold LampingBinderCut.window at win
  split at win
  · cases win
    exact ordinary_neg (by assumption) j
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp win
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,n,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,m,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases j <;> assumption

theorem socket_front (soc : socket g tree b = some s) (loc : locate g tree = some o) :
    ∃ obj j q, o = .front obj j q := by
  cases tree with
  | input => contradiction
  | output a slot p n =>
    obtain ⟨⟨side,aux,bs⟩,lay,_⟩ := Option.bind_eq_some_iff.mp soc
    obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp loc
    obtain ⟨y,_,born⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨obj,q,_,_,eq⟩ := CopiedNativeRequests.front born lay
    exact ⟨_,_,_,eq⟩

/-- Birth reports require a negative splitter object. A window at the
    same key already reads this producer as a travelling front. -/
theorem no_birth (win : LampingBinderCut.window g k = some w) :
    BinderSocketBirth.decode t g k = none := by
  cases r : BinderSocketBirth.decode t g k with
  | none => rfl
  | some b =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o,neg,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,_,rfl⟩ := socket_front (neg_socket win false) neg
    contradiction

private theorem pos_heads (loc : locate g tree = some o)
    (read : NativeBinderSocketRead.positive o = some (arms,scope))
    (group : groups g tree i = some us) (mem : m ∈ arms.get i) :
    ∃ u ∈ us, ∃ tail, m.copies = u :: tail := by
  cases o with
  | object => contradiction
  | front obj aux q =>
    obtain ⟨side,p,hp⟩ := ReturnRequestGroups.request_groups_source loc
      (show (Origin.front obj aux q).request = some q from rfl) group
    rw [← side]
    cases obj with
    | node tag h =>
      cases tag <;> try contradiction
      cases aux <;> try contradiction
      cases read
      apply through_head q hp h m
      cases i <;> exact mem
    | splitter r =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp read
      cases eq
      apply through_head q hp r.owner m
      cases i <;> exact mem

private theorem neg_heads (soc : socket g tree j = some pin) (loc : locate g tree = some o)
    (read : NativeBinderSocketRead.negative t o = some arms) (mem : x ∈ arms.get j) :
    ∃ u ∈ pin.uses, ∃ tail, x.copies = u :: tail := by
  obtain ⟨obj,aux,q,rfl⟩ := socket_front soc loc
  obtain ⟨side,p,hp⟩ := ReturnRequestGroups.request_groups_source loc
    (show (Origin.front obj aux q).request = some q from rfl) (ReturnRequestGroups.socket_groups soc)
  rw [← side]
  cases obj with
  | splitter => contradiction
  | node tag h =>
    cases tag <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    have inside : x ∈ ((q.through j h).marks.map fun m =>
      (⟨m.origin ++ [if aux == 0 then .arg else .fn],m.copies⟩ : Mark)) := by cases j <;> exact mem
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp inside
    exact through_head q hp h m hm

/-- A native binding and a cut window at the same key imply a common
    source address on these two specific arms, even on a later snapshot. -/
theorem native_cell (win : LampingBinderCut.window g k = some w)
    (dec : NativeBinderSocketRead.decode t g k = some arms)
    (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) ps = some s)
    (entry : BindingChoice.binding (arms.cells (VariablePortReference.owner s)) i j) :
    ReturnForkPartition.Common (w.pins.pos.get i).uses (w.pins.neg.get j).uses := by
  obtain ⟨p,lp,h⟩ := Option.bind_eq_some_iff.mp dec
  obtain ⟨⟨bs,scope⟩,pos,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,ln,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vs,neg,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨b,hb,x,hx,_,own⟩ := CopiedNativeBinding.occupied entry
  obtain ⟨u,hu,_,bu⟩ := pos_heads lp pos (CopiedInitialCutAgreement.window_groups win i).1 hb
  obtain ⟨v,hv,_,xv⟩ := neg_heads (neg_socket win j) ln neg hx
  exact ⟨u,hu,(owner_first ran own bu xv).symm ▸ hv⟩

theorem no_direct_comm (win : LampingBinderCut.window g k = some w) :
    ¬ Selects NativeBinderSocketRead.computed t g k false := by
  rintro ⟨xs,rows,rd,pick⟩
  have ct : t.Closed := rd.elim fun ct _ => ct
  obtain ⟨arms,s,dec,ran,observed⟩ := (NativeBinderSocketRead.reports_iff ct).mp rd
  unfold NativeBinderSocketRead.observe at observed
  split at observed <;> try contradiction
  cases observed
  obtain ⟨i,j,missing⟩ := OldGroupedCutAgreement.window_missing win
  exact missing (native_cell win dec ran
    (((((BindingChoice.select_eq_some_iff ..).mp pick).2 false).mpr rfl i j).mp (Patch.supports_comm i j)))

theorem no_native_comm (win : LampingBinderCut.window g k = some w) :
    ¬ Selects BinderSocketBirth.combined t g k false := by
  rintro ⟨xs,rows,old | birth,pick⟩
  · exact no_direct_comm win ⟨xs,rows,old,pick⟩
  · obtain ⟨_,_,_,_,_,dec,_⟩ := birth
    rw [no_birth win] at dec
    contradiction

/-- Any simultaneous successful decisions agree. Merely reaching a cut
    window already excludes native COMM and every native birth report. -/
theorem agreement (cut : InitialCutDecision.query t g k = some d)
    (native : Selects BinderSocketBirth.combined t g k e) : d = e := by
  obtain ⟨w,win,_⟩ := Option.bind_eq_some_iff.mp cut
  cases d <;> cases e <;> first | rfl | exact (no_native_comm win native).elim |
    exact (OldGroupedCutAgreement.initial_no_comm t g k cut).elim

end S8S10.PortOrigin.OldNativeCutAgreement
