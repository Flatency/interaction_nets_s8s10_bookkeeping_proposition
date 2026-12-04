import S8S10.ReturnPortAgreement

namespace S8S10.PortOrigin.ReturnSocketGeometry

open Development (Mark)
open FrozenSocketOrigins (Origin locate reqMarks)
open MultiOwnerBodyReturn (fromKey)
open GroupedRequestOrigins (History Request)
open SocketCausality (Tree socket groups)
open Source (Addr)

/-- The two frozen producers of an APP return, including their ordered requests. -/
theorem key_data (found : fromKey t g k = some f) :
    ∃ ap lh q v, locate g k.1 = some (.front (.node .app ap) 1 q) ∧
      locate g k.2 = some (.front (.node .lam lh) 1 v) ∧
      ap.marks = [⟨f.owner.origin ++ [.body],f.owner.copies⟩] ∧ lh.marks = [f.owner] ∧
      reqMarks q = some f.row ∧ reqMarks v = some f.col := by
  obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  unfold MultiOwnerBodyReturn.focus? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_,same,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard,Option.pure_def] at same
  split at same <;> try contradiction
  rename_i markEq
  cases beq_iff_eq.mp markEq
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨row,ar,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨col,ac,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨_,_,_,_,hl,hr,by assumption,by assumption,ar,ac⟩

private theorem birth_front (hit : FrozenSocketOrigins.birth a slot l r = some (.front obj aux q)) :
    ∃ bs, PropagatedSocket.frontLayout a slot = some (a.positive == .dupPos,aux,bs) ∧
      (if a.positive == .dupPos then r else l) = .object obj := by
  unfold FrozenSocketOrigins.birth at hit
  dsimp only at hit
  obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i passive eo
  obtain ⟨rhs,patch,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨way,route,h⟩ := Option.bind_eq_some_iff.mp h
  cases way with
  | copy bit => obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h; cases h
  | front j bs =>
    cases h
    exact ⟨bs,by simp only [PropagatedSocket.frontLayout,ok,patch,bind,Option.bind,route]; rfl,eo⟩

private theorem input_object (hit : locate g (.input name) = some o) :
    ∃ ob, o = .object ob := by
  obtain ⟨⟨_,tag⟩,_,h⟩ := Option.bind_eq_some_iff.mp hit
  cases name <;> obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  · cases h; exact ⟨_,rfl⟩
  · cases h; exact ⟨_,rfl⟩
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h; cases h; exact ⟨_,rfl⟩

private theorem no_binder (hit : locate g k.1 = some (.front obj 1 q))
    (found : LampingBinderCut.window g k = some w) :
    w.positive = .subtree ∧ LampingCommonCut.ports g k = some w.pins := by
  unfold LampingBinderCut.window at found
  split at found
  · cases found
    exact ⟨rfl,by assumption⟩
  · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨pins,binder,_⟩ := Option.bind_eq_some_iff.mp rest
    cases eq : k.1 with
    | input n =>
      rw [eq] at hit
      obtain ⟨_,e⟩ := input_object hit
      contradiction
    | output a slot l r =>
      rw [eq] at hit binder
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs,layout,_⟩ := birth_front h
      cases l with
      | output => contradiction
      | input name =>
        cases name with
        | application | fork => contradiction
        | lambda addr =>
          obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp binder
          obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp rest
          cases Option.some.inj (hv.symm.trans layout)
          cases side : a.positive == Tag.dupPos <;> simp [side] at rest

private theorem arms (found : LampingCommonCut.ports g k = some pins) (b : Bool) :
    socket g k.1 b = some (pins.pos.get b) ∧ socket g k.2 b = some (pins.neg.get b) := by
  obtain ⟨_,pos,h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,neg,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨_,p,more⟩ := Option.bind_eq_some_iff.mp pos
  obtain ⟨_,p',last⟩ := Option.bind_eq_some_iff.mp more
  cases last
  obtain ⟨_,n,more⟩ := Option.bind_eq_some_iff.mp neg
  obtain ⟨_,n',last⟩ := Option.bind_eq_some_iff.mp more
  cases last
  cases b <;> exact ⟨by assumption,by assumption⟩

private theorem ports_at (found : fromKey t g k = some f)
    (exposed : InputGraphSocketBindings.exposure t g k = some e) :
    e.ports.positive = .subtree ∧ LampingCommonCut.ports g k = some e.ports.pins := by
  obtain ⟨_,_,_,_,hl,_⟩ := key_data found
  obtain ⟨_,hw,h⟩ := Option.bind_eq_some_iff.mp exposed
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact no_binder hl hw

private theorem original_node (hit : locate g (.input name) = some (.object (.node tag h)))
    (kind : tag = .app ∨ tag = .lam) :
    ∃ p id, h = .source p ∧ SocketCausality.resolve g name = some (id,tag) ∧
      ((tag = .app ∧ name = .application p) ∨ (tag = .lam ∧ name = .lambda p)) := by
  obtain ⟨⟨id,z⟩,res,rest⟩ := Option.bind_eq_some_iff.mp hit
  cases name with
  | application p =>
    obtain ⟨_,ok,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e
    rcases kind with rfl | rfl
    · exact ⟨_,_,rfl,res,Or.inl ⟨rfl,rfl⟩⟩
    · contradiction
  | lambda p =>
    obtain ⟨_,ok,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e
    rcases kind with rfl | rfl
    · contradiction
    · exact ⟨_,_,rfl,res,Or.inr ⟨rfl,rfl⟩⟩
  | fork =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e

private theorem app_location {id : Nat} (input : Readback.graphInput? (graphOf g) = some t)
    (res : SocketCausality.resolve g (.application p) = some (id,.app)) :
    (syntaxLocations g [] (.port 0 0) t).lookup (.application id) = some p := by
  unfold SocketCausality.resolve at res
  have named := List.find?_some res
  have label := beq_iff_eq.mp named
  change ((Readback.graphInput? (graphOf g)).bind fun u =>
    ((syntaxLocations g [] (.port 0 0) u).lookup (.application id)).map
      SocketCausality.Object.application) = some (.application p) at label
  rw [input] at label
  obtain ⟨p',hp,e⟩ := Option.map_eq_some_iff.mp label
  cases e
  exact hp

private theorem lam_location {id : Nat} (input : Readback.graphInput? (graphOf g) = some t)
    (res : SocketCausality.resolve g (.lambda p) = some (id,.lam)) :
    (syntaxLocations g [] (.port 0 0) t).lookup (.lambda id) = some p := by
  unfold SocketCausality.resolve at res
  have named := List.find?_some res
  have label := beq_iff_eq.mp named
  change ((Readback.graphInput? (graphOf g)).bind fun u =>
    ((syntaxLocations g [] (.port 0 0) u).lookup (.lambda id)).map
      SocketCausality.Object.lambda) = some (.lambda p) at label
  rw [input] at label
  obtain ⟨p',hp,e⟩ := Option.map_eq_some_iff.mp label
  cases e
  exact hp

private theorem socket_at_node (input : Readback.graphInput? (graphOf g) = some t)
    (hit : locate g tree = some (.front (.node tag h) 1 q)) (kind : tag = .app ∨ tag = .lam)
    (read : socket g tree b = some s) :
    ∃ p, h = .source p ∧ s.focus = [if tag = .app then p else p ++ [.body]] ∧
      groups g tree b = some s.uses := by
  cases tree with
  | input name => contradiction
  | output a slot l r =>
    obtain ⟨lo,hl,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨ro,hr,born⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨bs,layout,pass⟩ := birth_front born
    have orig : locate g (if a.positive == .dupPos then r else l) = some (.object (.node tag h)) := by
      rw [← pass]
      split <;> assumption
    simp only [socket,layout] at read
    change (match (if a.positive == Tag.dupPos then r else l) with
      | .input _ => _ | _ => none) = some s at read
    split at read <;> try contradiction
    rename_i name atInput
    rw [atInput] at orig
    obtain ⟨p,id,rfl,res,use⟩ := original_node orig kind
    obtain ⟨focus,raw,h⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,grp,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine ⟨p,rfl,?_,grp⟩
    change (do
      let u ← Readback.graphInput? (graphOf g)
      let (i,z) ← SocketCausality.resolve g name
      guard ((if a.positive == Tag.dupPos then a.negative else a.positive) == z)
      PropagatedSocket.focus (fun loc => (syntaxLocations g [] (.port 0 0) u).lookup loc) _
        [] i (if a.positive == Tag.dupPos then a.negative else a.positive) 1) = some focus at raw
    rw [input,res] at raw
    obtain ⟨_,ok,raw⟩ := Option.bind_eq_some_iff.mp (show (do
      guard ((if a.positive == Tag.dupPos then a.negative else a.positive) == tag)
      PropagatedSocket.focus (fun loc => (syntaxLocations g [] (.port 0 0) t).lookup loc) _
        [] id (if a.positive == Tag.dupPos then a.negative else a.positive) 1) = some focus from raw)
    have same : (if a.positive == Tag.dupPos then a.negative else a.positive) = tag := by
      have truth {test : Bool} {u : Unit} (pass : (guard (test = true) : Option Unit) = some u) :
          test = true := by cases test <;> simp_all [guard]
      exact beq_iff_eq.mp (truth ok)
    rw [same] at raw
    rcases use with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have addr := app_location input res
      simp [PropagatedSocket.focus,PropagatedSocket.untouched,guard,addr] at raw
      simpa using raw.symm
    · have addr := lam_location input res
      simp [PropagatedSocket.focus,PropagatedSocket.untouched,guard,addr] at raw
      simpa using raw.symm

private theorem source_mark {p : Addr} {m : Mark} (atSource : (History.source p).marks = [m]) :
    p = m.origin ∧ m.copies = [] := by
  change [⟨p,[]⟩] = [m] at atSource
  cases List.cons.inj atSource |>.1
  exact ⟨rfl,rfl⟩

private theorem geometry (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) (exposed : InputGraphSocketBindings.exposure t g k = some e) (b : Bool) :
    f.owner.copies = [] ∧
      (e.ports.pins.pos.get b).focus = [f.owner.origin ++ [.body]] ∧
      (e.ports.pins.neg.get b).focus = [f.owner.origin ++ [.body]] ∧
      groups g k.1 b = some (e.ports.pins.pos.get b).uses ∧
      groups g k.2 b = some (e.ports.pins.neg.get b).uses := by
  obtain ⟨_,_,_,_,hl,hr,ap,lh,_⟩ := key_data found
  obtain ⟨pos,neg⟩ := arms (ports_at found exposed).2 b
  obtain ⟨p,rfl,app,rows⟩ := socket_at_node input hl (Or.inl rfl) pos
  obtain ⟨n,rfl,lam,cols⟩ := socket_at_node input hr (Or.inr rfl) neg
  obtain ⟨pat,_⟩ := source_mark ap
  obtain ⟨nat,uncopied⟩ := source_mark lh
  exact ⟨uncopied,by simpa only [if_pos rfl,pat] using app,by simpa [nat] using lam,rows,cols⟩

/-- Both ordinary subtree sockets select the body of the same original lambda.
    Their uses are the ordered groups of the corresponding native producers. -/
theorem overlap (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) (exposed : InputGraphSocketBindings.exposure t g k = some e) :
    e.ports.positive = .subtree ∧ ∀ b,
      (e.ports.pins.pos.get b).focus = [f.owner.origin ++ [.body]] ∧
      (e.ports.pins.neg.get b).focus = [f.owner.origin ++ [.body]] ∧
      groups g k.1 b = some (e.ports.pins.pos.get b).uses ∧
      groups g k.2 b = some (e.ports.pins.neg.get b).uses :=
  ⟨(ports_at found exposed).1,fun b => (geometry input found exposed b).2⟩

/-- A common cut also certifies that the object named by the return is uncopied. -/
theorem owner_uncopied (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) (exposed : InputGraphSocketBindings.exposure t g k = some e) :
    f.owner.copies = [] := (geometry input found exposed false).1

end S8S10.PortOrigin.ReturnSocketGeometry
