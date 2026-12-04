import S8S10.SourceSocketHistory

namespace S8S10.PortOrigin.SocketHistoryLexical

open SourceSocketHistory (Socket latest)
open Source (Addr)
open Development (Marked Mark)
open FiniteSourceHistory (run step initial)

private theorem from_prefix {probe : Marked → Option α} (hit : latest probe s saved xs = some w) :
    saved = some w ∨ ∃ ps rest t, xs = ps ++ rest ∧ run s ps = some t ∧ probe t = some w := by
  have atHead {s : Marked} {saved : Option α} (hit : (probe s <|> saved) = some w) :
      saved = some w ∨ probe s = some w := by
    cases h : probe s with
    | none => exact .inl (by simpa [h] using hit)
    | some v => exact .inr (by simpa [h] using hit)
  induction xs generalizing s saved with
  | nil => exact (atHead hit).imp_right fun h => ⟨[],[],s,rfl,rfl,h⟩
  | cons p xs ih =>
    obtain ⟨u,fire,tail⟩ := Option.bind_eq_some_iff.mp hit
    rcases ih tail with prev | ⟨ps,rest,t,rfl,ran,probe⟩
    · exact (atHead prev).imp_right fun h => ⟨[],_,s,rfl,rfl,h⟩
    · exact .inr ⟨p :: ps,rest,t,rfl,by simp [run,fire,ran],probe⟩

def InSuccessor (s : Marked) (wire : Mark × Mark) : Prop :=
  ∃ cut u v b, step s cut = some u ∧ Source.binderAt u.erase v = some b ∧
    RepeatedSource.markAt u v = some wire.1 ∧ RepeatedSource.markAt u b = some wire.2

theorem sampled (site : Socket) (cell : SourceSocketHistory.table site t scripts i j = some ws) :
    ∃ ps rest s, scripts i = ps ++ rest ∧ run (initial t) ps = some s ∧ site.cells s i j = some ws := by
  obtain impossible | hit := from_prefix cell
  · cases impossible
  · exact hit

theorem same_cell (site : Socket) (one : SourceSocketHistory.table site t xs i j = some ws)
    (two : SourceSocketHistory.table site t ys i j = some vs) : ws = vs := by
  obtain ⟨_,_,_,_,left,h⟩ := sampled site one
  obtain ⟨_,_,_,_,right,k⟩ := sampled site two
  exact SourceSocketHistory.raw_agreement site (FiniteSourceHistory.reach_of_run left)
    (FiniteSourceHistory.reach_of_run right) h k

private theorem frozen (d : FrozenFanContact.Site) (hit : d.cell s i j = some ws) (mem : wire ∈ ws) :
    InSuccessor s wire := by
  unfold FrozenFanContact.Site.cell at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨c,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨app,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨z,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨u,fire,hit⟩ := Option.bind_eq_some_iff.mp hit
  let occ := (c.cut ++ (v ++ c.owner)) ++ .body :: (app ++ [if d.argument then Branch.arg else .fn])
  let binder := c.cut ++ (z ++ c.owner)
  change (if Source.binderAt u.erase occ == some binder then _ else _) = some ws at hit
  by_cases bound : Source.binderAt u.erase occ = some binder
  · simp only [beq_iff_eq,if_pos bound] at hit
    obtain ⟨leaf,hv,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨owner,hb,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    cases List.mem_singleton.mp mem
    exact ⟨_,u,_,_,fire,bound,hv,hb⟩
  · simp only [beq_iff_eq,if_neg bound] at hit
    cases Option.some.inj hit
    contradiction

theorem single (site : Socket) (hit : site.cells s i j = some ws) (member : wire ∈ ws) : InSuccessor s wire := by
  cases site with
  | frozen d => exact frozen d hit member
  | fork d =>
    obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨u,fire,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,edge,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    cases List.mem_singleton.mp member
    obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp edge
    obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,bound,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨leaf,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨owner,hb,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    exact ⟨_,u,_,_,fire,bound,hv,hb⟩
  | eager d contact =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases contact with
    | argument => exact frozen _ h member
    | bodyReturn =>
      obtain ⟨ls,l,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rs,r,eq⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj eq
      exact (List.mem_append.mp member).elim (frozen _ l) (frozen _ r)

/-- A wire in a retained row has a lexical witness in the whole source term.
    Its history is a prefix of that row's supplied script followed by one
    legal source beta. That beta is determined by the socket lookup. -/
theorem source_wire (site : Socket) (cell : SourceSocketHistory.table site t scripts i j = some ws)
    (member : wire ∈ ws) :
    ∃ ps rest cut u v b, scripts i = ps ++ rest ∧ run (initial t) (ps ++ [cut]) = some u ∧
      Source.binderAt u.erase v = some b ∧ RepeatedSource.markAt u v = some wire.1 ∧
      RepeatedSource.markAt u b = some wire.2 := by
  obtain ⟨ps,rest,s,split,ran,h⟩ := sampled site cell
  obtain ⟨cut,u,v,b,fire,labels⟩ := single site h member
  exact ⟨ps,rest,cut,u,v,b,split,by simp [FiniteSourceHistory.run_append,ran,run,fire],labels⟩

end S8S10.PortOrigin.SocketHistoryLexical
