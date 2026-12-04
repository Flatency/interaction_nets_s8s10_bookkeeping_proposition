import S8S10.CopiedPinOrigins
import S8S10.FrozenSocketOrigins

namespace S8S10.PortOrigin.CopiedNativeRequests

open Source (Addr)
open Development (Mark)
open GroupedRequestOrigins (History Request route)
open FrozenSocketOrigins (Origin Object birth locate ordered)
open DynamicBinderPorts (Fork Label)
open SocketCausality (Tree)

/-- Every copying event in this history used exactly one source position. -/
def Single : History → Prop
  | .source _ => True
  | .copy caller sites obj => Single caller ∧ (∃ p, sites = [p]) ∧ Single obj

theorem Single.marks {h : History} (ok : Single h) : ∃ m, h.marks = [m] := by
  induction h with
  | source => exact ⟨_,rfl⟩
  | copy caller sites obj ih ij =>
    obtain ⟨oc,⟨_,rfl⟩,ob⟩ := ok
    obtain ⟨c,hc⟩ := ih oc
    obtain ⟨m,hm⟩ := ij ob
    change ∃ _, (caller.marks.flatMap _) = _
    simp [hc,hm]

def Agrees (q : Request) (f : Fork) := Single q.owner ∧
  ∀ b, q.uses.get b = [(f.uses.get b).origin]

theorem single_base (q : Request) (h : History) (ok : Single h) : Single (q.copyBase h) := by
  cases h with
  | source => exact ok
  | copy owner sites base =>
    change Single (if owner == q.owner && sites == q.segment then base else .copy owner sites base)
    split <;> first | exact ok.2.2 | exact ok

theorem through (agree : Agrees q f) (h : History) (single : Single h) (i : Bool) :
    Single (q.through i h) := ⟨agree.1,⟨_,agree.2 i⟩,single_base _ _ single⟩

private theorem order (agree : Agrees q f) (bs : Branches Bool) :
    Agrees (ordered q bs) (DynamicCopySockets.reorder f bs) :=
  ⟨agree.1,fun b => by cases b <;> exact agree.2 _⟩

private def Fits (o : Origin) : Label → Prop
  | .object _ => ∃ tag h, o = .object (.node tag h) ∧ Single h
  | .fork f | .moving f | .front _ f => ∃ q, o.request = some q ∧ Agrees q f

private def asRequest : Label → Option Fork
  | .fork f | .moving f | .front _ f => some f
  | _ => none

private theorem req {l : Label} (ok : Fits o l)
    (read : asRequest l = some f)
    (frozen : o.request = some q) : Agrees q f := by
  cases l <;> cases read <;> obtain ⟨r,hit,a⟩ := ok <;> cases Option.some.inj (hit.symm.trans frozen) <;> exact a

private theorem copy_fork {ob : Object} (ok : ∃ r, (Origin.object ob).request = some r ∧ Agrees r f)
    (move : Agrees q d) (b : Bool) :
    ∃ r, (Origin.object (ob.copied q b)).request = some r ∧ Agrees r (f.copy (d.uses.get b)) := by
  obtain ⟨r,eq,ag⟩ := ok
  cases ob with
  | node => contradiction
  | splitter orig =>
    cases eq
    exact ⟨_,rfl,through move _ ag.1 b,fun j => by cases j <;> exact ag.2 _⟩

private theorem ordinary (posOk : Fits x p) (negOk : Fits y n)
    (frozen : birth a slot x y = some o)
    (dynamic : DynamicBinderPorts.output a slot p n = some label) : Fits o label := by
  unfold birth at frozen
  dsimp only at frozen
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp frozen
  obtain ⟨q,atQ,h⟩ := Option.bind_eq_some_iff.mp h
  unfold DynamicBinderPorts.output at dynamic
  dsimp only at dynamic
  obtain ⟨_,_,d⟩ := Option.bind_eq_some_iff.mp dynamic
  obtain ⟨f,atF,d⟩ := Option.bind_eq_some_iff.mp d
  let left := a.positive == Tag.dupPos
  have M : Fits (if left then x else y) (if left then p else n) := by cases left <;> assumption
  have O : Fits (if left then y else x) (if left then n else p) := by cases left <;> assumption
  have agree : Agrees q f := req M atF atQ
  generalize ho : (if left then y else x) = passive at O
  change (match (if left then y else x) with | .object obj => _ | _ => _) = _ at h
  rw [ho] at h
  cases passive with
  | front => contradiction
  | object obj =>
    obtain ⟨rhs,patch,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rhs',patch',d⟩ := Option.bind_eq_some_iff.mp d
    cases Option.some.inj (patch.symm.trans patch')
    obtain ⟨way,path,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨way',path',d⟩ := Option.bind_eq_some_iff.mp d
    cases Option.some.inj (path.symm.trans path')
    generalize do_ : (if left then n else p) = ob at O
    cases way with
    | copy b =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      change (match (if left then n else p) with | .object m => _ | .fork inner => _ | .moving inner => _ | _ => _) = _ at d
      rw [do_] at d
      cases ob with
      | front => contradiction
      | object m =>
        cases d
        obtain ⟨tag,h,e,one⟩ := O
        cases e
        exact ⟨_,_,rfl,through agree _ one b⟩
      | fork inner | moving inner =>
        cases d
        exact copy_fork O agree b
    | front aux bs =>
      cases h
      change (match (if left then n else p) with | .object m => _ | _ => _) = _ at d
      rw [do_] at d
      cases ob <;> try contradiction
      obtain ⟨_,_,d⟩ := Option.bind_eq_some_iff.mp d
      split at d
      · cases d; exact ⟨_,rfl,order agree bs⟩
      · split at d <;> try contradiction
        cases d; exact ⟨_,rfl,order agree bs⟩

/-- The underlying object and ordered moving request of a successful
    native front, recovered from the very patch used by the pin reader. -/
theorem front (frozen : birth a slot x y = some o)
    (layout : PropagatedSocket.frontLayout a slot = some (left,aux,bs)) :
    ∃ ob q, (if left then y else x) = .object ob ∧ (if left then x else y).request = some q ∧
      o = .front ob aux (ordered q bs) := by
  unfold PropagatedSocket.frontLayout at layout
  dsimp only at layout
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp layout
  obtain ⟨rhs,patch,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨way,path,h⟩ := Option.bind_eq_some_iff.mp h
  cases way with
  | copy => contradiction
  | front k branches =>
    cases h
    unfold birth at frozen
    dsimp only at frozen
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp frozen
    obtain ⟨q,read,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i obj passive
    obtain ⟨rhs',patch',h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj (patch.symm.trans patch')
    obtain ⟨way,path',h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj (path.symm.trans path')
    cases h
    exact ⟨_,_,passive,read,rfl⟩

private theorem labels (frozen : locate g tree = some o) (dynamic : DynamicBinderPorts.decode g tree = some l) :
    Fits o l := by
  induction tree generalizing o l with
  | input obj =>
    obtain ⟨⟨id,tag⟩,_,h⟩ := Option.bind_eq_some_iff.mp frozen
    cases obj with
    | application => contradiction
    | lambda p =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h; cases dynamic; exact ⟨_,_,rfl,trivial⟩
    | fork owner cut =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨orig,original,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xs,hx,more⟩ := Option.bind_eq_some_iff.mp original
      obtain ⟨ys,hy,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨xs',hx',d⟩ := Option.bind_eq_some_iff.mp dynamic
      cases Option.some.inj (hx.symm.trans hx')
      split at d <;> try contradiction
      obtain ⟨ys',hy',d⟩ := Option.bind_eq_some_iff.mp d
      cases Option.some.inj (hy.symm.trans hy')
      split at d <;> try contradiction
      cases more; cases h; cases d
      exact ⟨_,rfl,trivial,fun b => by cases b <;> rfl⟩
  | output a slot pos neg ih ij =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp frozen
    obtain ⟨y,hy,born⟩ := Option.bind_eq_some_iff.mp h
    simp only [DynamicBinderPorts.decode] at dynamic
    split at dynamic
    · subst a
      obtain ⟨n,dn,d⟩ := Option.bind_eq_some_iff.mp dynamic
      obtain ⟨f,rq,d⟩ := Option.bind_eq_some_iff.mp d
      obtain ⟨rhs,patch,d⟩ := Option.bind_eq_some_iff.mp d
      obtain ⟨way,path,d⟩ := Option.bind_eq_some_iff.mp d
      cases way with
      | copy => contradiction
      | front aux bs =>
        cases d
        have lay : PropagatedSocket.frontLayout (actionOf .lapp .dupNeg false) slot = some (false,aux,bs) := by
          change (do
            let rhs ← nativeRhs false .lapp .dupNeg
            let .front k order ← route rhs false .lapp slot | none
            return (false,k,order)) = _
          simp [patch,path]
        obtain ⟨_,q,_,read,rfl⟩ := front born lay
        exact ⟨_,rfl,order (req (ij hy dn) rq read) bs⟩
    · obtain ⟨p,dp,d⟩ := Option.bind_eq_some_iff.mp dynamic
      obtain ⟨n,dn,d⟩ := Option.bind_eq_some_iff.mp d
      exact ordinary (ih hx dp) (ij hy dn) born d

theorem single_object (frozen : locate g tree = some (.object obj))
    (dynamic : DynamicBinderPorts.decode g tree = some d) :
    match obj with | .node _ h => Single h | .splitter f => Single f.owner := by
  have good := labels frozen dynamic
  cases d with
  | object m =>
    obtain ⟨_,_,eq,ok⟩ := good
    cases eq
    exact ok
  | fork f | moving f | front _ f =>
    obtain ⟨q,eq,ag⟩ := good
    cases obj <;> try contradiction
    cases eq
    exact ag.1

theorem request (frozen : locate g tree = some o) (present : o.request = some q)
    (dynamic : DynamicCopySockets.request g tree = some f) : Agrees q f := by
  induction tree generalizing q f o with
  | input obj =>
    obtain ⟨l,dl,df⟩ := Option.bind_eq_some_iff.mp dynamic
    exact req (labels frozen dl) df present
  | output a slot pos neg ih ij =>
    simp only [DynamicCopySockets.request] at dynamic
    cases lay : PropagatedSocket.frontLayout a slot with
    | none =>
      rw [lay] at dynamic
      obtain ⟨l,dl,df⟩ := Option.bind_eq_some_iff.mp dynamic
      exact req (labels frozen dl) df present
    | some v =>
      obtain ⟨left,aux,bs⟩ := v
      rw [lay] at dynamic
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp frozen
      obtain ⟨y,hy,born⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,old,_,read,rfl⟩ := front born lay
      cases present
      cases left
      · obtain ⟨f,df,rfl⟩ := Option.map_eq_some_iff.mp dynamic
        exact order (ij hy read df) bs
      · obtain ⟨f,df,rfl⟩ := Option.map_eq_some_iff.mp dynamic
        exact order (ih hx read df) bs

/-- On joint success the frozen request has two disjoint singleton use groups. -/
theorem disjoint_uses (frozen : locate g tree = some o) (present : o.request = some q)
    (dynamic : DynamicCopySockets.request g tree = some f) {u : Addr}
    (left : u ∈ q.uses.get false) (right : u ∈ q.uses.get true) : False := by
  have agree := request frozen present dynamic
  rewrite [agree.2 false, List.mem_singleton] at left
  rewrite [agree.2 true, List.mem_singleton] at right
  exact CopiedPinOrigins.request_origins dynamic (left.symm.trans right)

end S8S10.PortOrigin.CopiedNativeRequests
