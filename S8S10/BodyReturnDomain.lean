import S8S10.BodyReturnPorts
import S8S10.PortDomainReference

namespace S8S10.PortOrigin.BodyReturnDomain

open Source (Addr)
open Development (Mark)
open FrozenSocketOrigins (Origin reqMarks locate)
open PortDomainAdequacy (Domain Exact)
open CopyScopeHistory (Pins)
open ProducerBindingTransport (Key)

/-- Here the domain is determined by syntax lookup and branch requests,
    independently of the enumeration used to build the port table. -/
def bodyDomain (r c : SourceSocketPins.Request) (owner : Mark) (body : Term) : Domain :=
  ⟨r.caller,owner,fun i b => b ∈ r.uses.get i,fun j m x => m ∈ c.uses.get j ∧
    ∃ p k, Source.subtermAt body p = some (.var k) ∧ x = BodyReturnPorts.leafMark owner p⟩

theorem exact_body (r c : SourceSocketPins.Request) (owner : Mark) (body : Term) :
    Exact (bodyDomain r c owner body) (BodyReturnPorts.pinsFor r c owner body) :=
  ⟨rfl,rfl,fun _ _ => Iff.rfl,BodyReturnPorts.variable_iff r c owner body⟩

theorem inferred_exact (hit : BodyReturnPorts.infer t g left right = some p) :
    ∃ r c owner body a l, Exact (bodyDomain r c owner body) p ∧
      Source.subtermAt t owner.origin = some (.lam body) ∧ BodyReturnPorts.singleBinder body = true ∧
      SocketCausality.resolve g (.application (owner.origin ++ [.body])) = some (a,.app) ∧
      SocketCausality.resolve g (.lambda owner.origin) = some (l,.lam) ∧ g.HasWire (.port a 2) (.port l 2) ∧
      ∃ ah oh q v, left = .front (.node .app ah) 1 q ∧ right = .front (.node .lam oh) 1 v ∧
        ah.marks = [⟨owner.origin ++ [.body],owner.copies⟩] ∧ oh.marks = [owner] ∧
        FrozenSocketOrigins.reqMarks q = some r ∧ FrozenSocketOrigins.reqMarks v = some c ∧ r.caller = c.caller ∧ p = BodyReturnPorts.pinsFor r c owner body ∧ ∃ f arg, body = .app f arg := by
  unfold BodyReturnPorts.infer at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i owner markEq
  obtain ⟨_,same,hit⟩ := Option.bind_eq_some_iff.mp hit
  simp only [guard,Option.pure_def] at same
  split at same <;> try contradiction
  rename_i sameMark
  cases beq_iff_eq.mp sameMark
  obtain ⟨⟨a,tag⟩,app,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨⟨l,tag⟩,lam,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,wire,hit⟩ := Option.bind_eq_some_iff.mp hit
  simp only [guard,Option.pure_def] at wire
  split at wire <;> try contradiction
  rename_i joined
  split at hit <;> try contradiction
  rename_i atBody
  split at hit <;> try contradiction
  obtain ⟨_,owned,hit⟩ := Option.bind_eq_some_iff.mp hit
  simp only [guard,Option.pure_def] at owned
  split at owned <;> try contradiction
  rename_i allOwned
  obtain ⟨row,hrow,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨col,hcol,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,sameCaller,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  simp only [guard,Option.pure_def] at sameCaller
  split at sameCaller <;> try contradiction
  refine ⟨row,col,owner,_,_,_,exact_body ..,atBody,allOwned,?_,?_,joined,_,_,_,_,rfl,rfl,?_,markEq,hrow,hcol,?_,rfl,_,_,rfl⟩ <;> grind

/-- Source data identified before enumerating any four-port table. -/
structure Focus where
  row : SourceSocketPins.Request
  col : SourceSocketPins.Request
  owner : Mark
  body : Term

def Focus.domain (f : Focus) := bodyDomain f.row f.col f.owner f.body
def Focus.table (f : Focus) := BodyReturnPorts.pinsFor f.row f.col f.owner f.body

/-- A declarative reading of the two producer trees. The two original
    vertices must have their second auxiliaries wired together. The APP
    and lambda are from the same object copy, and each moving request
    names its own original arms. No negative or positive table is input. -/
def AtSockets (t : Term) (g : Net Tag) (left right : Origin) (z : Focus) : Prop :=
  ∃ ah oh q v a l f arg,
    left = .front (.node .app ah) 1 q ∧ right = .front (.node .lam oh) 1 v ∧
    ah.marks = [⟨z.owner.origin ++ [.body],z.owner.copies⟩] ∧ oh.marks = [z.owner] ∧
    SocketCausality.resolve g (.application (z.owner.origin ++ [.body])) = some (a,.app) ∧
    SocketCausality.resolve g (.lambda z.owner.origin) = some (l,.lam) ∧
    g.HasWire (.port a 2) (.port l 2) ∧ Source.subtermAt t z.owner.origin = some (.lam z.body) ∧
    z.body = .app f arg ∧ BodyReturnPorts.singleBinder z.body = true ∧
    reqMarks q = some z.row ∧ reqMarks v = some z.col ∧ z.row.caller = z.col.caller

def At (t : Term) (g : Net Tag) (k : Key) (z : Focus) : Prop :=
  ∃ left right, locate g k.1 = some left ∧ locate g k.2 = some right ∧ AtSockets t g left right z

theorem sockets_iff : BodyReturnPorts.infer t g left right = some p ↔ ∃ z, AtSockets t g left right z ∧ z.table = p := by
  constructor
  · intro hit
    obtain ⟨r,c,owner,body,a,l,_,syntax_,owns,app,lam,wire,ah,oh,q,v,lp,rp,am,om,
      row,col,same,table,f,arg,shape⟩ := inferred_exact hit
    exact ⟨⟨r,c,owner,body⟩,⟨ah,oh,q,v,a,l,f,arg,lp,rp,am,om,app,lam,wire,syntax_,shape,owns,row,col,same⟩,table.symm⟩
  · rintro ⟨⟨r,c,owner,body⟩,⟨ah,oh,q,v,a,l,f,arg,hp,hn,am,om,app,lam,wire,syntax_,shape,owns,row,col,same⟩,rfl⟩
    subst left right
    change body = .app f arg at shape
    subst body
    simp_all [BodyReturnPorts.infer,Focus.table,guard]

theorem at_iff : BodyReturnPorts.fromKey t g k = some p ↔ ∃ z, At t g k z ∧ z.table = p := by
  constructor
  · intro hit
    obtain ⟨left,lp,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨right,rp,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨z,sockets,table⟩ := sockets_iff.mp hit
    exact ⟨z,⟨left,right,lp,rp,sockets⟩,table⟩
  · rintro ⟨z,⟨left,right,lp,rp,at_⟩,table⟩
    simpa [BodyReturnPorts.fromKey,lp,rp] using sockets_iff.mpr ⟨z,at_,table⟩

/-- This reference function is specified solely by the source objects,
    copy histories and physical seed wire named in At. -/
noncomputable def domains : PortDomainReference.Domains := open Classical in fun t g k =>
  if h : ∃ z, At t g k z then some h.choose.domain else none

theorem presents : PortDomainReference.Presents domains BodyReturnPorts.fromKey := by
  classical
  intro t g k
  by_cases yes : ∃ z, At t g k z
  · have seed : BodyReturnPorts.fromKey t g k = some yes.choose.table := at_iff.mpr ⟨_,yes.choose_spec,rfl⟩
    have obs : domains t g k = some yes.choose.domain := by simp [domains,yes]
    refine ⟨by simp [seed,obs],?_⟩
    rintro d p here hit
    cases Option.some.inj (here.symm.trans obs)
    cases Option.some.inj (hit.symm.trans seed)
    exact exact_body ..
  · have absent : BodyReturnPorts.fromKey t g k = none := by
      cases h : BodyReturnPorts.fromKey t g k with
      | none => rfl
      | some p => obtain ⟨f,at_,_⟩ := at_iff.mp h; exact (yes ⟨f,at_⟩).elim
    simp [domains,yes,absent]

theorem fires (t : Term) :
    SourceTableSemantics.Fires (SourceReportSchedules.reader (PortDomainReference.reports domains)) t =
      SourceTableSemantics.Fires (FamilyWitnessErasure.source BodyReturnPorts.fromKey) t :=
  PortDomainReference.fires_eq presents t

end S8S10.PortOrigin.BodyReturnDomain
