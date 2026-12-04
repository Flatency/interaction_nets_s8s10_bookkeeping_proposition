import S8S10.BodyReturnExposure

namespace S8S10.PortOrigin.FrozenRequestBinding

open Source (Addr binderAt)
open Development (Mark)
open GroupedRequestOrigins (History Request)
open FrozenSocketOrigins (Object Origin ordered)
open Compiler.CompiledForks (rootLookup)
open GroupedRequestMachine (absoluteUses)

/-- Resolve the actual input splitter and check the source binder of every
    use. The seed net may have a recovered placement. -/
theorem original_group {id : Nat} (input : Readback.graphInput? (graphOf g) = some t)
    (resolved : SocketCausality.resolve g (.fork owner cut) = some (id,.dupNeg))
    (read : SocketCausality.groups g (.input (.fork owner cut)) arm = some sites) :
    ∀ p ∈ sites, binderAt t p = some owner := by
  let A := SourcePlacementRecovery.fromGraph g
  have check := resolved
  unfold SocketCausality.resolve at check
  have yes := List.find?_some check
  have matchName := beq_iff_eq.mp yes
  change (do
    let _ ← Readback.graphInput? (graphOf g)
    let d ← (Readback.graphInput? (graphOf g)).bind (fun v => rootLookup A v id)
    return SocketCausality.Object.fork d.owner (← (absoluteUses d true).head?)) = some (.fork owner cut) at matchName
  rw [input] at matchName
  have label : (rootLookup A t id).bind (fun d => (absoluteUses d true).head?.bind
      (fun h => some (SocketCausality.Object.fork d.owner h))) = some (.fork owner cut) := matchName
  obtain ⟨d,fork,more⟩ := Option.bind_eq_some_iff.mp label
  obtain ⟨h,_,eq⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨e1,e2⟩ := SocketCausality.Object.fork.inj (Option.some.inj eq)
  subst owner cut
  change (do
    let (n,_) ← SocketCausality.resolve g (.fork d.owner h)
    let d' ← (Readback.graphInput? (graphOf g)).bind (fun v => rootLookup A v n)
    return absoluteUses d' arm) = some sites at read
  simp [resolved,input,fork] at read
  have live := (Compiler.CompiledForks.rootLookup_domain A t id).mp (Option.isSome_iff_exists.mpr ⟨_,fork⟩)
  obtain ⟨q,rq⟩ := Option.isSome_iff_exists.mp ((GroupedRequestMachine.rootRequest_domain A t id).mpr live)
  obtain ⟨e,ff,_,_,arms⟩ := GroupedRequestMachine.rootRequest_lexical rq
  cases Option.some.inj (ff.symm.trans fork)
  intro p mem
  exact (arms arm).2 p (by rw [(arms arm).1,read]; exact mem)

def base : History → Addr
  | .source p => p
  | .copy _ _ obj => base obj

theorem base_mark (h : History) (mem : m ∈ h.marks) : m.origin = base h := by
  induction h generalizing m with
  | source p => cases List.mem_singleton.mp mem; rfl
  | copy caller sites obj _ ih =>
    change m ∈ caller.marks.flatMap _ at mem
    obtain ⟨o,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    exact ih (m := b) hb

theorem base_through (q : Request) (b : Bool) (h : History) : base (q.through b h) = base h := by
  cases h with
  | source => rfl
  | copy o paths obj =>
    change base (if _ then obj else History.copy o paths obj) = base obj
    split <;> rfl

def Lexical (t : Term) (q : Request) := ∀ b p, p ∈ q.uses.get b → binderAt t p = some (base q.owner)
def ObjOK (t : Term) : Object → Prop
  | .node _ _ => True
  | .splitter q => Lexical t q
def OK (t : Term) : Origin → Prop
  | .object o => ObjOK t o
  | .front o _ q => ObjOK t o ∧ Lexical t q

private theorem from_request (ok : OK t orig) (hit : orig.request = some q) : Lexical t q := by
  cases orig with
  | object o => cases o <;> cases hit; exact ok
  | front => cases hit; exact ok.2

private theorem copied (known : ObjOK t obj) : ObjOK t (obj.copied q b) := by
  cases obj with
  | node => trivial
  | splitter o =>
    intro i p hp
    exact (known i p hp).trans (congrArg some (base_through q b o.owner).symm)

private theorem reorder (valid : Lexical t q) : Lexical t (ordered q bs) := by
  intro i p h
  cases i
  · exact valid bs.first p h
  · exact valid bs.second p h

theorem birth (lOK : OK t l) (rOK : OK t r) (hit : FrozenSocketOrigins.birth a slot l r = some next) :
    OK t next := by
  unfold FrozenSocketOrigins.birth at hit
  dsimp only at hit
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hit
  let left := a.positive == Tag.dupPos
  have moving : OK t (if left then l else r) := by cases left <;> assumption
  have passive : OK t (if left then r else l) := by cases left <;> assumption
  obtain ⟨q,req,h⟩ := Option.bind_eq_some_iff.mp h
  have valid := from_request moving req
  generalize ho : (if left then r else l) = other at passive
  change (match (if left then r else l) with | .object obj => _ | _ => _) = _ at h
  rw [ho] at h
  cases other with
  | front => contradiction
  | object obj =>
    obtain ⟨rhs,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨route,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases route with
    | copy b =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact copied passive
    | front aux bs => cases h; exact ⟨passive,reorder valid⟩

theorem located (input : Readback.graphInput? (graphOf g) = some t) (hit : FrozenSocketOrigins.locate g tree = some o) :
    OK t o := by
  induction tree generalizing o with
  | output a n l r ih ij =>
    obtain ⟨pos,hp,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨neg,hn,h⟩ := Option.bind_eq_some_iff.mp h
    exact birth (ih hp) (ij hn) h
  | input obj =>
    obtain ⟨⟨id,tag⟩,res,h⟩ := Option.bind_eq_some_iff.mp hit
    cases obj with
    | application | lambda => obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h; cases h; trivial
    | fork owner cut =>
      obtain ⟨_,check,h⟩ := Option.bind_eq_some_iff.mp h
      have isFan : tag = .dupNeg := by cases tag <;> simp_all [guard]
      subst tag
      rw [FrozenSocketOrigins.locate,res] at hit
      have H : (SubdividedSourcePorts.original g (.input (.fork owner cut))).bind
          (fun q => some (Origin.object (.splitter ⟨.source q.owner,cut,q.sides⟩))) = some o := hit
      obtain ⟨q,original,last_⟩ := Option.bind_eq_some_iff.mp H
      obtain ⟨xs,hx,e⟩ := Option.bind_eq_some_iff.mp original
      obtain ⟨ys,hy,e⟩ := Option.bind_eq_some_iff.mp e
      cases e; cases last_
      intro b p mem
      cases b
      · exact original_group input res hx _ mem
      · exact original_group input res hy _ mem

def SourceUses (t : Term) (r : SourceSocketPins.Request) := ∀ b m, m ∈ r.uses.get b →
  m.copies = r.caller.copies ∧ binderAt t m.origin = some r.caller.origin

theorem marks (good : Lexical t q) (read : FrozenSocketOrigins.reqMarks q = some r) : SourceUses t r := by
  unfold FrozenSocketOrigins.reqMarks at read
  split at read <;> try contradiction
  rename_i caller owners
  cases read
  have same := base_mark q.owner (m := caller) (by simp [owners])
  intro b m hm
  cases b <;> obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hm
  · exact ⟨rfl,(good false p mem).trans (congrArg some same.symm)⟩
  · exact ⟨rfl,(good true p mem).trans (congrArg some same.symm)⟩

/-- Extract the lexical laws at an actual body/return contact from its
    pre-interaction key. An equality of four arm tables is not an input. -/
theorem focus (input : Readback.graphInput? (graphOf g) = some t)
    (hit : MultiOwnerBodyReturn.fromKey t g key = some f) :
    f.col.caller = f.row.caller ∧ SourceUses t f.row ∧ SourceUses t f.col ∧
      Source.subtermAt t f.owner.origin = some (.lam f.body) := by
  obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  have L := located input hl
  have R := located input hr
  unfold MultiOwnerBodyReturn.focus? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i body shape
  split at h <;> try contradiction
  obtain ⟨row,ar,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨col,ac,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,same,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have eq : row.caller = col.caller := by
    by_cases yes : row.caller = col.caller
    · exact yes
    · simp [yes,guard] at same
  exact ⟨eq.symm,marks L.2 ar,marks R.2 ac,by assumption⟩

end S8S10.PortOrigin.FrozenRequestBinding
