import S8S10.BodyReturnCheckpoint

namespace S8S10.PortOrigin.BodyReturnExposure

open Source (Addr subtermAt)
open Development (Mark Marked)
open MultiOwnerBodyReturn (Window uses)
open BodyReturnDomain (Focus)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run step)
open SourceMarkWords (address? code)

/-- Use absolute addresses only to locate the named occurrences in this
    snapshot. Every proposed coordinate is then checked against the redex. -/
def cutOf (f : Focus) (s : Marked) := ((address? s (code f.row.caller)).getD []).dropLast
def hostOf (f : Focus) (s : Marked) (c : Addr) := ((address? s (code f.owner)).getD []).drop (c.length+1)
def useOf (s : Marked) (c : Addr) (m : Mark) := ((address? s (code m)).getD []).drop (c.length+2)

private def leafTest (f : Focus) (body : Marked) := (BodyReturnPorts.leaves f.body).all fun p =>
  markAt body p == some (BodyReturnPorts.leafMark f.owner p)

private def useTest (f : Focus) (s body : Marked) (c : Addr) :=
  (uses f.row ++ uses f.col).all fun m =>
    subtermAt body.erase (useOf s c m) == some (.var ((useOf s c m).count .body)) &&
    markAt body (useOf s c m) == some m

/-- Executable on *one* snapshot. It inspects the two decoded requests,
    lexical addresses and the input of the proposed beta. It takes no
    source script, post-state, pairing, or success certificate as input. -/
def expose (f : Focus) (s : Marked) : Option (Addr × Marked) := do
  let c := cutOf f s
  let .app _ (.lam caller body) arg ← subtree s c | none
  let .lam obj inner ← subtree arg (hostOf f s c) | none
  guard (caller == f.row.caller && f.col.caller == f.row.caller && obj == f.owner &&
    inner.erase == f.body && leafTest f inner && useTest f s body c)
  return (c,← step s c)

theorem coordinates (ran : run (initial t) ps = some s) (w : Window f s u) :
    cutOf f s = w.cut ∧ hostOf f s w.cut = w.host ∧
    ∀ m ∈ uses f.row ++ uses f.col, useOf s w.cut m = w.usePath m := by
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
  have call : markAt s (w.cut ++ [.fn]) = some f.row.caller :=
    (DynamicBinderPorts.under w.redex [.fn]).trans rfl
  have object : markAt s (w.cut ++ .arg :: w.host) = some f.owner :=
    (DynamicBinderPorts.under w.redex (.arg :: w.host)).trans (by
      simpa using (DynamicBinderPorts.under w.object []).trans (show markAt (.lam f.owner w.objectBody) [] = _ from rfl))
  refine ⟨by simp [cutOf,SourceMarkWords.address_of_read free call],?_,?_⟩
  · simp [hostOf,SourceMarkWords.address_of_read free object,List.drop_append]
  · intro m mem
    have h := List.all_eq_true.mp w.boundUses m mem
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have leaf := (DynamicBinderPorts.under w.redex (.fn :: .body :: w.usePath m)).trans h.2
    simp [useOf,SourceMarkWords.address_of_read free leaf,List.drop_append]

theorem found (out : expose f s = some (c,u)) : ∃ w : Window f s u, w.cut = c := by
  unfold expose at out
  dsimp only at out
  obtain ⟨red,redex,out⟩ := Option.bind_eq_some_iff.mp out
  split at out <;> try contradiction
  rename_i app caller body arg
  obtain ⟨o_,object,out⟩ := Option.bind_eq_some_iff.mp out
  split at out <;> try contradiction
  rename_i obj inner
  obtain ⟨_,test,h⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨v,fire,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have ok {b : Bool} {z : Unit} (h : (guard (b = true) : Option Unit) = some z) : b = true := by cases b <;> simp_all [guard]
  have flags := ok test
  simp only [Bool.and_eq_true,beq_iff_eq] at flags
  obtain ⟨⟨⟨⟨⟨call,same⟩,objEq⟩,shape⟩,leaves⟩,uses_⟩ := flags
  subst caller obj
  exact ⟨⟨_,_,_,app,body,arg,inner,fire,redex,same,object,shape,leaves,uses_⟩,rfl⟩

theorem finds (ran : run (initial t) ps = some s) (w : Window f s u) : expose f s = some (w.cut,u) := by
  obtain ⟨cut,host,use⟩ := coordinates ran w
  have uses_ : useTest f s w.callerBody w.cut = true := by
    apply List.all_eq_true.mpr
    intro m mem
    simpa [use m mem] using List.all_eq_true.mp w.boundUses m mem
  simp [expose,cut,host,w.redex,w.object,w.caller,w.shape,
    (show leafTest f w.objectBody = true from w.leaves),uses_,w.step,guard]

theorem expose_iff (ran : run (initial t) ps = some s) :
    expose f s = some (c,u) ↔ ∃ w : Window f s u, w.cut = c :=
  ⟨found,fun ⟨w,h⟩ => h ▸ finds ran w⟩

/-- Existence of a window on any finite source history is now a search
    over source histories alone. No assignment of four ports or source
    coordinates is guessed by the certificate. -/
theorem hasWindow_iff : MultiOwnerBodyReturn.HasWindow t f ↔
    ∃ ps s, run (initial t) ps = some s ∧ (expose f s).isSome = true := by
  constructor
  · rintro ⟨ps,s,u,h,⟨w⟩⟩
    exact ⟨ps,s,h,Option.isSome_iff_exists.mpr ⟨_,finds h w⟩⟩
  · rintro ⟨ps,s,h,ok⟩
    obtain ⟨⟨c,u⟩,e⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨w,_⟩ := found e
    exact ⟨ps,s,u,h,⟨w⟩⟩

end S8S10.PortOrigin.BodyReturnExposure
