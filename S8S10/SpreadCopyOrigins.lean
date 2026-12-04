import S8S10.NestedSpreadPhysical
import S8S10.ForkChainLabels

namespace S8S10.PortOrigin.SpreadCopyOrigins

open Source (Addr)
open Compiler.CompiledForks (Origin rootLookup)
open GroupedRequestMachine (rootRequest)
open GroupedRequestOrigins (Label History Request)

/-- Choices are newest first. Each names the original compiler fork, even
    when the request reached this lambda through another lambda's body. -/
structure Object where
  location : Addr
  choices : List (Nat × Bool)
  deriving DecidableEq, Repr

inductive OriginAt where
  | object (obj : Object)
  | fork (original : Nat)
  | front (obj : Object) (side : LamSide) (original : Nat)
  | moving (original : Nat)
  deriving DecidableEq, Repr

def OriginAt.request : OriginAt → Option Nat
  | .object _ => none
  | .fork id | .front _ _ id | .moving id => some id

def initial (g : Net Tag) (t : Term) (fork : Nat → Option Origin) (id : Nat) : Tag → Option OriginAt
  | .lam => ((syntaxLocations g [] (.port 0 0) t).lookup (.lambda id)).map fun p => .object ⟨p,[]⟩
  | .dupNeg => (fork id).map fun _ => .fork id
  | _ => none

def output (obj : Object) (id : Nat) : Tag → Nat → Option OriginAt
  | .lam,0 => some (.object {obj with choices := (id,false) :: obj.choices})
  | .lam,1 => some (.object {obj with choices := (id,true) :: obj.choices})
  | .dupPos,2 => some (.front obj .binder id)
  | .dupNeg,3 => some (.front obj .body id)
  | _,_ => none

def lappOutput (original : Nat) : Tag → Nat → Option OriginAt
  | .dupNeg,2 | .dupNeg,3 => some (.moving original)
  | _,_ => none

/-- Follow lambda-copy slots and the two negative fronts that propagate
    the request through a frozen application. Other births have no
    derivation in this fragment. A consumed handle cannot refer back to
    an older cell, including when an address is later reused. -/
def history (base : Nat → Tag → Option OriginAt) : List Frame → Nat → Tag → Option OriginAt
  | [],id,tag => base id tag
  | f :: fs,id,tag =>
    if id < f.before.nextId then
      if id = f.positiveId ∨ id = f.negativeId then none else history base fs id tag
    else if f.action.positive = .lam ∧ f.action.negative = .dupNeg then do
      let .object obj ← history base fs f.positiveId .lam | none
      let key ← (history base fs f.negativeId .dupNeg).bind OriginAt.request
      output obj key tag (id - f.before.nextId)
    else if f.action.positive = .lapp ∧ f.action.negative = .dupNeg then do
      let key ← (history base fs f.negativeId .dupNeg).bind OriginAt.request
      lappOutput key tag (id - f.before.nextId)
    else none

def atNode (r : RefState) (id : Nat) (tag : Tag) : Option OriginAt := do
  let t ← r.source?
  history (initial r.initialNet t (SourcePlacementRecovery.fork? r)) r.past id tag

private def key (A : Placement) (t : Term) (id : Nat) : Request :=
  (rootRequest A t id).getD ⟨.source [],[],⟨[],[]⟩⟩

def Object.render (A : Placement) (t : Term) (obj : Object) : History :=
  obj.choices.foldr (fun (id,b) h => (key A t id).through b h) (.source obj.location)

def OriginAt.render (A : Placement) (t : Term) : OriginAt → Label
  | .object obj => .syntax (obj.render A t)
  | .fork n => .fork (key A t n)
  | .front obj side n => .front (key A t n) (some (obj.render A t,side))
  | .moving n => .front (key A t n) none

theorem render_fork (q : rootRequest A t n = some req) :
    (OriginAt.fork n).render A t = .fork req := by simp [OriginAt.render,key,q]

theorem render_front (q : rootRequest A t n = some req) :
    (OriginAt.front obj side n).render A t = .front req (some (obj.render A t,side)) := by simp [OriginAt.render,key,q]

variable {id : Nat} {n l : OriginAt}

private theorem base_sound
    (hit : initial (compileRoot A t) t (rootLookup A t) id tag = some label) :
    GroupedRequestMachine.seed A t id tag = some (label.render A t) := by
  cases tag <;> simp only [initial] at hit <;> try contradiction
  · obtain ⟨p,loc,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact (IdentityForkPhysicalPorts.seed_lam loc).2
  · obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    have mem := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨d,found⟩)
    obtain ⟨q,h⟩ := Option.isSome_iff_exists.mp ((GroupedRequestMachine.rootRequest_domain ..).mpr mem)
    simp [GroupedRequestMachine.seed,h,OriginAt.render,key]

private theorem output_sound (hit : output obj id tag slot = some label) (req : n.request = some id) :
    GroupedRequestOrigins.localNewborn .lam .dupNeg (some (.syntax (obj.render A t)))
      (some (n.render A t)) ForkChainLabels.lamPatch slot = some (label.render A t) := by
  have move : (n.render A t).request = some (key A t id) := by
    cases n <;> simp_all [OriginAt.request,OriginAt.render,Label.request]
  change ((n.render A t).request >>= fun q => GroupedRequestOrigins.spread ForkChainLabels.lamPatch
    false .lam q (some (.syntax (obj.render A t))) slot) = _
  rw [move]
  unfold output at hit
  split at hit <;> cases hit <;> rfl

private theorem history_sound {phys : FrontCopyReplay.Labels} {base : Nat → Tag → Option OriginAt}
    (sound : ∀ {i a l}, base i a = some l → phys i a = some (l.render A t))
    (hit : history base fs id tag = some l) :
    FrontCopyReplay.history phys fs id tag = some (l.render A t) := by
  induction fs generalizing id tag l with
  | nil => exact sound hit
  | cons f fs ih =>
    simp only [history] at hit
    simp only [FrontCopyReplay.history,FrontCopyReplay.advance]
    split at hit
    · rename_i old
      rw [if_pos old]
      split at hit
      · contradiction
      · rename_i kept
        exact (if_neg kept).trans (ih hit)
    · rename_i fresh
      rw [if_neg fresh]
      split at hit
      · rename_i types
        obtain ⟨a,b⟩ := types
        obtain ⟨obj,hp,more⟩ := Option.bind_eq_some_iff.mp hit
        cases obj with
        | object obj =>
          obtain ⟨id,req,out⟩ := Option.bind_eq_some_iff.mp more
          obtain ⟨n,hn,nr⟩ := Option.bind_eq_some_iff.mp req
          simp only [a,b,IdentityNativeMeeting.native_patch,ih hp,ih hn,FrontCopyMachine.newborn]
          exact output_sound out nr
        | _ => contradiction
      · split at hit
        · rename_i types
          obtain ⟨a,b⟩ := types
          obtain ⟨origin,req,out⟩ := Option.bind_eq_some_iff.mp hit
          obtain ⟨n,hn,nr⟩ := Option.bind_eq_some_iff.mp req
          let rhs := (nativeRhs false .lapp .dupNeg).getD default
          have choice (d : Bool) : nativeRhs d .lapp .dupNeg = some rhs := by cases d <;> rfl
          have stored : (n.render A t).request = some (key A t origin) := by
            cases n <;> simp_all [OriginAt.request,OriginAt.render,Label.request]
          simp only [a,b,choice,ih hn,FrontCopyMachine.newborn]
          change ((n.render A t).request >>= fun q => GroupedRequestOrigins.spread rhs false .lapp q _ _) = _
          rw [stored]
          generalize id - f.before.nextId = slot at out ⊢
          unfold lappOutput at out
          split at out <;> cases out <;> rfl
        · contradiction

theorem records (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : atNode r id tag = some l) : FrontCopyReplay.records r id tag = some (l.render A t) := by
  have forks : SourcePlacementRecovery.fork? r = rootLookup A t := funext (SourcePlacementRecovery.fork_of_steps closed pre)
  simp only [atNode,RefState.source_of_steps closed pre,RefState.initialNet_of_steps pre,forks] at hit
  rw [FrontCopyReplay.records,FrontCopySeed.seed_of_steps closed pre]
  exact history_sound (fun h => base_sound h) hit

private theorem linked_fold (ok : CompilerForkPath.linked (compileRoot A t) (rootLookup A t) xs last = true)
    (h : History) :
    ForkChainLabels.foldCopies A t xs (some (.syntax h)) =
      some (.syntax (xs.foldl (fun acc (n,b) => (key A t n).through b acc) h)) := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,b⟩ := x
    obtain ⟨edge,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨d,_,found,_,_,_,_⟩ := CompilerForkPath.edge_spec edge
    have mem := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨d,found⟩)
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp ((GroupedRequestMachine.rootRequest_domain ..).mpr mem)
    simp only [ForkChainLabels.foldCopies,hq,Option.map_some,List.foldl_cons]
    rw [ForkChainLabels.copy_birth,ih tail]
    simp [key,hq]

/-- Decode the actual two auxiliary sockets of a front through any number
    of linked copies, including spreads driven by previously generated fans. -/
theorem ports (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : atNode r id tag = some (.front obj side last))
    (path : CompilerForkPath.linked (compileRoot A t) (rootLookup A t) obj.choices.reverse last = true)
    (fork : rootLookup A t last = some d) (b : Bool) :
    Label.ports (FrontCopyReplay.records r id tag) b =
      some ((GroupedRequestMachine.absoluteUses d b).map fun p =>
        (⟨⟨obj.location,[]⟩,side,⟨p,[]⟩⟩ : Lineage.Port)) := by
  obtain ⟨d',found,pins⟩ := ForkChainLabels.linked_ports obj.location path
  cases Option.some.inj (found.symm.trans fork)
  have mem := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,found⟩)
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp ((GroupedRequestMachine.rootRequest_domain ..).mpr mem)
  have folded := linked_fold path (.source obj.location)
  simp only [List.foldl_reverse] at folded
  have pin := pins side b
  rw [folded,hq,Option.map_some,ForkChainLabels.front_birth] at pin
  rw [records closed pre hit]
  simpa only [OriginAt.render,key,hq,Option.getD_some,Object.render] using pin

end S8S10.PortOrigin.SpreadCopyOrigins
