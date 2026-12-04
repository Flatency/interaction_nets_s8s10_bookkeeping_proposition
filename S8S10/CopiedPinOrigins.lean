import S8S10.DynamicCopySockets

namespace S8S10.PortOrigin.CopiedPinOrigins

open Source (Addr)
open Development (Mark)
open DynamicBinderPorts (Label Fork)
open DynamicCopySockets (pin reorder)
open GroupedRequestMachine (absoluteUses)
open Compiler.CompiledForks (rootLookup)

private def distinctLayout (a : Action) (slot : Nat) :=
  (PropagatedSocket.frontLayout a slot).all fun (_,_,bs) => bs.first != bs.second

/-- The two auxiliaries of every native travelling fan read different arms
    of the moving request. Slots beyond the native patch cannot decode. -/
theorem layout_distinct (layout : PropagatedSocket.frontLayout a slot = some (left,aux,bs)) :
    bs.first ≠ bs.second := by
  have all (a : Action) (slot : Nat) : distinctLayout a slot = true := by
    obtain ⟨p,n,bit⟩ := a
    have reduce : ∀ (p n : Tag) (b : Bool) (slot : Fin 4), distinctLayout ⟨p,n,some b⟩ slot = true := by
      intro p n
      cases p <;> cases n <;> decide +kernel
    rcases slot with _ | (_ | (_ | (_ | slot)))
    all_goals first
      | exact reduce p n (bit.getD false) ⟨_,by decide⟩
      | skip
    cases p <;> cases n <;> cases bit with
      | none => rfl
      | some b => cases b <;> rfl
  simpa [distinctLayout,layout] using all a slot

private def Separate (f : Fork) := f.uses.first.origin ≠ f.uses.second.origin

private def Valid : Label → Prop
  | .object _ => True
  | .fork q | .moving q | .front _ q => Separate q

private theorem reordered (good : Separate f) (distinct : bs.first ≠ bs.second) : Separate (reorder f bs) := by
  rcases bs with ⟨i,j⟩
  cases i <;> cases j <;> first | contradiction | exact good | exact Ne.symm good

private theorem seed (l : SocketCausality.groups g (.input (.fork owner cut)) false = some [x])
    (r : SocketCausality.groups g (.input (.fork owner cut)) true = some [y]) : x ≠ y := by
  let initial := Readback.graphInput? (graphOf g)
  let label := SocketCausality.resolve g (.fork owner cut)
  have group (b : Bool) : SocketCausality.groups g (.input (.fork owner cut)) b =
      (do
        let (i,_) ← label
        let d ← initial.bind fun t => rootLookup (SourcePlacementRecovery.fromGraph g) t i
        return absoluteUses d b) := rfl
  rw [group] at l r
  obtain ⟨⟨id,tag⟩,res,h⟩ := Option.bind_eq_some_iff.mp l
  obtain ⟨d,find,e⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,input,hit⟩ := Option.bind_eq_some_iff.mp find
  have xs : absoluteUses d false = [x] := Option.some.inj e
  have ys : absoluteUses d true = [y] := by simpa [res,input,hit] using r
  have live := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
  obtain ⟨_,got,ok⟩ := Compiler.CompiledForks.compileRoot_fork _ t id live
  cases Option.some.inj (got.symm.trans hit)
  intro same
  obtain ⟨u,inL,eq⟩ := List.mem_map.mp (show x ∈ absoluteUses d false by simp [xs])
  obtain ⟨v,inR,eq'⟩ := List.mem_map.mp (show x ∈ absoluteUses d true by simp [ys,same])
  have identical : v.1 = u.1 := by simpa using eq'.trans eq.symm
  exact ok.separate _ (List.mem_map_of_mem inL) (identical ▸ List.mem_map_of_mem inR)

private theorem guard_true {b : Bool} (h : (guard (b = true) : Option Unit) = some u) : b = true := by
  cases b <;> simp_all [guard]

private theorem output (po : Valid p) (no : Valid n) (read : DynamicBinderPorts.output a slot p n = some l) :
    Valid l := by
  unfold DynamicBinderPorts.output at read
  obtain ⟨_,pass,h⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨moving,req,h⟩ := Option.bind_eq_some_iff.mp h
  have mv : Valid (if a.positive == Tag.dupPos then p else n) := by split <;> assumption
  have ob : Valid (if a.positive == Tag.dupPos then n else p) := by split <;> assumption
  have good : Separate moving := by
    generalize e : (if a.positive == Tag.dupPos then p else n) = parent at mv req
    cases parent <;> cases req <;> exact mv
  obtain ⟨rhs,patch,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨way,route,h⟩ := Option.bind_eq_some_iff.mp h
  generalize e : (if a.positive == Tag.dupPos then n else p) = obj at ob h
  cases way with
  | copy b =>
    cases obj <;> cases h <;> first | trivial | exact ob
  | front aux bs =>
    have yes := (Bool.and_eq_true_iff.mp (guard_true pass)).2
    have passed : (a.positive == Tag.dupPos || a.negative == Tag.dupNeg) = true := by simp [yes]
    have lay : PropagatedSocket.frontLayout a slot = some (a.positive == .dupPos,aux,bs) := by
      simp only [PropagatedSocket.frontLayout,passed,guard,if_true,patch,bind,Option.bind,route]; rfl
    have inherit := reordered good (layout_distinct lay)
    cases obj <;> try contradiction
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> first | cases h; exact inherit | skip
    split at h <;> cases h; exact inherit

private theorem lapp (valid : Valid n) (read : DynamicBinderPorts.lappFront slot n = some label) :
    Valid label := by
  obtain ⟨req,rq,h⟩ := Option.bind_eq_some_iff.mp read
  have good : Separate req := by cases n <;> cases rq <;> exact valid
  obtain ⟨rhs,patch,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨way,route,h⟩ := Option.bind_eq_some_iff.mp h
  cases way with
  | copy => contradiction
  | front aux bs =>
    cases h
    have lay : PropagatedSocket.frontLayout (actionOf .lapp .dupNeg false) slot = some (false,aux,bs) := by
      change (do
        let patch ← nativeRhs false .lapp .dupNeg
        let .front k order ← GroupedRequestOrigins.route patch false .lapp slot | none
        return (false,k,order)) = _
      simp [patch,route]
    exact reordered good (layout_distinct lay)

private theorem decode (hit : DynamicBinderPorts.decode g tree = some label) : Valid label := by
  induction tree generalizing label with
  | input obj =>
    cases obj with
    | application => contradiction
    | lambda => cases hit; trivial
    | fork owner cut =>
      obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp hit
      split at h <;> try contradiction
      obtain ⟨ys,hy,h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> try contradiction
      cases h
      exact seed hx hy
  | output a slot pos neg ih ij =>
    simp only [DynamicBinderPorts.decode] at hit
    split at hit
    · obtain ⟨_,hp,h⟩ := Option.bind_eq_some_iff.mp hit
      exact lapp (ij hp) h
    · obtain ⟨_,hp,h⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,hn,h⟩ := Option.bind_eq_some_iff.mp h
      exact output (ih hp) (ij hn) h

/-- An arbitrary successful request preserves the two different lexical use
    addresses of an original binary fork through fronts and copies. -/
theorem request_origins (hit : DynamicCopySockets.request g tree = some q) :
    q.uses.first.origin ≠ q.uses.second.origin := by
  change Separate q
  induction tree generalizing q with
  | input obj =>
    obtain ⟨label,dl,req⟩ := Option.bind_eq_some_iff.mp hit
    have v := decode dl
    cases label <;> cases req <;> exact v
  | output a slot pos neg ih ij =>
    simp only [DynamicCopySockets.request] at hit
    cases lay : PropagatedSocket.frontLayout a slot with
    | some v =>
      obtain ⟨left,aux,bs⟩ := v
      obtain ⟨_,rq,rfl⟩ := Option.map_eq_some_iff.mp (by
        rw [lay] at hit
        cases left <;> exact hit : (DynamicCopySockets.request g (if left then pos else neg)).map
          (reorder · bs) = some q)
      apply reordered _ (layout_distinct lay)
      split at rq <;> first | exact ih rq | exact ij rq
    | none =>
      rw [lay] at hit
      obtain ⟨label,dl,req⟩ := Option.bind_eq_some_iff.mp hit
      have v := decode dl
      cases label <;> cases req <;> exact v

/-- Both pins inherit their caller, object and child from the same producer
    socket. The native branch order distinguishes their original use addresses. -/
theorem pins (leftPin : pin g tree false = some x) (rightPin : pin g tree true = some y) :
    x.caller = y.caller ∧ x.object = y.object ∧ x.child = y.child ∧ x.use.origin ≠ y.use.origin := by
  cases tree with
  | input => contradiction
  | output a slot pos neg =>
    obtain ⟨⟨left,aux,bs⟩,lay,h⟩ := Option.bind_eq_some_iff.mp leftPin
    obtain ⟨q,rq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨obj,child⟩,focus,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [pin,lay,bind,Option.bind,rq,focus] at rightPin
    cases rightPin
    refine ⟨rfl,rfl,rfl,?_⟩
    have sep := request_origins rq
    have order := layout_distinct lay
    rcases bs with ⟨u,v⟩
    cases u <;> cases v <;> first | contradiction | exact sep | exact Ne.symm sep

theorem pin_origins (leftPin : pin g tree false = some x) (rightPin : pin g tree true = some y) :
    x.use.origin ≠ y.use.origin := (pins leftPin rightPin).2.2.2

theorem pin_uses (leftPin : pin g tree false = some x) (rightPin : pin g tree true = some y) :
    x.use ≠ y.use := fun same => pin_origins leftPin rightPin (congrArg Mark.origin same)

end S8S10.PortOrigin.CopiedPinOrigins
