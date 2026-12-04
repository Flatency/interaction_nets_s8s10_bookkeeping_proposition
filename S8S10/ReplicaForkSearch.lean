import S8S10.ForkChildSearch

namespace S8S10.PortOrigin.ReplicaForkSearch

open Source (Addr)
open Compiler (Builder emit useLocations)
open Compiler.BinderUsePartition (layout Tree)
open Compiler.CompiledForks (Origin rootLookup)
open GroupedRequestMachine (absoluteUses)
open ForkChildReference (Fork)

private theorem layout_unique (b : Term) (A path sink) (s : Builder) (start : Nat)
    (x : (layout start (useLocations A path sink s 0 b)).find i = some (l,r))
    (y : (layout start (useLocations A path sink s 0 b)).find j = some (l',r'))
    (hi : r.uses.head?.map Prod.fst = some key) (hj : r'.uses.head?.map Prod.fst = some key) : i = j := by
  obtain ⟨leaves,bal,_⟩ := Compiler.BinderUsePartition.layout_spec start (useLocations A path sink s 0 b)
  exact Tree.fork_identified_by_cut Prod.fst bal
    (by rw [leaves]; exact Compiler.location_paths_nodup b A path sink s 0) x y hi hj

private theorem identified (t : Term)
    (first : Compiler.CompiledForks.lookup A i path sink s t = some d)
    (second : Compiler.CompiledForks.lookup A j path sink s t = some e)
    (owner : d.owner = e.owner) (left : d.right.uses.head?.map Prod.fst = some key)
    (right : e.right.uses.head?.map Prod.fst = some key) : i = j := by
  induction t generalizing d e path sink s with
  | var => contradiction
  | lam b ih =>
    simp only [Compiler.CompiledForks.lookup] at first second
    split at first <;> split at second
    · obtain ⟨⟨_,_⟩,h,rfl⟩ := Option.map_eq_some_iff.mp first
      obtain ⟨⟨_,_⟩,k,rfl⟩ := Option.map_eq_some_iff.mp second
      exact layout_unique b _ _ _ _ _ h k left right
    · obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp first
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp second
      cases owner
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp first
      obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp second
      cases owner
    · obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp first
      obtain ⟨_,k,rfl⟩ := Option.map_eq_some_iff.mp second
      exact ih h k (List.cons.inj owner).2 left right
  | app f a hf ha =>
    simp only [Compiler.CompiledForks.lookup] at first second
    cases mode : A path <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at first second <;>
      split at first <;> split at second <;>
      obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp first <;>
      obtain ⟨_,k,rfl⟩ := Option.map_eq_some_iff.mp second <;>
      first | exact hf h k (List.cons.inj owner).2 left right |
        exact ha h k (List.cons.inj owner).2 left right | cases owner

private theorem local_cut (h : (absoluteUses d true).head? = some divider) :
    ∃ rel, d.right.uses.head?.map Prod.fst = some rel ∧ divider = d.owner ++ .body :: rel := by
  cases hr : d.right.uses with
  | nil => simp [absoluteUses,hr] at h
  | cons x xs => exact ⟨x.1,rfl,by simpa [absoluteUses,hr] using h.symm⟩

theorem identified_by_name (first : rootLookup A t i = some d) (second : rootLookup A t j = some e)
    (owner : d.owner = e.owner) (left : (absoluteUses d true).head? = some divider)
    (right : (absoluteUses e true).head? = some divider) : i = j := by
  obtain ⟨l,hl,rfl⟩ := local_cut left
  obtain ⟨z,hz,eq⟩ := local_cut right
  have same : l = z := by simpa [owner] using eq
  exact identified t first second owner hl (same.symm ▸ hz)

private def entries (r : RefState) : List Fork :=
  r.initialNet.nodes.filterMap fun (id,tag) => do
    guard (tag == .dupNeg)
    return ⟨id,← SourcePlacementRecovery.fork? r id⟩

private def named (owner divider : Addr) (f : Fork) : Bool :=
  f.origin.owner == owner && (absoluteUses f.origin true).head? == some divider

/-- Look up the whole compiler split by two syntax coordinates. Physical
    handles are recovered outputs. They never identify a site across runs. -/
def lookup (r : RefState) (owner divider : Addr) : Option Fork :=
  (entries r).find? (named owner divider)

private theorem member (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    f ∈ entries r ↔ rootLookup A t f.inputId = some f.origin := by
  constructor
  · intro h
    obtain ⟨⟨n,tag⟩,_,rest⟩ := List.mem_filterMap.mp h
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨d,found,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e
    exact (SourcePlacementRecovery.fork_of_steps ct pre n).symm.trans found
  · intro got
    have hit := (SourcePlacementRecovery.fork_of_steps ct pre f.inputId).trans got
    have mem := (SourcePlacementRecovery.fork_domain ct pre f.inputId).mp
      (Option.isSome_iff_exists.mpr ⟨f.origin,hit⟩)
    exact List.mem_filterMap.mpr ⟨(f.inputId,.dupNeg),mem,by simp [guard,hit]⟩

theorem lookup_sound (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : lookup r owner divider = some f) :
    rootLookup A t f.inputId = some f.origin ∧ f.origin.owner = owner ∧
    (absoluteUses f.origin true).head? = some divider := by
  have key : named owner divider f := List.find?_some hit
  exact ⟨(member ct pre).mp (List.mem_of_find?_eq_some hit),by simpa [named] using key⟩

/-- Every compiled fork with this source name appears in the search and
    has the same handle as the one found, at every reachable input prefix. -/
theorem lookup_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    lookup r owner divider = some f ↔ rootLookup A t f.inputId = some f.origin ∧
      f.origin.owner = owner ∧ (absoluteUses f.origin true).head? = some divider := by
  refine ⟨lookup_sound ct pre,?_⟩
  rintro ⟨got,own,cut⟩
  have present : (lookup r owner divider).isSome :=
    List.find?_isSome.mpr ⟨f,(member ct pre).mpr got,by simp [named,own,cut]⟩
  obtain ⟨other,found⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨record,own',cut'⟩ := lookup_sound ct pre found
  have ids := identified_by_name record got (own'.trans own.symm) cut' cut
  have orig := Option.some.inj (record.symm.trans (ids.symm ▸ got))
  cases f
  cases other
  simp only at ids orig
  subst_vars
  exact found

/-- A feasible causal leaf resolves to precisely its two ordered source
    groups. This connects the numerical lookup back to the named history. -/
theorem of_leaf (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (leaf : SocketCausality.feasible r.initialNet (.input (.fork owner divider)) .dupNeg = true) :
    ∃ f, lookup r owner divider = some f ∧ ∀ b,
      SocketCausality.groups r.initialNet (.input (.fork owner divider)) b = some (absoluteUses f.origin b) := by
  obtain ⟨id,d,got,own,cut,groups⟩ := SocketCausality.fork_origin ct pre leaf
  exact ⟨⟨id,d⟩,(lookup_iff ct pre).mpr ⟨got,own,cut⟩,groups⟩

theorem groups_of_lookup (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (leaf : SocketCausality.feasible r.initialNet (.input (.fork owner divider)) .dupNeg = true)
    (hit : lookup r owner divider = some f) (b : Bool) :
    SocketCausality.groups r.initialNet (.input (.fork owner divider)) b = some (absoluteUses f.origin b) := by
  obtain ⟨_,found,groups⟩ := of_leaf ct pre leaf
  obtain rfl := Option.some.inj (found.symm.trans hit)
  exact groups b

private theorem forks_kept (path : Schedule.Trace (RefFire o) fs r u) :
    SourcePlacementRecovery.fork? u = SourcePlacementRecovery.fork? r := by
  funext id
  simp only [SourcePlacementRecovery.fork?,SourcePlacementRecovery.placement,RefState.source?,
    RefState.initialNet_steps path.steps]

theorem retained (path : Schedule.Trace (RefFire o) fs r u) (owner divider : Addr) :
    lookup u owner divider = lookup r owner divider := by
  simp only [lookup,entries,RefState.initialNet_steps path.steps,forks_kept path]

abbrev edge (r : RefState) (parent : Fork) (side : Bool) (child : Fork) :=
  CompilerForkPath.edge r.initialNet (SourcePlacementRecovery.fork? r) parent.inputId side child.inputId

theorem edge_sound (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hp : lookup r po pd = some parent) (hh : lookup r co cd = some child)
    (wire : edge r parent side child = true) :
    r.initialNet.HasWire (.port parent.inputId (if side then 2 else 1)) (.port child.inputId 0) ∧
    parent.origin.owner = child.origin.owner ∧ CompilerForkPath.arm parent.origin side = CompilerForkPath.positions child.origin := by
  obtain ⟨a,c,ha,hc,w,h,l⟩ := CompilerForkPath.edge_spec wire
  have parentFork := (SourcePlacementRecovery.fork_of_steps ct pre parent.inputId).trans (lookup_sound ct pre hp).1
  have childFork := (SourcePlacementRecovery.fork_of_steps ct pre child.inputId).trans (lookup_sound ct pre hh).1
  obtain rfl := Option.some.inj (ha.symm.trans parentFork)
  obtain rfl := Option.some.inj (hc.symm.trans childFork)
  exact ⟨w,h,l⟩

theorem edge_retained (path : Schedule.Trace (RefFire o) fs r u) :
    edge u parent side child = edge r parent side child := by
  simp only [edge,RefState.initialNet_steps path.steps,forks_kept path]

/-- At the T D source cut the copied right arm is a genuine compiler
    child, and the argument fork is the root of its own lambda's tree. -/
theorem triple_dup_edges :
    let t := Term.app ForkChildWindow.triple ReferenceExamples.dupTerm
    let r := refInit allLAPP t
    (do
      let outer ← lookup r [.fn] [.fn,.body,.fn,.arg]
      let child ← lookup r [.fn] [.fn,.body,.arg]
      let inner ← lookup r [.arg] [.arg,.body,.arg]
      return edge r outer true child &&
        (ForkChainMeeting.rootFork r.initialNet t [.fn] == some outer.inputId) &&
        (ForkChainMeeting.rootFork r.initialNet t [.arg] == some inner.inputId)) = some true := by decide +kernel

end S8S10.PortOrigin.ReplicaForkSearch
