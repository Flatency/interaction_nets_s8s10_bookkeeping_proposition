import S8S10.OmegaDynamicCoverage
import S8S10.PublicPrefixReplay
import S8S10.FrozenFanWindow

namespace S8S10.PortOrigin.OmegaFrozenHistory

open OmegaDynamicSource (call parents spread arm)
open FrozenFanContact (Births Site describe appMark)
open SocketCausality (Tree atNode)
open ReferenceExamples (omega)
open FiniteSourceHistory (run initial)

/-- The application in the argument copy survives at the second LAPP
    copy output. Each generation has its own moving body fan. -/
def application : Nat → Tree
  | 0 => .input (.application [.arg,.body])
  | k+1 => DynamicBinderAncestry.lappOut 1 (application k) (spread (parents k) 3)

def producers (k : Nat) (column argument : Bool) : Births :=
  ⟨(parents k).object,(parents k).request,(parents k).inner,application k,column,argument⟩

def site (k : Nat) (column argument : Bool) : Site :=
  let c := call k
  ⟨c.arg.ports.owner,c.fn.ports,c.arg.ports,c.arg.appMark,column,argument⟩

theorem application_mark (A : Placement) (k : Nat) :
    appMark (compileRoot A omega) (application k) = some (call k).arg.appMark := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have gen := OmegaDynamicSource.correspondence A k
    simp only [application,DynamicBinderAncestry.lappOut,appMark,spread,DynamicBinderPorts.decode,
      gen.1,gen.2.1,ih]
    rfl

theorem described (A : Placement) (k : Nat) (column argument : Bool) :
    describe (compileRoot A omega) (producers k column argument) = some (site k column argument) := by
  obtain ⟨req,obj,fork⟩ := OmegaDynamicCoverage.generated A k
  simp only [describe,producers,DynamicBinderAncestry.parse_complete req,
    DynamicBinderAncestry.parse_complete obj,DynamicBinderAncestry.parse_complete fork,application_mark]
  rfl

private theorem exposed (k : Nat) (b : Bool) : FrozenFanContact.Exposed (site k b b) (call k).term := by
  let c := call k
  refine ⟨⟨[],[],OmegaDynamicSource.window c⟩,[],fun eq =>
    (OmegaDynamicSource.distinct k).1 (congrArg Development.Mark.origin eq),rfl,?_,?_⟩
  · exact DynamicBinderPorts.found_use (OmegaDynamicSource.find c.arg (OmegaDynamicSource.distinct k).2 b)
  · intro i
    exact ⟨arm i,DynamicBinderPorts.found_use (OmegaDynamicSource.find c.fn (OmegaDynamicSource.distinct k).1 i)⟩

theorem four (k : Nat) (b i j : Bool) :
    let d := site k b b
    d.cell (call k).term i j = some (if i = j then [d.wire i] else []) :=
  FrozenFanContact.cells_of_exposed (FiniteSourceHistory.reach_of_run (OmegaDynamicSource.source_history k))
    (exposed k b) i j

/-- The source history and the equality of the two independently recovered
    operand positions are forced by lexical exposure. -/
theorem exposed_iff (legal : run (initial omega) moves = some s) :
    FrozenFanContact.Exposed (site k col arg) s ↔ moves = List.replicate k [] ∧ col = arg := by
  constructor
  · rintro ⟨c,app,_,_,operand,_⟩
    obtain ⟨ms,_,_⟩ := OmegaDynamicSource.history_unique legal c.window
    have eq := Option.some.inj (legal.symm.trans (ms ▸ OmegaDynamicSource.source_history k))
    subst s
    have reach := FiniteSourceHistory.reach_of_run (OmegaDynamicSource.source_history k)
    have canon := DynamicBinderContact.recover reach (OmegaDynamicSource.window (call k))
    have actual := DynamicBinderContact.recover reach c.window
    have ceq : c = ⟨[],[],OmegaDynamicSource.window (call k)⟩ := Option.some.inj (actual.symm.trans canon)
    subst c
    have use := (DynamicBinderContact.find_col reach (OmegaDynamicSource.window (call k))).mpr operand
    have path := Option.some.inj ((OmegaDynamicSource.find (call k).arg (OmegaDynamicSource.distinct k).2 col).symm.trans use)
    have last := congrArg List.getLast? path
    refine ⟨ms,?_⟩
    cases col <;> cases arg <;> first | rfl | simp [arm,site] at last
  · rintro ⟨rfl,rfl⟩
    obtain rfl := Option.some.inj (legal.symm.trans (OmegaDynamicSource.source_history k))
    exact exposed k col

/-- Test only the causal producers and their native slots. The generation is
    obtained from the fork ancestry; the column and operand bits are separate. -/
def coordinates (r : RefState) (p n : Nat) : Option (Nat × Bool × Bool) := do
  let x ← atNode r p .dupPos
  let y ← atNode r n .dupNeg
  let b ← FrozenFanContact.births x y
  let k := OmegaDynamicCoverage.depth b.fork
  let candidate := producers k b.column b.argument
  guard (x == candidate.pos && y == candidate.neg)
  return (k,b.column,b.argument)

theorem coordinates_iff : coordinates r p n = some (k,col,arg) ↔
    atNode r p .dupPos = some (producers k col arg).pos ∧ atNode r n .dupNeg = some (producers k col arg).neg := by
  constructor
  · intro h
    obtain ⟨x,px,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,ny,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    simp only [guard] at ok
    split at ok <;> try contradiction
    obtain ⟨a,z⟩ := Bool.and_eq_true_iff.mp (by assumption : (_ == _ && _ == _) = true)
    exact ⟨px.trans (congrArg some (beq_iff_eq.mp a)),ny.trans (congrArg some (beq_iff_eq.mp z))⟩
  · rintro ⟨px,ny⟩
    simp [coordinates,px,ny,FrozenFanContact.births_self,producers,OmegaDynamicCoverage.depth_inner,guard]

private theorem closed : omega.Closed := by
  simp [ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

theorem query_iff (pre : Schedule.Steps (RefStep prior) l (refInit A omega) r)
    (live : HistoryOracle.LiveFan r p n) (occ : coordinates r p n = some (k,col,arg)) :
    FrozenFanContact.query r p n moves = some bit ↔
      moves = List.replicate k [] ∧ col = arg ∧ bit = true := by
  obtain ⟨x,y⟩ := coordinates_iff.mp occ
  have loc := FrozenFanContact.locate_of_births live (producers k col arg) x y
  rw [RefState.initialNet_of_steps pre,described] at loc
  rw [FrozenFanContact.source_iff (RefState.source_of_steps closed pre)]
  constructor
  · rintro ⟨⟨d,s,found,legal,visible⟩,rfl⟩
    obtain rfl := Option.some.inj (found.symm.trans loc)
    obtain ⟨ms,same⟩ := (exposed_iff legal).mp visible
    exact ⟨ms,same,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨⟨_,_,loc,OmegaDynamicSource.source_history k,exposed k col⟩,rfl⟩

theorem budget (pre : Schedule.Steps (RefStep prior) l (refInit A omega) r)
    (live : HistoryOracle.LiveFan r p n) (occ : coordinates r p n = some (k,col,arg)) :
    (FanBindingSearch.searchFrozen r p n fuel).isSome = true ↔ k ≤ fuel ∧ col = arg := by
  constructor
  · intro h
    obtain ⟨ms,found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨len,hit⟩ := FanBindingSearch.sound found
    obtain ⟨rfl,same,_⟩ := (query_iff pre live occ).mp hit
    exact ⟨by simpa using len,same⟩
  · rintro ⟨le,rfl⟩
    exact FanBindingSearch.complete ((query_iff pre live occ).mpr ⟨rfl,rfl,rfl⟩) (by simpa using le)

theorem cross (v : PublicPrefixReplay.Observers) (rem : Paired)
    (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) l (refInit A omega) r)
    (live : HistoryOracle.LiveFan r p n) (occ : coordinates r p n = some (k,b,b)) :
    NestedSpreadReplay.Crosses r p n true (fun _ => PublicPrefixReplay.reference v rem) :=
  PublicPrefixReplay.cross_frozen v rem closed pre ((query_iff pre live occ).mpr ⟨rfl,rfl,rfl⟩)

end S8S10.PortOrigin.OmegaFrozenHistory
