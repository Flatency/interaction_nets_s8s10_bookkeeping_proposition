import S8S10.ReplicaWindow
import S8S10.LexicalWireMarks
import S8S10.SourceTableSemantics

namespace S8S10.PortOrigin.ReplicaSourceTable

open Schedule (Steps)
open ReplicaContact (Site)
open ReplicaWindow (Data)
open HistoryOracle (LiveFan)
open Development (Marked Mark)
open FanJointWitness (Cells)
open SocketCausality (atNode)
open RepeatedSource (markAt)
open FrontCopyFanHistory (compareRequests)

private instance (r : RefState) (p n : Nat) : Decidable (LiveFan r p n) := by
  unfold LiveFan ActiveAt Net.HasWire
  infer_instance

/-- The replica probe traverses the chosen parent mask and the inner arm.
    Each retained variable is bound to the address returned by lookup. -/
theorem bound_wire (s : Site) (m : Data) (i j : Bool)
    (h : (v,l) ∈ (ReplicaWindow.table s m i j).getD []) :
    Source.binderAt m.afterBeta.erase v = some l := by
  obtain ⟨use,_,inside⟩ := List.mem_flatMap.mp h
  obtain ⟨obj,_,hit⟩ := List.mem_filterMap.mp inside
  obtain ⟨binder,hb,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp rest
  cases e
  exact hb

/-- Every mark is fetched at a genuine node of the marked source successor. -/
def rows (s : Site) (m : Data) : Cells := fun i j =>
  some (((ReplicaWindow.table s m i j).getD []).attach.map fun w =>
    let marks := LexicalWireMarks.total m.afterBeta (bound_wire s m i j (v := w.val.1) (l := w.val.2) w.property)
    ((markAt m.afterBeta w.val.1).get marks.1, (markAt m.afterBeta w.val.2).get marks.2))

theorem cell_length (s : Site) (m : Data) (i j : Bool) :
    ((rows s m i j).getD []).length = ((ReplicaWindow.table s m i j).getD []).length := by
  simp [rows]

def Read : SourceTableSemantics.Reader := fun t r p n xs table =>
  xs = [] ∧ LiveFan r p n ∧ ∃ s m, ReplicaContact.locate r p n = some s ∧
    ReplicaWindow.resolve r s = some m ∧ m.src = t ∧ rows s m = table

def report (r : RefState) (p n : Nat) : Option Cells := do
  guard (decide (LiveFan r p n))
  let s ← ReplicaContact.locate r p n
  let m ← ReplicaWindow.resolve r s
  return rows s m

theorem report_iff (src : r.source? = some t) :
    report r p n = some table ↔ ∃ xs, Read t r p n xs table := by
  by_cases live : LiveFan r p n
  · simp only [report,live,decide_true,guard,↓reduceIte,pure,Option.bind_eq_bind,Option.bind_some]
    constructor
    · intro hit
      obtain ⟨s,loc,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨m,res,eq⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨[],rfl,live,s,m,loc,res,Option.some.inj ((ReplicaWindow.resolve_iff.mp res).source.symm.trans src),
        Option.some.inj eq⟩
    · rintro ⟨_,_,_,s,m,loc,res,_,rfl⟩
      simp [loc,res]
  · simp [report,live,guard,failure,Read]

theorem of_resolve (src : r.source? = some t) (live : LiveFan r p n)
    (loc : ReplicaContact.locate r p n = some s) (res : ReplicaWindow.resolve r s = some m) :
    Read t r p n [] (rows s m) :=
  ⟨rfl,live,s,m,loc,res,Option.some.inj ((ReplicaWindow.resolve_iff.mp res).source.symm.trans src),rfl⟩

theorem agreement (a : Read t r p n xs table) (b : Read t r p n ys other) : table = other := by
  obtain ⟨_,_,_,_,loc,res,_,rfl⟩ := a
  obtain ⟨_,_,_,_,loc',res',_,rfl⟩ := b
  cases Option.some.inj (loc.symm.trans loc')
  cases Option.some.inj (res.symm.trans res')
  rfl

def answer : SourcePrefixReplay.Lookup := fun r p n => (report r p n).bind BindingChoice.select

theorem answer_iff (src : r.source? = some t) :
    answer r p n = some bit ↔ SourceTableSemantics.Justifies Read t r p n bit := by
  constructor
  · intro hit
    obtain ⟨table,got,pick⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨xs,read⟩ := (report_iff src).mp got
    exact ⟨xs,table,read,pick⟩
  · rintro ⟨xs,table,read,pick⟩
    exact Option.bind_eq_some_iff.mpr ⟨table,(report_iff src).mpr ⟨xs,read⟩,pick⟩

private theorem from_lookup (hit : ReplicaForkSearch.lookup r a b = some fork) :
    SourcePlacementRecovery.fork? r fork.inputId = some fork.origin := by
  have mem := List.mem_of_find?_eq_some hit
  obtain ⟨⟨id,tag⟩,_,here⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,_,here⟩ := Option.bind_eq_some_iff.mp here
  obtain ⟨origin,got,eq⟩ := Option.bind_eq_some_iff.mp here
  cases eq
  exact got

/-- The compiler lookups in the source window recover the child partition
    and the inner partition even before assuming that the state is reachable. -/
theorem bindings (hit : ReplicaWindow.resolve r s = some m) :
    BindingChoice.select (ReplicaWindow.table s m) = some false := by
  have e := ReplicaWindow.resolve_iff.mp hit
  have outer := from_lookup e.parent
  have child := from_lookup e.child
  have inner := from_lookup e.inner
  obtain ⟨_,_,po,co,_,_,mask⟩ := CompilerForkPath.edge_spec e.edge
  cases Option.some.inj (po.symm.trans outer)
  cases Option.some.inj (co.symm.trans child)
  simp only [SourcePlacementRecovery.fork?,e.source,Option.bind_some] at child inner
  obtain ⟨_,beta,_,full⟩ := ReplicaBinding.compiled child inner e.fn (e.object.trans e.arg) e.redex mask
  cases Option.some.inj (beta.symm.trans e.beta)
  exact full

theorem select (read : Read t r p n xs table) : BindingChoice.select table = some false := by
  obtain ⟨_,_,s,m,_,hit,_,rfl⟩ := read
  have raw := bindings hit
  apply BindingChoice.select_by_occupancy false (fun _ _ => rfl)
  intro i j
  have occ := ((BindingChoice.select_eq_some_iff ..).mp raw).2 false |>.mpr rfl i j
  have rawHit : ReplicaWindow.table s m i j = some ((ReplicaWindow.table s m i j).getD []) := rfl
  have mapped : rows s m i j = some ((rows s m i j).getD []) := rfl
  have eq : ((rows s m i j).getD []) = [] ↔ ((ReplicaWindow.table s m i j).getD []) = [] := by
    rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,cell_length]
  apply Iff.trans _ occ.symm
  unfold BindingChoice.binding
  rw [mapped,rawHit]
  simpa only [Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff] using not_congr eq

theorem transfer (pre : Steps (RefStep o) k (refInit A t) r) (other : Steps (RefStep q) h (refInit A t) u)
    (there : LiveFan u a b) (pos : atNode r p .dupPos = atNode u a .dupPos)
    (neg : atNode r n .dupNeg = atNode u b .dupNeg) (read : Read t r p n xs table) :
    Read t u a b xs table := by
  obtain ⟨rfl,_,s,m,loc,res,src,eq⟩ := read
  obtain ⟨x,y⟩ := ReplicaContact.locate_iff.mp loc
  obtain ⟨_,one,_⟩ := pre.labels
  obtain ⟨_,two,_⟩ := other.labels
  have same := (ReplicaWindow.resolve_retained (s := s) two).trans (ReplicaWindow.resolve_retained one).symm
  exact ⟨rfl,there,s,m,ReplicaContact.locate_iff.mpr ⟨pos.symm.trans x,neg.symm.trans y⟩,
    same.trans res,src,eq⟩

theorem compatible : SourceTableSemantics.Compatible Read where
  agrees ct pre read sel := by
    have bit := Option.some.inj ((select read).symm.trans sel)
    obtain ⟨_,live,_,_,loc,_⟩ := read
    exact (ReplicaContact.physical ct pre live loc).trans bit
  named _ _ read _ := by
    obtain ⟨_,_,s,_,loc,_⟩ := read
    exact Option.isSome_iff_exists.mpr ⟨(s.positive,s.negative),ProducerBindingTransport.key_iff.mpr
      (ReplicaContact.locate_iff.mp loc)⟩
  transport _ pre other _ there pos neg read := transfer pre other there pos neg read

end S8S10.PortOrigin.ReplicaSourceTable
