import S8S10.ReplicaOperandWindow
import S8S10.ReplicaSourceTable
import S8S10.LexicalWireMarks
import S8S10.SourceTableSearch

namespace S8S10.PortOrigin.ReplicaOperandSourceTable

open Schedule (Steps)
open ReplicaOperandContact (Site)
open ReplicaWindow (Data cut owner)
open ReplicaOperandWindow (Aligned)
open HistoryOracle (LiveFan)
open Development (Marked Mark)
open FanJointWitness (Cells)
open Source (Addr binderAt)
open SocketCausality (atNode)
open CompilerForkPath (arm)
open FrontCopyFanHistory (compareRequests)

private instance (r : RefState) (p n : Nat) : Decidable (LiveFan r p n) := by
  unfold LiveFan ActiveAt Net.HasWire
  infer_instance

private def varAt (s : Site) (inside use : Addr) := (ReplicaBinding.wire (cut s.crossing) (owner s.crossing) use inside).1
private def lamAt (s : Site) (use : Addr) := ReplicaBinding.binder (cut s.crossing) (owner s.crossing) use

/-- Both producing trees trace their arms back to the child split. The negative
    arm supplies variable candidates, and the selected parent limits the binders
    supplied by the positive arm. Test actual lexical ownership in the successor. -/
def uses (s : Site) (m : Data) (inside : Addr) (i j : Bool) : List Addr :=
  let mask := arm m.parent.origin s.crossing.branch
  let binders := (arm m.child.origin i).filter mask.contains
  (arm m.child.origin j).filter fun v => binders.any fun w => binderAt m.afterBeta.erase (varAt s inside v) == some (lamAt s w)

private theorem bound_use (mem : v ∈ uses s m inside i j) : (binderAt m.afterBeta.erase (varAt s inside v)).isSome := by
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp (List.mem_filter.mp mem).2
  exact Option.isSome_iff_exists.mpr ⟨_,beq_iff_eq.mp test⟩

/-- Fetch the binder mark at the address returned by de Bruijn lookup. -/
def rows (s : Site) (m : Data) (inside : Addr) : Cells := fun i j =>
  some ((uses s m inside i j).attach.map fun v =>
    let found := bound_use v.property
    let marks := LexicalWireMarks.total m.afterBeta (Option.some_get found).symm
    ((RepeatedSource.markAt m.afterBeta (varAt s inside v.val)).get marks.1,
      (RepeatedSource.markAt m.afterBeta ((binderAt m.afterBeta.erase (varAt s inside v.val)).get found)).get marks.2))

private theorem from_lookup (hit : ReplicaForkSearch.lookup r a b = some fork) :
    SourcePlacementRecovery.fork? r fork.inputId = some fork.origin := by
  obtain ⟨⟨id,tag⟩,_,here⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨_,_,here⟩ := Option.bind_eq_some_iff.mp here
  obtain ⟨origin,got,eq⟩ := Option.bind_eq_some_iff.mp here
  cases eq
  exact got

private def raw (s : Site) (m : Data) := ReplicaOperandBinding.probe m.afterBeta (cut s.crossing) (owner s.crossing)
  (arm m.child.origin) (arm m.child.origin) (arm m.parent.origin s.crossing.branch)
  (arm m.inner.origin s.column) s.variable

private theorem compiled (res : ReplicaWindow.resolve r s.crossing = some m) (align : Aligned s m inside) :
    (∀ i j, raw s m i j = some (if i = j then ReplicaOperandBinding.expected (cut s.crossing) (owner s.crossing)
      inside (arm m.child.origin i) else [])) ∧ BindingChoice.select (raw s m) = some true := by
  have e := ReplicaWindow.resolve_iff.mp res
  have outer := from_lookup e.parent
  have child := from_lookup e.child
  have inner := from_lookup e.inner
  obtain ⟨_,_,po,co,_,_,mask⟩ := CompilerForkPath.edge_spec e.edge
  cases Option.some.inj (po.symm.trans outer)
  cases Option.some.inj (co.symm.trans child)
  simp only [SourcePlacementRecovery.fork?,e.source,Option.bind_some] at child inner
  obtain ⟨_,beta,table,choice⟩ := ReplicaOperandBinding.compiled child inner e.fn (e.object.trans e.arg) e.redex mask align.1 align.2
  cases Option.some.inj (beta.symm.trans e.beta)
  exact ⟨table,choice⟩

private theorem addresses (align : Aligned s m inside) (i j : Bool) : raw s m i j =
    some ((uses s m inside i j).map (fun v => ReplicaBinding.wire (cut s.crossing) (owner s.crossing) v inside)) := by
  simp [raw,ReplicaOperandBinding.probe,align.1,align.2,SourceEventCells.probe,uses,varAt,lamAt,guard,ReplicaBinding.wire,ReplicaBinding.binder]

/-- Check each ordered port against the independently extracted positive and negative groups. -/
theorem native_cells (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (loc : ReplicaOperandContact.locate r p n = some s) (res : ReplicaWindow.resolve r s.crossing = some m)
    (align : Aligned s m inside) (i j : Bool) :
    ReplicaOperandWindow.table r.initialNet s m i j =
      some ((uses s m inside i j).map (fun v => ReplicaBinding.wire (cut s.crossing) (owner s.crossing) v inside)) :=
  ((ReplicaOperandWindow.bindings ct pre loc res align).1 i j).trans (((compiled res align).1 i j).symm.trans (addresses align i j))

/-- Every address wire reported by the native operand table points to the actual
    binder whose mark was fetched. The predecessor's COMM cell contains that
    same wire in the selected column of the negative arm. -/
theorem actual_owner (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (res : ReplicaWindow.resolve r s.crossing = some m) (align : Aligned s m inside)
    (member : v ∈ uses s m inside i j) :
    binderAt m.afterBeta.erase (ReplicaBinding.wire (cut s.crossing) (owner s.crossing) v inside).1 =
      some (ReplicaBinding.wire (cut s.crossing) (owner s.crossing) v inside).2 := by
  apply ReplicaSourceTable.bound_wire s.crossing m j s.column
  rw [(ReplicaWindow.bindings ct pre res).1 j s.column]
  apply List.mem_flatMap.mpr
  refine ⟨v,(List.mem_filter.mp member).1,?_⟩
  rw [align.1]
  exact List.mem_map_of_mem List.mem_cons_self

private def locateInside (s : Site) (m : Data) : Option Addr := do
  let [v] := arm m.inner.origin s.column | none
  guard (s.variable == ((cut s.crossing ++ [.arg]) ++ owner s.crossing) ++ .body :: v)
  return v

private theorem inside_iff : locateInside s m = some v ↔ Aligned s m v := by
  cases h : arm m.inner.origin s.column with
  | nil => simp [locateInside,Aligned,h]
  | cons a rest =>
    cases rest with
    | nil =>
      by_cases eq : s.variable = ((cut s.crossing ++ [.arg]) ++ owner s.crossing) ++ .body :: a
      · simp [locateInside,Aligned,h,eq,guard]
      · simp only [List.append_assoc,List.cons_append,List.nil_append] at eq
        simp [locateInside,Aligned,h,eq,guard,failure]
        rintro rfl
        exact eq
    | cons => simp [locateInside,Aligned,h]

def Read : SourceTableSemantics.Reader := fun t r p n xs table =>
  xs = [] ∧ LiveFan r p n ∧ ∃ s m inside, ReplicaOperandContact.locate r p n = some s ∧
    ReplicaWindow.resolve r s.crossing = some m ∧ m.src = t ∧ Aligned s m inside ∧ rows s m inside = table

def report (r : RefState) (p n : Nat) : Option Cells := do
  guard (decide (LiveFan r p n))
  let s ← ReplicaOperandContact.locate r p n
  let m ← ReplicaWindow.resolve r s.crossing
  return rows s m (← locateInside s m)

theorem of_resolve (src : r.source? = some t) (live : LiveFan r p n) (loc : ReplicaOperandContact.locate r p n = some s)
    (res : ReplicaWindow.resolve r s.crossing = some m) (align : Aligned s m inside) : Read t r p n [] (rows s m inside) :=
  ⟨rfl,live,s,m,inside,loc,res,Option.some.inj ((ReplicaWindow.resolve_iff.mp res).source.symm.trans src),align,rfl⟩

theorem report_iff (src : r.source? = some t) : report r p n = some table ↔ ∃ xs, Read t r p n xs table := by
  by_cases live : LiveFan r p n
  · simp only [report,live,decide_true,guard,↓reduceIte,pure,Option.bind_eq_bind,Option.bind_some]
    constructor
    · intro hit
      obtain ⟨s,loc,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨m,res,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨v,ins,eq⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨[],Option.some.inj eq ▸ of_resolve src live loc res (inside_iff.mp ins)⟩
    · rintro ⟨_,_,_,s,m,v,loc,res,_,align,rfl⟩
      simp [loc,res,inside_iff.mpr align]
  · simp [report,live,guard,failure,Read]

theorem agreement (a : Read t r p n xs table) (b : Read t r p n ys other) : table = other := by
  obtain ⟨_,_,s,m,v,loc,res,src,align,rfl⟩ := a
  obtain ⟨_,_,_,_,_,loc',res',_,align',rfl⟩ := b
  cases Option.some.inj (loc.symm.trans loc')
  cases Option.some.inj (res.symm.trans res')
  cases Option.some.inj ((inside_iff.mpr align).symm.trans (inside_iff.mpr align'))
  rfl

theorem select (read : Read t r p n xs table) : BindingChoice.select table = some true := by
  obtain ⟨_,_,s,m,v,_,res,_,align,rfl⟩ := read
  have ⟨_,pick⟩ := compiled res align
  apply BindingChoice.select_by_occupancy true (fun _ _ => rfl)
  intro i j
  have same := ((BindingChoice.select_eq_some_iff ..).mp pick).2 true |>.mpr rfl i j
  apply Iff.trans _ same.symm
  simp [BindingChoice.binding,rows,addresses align]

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

def search : SourceTableSearch.Search Read where
  lookup _ := answer
  exact_iff ct pre := by
    rw [answer_iff (RefState.source_of_steps ct pre)]
    constructor
    · rintro ⟨xs,table,read,pick⟩
      exact ⟨xs,table,by simp [read.1],read,pick⟩
    · rintro ⟨xs,table,_,read,pick⟩
      exact ⟨xs,table,read,pick⟩

theorem transfer (pre : Steps (RefStep o) k (refInit A t) r) (other : Steps (RefStep q) h (refInit A t) u)
    (there : LiveFan u a b) (pos : atNode r p .dupPos = atNode u a .dupPos)
    (neg : atNode r n .dupNeg = atNode u b .dupNeg) (read : Read t r p n xs table) : Read t u a b xs table := by
  obtain ⟨rfl,_,s,m,inside,loc,res,src,align,eq⟩ := read
  obtain ⟨x,y⟩ := ReplicaOperandContact.locate_iff.mp loc
  obtain ⟨_,one,_⟩ := pre.labels
  obtain ⟨_,two,_⟩ := other.labels
  have same := (ReplicaWindow.resolve_retained (s := s.crossing) two).trans (ReplicaWindow.resolve_retained one).symm
  exact ⟨rfl,there,s,m,inside,ReplicaOperandContact.locate_iff.mpr ⟨pos.symm.trans x,neg.symm.trans y⟩,
    same.trans res,src,align,eq⟩

theorem compatible : SourceTableSemantics.Compatible Read where
  agrees ct pre read sel := by
    have bit := Option.some.inj ((select read).symm.trans sel)
    obtain ⟨_,live,_,_,_,loc,_⟩ := read
    exact (ReplicaOperandContact.physical ct pre live loc).trans bit
  named _ _ read _ := by
    obtain ⟨_,_,s,_,_,loc,_⟩ := read
    exact Option.isSome_iff_exists.mpr ⟨(s.positive,s.negative),ProducerBindingTransport.key_iff.mpr
      (ReplicaOperandContact.locate_iff.mp loc)⟩
  transport _ pre other _ there pos neg read := transfer pre other there pos neg read

end S8S10.PortOrigin.ReplicaOperandSourceTable
