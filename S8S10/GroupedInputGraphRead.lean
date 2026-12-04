import S8S10.InputGraphBindingLookup
import S8S10.VariableHistoryWindows
import S8S10.GroupedSocketLamping

namespace S8S10.PortOrigin.GroupedInputGraphRead

open GroupedLambdaSockets (Sockets At fromKey locate cells)
open LambdaSocketRows (Row Answer now)
open VariableHistorySearch (State Valid)
open Source (Addr)
open Development (Mark)
open VariablePortReference (owner)
open FiniteSourceHistory (run initial)
open ProducerBindingTransport (Key)
open SourceReportSchedules (Reports)

/-- Supply the binding of every candidate in the row before filtering by
    its particular positive lambda. A missing observation fails the row. -/
def rowWith (value : Mark → Option Mark) (row : Row) : Option Answer := do
  guard (row.queries.all.all fun x => (value x).isSome)
  row.filter (HistoryWireReference.table row.queries value)

theorem rowWith_owner (row : Row) (s : Development.Marked) :
    rowWith (owner s) row = now row s := by
  unfold rowWith now VariablePortReference.observe?
  cases h : row.queries.all.all (fun x => (owner s x).isSome) <;> rfl

def half (base : Addr → Option Addr) (t : Term) (k : Sockets) (i : Bool) (v : State) :
    Option (List Answer) := do
  let rows ← locate t v.term k i
  rows.mapM (rowWith (VariableHistorySeed.answer base v))

theorem half_eq (ct : t.Closed) (valid : Valid t pre v) :
    half (InputGraphBindingLookup.input t ct) t k i v =
      (locate t v.term k i).bind (fun rows => GroupedLambdaSockets.read rows v.term) := by
  have val := funext (InputGraphBindingLookup.dynamic ct valid)
  have rows := funext (fun row => rowWith_owner row v.term)
  simp only [half,val,rows,GroupedLambdaSockets.read]
  rfl

/-- The script is replayed once. Each arm may be seen at a different cut of
    this same script. A row always gets all of its columns at one cut. -/
def scan (base : Addr → Option Addr) (t : Term) (k : Sockets) (xs : List Addr) :
    Option (Branches (List (List Answer))) := do
  let vs ← VariableHistoryWindows.prefixes (VariableHistorySearch.start t) xs
  return ⟨vs.filterMap (half base t k false),vs.filterMap (half base t k true)⟩

private theorem arm_eq (ok : VariableHistoryWindows.prefixes (VariableHistorySearch.start t) xs = some vs) (i : Bool) :
    scan base t k xs = some ⟨vs.filterMap (half base t k false),vs.filterMap (half base t k true)⟩ ∧
    (Branches.mk (vs.filterMap (half base t k false)) (vs.filterMap (half base t k true))).get i =
       vs.filterMap (half base t k i) := by
  exact ⟨by simp [scan,ok],by cases i <;> rfl⟩

theorem arm_iff (ct : t.Closed) (ok : scan (InputGraphBindingLookup.input t ct) t k xs = some arms) :
    a ∈ arms.get i ↔ At t k xs i a := by
  obtain ⟨vs,pref⟩ : ∃ vs, VariableHistoryWindows.prefixes (VariableHistorySearch.start t) xs = some vs := by
    cases e : VariableHistoryWindows.prefixes (VariableHistorySearch.start t) xs with
    | none => simp [scan,e] at ok
    | some vs => exact ⟨vs,rfl⟩
  obtain ⟨computed,atArm⟩ := arm_eq (base := InputGraphBindingLookup.input t ct) (k := k) pref i
  rw [Option.some.inj (ok.symm.trans computed),atArm,List.mem_filterMap]
  constructor
  · rintro ⟨v,inside,found⟩
    obtain ⟨pre,tail,_,path,valid,_⟩ := VariableHistoryWindows.visited pref inside
    obtain ⟨rows,live,seen⟩ := Option.bind_eq_some_iff.mp ((half_eq ct valid).symm.trans found)
    exact ⟨pre,tail,v.term,rows,path,valid.ran,live,seen⟩
  · rintro ⟨pre,tail,s,rows,path,first,live,seen⟩
    have full : (run (initial t) xs).isSome = true := (VariableHistoryWindows.legal (v := VariableHistorySearch.start t) (xs := xs)).symm.trans (by simp [pref])
    change (run (initial t) xs).isSome = true at full
    rw [path,FiniteSourceHistory.run_append,first,Option.bind_some] at full
    obtain ⟨fin,rest⟩ := Option.isSome_iff_exists.mp full
    obtain ⟨vs',v,found,inside,term,valid⟩ := VariableHistoryWindows.visits path first rest
    cases Option.some.inj (pref.symm.trans found)
    exact ⟨v,inside,(half_eq ct valid).trans (by rw [term,live,Option.bind_some,seen])⟩

def product (arms : Branches (List (List Answer))) :=
  arms.first.flatMap (fun l => arms.second.map (fun r => cells (fun i => if i then r else l)))

def tables (base : Addr → Option Addr) (t : Term) (g : Net Tag) (key : Key) (xs : List Addr) :
    Option (List FanJointWitness.Cells) := do
  let tickets ← fromKey g key
  let arms ← scan base t tickets xs
  return product arms

def computed : Reports := fun t g key xs w =>
  ∃ (ct : t.Closed) (result : List FanJointWitness.Cells), tables (InputGraphBindingLookup.input t ct) t g key xs = some result ∧ w ∈ result

theorem computed_iff (ct : t.Closed) : computed t g key xs w ↔ GroupedLambdaSockets.reports At t g key xs w := by
  constructor
  · rintro ⟨_,result,found,inside⟩
    obtain ⟨k,named,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨arms,got,e⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj e
    obtain ⟨l,left,rs⟩ := List.mem_flatMap.mp inside
    obtain ⟨r,right,rfl⟩ := List.mem_map.mp rs
    obtain ⟨v,legal,_⟩ := Option.bind_eq_some_iff.mp got
    have full : (run (initial t) xs).isSome = true := (VariableHistoryWindows.legal (v := VariableHistorySearch.start t) (xs := xs)).symm.trans (by simp [legal])
    obtain ⟨s,ran⟩ := Option.isSome_iff_exists.mp full
    refine ⟨k,_,s,named,ran,?_,rfl⟩
    intro i
    cases i
    · exact (arm_iff (i := false) ct got).mp left
    · exact (arm_iff (i := true) ct got).mp right
  · rintro ⟨k,a,s,named,ran,seen,rfl⟩
    obtain ⟨vs,pref⟩ := Option.isSome_iff_exists.mp
      ((VariableHistoryWindows.legal (v := VariableHistorySearch.start t) (xs := xs)).trans (by change (run (initial t) xs).isSome = true; simp [ran]))
    have got := (arm_eq (base := InputGraphBindingLookup.input t ct) (k := k) pref false).1
    have l := (arm_iff (i := false) ct got).mpr (seen false)
    have r := (arm_iff (i := true) ct got).mpr (seen true)
    refine ⟨ct,product _,by simp only [tables,named,Option.bind_eq_bind,Option.bind_some,got]; rfl,?_⟩
    exact List.mem_flatMap.mpr ⟨_,l,List.mem_map.mpr ⟨_,r,by
      exact congrArg cells (funext fun i => by cases i <;> rfl)⟩⟩

end S8S10.PortOrigin.GroupedInputGraphRead
