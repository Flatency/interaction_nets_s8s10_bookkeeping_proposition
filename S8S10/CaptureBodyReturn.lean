import S8S10.MultiOwnerBodyReturn
import S8S10.OrderedCopyHistories
import S8S10.CopyScopeReplay
import S8S10.CompleteFamilyScript
namespace S8S10.PortOrigin.CaptureBodyReturn
open Source (Addr)
open Development (Mark Marked)
open VariablePortReference (Ports)
open FiniteSourceHistory (initial run)
def obj : Term := .lam (.app (.var 0) (.lam (.app (.var 0) (.var 2))))
def payload : Term := .app (.lam (.app (.var 0) (.var 0))) obj
def term : Term := .lam (.app (.app (.var 0) payload) (.app (.lam (.var 0)) (.var 0)))
def cut : Addr := [.body,.fn,.arg]
def other : Addr := [.body,.arg]
def place : Placement := fun _ => true
def seed := refInit place term
def pre := CopyScopeReplay.run (fun _ _ _ => none) 40 seed
def site := pre.2
def focusAt (r : RefState) (i j : Nat) := do
  let k ← ProducerBindingTransport.key r i j
  MultiOwnerBodyReturn.fromKey term r.initialNet k
/-- Node numbers only locate this concrete witness. The decoder follows producers. -/
def focus := (focusAt site 37 33).get (by decide +kernel)
def domain := MultiOwnerBodyReturn.ports focus
def snapshot := (run (initial term) [cut]).get (by decide +kernel)
def cells := VariablePortReference.observe domain snapshot
def fixed : Marked → Bool := fun s =>
  !(domain.all.all fun x => (VariablePortReference.owner s x).isSome) ||
    [false,true].all fun i => [false,true].all fun j => domain.cell s i j == domain.cell snapshot i j

theorem closed : term.Closed := by simp [term,payload,obj,Term.Closed,Term.Scoped]

theorem native_prefix (R : SourceTableSemantics.Reader) :
    Schedule.Trace (SourceTableSemantics.Fires R term) pre.1 seed site :=
  CopyScopeReplay.trace (q := fun _ _ _ => none) (fun h => by contradiction) 40 _

theorem waiting : HistoryOracle.LiveFan site 37 33 ∧ pre.1.length = 20 ∧
    TraceSourceJoin.contacts [] pre.1 = [] := ⟨by decide +kernel,rfl,rfl⟩

def key := (ProducerBindingTransport.key site 37 33).get (by decide +kernel)
theorem located : ProducerBindingTransport.key site 37 33 = some key :=
  (Option.some_get _).symm

theorem identified : MultiOwnerBodyReturn.fromKey term site.initialNet key = some focus := by
  have atSite := (Option.some_get (show (focusAt site 37 33).isSome = true by decide +kernel)).symm
  simpa only [focusAt,located,Option.bind_some] using atSite

theorem decoded : MultiOwnerBodyReturn.decode term site.initialNet key = some domain := by
  simp only [MultiOwnerBodyReturn.decode,identified]; rfl

theorem copied : run (initial term) [cut] = some snapshot := (Option.some_get _).symm

/-- Express the expected lexical edges directly in terms of source paths. -/
def copyMark (i : Bool) (path : Addr) : Mark :=
  ⟨cut ++ [.arg] ++ path,[cut ++ [.fn,.body,if i then .arg else .fn]]⟩
def enclosing : Mark := ⟨[],[]⟩
def xWire (i : Bool) : Mark × Mark := (copyMark i [.body,.fn],copyMark i [])
def yWire (i : Bool) : Mark × Mark := (copyMark i [.body,.arg,.body,.fn],copyMark i [.body,.arg])
def zWire (i : Bool) : Mark × Mark := (copyMark i [.body,.arg,.body,.arg],enclosing)
def expected (i j : Bool) : List (Mark × Mark) :=
  if i = j then [xWire i,yWire i,zWire i] else []

theorem wires (i j : Bool) : cells i j = some (expected i j) := by
  cases i <;> cases j <;> decide +kernel

theorem captured : (zWire false).1 ≠ (zWire true).1 ∧ (zWire false).2 = (zWire true).2 ∧
    (xWire false).2 ≠ (xWire true).2 ∧ (yWire false).2 ≠ (yWire true).2 := by decide +kernel

theorem no_binder_only_join :
    ∃ left right owner, (left,owner) ∈ domain.cell snapshot false false ∧
      (right,owner) ∈ domain.cell snapshot true true ∧ left ≠ right ∧ domain.cell snapshot false true = [] := by
  exact ⟨(zWire false).1,(zWire true).1,enclosing,by decide +kernel⟩
theorem first_check : FirstPortReport.check domain fixed 2 (initial term) = true := by decide +kernel

/-- Decode the initial lexical binder and its copy from the port marks.
    The proof applies to incomparable first sightings without searching runs. -/
theorem any_history (ran : run (initial term) ps = some s)
    (seen : VariablePortReference.observe? domain s = some rows) : rows = cells := by
  have check : OrderedCopyHistories.agrees term domain = true := by decide +kernel
  have covered : (domain.all.all fun x => (VariablePortReference.owner snapshot x).isSome) = true := by decide +kernel
  exact OrderedCopyHistories.same_rows closed check ran copied seen (by simp [VariablePortReference.observe?,covered,guard,cells])


theorem picks : BindingChoice.select cells = some true := by decide +kernel

def window : MultiOwnerBodyReturn.Window focus (initial term) snapshot where
  cut := cut
  host := []
  usePath m := m.origin.drop (cut.length + 2)
  app := ⟨cut,[]⟩
  callerBody := (RepeatedLocalHistory.subtree (initial term) (cut ++ [.fn,.body])).get (by decide +kernel)
  arg := (RepeatedLocalHistory.subtree (initial term) (cut ++ [.arg])).get (by decide +kernel)
  objectBody := (RepeatedLocalHistory.subtree (initial term) (cut ++ [.arg,.body])).get (by decide +kernel)
  step := by rfl
  redex := by rfl
  caller := by rfl
  object := by rfl
  shape := by rfl
  leaves := by decide +kernel
  boundUses := by decide +kernel

abbrev reader := SourceReportSchedules.reader MultiOwnerBodyReturn.reports

theorem justified_iff : SourceTableSemantics.Justifies reader term site 37 33 d ↔ d = true := by
  constructor
  · rintro ⟨ps,rows,⟨k,hk,_,p,s,hp,ran,seen⟩,selected⟩
    cases Option.some.inj (located.symm.trans hk)
    cases Option.some.inj (decoded.symm.trans hp)
    rw [any_history ran seen,picks] at selected
    exact (Option.some.inj selected).symm
  · rintro rfl
    exact ⟨[cut],cells,⟨key,located,⟨focus,identified,[],_,_,rfl,⟨window⟩⟩,domain,snapshot,decoded,copied,by
      have full : (domain.all.all fun x => (VariablePortReference.owner snapshot x).isSome) = true := by decide +kernel
      simp [VariablePortReference.observe?,full,guard,cells]⟩,picks⟩

def order (reverse_ : Bool) : List Addr := if reverse_ then [other,cut] else [cut,other]
def after (reverse_ : Bool) := (run (initial term) (order reverse_)).get (by cases reverse_ <;> decide +kernel)

theorem order_witness (b : Bool) :
    RepresentativePortReplay.FamilyScript term (order b) ∧
    VariablePortReference.observe? domain (after b) = some cells := by
  constructor
  · cases b
    · exact CompleteFamilyScript.sound (rounds := [[cut],[other]]) (by decide +kernel)
    · exact CompleteFamilyScript.sound (rounds := [[other],[cut]]) (by decide +kernel)
  · have full : (domain.all.all fun x => (VariablePortReference.owner (after b) x).isSome) = true := by
      cases b <;> decide +kernel
    have seen : VariablePortReference.observe? domain (after b) = some (VariablePortReference.observe domain (after b)) := by
      simp [VariablePortReference.observe?,full,guard]
    exact seen.trans (congrArg some (any_history (ps := order b) (Option.some_get _).symm seen))

/-- Both independent orders have an actual upstream witness for every wire
    and every absent wire. Graphs and their physical vertex IDs may differ. -/
theorem graph_for_order (z : Bool) :
    ∃ g : Lamping.AG.ActualNet (Lamping.AG.Boundary (LampingProjection.encode term)),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (LampingProjection.encode term)) g ∧
      ∀ i j x b, (x,b) ∈ expected i j ↔ domain.contains i j x ∧
        ∃ v a, RepeatedSource.markAt (after z) v = some x ∧
          RepeatedSource.markAt (after z) a = some b ∧ LampingProjection.AccessBinds g.net (.inl ()) v a := by
  obtain ⟨family,seen⟩ := order_witness z
  have ran : run (initial term) (order z) = some (after z) := (Option.some_get _).symm
  obtain ⟨g,reach,graph⟩ := VariablePortReference.graph_replay closed family ran domain
  refine ⟨g,reach,fun i j x b => ?_⟩
  have eq := congrFun (congrFun (VariablePortReference.observed seen).2 i) j
  rw [wires] at eq
  rw [Option.some.inj eq]
  exact graph i j x b

end S8S10.PortOrigin.CaptureBodyReturn
