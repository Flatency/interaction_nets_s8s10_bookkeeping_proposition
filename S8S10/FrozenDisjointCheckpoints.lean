import S8S10.FrozenInputWindowFrontier

namespace S8S10.PortOrigin.FrozenDisjointCheckpoints

open TwoCommReadbackExample (source closed)
open FrozenInputWindowFrontier (atSite producer)
open FrozenSocketOrigins (locate reqMarks)
open FrozenChurchDynamicBinding (middle developed)
open Development (Mark Marked)
open FiniteSourceHistory (initial run step Reach check)
open VariablePortReference (owner)
open SourceMarkWords (address? code)
open RepeatedSource (markAt)

structure Origins where
  caller : Mark
  binders : List Mark
  objects : List Mark

/-- Extract both object histories independently. The caller is read from
    both travelling requests; its equality is checked before reading any
    source variable. The two object lists need not be singletons. -/
def extract (g : Net Tag) (k : ProducerBindingTransport.Key) : Option Origins := do
  let .front (.node .lam l) 0 p ← locate g k.1 | none
  let .front (.node .lapp a) 0 n ← locate g k.2 | none
  let row ← reqMarks p
  let col ← reqMarks n
  guard (row.caller == col.caller)
  return ⟨row.caller,l.marks,a.marks⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def seen := (extract FrozenInputWindowFrontier.g (producer 7)).get (by decide +kernel)
def present (s : Marked) (x : Mark) := (address? s (code x)).isSome

/-- In this example the LAPP argument itself is a variable, so its mark
    inherits the object's copy word and descends one syntax edge. -/
def leaf (obj : Mark) : Mark := ⟨obj.origin ++ [.arg],obj.copies⟩

def crossingFree (s : Marked) := !(present s seen.caller && seen.binders.any (present s))

theorem histories : run (initial source) [[]] = some middle ∧ step middle [.body] = some developed ∧
    present middle seen.caller ∧ seen.binders.all (fun b => !present middle b) ∧
    present developed seen.caller = false ∧ seen.binders.all (present developed) ∧
    (seen.objects.map leaf).all (present developed) := by decide +kernel

theorem shape : extract FrozenInputWindowFrontier.g (producer 7) = some seen ∧
    seen.binders.length = 2 ∧ seen.objects.length = 2 ∧
    seen.objects.all (fun x => Source.subtermAt source (leaf x).origin == some (.var 0)) := by
  exact ⟨(Option.some_get _).symm,by decide +kernel⟩

/-- A finite exhaustive certificate uses successor exhaustion at depth zero.
    Its conclusion therefore quantifies *all* reachable marked snapshots. -/
private theorem separated : check crossingFree 12 (initial source) = true := by decide +kernel

theorem no_common (path : Reach (initial source) s) (bmem : b ∈ seen.binders) :
    ¬ (present s seen.caller = true ∧ present s b = true) := by
  intro ⟨c,b_⟩
  have any_ := List.any_eq_true.mpr ⟨b,bmem,b_⟩
  simpa [crossingFree,c,any_] using FiniteSourceHistory.check_sound separated path

/-- Even splitting the list of two object histories into separate pin
    queries cannot provide a one-checkpoint substitution window. This
    quantifies over the other pins, the cut and every finite source prefix. -/
theorem no_partition_window {p : CopyScopeHistory.Pins} (caller : p.funBinder = seen.caller)
    (binder : p.argBinder ∈ seen.binders) (ran : run (initial source) xs = some s) :
    ¬ Nonempty (CopyScopeHistory.Window p s cut) := by
  rintro ⟨w⟩
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
  have located {a m} (hit : markAt s a = some m) : present s m = true := by
    simp [present,SourceMarkWords.address_of_read free hit]
  have head : markAt s (cut ++ [.fn]) = some p.funBinder := (DynamicBinderPorts.under w.redex [.fn]).trans rfl
  have obj : markAt s (cut ++ .arg :: w.owner) = some p.argBinder := (DynamicBinderPorts.under w.redex (.arg :: w.owner)).trans w.binder
  exact no_common (FiniteSourceHistory.reach_of_run ran) binder ⟨caller ▸ located head,located obj⟩

private def bindings (s : Marked) := seen.objects.all fun a => seen.binders.all fun b =>
  !(present s (leaf a)) || ((owner s (leaf a) == some b) == (a.copies == b.copies))

private theorem binding_check : check bindings 12 (initial source) = true := by decide +kernel

/-- No copy-word rule is assumed. Direct tests of the lexical binder over
    the complete source development establish this equivalence for the two
    sets of marks obtained from this native producer pair. -/
theorem lexical (path : Reach (initial source) s) (obj : a ∈ seen.objects)
    (binder : b ∈ seen.binders) (live : present s (leaf a) = true) :
    owner s (leaf a) = some b ↔ a.copies = b.copies := by
  have all_ := FiniteSourceHistory.check_sound binding_check path
  unfold bindings at all_
  have atObj := List.all_eq_true.mp all_ a obj
  have atB := List.all_eq_true.mp atObj b binder
  rw [live] at atB
  have eq : (owner s (leaf a) == some b) = (a.copies == b.copies) := beq_iff_eq.mp atB
  exact ⟨fun h => beq_iff_eq.mp (eq ▸ beq_iff_eq.mpr h),fun h => beq_iff_eq.mp (eq.symm ▸ beq_iff_eq.mpr h)⟩

/-- Two distinct lambda copies bind variables with the same source origin.
    Witnesses are not ordered in the hypotheses and the old caller is absent.
    This statement identifies lexical bindings, not the four-arm patch. -/
theorem different_binders : ∃ a ∈ seen.objects, ∃ z ∈ seen.objects, ∃ b ∈ seen.binders, ∃ d ∈ seen.binders,
    (leaf a).origin = (leaf z).origin ∧ b.origin = d.origin ∧ a.copies ≠ z.copies ∧ b ≠ d ∧
    present developed (leaf a) = true ∧ present developed (leaf z) = true ∧
    owner developed (leaf a) = some b ∧ owner developed (leaf z) = some d := by
  let a := seen.objects[0]'(by decide +kernel)
  let z := seen.objects[1]'(by decide +kernel)
  let b := seen.binders[0]'(by decide +kernel)
  let d := seen.binders[1]'(by decide +kernel)
  exact ⟨a,List.getElem_mem ..,z,List.getElem_mem ..,b,List.getElem_mem ..,d,List.getElem_mem ..,by decide +kernel⟩

end S8S10.PortOrigin.FrozenDisjointCheckpoints
