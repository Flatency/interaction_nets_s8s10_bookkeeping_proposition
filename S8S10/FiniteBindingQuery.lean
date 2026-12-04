import S8S10.VariableHistorySeed
import S8S10.VariableHistoryWindows
import S8S10.CommResidualPorts

namespace S8S10.PortOrigin.FiniteBindingQuery

open Development (Mark Marked)
open Source (Addr)
open FiniteSourceHistory (initial run)
open FanJointWitness (Cells)
open VariableHistorySearch (State Valid)
open VariableHistorySeed (Certifies answer entries)
open CommResidualPorts (Labels)
open VariablePortReference (owner)

/-- Sockets needed to admit a checkpoint and four independently supplied
    lists of possible wires. Missing and successfully empty sockets differ. -/
structure Query where
  required : List (Option Labels)
  ports : Cells

def needs (q : Query) : List Addr :=
  let cells := [q.ports false false,q.ports false true,q.ports true false,q.ports true true]
  (q.required ++ cells).flatMap fun r => (r.getD []).map (fun w => w.1.origin)

def known (f : Mark → Option Mark) (w : Mark × Mark) := f w.1 == some w.2

def admissible (q : Query) (f : Mark → Option Mark) : Bool :=
  q.required.all fun r => r.any fun ws => ws.all (known f)

def table (q : Query) (f : Mark → Option Mark) : Cells := fun i j =>
  (q.ports i j).map (fun ws => ws.filter (known f))

def sample (q : Query) (f : Mark → Option Mark) : Option Cells :=
  if admissible q f then some (table q f) else none

private theorem contains_ {q : Query} {ls : Labels} (socket : some ls ∈ q.required ∨ ∃ i j, q.ports i j = some ls)
    (mem : w ∈ ls) : w.1.origin ∈ needs q := by
  unfold needs
  refine List.mem_flatMap.mpr ⟨some ls,?_,List.mem_map.mpr ⟨w,mem,rfl⟩⟩
  apply List.mem_append.mpr
  rcases socket with left | ⟨i,j,hit⟩
  · exact .inl left
  · right; cases i <;> cases j <;> simp [hit]

theorem admissible_iff : admissible q f = true ↔
    ∀ r ∈ q.required, ∃ ws, r = some ws ∧ ∀ w ∈ ws, f w.1 = some w.2 := by
  simp only [admissible,List.all_eq_true,Option.any_eq_true,known,beq_iff_eq]

theorem equal_on_query (agree : ∀ x, x.origin ∈ needs q → f x = g x) :
    admissible q f = admissible q g ∧ table q f = table q g := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [admissible_iff,admissible_iff]
    have move {f g : Mark → Option Mark} (same : ∀ x, x.origin ∈ needs q → f x = g x)
        (old : ∀ r ∈ q.required, ∃ ws, r = some ws ∧ ∀ w ∈ ws, f w.1 = some w.2) :
        ∀ r ∈ q.required, ∃ ws, r = some ws ∧ ∀ w ∈ ws, g w.1 = some w.2 := by
      intro r hr
      obtain ⟨ws,rfl,each⟩ := old r hr
      exact ⟨_,rfl,fun w h => (same _ (contains_ (.inl hr) h)).symm.trans (each w h)⟩
    exact ⟨move agree,move (fun x h => (agree x h).symm)⟩
  · funext i j
    cases hit : q.ports i j with
    | none => simp [table,hit]
    | some ws =>
      simp only [table,hit,Option.map_some,Option.some.injEq]
      exact List.filter_congr fun w h => by unfold known; rw [agree _ (contains_ (.inr ⟨i,j,hit⟩) h)]

def lookup (env : List (Addr × Addr)) (s : State) := answer (fun p => env.lookup p) s

theorem checked (ct : t.Closed) (valid : Valid t ps v) (seed : Certifies t (needs q) env) :
    sample q (lookup env v) = sample q (owner v.term) := by
  obtain ⟨gate,cells⟩ := equal_on_query fun _ hp => VariableHistorySeed.certified_answer ct valid seed hp
  simp only [sample,lookup,gate,cells]

/-- All qualifying checkpoints of a supplied finite script. The executable
    lookup does not query the lexical owner in a successor. -/
def scanWith (t : Term) (q : Query) (env : List (Addr × Addr)) (xs : List Addr) : Option (List Cells) :=
  (VariableHistoryWindows.prefixes (VariableHistorySearch.start t) xs).map
    (fun vs => vs.filterMap fun v => sample q (lookup env v))

def scan (t : Term) (q : Query) := scanWith t q (entries t (needs q))

def Observes (t : Term) (q : Query) (xs : List Addr) (w : Cells) : Prop :=
  ∃ pre tail s fin, xs = pre ++ tail ∧ run (initial t) pre = some s ∧ run s tail = some fin ∧
    admissible q (owner s) = true ∧ w = table q (owner s)

theorem scanWith_iff (ct : t.Closed) (seed : Certifies t (needs q) env) :
    (∃ result, scanWith t q env xs = some result ∧ w ∈ result) ↔ Observes t q xs w := by
  constructor
  · rintro ⟨result,found,mem⟩
    obtain ⟨vs,all_,rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨v,inside,atV⟩ := List.mem_filterMap.mp mem
    obtain ⟨pre,tail,fin,path,valid,after_⟩ := VariableHistoryWindows.visited all_ inside
    rw [checked ct valid seed] at atV
    unfold sample at atV
    split at atV
    next yes => exact ⟨pre,tail,v.term,fin,path,valid.ran,after_,yes,(Option.some.inj atV).symm⟩
    next => contradiction
  · rintro ⟨pre,tail,s,fin,path,ran,after_,yes,rfl⟩
    obtain ⟨vs,v,all_,inside,atV,valid⟩ := VariableHistoryWindows.visits path ran after_
    refine ⟨_,Option.map_eq_some_iff.mpr ⟨_,all_,rfl⟩,List.mem_filterMap.mpr ⟨v,inside,?_⟩⟩
    rw [checked ct valid seed,atV,sample,if_pos yes]

theorem scan_iff (ct : t.Closed) :
    (∃ result, scan t q xs = some result ∧ w ∈ result) ↔ Observes t q xs w :=
  scanWith_iff ct (VariableHistorySeed.certify ct _)

theorem legal : (scan t q xs).isSome = (run (initial t) xs).isSome := by
  simp only [scan,scanWith,Option.isSome_map,VariableHistoryWindows.legal]; rfl

end S8S10.PortOrigin.FiniteBindingQuery
