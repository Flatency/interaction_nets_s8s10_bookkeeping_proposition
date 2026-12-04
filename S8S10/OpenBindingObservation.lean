import S8S10.LineageRootObservation
import S8S10.FiniteSourceHistory

namespace S8S10.PortOrigin.OpenBindingObservation

open Source (Addr)
open LineageRootObservation (Cursor visit)

inductive Role where
  | binder | occurrence
  deriving DecidableEq

/-- Follow the wire ending at an exposed auxiliary port. Demand wrappers
    can separate that port from its lexical endpoint. Never cross the fan. -/
private def socket (g : Net Tag) (target : Nat) (fan demand : Tag) :
    Nat → Endpoint → Option Bool
  | 0,_ => none
  | k+1,e => do
    let some (.port id slot) := Readback.mate g e | none
    let tag ← Readback.label g id
    if id = target ∧ tag = fan then
      match slot with
      | 1 => some false
      | 2 => some true
      | _ => none
    else if tag = demand ∧ slot = 1 then socket g target fan demand k (.port id 0)
    else none

structure Hit where
  side : Bool
  /-- Innermost lambda first, including the lambda of a binder query. -/
  env : List Nat
  deriving DecidableEq, Repr

private def walk [DecidableEq K] (g : Net Tag) (outside : Nat → Option K) (p n : Nat) (role : Role) :
    Nat → Cursor K → Addr → Option Hit
  | 0,_,_ => none
  | k+1,c,path => Id.run do
    if path.isEmpty then
      match role with
      | .binder =>
        if let .abstraction lam := Readback.view g c.sink then
          return (socket g p .dupPos .nfrcPos (k+1) (.port lam 1)).map (⟨·,lam :: c.env⟩)
      | .occurrence =>
        if let some side := socket g n .dupNeg .nfrcNeg (k+1) c.sink then return some ⟨side,c.env⟩
    return match visit g outside c, path with
      | some (.hop next), _ => walk g outside p n role k next path
      | some (.lam b), .body :: rest => walk g outside p n role k b rest
      | some (.app f _), .fn :: rest => walk g outside p n role k f rest
      | some (.app _ x), .arg :: rest => walk g outside p n role k x rest
      | _,_ => none

/-- Descend at an ordinary lambda address. Routing at other fans uses
    the usual keyed visitor. The two participants cannot be queried. -/
def rootProbe [DecidableEq K] (g : Net Tag) (keys : Nat → Option K) (p n fuel : Nat)
    (role : Role) (path : Addr) : Option Hit :=
  walk g (fun id => if id = p ∨ id = n then none else keys id) p n role fuel ⟨[],fun _ => [],.pin 0⟩ path

theorem rootProbe_congr [DecidableEq K] {x y : Nat → Option K}
    (off : ∀ id, id ≠ p → id ≠ n → x id = y id) :
    rootProbe g x p n fuel = rootProbe g y p n fuel := by
  have eq : (fun id => if id = p ∨ id = n then none else x id) =
      (fun id => if id = p ∨ id = n then none else y id) := by
    funext id
    split <;> simp_all
  funext role path
  simp only [rootProbe,eq]

structure Wire where
  occurrence : Addr
  binder : Addr
  occurrenceMark : Development.Mark
  binderMark : Development.Mark
  deriving DecidableEq, Repr

/-- Match an exposed use to its lexical binder. The de Bruijn index must
    select the same physical lambda in the use's environment. -/
def wire (readPort : Role → Addr → Option Hit) (s : Development.Marked) (path : Addr)
    (i j : Bool) : Option Wire := do
  let some (.var index) := Source.subtermAt s.erase path | none
  let binder ← Source.binderAt s.erase path
  let a ← readPort .binder binder
  let b ← readPort .occurrence path
  guard (a.side == i && b.side == j)
  let actual ← b.env[index]?
  guard (a.env == actual :: b.env.drop (index+1))
  return ⟨path,binder,← RepeatedSource.markAt s path,← RepeatedSource.markAt s binder⟩

def wires (readPort : Role → Addr → Option Hit) (s : Development.Marked) (i j : Bool) :=
  (FiniteSourceHistory.addresses s).filterMap fun path => wire readPort s path i j

theorem located {s : Development.Marked} {path : Addr} (found : Source.subtermAt s.erase path = some t) :
    path ∈ FiniteSourceHistory.addresses s ∧ ∃ m, RepeatedSource.markAt s path = some m := by
  induction s generalizing path with
  | var m k =>
    cases path with
    | nil => exact ⟨by simp [FiniteSourceHistory.addresses],m,rfl⟩
    | cons b path => cases b <;> contradiction
  | lam m b ih =>
    cases path with
    | nil => exact ⟨List.mem_cons_self,m,rfl⟩
    | cons step path =>
      cases step <;> try contradiction
      obtain ⟨mem,mark⟩ := ih found
      exact ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem mem),mark⟩
  | app m f x ihf ihx =>
    cases path with
    | nil => exact ⟨List.mem_cons_self,m,rfl⟩
    | cons step path =>
      cases step <;> try contradiction
      · obtain ⟨mem,mark⟩ := ihf found
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mem)),mark⟩
      · obtain ⟨mem,mark⟩ := ihx found
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem mem)),mark⟩

theorem subterm_append (h : Source.subtermAt t p = some u) (q : Addr) :
    Source.subtermAt t (p ++ q) = Source.subtermAt u q := by
  induction p generalizing t with
  | nil => have eq : t = u := by cases t <;> simpa [Source.subtermAt] using h
           simp [eq]
  | cons b p ih => cases t <;> cases b <;> first | exact ih h | contradiction

/-- An inhabited cell has a witness from the physical probes and the marked
    term even when other parts of the term or net are still reducing. -/
theorem witness {s : Development.Marked} (v : Source.subtermAt s.erase path = some (.var index))
    (l : Source.subtermAt s.erase binder = some (.lam body)) (bound : Source.binderAt s.erase path = some binder)
    (a : readPort Role.binder binder = some ⟨i,owner :: rest⟩)
    (b : readPort Role.occurrence path = some ⟨j,env⟩) (owns : env[index]? = some owner)
    (outer : env.drop (index+1) = rest) :
    ∃ w ∈ wires readPort s i j, w.occurrence = path ∧ w.binder = binder := by
  obtain ⟨mem,vm,hv⟩ := located v
  obtain ⟨_,bm,hb⟩ := located l
  refine ⟨⟨path,binder,vm,bm⟩,List.mem_filterMap.mpr ⟨path,mem,?_⟩,rfl,rfl⟩
  simp [wire,v,bound,a,b,owns,outer,hv,hb,guard]

theorem lexical (mem : w ∈ wires readPort s i j) :
    Source.binderAt s.erase w.occurrence = some w.binder ∧
    RepeatedSource.markAt s w.occurrence = some w.occurrenceMark ∧
    RepeatedSource.markAt s w.binder = some w.binderMark := by
  obtain ⟨path,_,found⟩ := List.mem_filterMap.mp mem
  unfold wire at found
  split at found <;> try contradiction
  obtain ⟨binder,bound,more⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨a,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨b,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨actual,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨vm,variableMark,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨bm,binderMark,done_⟩ := Option.bind_eq_some_iff.mp more
  cases done_
  exact ⟨bound,variableMark,binderMark⟩

end S8S10.PortOrigin.OpenBindingObservation
