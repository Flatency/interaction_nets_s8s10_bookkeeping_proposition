import S8S10.InterleavedErasureCollision

namespace S8S10.PortOrigin.GroupedKeyedObservation

open GroupedRequestMachine (Node Record erase)
open GroupedStackOrder (Key keyAt branch keyedRead)
open Readback (mate label view)

theorem fuel_mono (seen : keyedRead g k env st sink = some t) (more : k ≤ m) :
    keyedRead g m env st sink = some t := by
  induction k generalizing m env st sink t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have le := Nat.le_of_succ_le_succ more
    cases how : view (erase g) sink <;> simp only [keyedRead,how] at seen ⊢
    case binder => exact seen
    case abstraction =>
      obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp seen
      simp [ih body le]
    case application =>
      obtain ⟨l,fn,tail⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨r,arg,done⟩ := Option.bind_eq_some_iff.mp tail
      simpa [ih fn le,ih arg le] using (Option.some.inj done)
    case follow out =>
      cases out with
      | pin => contradiction
      | port n slot =>
        cases slot with
        | succ => contradiction
        | zero =>
          obtain ⟨key,found,read⟩ := Option.bind_eq_some_iff.mp seen
          exact Option.bind_eq_some_iff.mpr ⟨_,found,ih read le⟩
    case stuck =>
      split at seen <;> try contradiction
      next n _ =>
        obtain ⟨_,guarded,tail⟩ := Option.bind_eq_some_iff.mp seen
        obtain ⟨key,found,last⟩ := Option.bind_eq_some_iff.mp tail
        cases bits : st key with
        | nil => simp [bits] at last
        | cons b rest =>
          refine Option.bind_eq_some_iff.mpr ⟨_,guarded,Option.bind_eq_some_iff.mpr ⟨_,found,?_⟩⟩
          simp only [bits] at last ⊢
          exact ih last le

theorem lookup_rename {f : Nat → Nat} (inj : Function.Injective f) (ns : List (Nat × Node)) (i : Nat) :
    (ns.map (fun (n,t) => (f n,t))).lookup (f i) = ns.lookup i := by
  induction ns with
  | nil => rfl
  | cons v ns ih =>
    obtain ⟨n,t⟩ := v
    by_cases h : i = n
    · subst i; simp
    · have ne : f i ≠ f n := fun e => h (inj e)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr ne,ih]

theorem lookup_spec {ns : List (Nat × Node)} (ids : (ns.map Prod.fst).Nodup) :
    ns.lookup n = some t ↔ (n,t) ∈ ns := by
  induction ns with
  | nil => simp
  | cons row ns ih =>
    obtain ⟨i,v⟩ := row
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ids
    by_cases h : n = i
    · subst n
      have absent : (i,t) ∉ ns := fun hit =>
        fresh (List.mem_map_of_mem (f := Prod.fst) (a := (i,t)) hit)
      simp [absent,eq_comm]
    · simp [List.lookup_cons,h,beq_eq_false_iff_ne.mpr h,ih tail]

theorem branch_map {f : Nat → Nat} (wire : ∀ e, mate h (renameEndpoint f e) =
      (mate g e).map (renameEndpoint f)) (e : Endpoint) :
    branch h (renameEndpoint f e) = branch g e := by
  unfold branch
  rw [wire]
  cases mate g e with
  | none => rfl
  | some p => cases p with
    | pin => rfl
    | port n k => cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ k => cases k <;> rfl

private theorem transport {g h : Net Node} {f : Nat → Nat} (inj : Function.Injective f)
    (wire : ∀ e, mate (erase h) (renameEndpoint f e) = (mate (erase g) e).map (renameEndpoint f))
    (tag : ∀ i, label (erase h) (f i) = label (erase g) i)
    (key : ∀ i, keyAt h (f i) = keyAt g i) (k : Nat) (env : List Nat) (st : FanContext.Context Key) (e : Endpoint) :
    keyedRead h k (env.map f) st (renameEndpoint f e) = keyedRead g k env st e := by
  induction k generalizing env st e with
  | zero => rfl
  | succ k ih =>
    simp only [keyedRead,Readback.view_transport wire tag]
    cases view (erase g) e with
    | binder n =>
      have result := congrArg (Option.map Term.var) (Readback.idx_rename (fun eq => inj eq) env n)
      simpa only [Readback.View.rename,List.idxOf?_eq_map_finIdxOf?_val,Option.map_map,Function.comp_def] using result
    | abstraction n => exact congrArg (Option.map Term.lam) (ih (n::env) st (.port n 2))
    | application x y => simp only [Readback.View.rename,ih]
    | follow p =>
      cases p with
      | pin => rfl
      | port n slot =>
        cases slot with
        | succ => rfl
        | zero =>
          rw [branch_map wire e]
          simp only [Readback.View.rename,renameEndpoint,key]
          congr 1
          funext z
          exact ih env _ (.port n 0)
    | stuck =>
      simp only [Readback.View.rename,wire]
      cases mate (erase g) e with
      | none => rfl
      | some p =>
        cases p with
        | pin => rfl
        | port n slot =>
          cases slot with
          | succ => rfl
          | zero =>
            simp only [Option.map_some,renameEndpoint,key,tag]
            cases (label (erase g) n == some .dupPos) <;>
              cases keyAt g n <;> simp [guard,Option.bind]
            split <;> first | rfl | exact ih env _ (.port n _)

theorem erase_rename (g : Net Node) (f : Nat → Nat) :
    erase (g.renameNodes f) = (erase g).renameNodes f := by
  simp [erase,Net.mapLabels,Net.renameNodes,List.map_map,Function.comp_def]

private theorem id_root {g h : Net Node} (wire : ∀ e, mate (erase h) e = mate (erase g) e)
    (tag : ∀ n, label (erase h) n = label (erase g) n) (key : ∀ n, keyAt h n = keyAt g n) (k : Nat) :
    keyedRead h k [] (fun _ => []) (.pin 0) = keyedRead g k [] (fun _ => []) (.pin 0) := by
  have names : renameEndpoint id = id := by funext e; cases e <;> rfl
  apply transport (f := id) (fun _ _ h => h) (env := []) (e := .pin 0) (tag := tag) (key := key)
  intro e
  simpa [names] using wire e

private def rawAt (g : Net Node) (k : Nat) :=
  if (g.nodes.map Prod.fst).Nodup then keyedRead g k [] (fun _ => []) (.pin 0) else none

private theorem raw_presentation (p : Presentation g h) (k : Nat) : rawAt g k = rawAt h k := by
  have ids : (g.nodes.map Prod.fst).Nodup = (h.nodes.map Prod.fst).Nodup :=
    congrArg ReachableNodeIds.graphUnique (Quot.sound p)
  unfold rawAt
  by_cases nd : (g.nodes.map Prod.fst).Nodup
  · rw [if_pos nd,if_pos (ids ▸ nd)]
    symm
    cases p with
    | rename f inv l _ =>
      have inj : Function.Injective f := fun _ _ eq => by simpa only [l] using congrArg inv eq
      apply transport inj (env := []) (e := .pin 0)
      · intro e; rw [erase_rename]; exact Readback.mate_rename _ (fun h => inj h) _
      · intro n; rw [erase_rename]; exact Readback.label_rename _ (fun h => inj h) _
      · intro n; simp [keyAt,Net.renameNodes,lookup_rename inj]
    | order ns ws =>
      apply id_root
      · intro e; exact Readback.unique_perm (ws.symm.filterMap _)
      · intro n
        have nodes := ns.map (fun v => (v.1,GroupedRequestMachine.eraseTag v.2))
        exact Readback.unique_perm (nodes.symm.filterMap _)
      · intro n
        have lookup : h.nodes.lookup n = g.nodes.lookup n := by
          apply Option.ext
          intro a
          rw [lookup_spec (ids ▸ nd),lookup_spec nd]
          exact ns.symm.mem_iff
        simp [keyAt,lookup]
    | flip x y rest eq =>
      apply id_root (g := g) (h := ⟨g.nodes,(y,x)::rest⟩) (tag := fun _ => rfl) (key := fun _ => rfl)
      intro e
      by_cases hx : x = e <;> by_cases hy : y = e <;> simp_all [mate,erase,Net.mapLabels]
  · rw [if_neg nd,if_neg (fun m => nd (ids.symm ▸ m))]

/-- A fuel-indexed computation on the physical graph quotient. Duplicate
    node IDs fail the raw lookup precondition; every live graph has unique IDs. -/
def atFuel (g : Graph Node) (k : Nat) : Option Term :=
  Quot.lift (fun raw => rawAt raw k) (fun _ _ p => raw_presentation p k) g

theorem representative (raw : Net Node) (ids : (raw.nodes.map Prod.fst).Nodup) (k : Nat) :
    atFuel (graphOf raw) k = keyedRead raw k [] (fun _ => []) (.pin 0) := if_pos ids

theorem raw_of_some {raw : Net Node} (seen : atFuel (graphOf raw) k = some t) :
    keyedRead raw k [] (fun _ => []) (.pin 0) = some t := by
  change rawAt raw k = some t at seen
  unfold rawAt at seen
  split at seen <;> first | exact seen | contradiction

theorem live_representative (s : Live GroupedRequestMachine.implementation) (rep : graphOf raw = s.val) (k : Nat) :
    atFuel s.val k = keyedRead raw k [] (fun _ => []) (.pin 0) := by
  rw [← rep]
  exact representative raw (ReachableNodeIds.live_representative s rep) k

theorem monotone (seen : atFuel g k = some t) (more : k ≤ m) : atFuel g m = some t := by
  induction g using Quot.ind with
  | _ raw =>
    change rawAt raw k = some t at seen
    change rawAt raw m = some t
    unfold rawAt at seen ⊢
    split at seen <;> rename_i h
    · simpa only [if_pos h] using fuel_mono seen more
    · contradiction

def Reads : Observer Record Empty := fun g t => ∃ k, atFuel g k = some t

theorem unique (first : Reads g t) (second : Reads g u) : t = u := by
  obtain ⟨k,h⟩ := first
  obtain ⟨m,j⟩ := second
  exact Option.some.inj ((monotone h (Nat.le_max_left k m)).symm.trans (monotone j (Nat.le_max_right k m)))

open InterleavedErasureCollision (rowsColored columnsColored rowsNF columnsNF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rows_columns_at_twelve :
    atFuel (graphOf rowsColored) 12 = some rowsNF ∧ atFuel (graphOf columnsColored) 12 = some columnsNF := by
  obtain ⟨r,c⟩ := InterleavedErasureCollision.keyed_reads
  exact ⟨(representative rowsColored (by decide +kernel) 12).trans r,
    (representative columnsColored (by decide +kernel) 12).trans c⟩

theorem rows_columns : Reads (graphOf rowsColored) rowsNF ∧ Reads (graphOf columnsColored) columnsNF :=
  ⟨⟨12,rows_columns_at_twelve.1⟩,⟨12,rows_columns_at_twelve.2⟩⟩

theorem rows_columns_representatives {r c : Net Node}
    (rows : graphOf r = graphOf rowsColored) (columns : graphOf c = graphOf columnsColored) :
    keyedRead r 12 [] (fun _ => []) (.pin 0) = some rowsNF ∧
    keyedRead c 12 [] (fun _ => []) (.pin 0) = some columnsNF :=
  ⟨raw_of_some (rows ▸ rows_columns_at_twelve.1),raw_of_some (columns ▸ rows_columns_at_twelve.2)⟩

theorem colored_graphs_distinct : graphOf rowsColored ≠ graphOf columnsColored := by
  intro same
  exact InterleavedErasureCollision.different_nf (unique (same ▸ rows_columns.1) rows_columns.2)

end S8S10.PortOrigin.GroupedKeyedObservation
