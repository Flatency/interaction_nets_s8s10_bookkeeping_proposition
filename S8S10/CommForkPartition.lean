import S8S10.CommForkScript

namespace S8S10.PortOrigin.CommForkPartition

open GroupedRequestOrigins (Request)
open GroupedRequestMachine (rootRequest)
open Compiler.CompiledForks (rootLookup)
open CommResidualPorts (Labels entries cell)
open Source (Addr)
open Development (Mark)

theorem separate {id : Nat} (req : rootRequest A t id = some q) :
    ∀ p ∈ q.uses.first, p ∉ q.uses.second := by
  obtain ⟨d,fork,_,_,arms⟩ := GroupedRequestMachine.rootRequest_lexical req
  have left := (arms false).1.trans (ForkChainLabels.absolute_arm d false)
  have right := (arms true).1.trans (ForkChainLabels.absolute_arm d true)
  intro p hp hn
  rw [show q.uses.first = _ from left] at hp
  rw [show q.uses.second = _ from right] at hn
  obtain ⟨v,lv,rfl⟩ := List.mem_map.mp hp
  obtain ⟨w,rw_,eq⟩ := List.mem_map.mp hn
  obtain rfl := (List.cons.inj (List.append_cancel_left eq)).2
  exact (CompiledForkCells.valid_lookup fork).separate _ lv rw_

/-- Filtering a group of pairs preserves the order within each dynamic
    copy as well as the multiplicity across different copies. -/
theorem split (os : List Mark) (arms : Branches (List Addr)) (apart : ∀ p ∈ arms.first, p ∉ arms.second)
    (j : Bool) :
    (entries os (arms.first ++ arms.second)).filter (fun w => (arms.get j).contains w.1.origin) =
    entries os (arms.get j) := by
  have ll : arms.first.filter arms.first.contains = arms.first := List.filter_eq_self.mpr (fun _ => List.contains_iff_mem.mpr)
  have rr : arms.second.filter arms.second.contains = arms.second := List.filter_eq_self.mpr (fun _ => List.contains_iff_mem.mpr)
  have lr : arms.first.filter arms.second.contains = [] :=
    List.filter_eq_nil_iff.mpr (fun a mem bad => apart a mem (List.contains_iff_mem.mp bad))
  have rl : arms.second.filter arms.first.contains = [] :=
    List.filter_eq_nil_iff.mpr (fun a mem bad => apart a (List.contains_iff_mem.mp bad) mem)
  cases j <;> simp only [entries,List.filter_flatMap,List.filter_map,Function.comp_def,List.filter_append,Branches.get,Bool.false_eq_true,↓reduceIte,ll,rr,lr,rl,List.nil_append,List.append_nil]

/-- For a certified compiler subdivision the successor row is literally
    a stable filter of the parent row. The compiler-edge certificate checks
    the lexical interval in addition to the input wire. -/
theorem inherited (q : Request) {n cid : Nat}
    (link : CompilerForkPath.edge (compileRoot A t) (rootLookup A t) n side cid = true)
    (parent : rootRequest A t n = some r) (child : rootRequest A t cid = some z) (i j : Bool) :
    (cell q r i side).filter (fun w => (z.uses.get j).contains w.1.origin) = cell q z i j := by
  obtain ⟨o,part⟩ := ForkChainLabels.request_edge link parent child
  simp only [cell,o,part,Request.segment]
  exact split _ _ (separate child) j

end S8S10.PortOrigin.CommForkPartition
