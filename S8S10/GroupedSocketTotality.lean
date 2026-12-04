import S8S10.GroupedSocketLamping

namespace S8S10.PortOrigin.GroupedSocketTotality

open GroupedLambdaSockets (Sockets Shell At locate read reports fromKey unique)
open GroupedSocketDomain (unique_iff shell_iff map_mem splitPiece column_members)
open Development (Mark Marked)
open LambdaSocketRows (Row Answer now)
open FiniteSourceHistory (initial run)
open VariablePortReference (owner)
open Source (Addr subtermAt)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)

private theorem real (sub : subtree s p = some (.lam b body)) (leaf : subtree body q = some (.var x idx)) :
    VariableCopyBirth.Var s x := by
  have inner : markAt body q = some x := by simpa using (DynamicBinderPorts.under leaf []).trans (show markAt (.var x idx) [] = some x from rfl)
  have outer : subtermAt s.erase p = some (.lam body.erase) := by simp [CompiledIdentityWindows.erased_subtree,sub,Marked.erase]
  have var_ : subtermAt body.erase q = some (.var idx) := by simp [CompiledIdentityWindows.erased_subtree,leaf,Marked.erase]
  exact VariableCopyBirth.var_iff.mpr ⟨p ++ .body :: q,idx,(DynamicBinderPorts.under sub (.body :: q)).trans inner,
    (LampingProjection.descend outer (.body :: q)).trans var_⟩

theorem piece_defined (ct : t.Closed) (go : run (initial t) xs = some s)
    (ok : GroupedLambdaSockets.piece t s neg w = some r) : (now r s).isSome = true := by
  obtain ⟨a,_,_,cols⟩ := splitPiece ok
  have valid (j : Bool) (x : Mark) (mem : x ∈ (r.columns.get j).map Prod.snd) : (owner s x).isSome = true := by
    obtain ⟨⟨p,x⟩,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,sh,atShell,q,idx,_,leaf⟩ := (column_members (cols j)).mp m
    have shape := (shell_iff.mp (show (sh.1,sh.2.1,sh.2.2) ∈ _ from
      (unique_iff.mp atShell).symm ▸ List.mem_cons_self)).2.1
    obtain ⟨h,hist,rfl⟩ := SourceVariableHistory.complete go (real shape leaf)
    obtain ⟨b,_,value⟩ := hist.sound ct
    simp [value]
  have cover (x : Mark) (mem : x ∈ r.queries.all) : (owner s x).isSome = true := by
    have l := valid false x
    have r' := valid true x
    simp only [VariablePortReference.Ports.all,LambdaSocketRows.Row.queries,List.mem_append] at mem
    dsimp only [Branches.get] at l r'
    grind only
  have ok_ := List.all_eq_true.mpr cover
  simp [now,VariablePortReference.observe?,ok_,guard,LambdaSocketRows.Row.filter,VariablePortReference.observe]

theorem read_defined (ct : t.Closed) (go : run (initial t) xs = some s) (found : locate t s k i = some rs) :
    ∃ a, read rs s = some a := by
  obtain ⟨_,_,all⟩ := Option.bind_eq_some_iff.mp found
  have each (r) (m : r ∈ rs) : ∃ a, now r s = some a := by
    obtain ⟨w,_,ok⟩ := (map_mem all).mp m
    exact Option.isSome_iff_exists.mp (piece_defined ct go ok)
  suffices ∀ (ls : List Row), (∀ r ∈ ls, ∃ a, now r s = some a) → ∃ a, read ls s = some a from this rs each
  intro ls
  induction ls with
  | nil => exact fun _ => ⟨[],rfl⟩
  | cons r ls ih =>
    intro defined_
    obtain ⟨a,got⟩ := defined_ r (.head _)
    obtain ⟨rest,tail⟩ := ih (fun _ h => defined_ _ (.tail _ h))
    change ls.mapM (now · s) = some rest at tail
    exact ⟨a::rest,by simp [GroupedLambdaSockets.read,got,tail]⟩

def Exposed (t : Term) (k : Sockets) (xs : List Addr) : Prop :=
  (∃ s, run (initial t) xs = some s) ∧ ∀ i, ∃ pre rest s rs, xs = pre ++ rest ∧
    run (initial t) pre = some s ∧ locate t s k i = some rs

/-- No normalization or consistency hypothesis. Once all native arms have
    structural windows on one script, their full binding table exists. Its
    support and whether it selects a patch remain separate questions. -/
theorem reports_iff (ct : t.Closed) (decode : fromKey g k = some sockets) :
    (∃ out, reports At t g k xs out) ↔ Exposed t sockets xs := by
  constructor
  · rintro ⟨_,q,as_,u,native,legal,seen,_⟩
    cases Option.some.inj (native.symm.trans decode)
    refine ⟨⟨_,legal⟩,fun i => ?_⟩
    obtain ⟨_,_,_,_,eq,ran,loc,_⟩ := seen i
    exact ⟨_,_,_,_,eq,ran,loc⟩
  · rintro ⟨⟨u,legal⟩,each⟩
    have one (i : Bool) : ∃ a, At t sockets xs i a := by
      obtain ⟨pre,rest,s,rs,eq,ran,loc⟩ := each i
      obtain ⟨a,hit⟩ := read_defined ct ran loc
      exact ⟨a,pre,rest,s,rs,eq,ran,loc,hit⟩
    exact ⟨_,sockets,(fun i => (one i).choose),u,decode,legal,fun i => (one i).choose_spec,rfl⟩

end S8S10.PortOrigin.GroupedSocketTotality
