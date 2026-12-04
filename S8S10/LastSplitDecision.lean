import S8S10.CopiedForkAgreement

namespace S8S10.PortOrigin.LastSplitDecision

open Source (Addr)
open LocalFanPatch (eval input records)
open SocketCausality (Tree feasible)
open DynamicBinderAncestry (lamOut commOut inputs)
open Schedule (Steps Trace)

/-- Static cut of the current fork and the cut/arm of its last copier.
    A fresh fork has no copier. -/
structure Request where
  cut : Addr
  last : Option (Addr × Bool)
  deriving DecidableEq, Repr

def born (outer inner : Request) : Nat → Option Request
  | 0 => some {inner with last := some (outer.cut,false)}
  | 1 => some {inner with last := some (outer.cut,true)}
  | 2 | 3 => some outer
  | _ => none

def policy : LocalFanPatch.Policy Request where
  seed q := ⟨q.cut,none⟩
  decidePair p n := match p,n with
    | some a,some b => a == b
    | _,_ => false
  born := born

private theorem fork_record (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (ok : feasible r.initialNet (.input (.fork owner cut)) .dupNeg = true) :
    eval policy r.initialNet (input r) (.input (.fork owner cut)) = some ⟨cut,none⟩ := by
  obtain ⟨_,_,_,_,atCut,groups⟩ := SocketCausality.fork_origin ct pre ok
  have head := congrArg (fun group : Option (List Addr) => group.bind List.head?) (groups true)
  simp only [Option.bind_some,atCut] at head
  change ((do
    let (id,_) ← SocketCausality.resolve r.initialNet (.fork owner cut)
    return GroupedRequestMachine.absoluteUses (← SourcePlacementRecovery.fork? r id) true) >>= List.head?) = some cut at head
  cases name : SocketCausality.resolve r.initialNet (.fork owner cut) with
  | none => simp [name] at head
  | some pair =>
    obtain ⟨id,tag⟩ := pair
    cases found : SourcePlacementRecovery.fork? r id with
    | none => simp [name,found] at head
    | some d =>
      cases uses : d.right.uses with
      | nil => simp [name,found,GroupedRequestMachine.absoluteUses,uses] at head
      | cons first rest =>
        simp [name,found,GroupedRequestMachine.absoluteUses,uses] at head
        simp [eval,input,name,found,SourceForkRequests.fromOrigin,uses,policy,head]

private theorem cuts_ne (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (w : ReplicaWindow.Evidence r s m) : s.parent.divider ≠ s.child.divider := by
  obtain ⟨_,owner,edge⟩ := ReplicaForkSearch.edge_sound ct pre w.parent w.child w.edge
  obtain ⟨got,parentName,_⟩ := ReplicaForkSearch.lookup_sound ct pre w.parent
  have childName := (ReplicaForkSearch.lookup_sound ct pre w.child).2.1
  have names := parentName.symm.trans (owner.trans childName)
  intro same
  have eq := Option.some.inj (w.parent.symm.trans (names ▸ same ▸ w.child))
  have len := congrArg List.length edge
  rw [←eq,CompilerForkPath.positions,List.length_append] at len
  have valid := CompiledForkCells.valid_lookup got
  obtain ⟨x,hx⟩ := CompiledForkCells.populated valid (!s.branch)
  have positive := List.length_pos_of_mem hx
  cases e : s.branch <;> simp_all

/-- The stored records are read at the two actual principals. The same
    side bit may appear on both; the compiler edge distinguishes its cuts. -/
theorem copied_records (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (names : ProducerBindingTransport.key r p n = some (x,y))
    (hit : ReplicaCopiedForkWindow.ancestry x y = some (s,b)) :
    records policy r p = some ⟨s.inner.divider,some (s.parent.divider,!s.branch)⟩ ∧
    records policy r n = some ⟨s.inner.divider,some (s.child.divider,b)⟩ := by
  obtain ⟨rfl,rfl⟩ := CopiedForkAgreement.parents hit
  obtain ⟨px,ny⟩ := ProducerBindingTransport.key_iff.mp names
  have sides := inputs (SocketCausality.feasible_of_extract ny)
  have copy := inputs sides.1
  have hp := fork_record ct pre (inputs copy.1).2
  have hc := fork_record ct pre copy.2
  have hi := fork_record ct pre (inputs sides.2).2
  change LocalFanPatch.history policy (input r) r.past p = _ ∧ LocalFanPatch.history policy (input r) r.past n = _
  rw [LocalFanPatch.history_of_tree policy px,LocalFanPatch.history_of_tree policy ny]
  simp only [CopiedForkAgreement.positive,ReplicaContact.Site.positive,ReplicaContact.Site.negative,
    lamOut,commOut,eval,ReplicaContact.ForkName.tree] at hp hc hi ⊢
  cases s.branch <;> cases b <;> rw [hp,hc,hi] <;> exact ⟨rfl,rfl⟩

theorem copied_choice (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (read : ReplicaCopiedForkWindow.Read t r p n xs rows) :
    BindingChoice.select rows = some (LocalFanPatch.oracle policy r p n) := by
  have pick := CopiedForkAgreement.source_choice read
  obtain ⟨_,_,_,s,b,_,_,_,names,hit,loc,_⟩ := read
  have ne := cuts_ne ct pre (ReplicaWindow.resolve_iff.mp loc)
  obtain ⟨pos,neg⟩ := copied_records ct pre names hit
  have diff : (⟨s.inner.divider,some (s.parent.divider,!s.branch)⟩ : Request) ≠
      ⟨s.inner.divider,some (s.child.divider,b)⟩ := by
    intro eq
    exact ne (Prod.mk.inj (Option.some.inj (Request.mk.inj eq).2)).1
  rw [LocalFanPatch.oracle,pos,neg]
  change BindingChoice.select rows = some (_ == _)
  rw [beq_eq_false_iff_ne.mpr diff]
  exact pick

end S8S10.PortOrigin.LastSplitDecision
