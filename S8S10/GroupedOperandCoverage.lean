import S8S10.ForkOperandReplay

namespace S8S10.PortOrigin.GroupedOperandCoverage

open Source (Addr subtermAt binderAt)
open PropagatedSocket (Socket socket)
open CompilerForkPath (arm)
open GroupedOperandWindow (port)

/-- Inspect the object coordinate of each auxiliary independently. The use
    lists are intentionally absent from this observation. -/
def Focused (r : RefState) (p n : Nat) (path : Addr) :=
  ∀ b, ((socket r p .dupPos b).map Socket.focus = some [path]) ∧
       ((socket r n .dupNeg b).map Socket.focus = some [path])

/-- One source binder lookup locates the ancestral compiler fork on the
    function side of this beta. No comparison between the two fans occurs. -/
def FunctionUse (t : Term) (r : RefState) (p : Nat) (cut : Addr) :=
  ∃ s u, socket r p .dupPos false = some s ∧ u ∈ s.uses ∧ binderAt t u = some (cut ++ [.fn])

def SourceSite (t : Term) (r : RefState) (p n : Nat) (cut : Addr) :=
  ∃ f g inside, subtermAt t cut = some (.app (.lam f) (.lam g)) ∧
    subtermAt g inside = some (.var (inside.count .body)) ∧
    Focused r p n (cut ++ .arg :: .body :: inside) ∧ FunctionUse t r p cut

private theorem port_eq {x : Option Socket}
    (focus : x.map Socket.focus = some [cut ++ .arg :: .body :: inside])
    (uses : ∀ s, x = some s → s.uses = (xs.map fun u => cut ++ .fn :: .body :: u)) :
    x = some (port cut inside xs) := by
  obtain ⟨s,h,atFocus⟩ := Option.map_eq_some_iff.mp focus
  have hu := uses s h
  obtain ⟨f,us⟩ := s
  exact h.trans (congrArg some (by simp_all [port,GroupedSubtreeWires.socket]))

/-- The native producer chains force both sides to inherit the entire same
    compiler arm. It suffices to check the selected variable and one lexical
    binder. Neither branch lists nor their equality are premises. -/
theorem of_site (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (anchor : OperandRequestHistory.anchor r p n = some cut) (site : SourceSite t r p n cut) :
    ForkOperandReplay.locate r p n = some cut := by
  obtain ⟨f,g,inside,redex,leaf,focus,s,u,hs,mem,owner⟩ := site
  obtain ⟨id,d,fork,_,groups⟩ := OperandRequestHistory.anchor_uses ct pre anchor
  have valid := CompiledForkCells.valid_lookup fork
  rw [groups false s (Or.inl hs),ForkChainLabels.absolute_arm] at mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  have binder := Source.binderAt_of_body_index valid.lambda (CompiledForkCells.valid_arm valid false v hv)
  have atFn : d.owner = cut ++ [.fn] := Option.some.inj (binder.symm.trans owner)
  have lam := valid.lambda
  rw [atFn,OpenBindingObservation.subterm_append redex] at lam
  obtain rfl : f = d.body := Term.lam.inj (Option.some.inj lam)
  obtain ⟨_,after_,_,fire,_⟩ := CompiledForkBeta.initial_fork_copy (inner := []) fork atFn redex
    (show subtermAt (.lam g) [] = some (.lam g) from rfl)
  have same b s (h : socket r p .dupPos b = some s ∨ socket r n .dupNeg b = some s) :
      s.uses = ((arm d b).map fun u => cut ++ .fn :: .body :: u) := by
    rw [groups b s h,ForkChainLabels.absolute_arm,atFn]
    simp [List.append_assoc]
  have hit := GroupedOperandWindow.of_ports (RefState.source_of_steps ct pre) redex fire leaf (arm d)
    (fun b nil => by obtain ⟨_,h⟩ := CompiledForkCells.populated valid b; simp [nil] at h)
    valid.separate (CompiledForkCells.valid_arm valid)
    (fun b => ⟨port_eq (focus b).1 (fun s h => same b s (.inl h)),
               port_eq (focus b).2 (fun s h => same b s (.inr h))⟩)
  simp [ForkOperandReplay.locate,anchor,hit,guard]

/-- On any reachable prefix this lexical condition characterizes the public
    operand window. The copy groups and the selected patch are consequences. -/
theorem locate_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    ForkOperandReplay.locate r p n = some cut ↔
      OperandRequestHistory.anchor r p n = some cut ∧ SourceSite t r p n cut := by
  refine ⟨?_,fun ⟨a,s⟩ => of_site ct pre a s⟩
  intro found
  obtain ⟨a,v⟩ := ForkOperandReplay.location found
  obtain ⟨src,f,g,s,inside,uses,input,redex,_,leaf,populated,_,bound,ports⟩ := GroupedOperandWindow.evidence v
  obtain rfl : t = src := Option.some.inj ((RefState.source_of_steps ct pre).symm.trans input)
  have lam : subtermAt t (cut ++ [.fn]) = some (.lam f) := OpenBindingObservation.subterm_append redex [.fn]
  refine ⟨a,f,g,inside,redex,leaf,fun b => ?_,?_⟩
  · simp only [(ports b).1,(ports b).2,Option.map_some]
    exact ⟨rfl,rfl⟩
  · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (populated false)
    refine ⟨_,cut ++ .fn :: .body :: u,(ports false).1,List.mem_map_of_mem hu,?_⟩
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      Source.binderAt_of_body_index lam (bound false u hu)

end S8S10.PortOrigin.GroupedOperandCoverage
