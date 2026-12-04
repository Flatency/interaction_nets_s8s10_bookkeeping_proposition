import S8S10.NestedSpreadRecognition

namespace S8S10.PortOrigin.NestedSpreadTable

open NestedSpreadRecognition (Site locate projection)
open Schedule (Steps)
open CompilerForkPath (arm)
open Source (Addr)
open FrontCopyFanHistory (compareRequests)

/-- The variable at the body of the second lambda has index one. Its
    lexical owner is the first lambda inside this copied argument. -/
def table (u : Development.Marked) (m : Site) :=
  SourceEventCells.probe u m.cut [] [.body] (arm m.fork) (arm m.fork)

def sourceChoice (t : Term) (m : Site) := do
  let u ← FiniteSourceHistory.step (FiniteSourceHistory.initial t) m.cut
  BindingChoice.select (table u m)

def query (r : RefState) (p n : Nat) : Option Bool := do
  let m ← locate r p n
  let t ← r.source?
  sourceChoice t m

theorem source_cells (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) :
    ∃ u, FiniteSourceHistory.step (FiniteSourceHistory.initial t) m.cut = some u ∧
      (∀ i j, table u m i j = some ((arm m.fork i).filter (arm m.fork j).contains)) ∧
      BindingChoice.select (table u m) = some true := by
  have a := (NestedSpreadRecognition.located ct pre hit).1
  exact CompiledForkCells.lexical_split a.fork a.owner a.redex
    (show CopiedSourceBinder.Owns projection [] [.body] from ⟨_,rfl,rfl⟩)

theorem answer (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) : query r p n = some true := by
  obtain ⟨_,fire,_,choice⟩ := source_cells ct pre hit
  simpa [query,hit,RefState.source_of_steps ct pre,sourceChoice,fire] using choice

/-- Both stored requests, including every leaf in each arm, are forced by
    the actual producers and the original compiler fork. The endpoint is
    proved active independently, by transporting the initial binder wire. -/
theorem physical (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) :
    ActiveAt nativeSignature r.net p n .dupPos .dupNeg ∧ compareRequests r p n = true ∧
      ∃ q, (FrontCopyReplay.records r p .dupPos).bind GroupedRequestOrigins.Label.request = some q ∧
        (FrontCopyReplay.records r n .dupNeg).bind GroupedRequestOrigins.Label.request = some q ∧
        ∀ b, q.uses.get b = (arm m.fork b).map (fun v => m.fork.owner ++ .body :: v) := by
  obtain ⟨a,_,_,_,_,early,first,gap,second,tail⟩ := NestedSpreadRecognition.located ct pre hit
  have l := a.layout
  obtain ⟨⟨d,seed,pos,neg⟩,selected⟩ := NestedSpreadAncestry.decision ct early first gap second tail
    l.lam₁ l.fan₁ l.lam₂ l.fan₂ l.moving l.transit l.binder l.body
  have live := NestedSpreadAncestry.active ct early first gap second tail l.lam₁ l.fan₁ l.lam₂ l.fan₂
    a.wire l.outer l.inner l.binder l.body
  have original := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,a.fork⟩)
  obtain ⟨req,fromFork⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain ..).mpr original)
  have initial := NestedSpreadAncestry.original_request ct early fromFork l.fork
  cases Option.some.inj (seed.symm.trans initial)
  obtain ⟨d',look,_,_,left,right,_⟩ := SourceForkRequests.lookup_spec fromFork
  have eq := Option.some.inj (look.symm.trans a.fork)
  subst d'
  rw [l.pos,l.neg]
  obtain ⟨_,atPos,repPos⟩ := FrontCopyFanHistory.represents ct pre live.2.1 (.inl rfl)
  obtain ⟨_,atNeg,repNeg⟩ := FrontCopyFanHistory.represents ct pre live.2.2.1 (.inr rfl)
  cases Option.some.inj (atPos.symm.trans pos)
  cases Option.some.inj (atNeg.symm.trans neg)
  refine ⟨live,selected,_,ResidualCommPatch.stored repPos,ResidualCommPatch.stored repNeg,?_⟩
  intro b
  cases b <;> simpa [ResidualRequests.Descriptor.physical,ResidualRequests.Descriptor.asFront,
    ResidualRequests.Descriptor.initial,arm,SourceForkRequests.absolute,List.map_map,Function.comp_def] using
    (by first | exact left | exact right)

/-- Look up the two physical records independently before reading any
    lexical wire. Stored use addresses are absolute in the compiled source. -/
def physicalTable (r : RefState) (u : Development.Marked) (cut : Addr) (p n : Nat) (i j : Bool) := do
  let b ← (FrontCopyReplay.records r p .dupPos).bind GroupedRequestOrigins.Label.request
  let v ← (FrontCopyReplay.records r n .dupNeg).bind GroupedRequestOrigins.Label.request
  let localUses := fun (xs : List Addr) => xs.map (List.drop (cut.length+2))
  SourceEventCells.probe u cut [] [.body] (fun s => localUses (b.uses.get s)) (fun s => localUses (v.uses.get s)) i j

theorem physical_table (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (u : Development.Marked) :
    physicalTable r u m.cut p n = table u m := by
  obtain ⟨_,_,q,pos,neg,groups⟩ := physical ct pre hit
  have owner := (NestedSpreadRecognition.located ct pre hit).1.owner
  have strip (i) : (q.uses.get i).map (List.drop (m.cut.length+2)) = arm m.fork i := by
    rw [groups,owner,List.map_map]
    simp [Function.comp_def]
  funext i j
  simp [physicalTable,pos,neg,strip,table]

end S8S10.PortOrigin.NestedSpreadTable
