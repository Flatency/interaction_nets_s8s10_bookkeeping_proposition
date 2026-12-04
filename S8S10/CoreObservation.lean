import S8S10.Problem

namespace S8S10

private theorem Presentation.mapLabels (f : α → β) (p : Presentation g h) :
    Presentation (g.mapLabels f) (h.mapLabels f) := by
  cases p with
  | rename name undo left right =>
    simpa [Net.mapLabels,Net.renameNodes,List.map_map,Function.comp_def] using
      Presentation.rename (g.mapLabels f) name undo left right
  | order ns ws => exact .order (ns.map _) ws
  | flip x y rest w => exact .flip _ x y rest w

def Graph.mapLabels (f : α → β) : Graph α → Graph β :=
  Quot.lift (fun g => graphOf (g.mapLabels f)) (fun _ _ p => Quot.sound (p.mapLabels f))

def Cell.coreTag : Cell R Empty → Tag
  | .core a _ => a
  | .manager _ m => nomatch m

/-- An empty manager type makes every realization of the edge decoration
    erase to its own native graph, even if multiple realizations were given. -/
theorem EdgeDecoration.erase_core {g : Net (Cell R Empty)} (d : EdgeDecoration base g) :
    g.mapLabels Cell.coreTag = base := by
  cases d with
  | core label =>
    cases base
    simp [Net.mapLabels,Cell.coreTag,List.map_map,Function.comp_def]
  | insert => contradiction

theorem readsDecorated.core {g : Graph (Cell R Empty)} (h : readsDecorated g v) :
    GraphReadsRoot (Graph.mapLabels Cell.coreTag g) v := by
  obtain ⟨raw,base,rfl,d,read⟩ := h
  change ReadsRoot (raw.mapLabels Cell.coreTag) v
  rwa [d.erase_core]

theorem readsDecorated.unique_core {g : Graph (Cell R Empty)}
    (left : readsDecorated g v) (right : readsDecorated g w) : v = w :=
  GraphReadsRoot.unique left.core right.core

end S8S10
