import S8S10.GeneralIdentityBindings
import S8S10.OnePrincipalCorrespondence

namespace S8S10.PortOrigin.IdentitySiblingCorrespondence

open GeneralIdentityBindings
open Schedule (Steps)
open FrontCopyFanHistory (compareRequests)
open OnePrincipalCorrespondence (fanPrincipal)
open FiniteSourceHistory (step)
open HistoryOracle (LiveFan)

/-- A single named principal pins the source descriptor at both waiting pairs.
    Neither the other principal nor the result of the source probe is given. -/
theorem locate_eq (ct : t.Closed)
    (l : Steps (RefStep compareRequests) k (refInit A t) r)
    (h : Steps (RefStep compareRequests) j (refInit A t) u)
    (left : LiveFan r p n) (right : LiveFan u a b)
    (first : fanPrincipal side r p n = some tree)
    (second : fanPrincipal side u a b = some tree) :
    locate r p n = locate u a b := by
  obtain ⟨both,_⟩ := OnePrincipalCorrespondence.waiting ct l h left right first second
  have eq := (RefState.initialNet_steps l).trans (RefState.initialNet_steps h).symm
  have pos := both .pos
  have neg := both .neg
  change SocketCausality.atNode r p .dupPos = SocketCausality.atNode u a .dupPos at pos
  change SocketCausality.atNode r n .dupNeg = SocketCausality.atNode u b .dupNeg at neg
  simp only [locate, left, right, decide_true, pos, neg, eq]

/-- The same source histories succeed (or fail) on the two native runs.
    The source search budget can be chosen after those runs. -/
theorem probes (ct : t.Closed)
    (l : Steps (RefStep compareRequests) k (refInit A t) r)
    (h : Steps (RefStep compareRequests) j (refInit A t) u)
    (left : LiveFan r p n) (right : LiveFan u a b)
    (first : fanPrincipal side r p n = some tree)
    (second : fanPrincipal side u a b = some tree) :
    (∀ script, query r p n script = query u a b script) ∧
    ∀ fuel, answer r p n fuel = answer u a b fuel := by
  have loc := locate_eq ct l h left right first second
  have src := (RefState.source_of_steps ct l).trans (RefState.source_of_steps ct h).symm
  have q : ∀ script, query r p n script = query u a b script := by simp only [query,loc,src,implies_true]
  exact ⟨q,fun fuel => by simp only [answer,search,loc,src,q]⟩

/-- The variable position is inspected in each *whole* marked successor by
    Window.cell. Project its actual binder mark, retaining empty cells. -/
def binders (table : Option (List (Development.Mark × Development.Mark))) :=
  table.map (List.map Prod.snd)

/-- The two source histories may expose different redex addresses and bodies.
    The four lexical binder lists, including empty routes, still coincide. -/
theorem binder_cells (w : Window d s cut) (v : Window d z atCut)
    (fw : step s cut = some s') (fv : step z atCut = some z') (i j : Bool) :
    binders (w.cell s' i j) = binders (v.cell z' i j) := by
  rw [cell_value w fw,cell_value v fv]
  by_cases same : i = j <;> simp [binders,same,Window.wire]

/-- Coupling two independently reached native contacts and two independently
    exposed beta windows. Source contraction addresses, scripts and physical
    node ids need not agree. Each physical choice is read off its own run. -/
theorem bindings (ct : t.Closed)
    (l : Steps (RefStep compareRequests) k (refInit A t) r)
    (h : Steps (RefStep compareRequests) j (refInit A t) u)
    (left : LiveFan r p n) (right : LiveFan u a b)
    (first : fanPrincipal side r p n = some tree)
    (second : fanPrincipal side u a b = some tree)
    (loc : locate r p n = some d) (other : locate u a b = some e)
    (w : Window d s cut) (v : Window e z atCut)
    (fw : step s cut = some s') (fv : step z atCut = some z') :
    (∀ i j, binders (w.cell s' i j) = binders (v.cell z' i j)) ∧
    (w.wire false).2 ≠ (w.wire true).2 ∧
    BindingChoice.select (w.cell s') = some (compareRequests r p n) ∧
    BindingChoice.select (v.cell z') = some (compareRequests u a b) := by
  cases Option.some.inj (loc.symm.trans ((locate_eq ct l h left right first second).trans other))
  exact ⟨binder_cells w v fw fv,distinct_binders w,
    (select w fw).trans (congrArg some (physical_ann ct l loc)).symm,
    (select v fv).trans (congrArg some (physical_ann ct h other)).symm⟩

end S8S10.PortOrigin.IdentitySiblingCorrespondence
