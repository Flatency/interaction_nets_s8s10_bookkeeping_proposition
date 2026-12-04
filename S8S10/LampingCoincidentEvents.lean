import S8S10.LampingMarkedWireCheck

namespace S8S10.PortOrigin.LampingCoincidentEvents

open Lamping
open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (addresses initial run)
open LampingPrefixObservation (Stage)
open LampingProducerPorts (Port event)
open LampingProjection (direction address encode familyAt)
open ProducerBindingTransport (Key key)
open LampingSourceTableReader (markings script)
open LampingResidualCutReader (combined)

/-- At a checkpoint with a single redex, the upstream family query
    includes that occurrence once, regardless of how it was created. -/
theorem only_family (h : Lambda.ParallelHistory src mid) (only : Lambda.redexPositions mid = [p]) :
    familyAt src h.derivation.paths p = some [p] := by
  let original := Lambda.Labelled.initLabels src
  have start : original.erase = src := Lambda.Labelled.erase_initLabels _
  obtain ⟨q,hist,eq⟩ := Lambda.Labelled.lift_history h.derivation.valid original start
  have single : Lambda.redexPositions q.erase = [p] := eq ▸ only
  have atP := (Lambda.mem_redexPositions _ _).mp (single ▸ List.mem_singleton_self _)
  obtain ⟨d,degree⟩ := Lambda.Labelled.degreeAt_exists q ⟨p,atP⟩
  simp [familyAt,show (Lambda.Labelled.initLabels src).replay h.derivation.paths = some q from hist.replay,
    degree,single]

private theorem addresses_eq {a b : Marked} (eq : a.erase = b.erase) : addresses a = addresses b := by
  induction a generalizing b <;> cases b <;> simp_all [Development.Marked.erase,addresses]
  case lam.lam => rename_i ih; rw [ih rfl]
  case app.app => rename_i ihf iha; rw [ihf rfl,iha rfl]

def lexicalWires (t : Term) : List (Addr × Addr) :=
  (addresses (initial t)).filterMap fun v => (Source.binderAt t v).map (v, ·)

theorem filter_lexical (t : Term) (ok : Addr → Addr → Bool) :
    LampingJoinedPorts.boundRows t ok = (lexicalWires t).filter (fun w => ok w.1 w.2) := by
  unfold LampingJoinedPorts.boundRows lexicalWires
  generalize addresses (initial t) = ps
  induction ps with
  | nil => rfl
  | cons v vs ih =>
    cases h : Source.binderAt t v with
    | none => simpa [List.filterMap_cons,h] using ih
    | some b => cases test : ok v b <;> simpa [List.filterMap_cons,h,test,guard] using ih

/-- Pulling a binding back over an empty tail keeps both addresses, including
    when the dynamic marks at those addresses are different from initial marks. -/
theorem accepts_nil (port : Port) (bound : Source.binderAt u.erase v = some b) :
    LampingJoinedPorts.accepts s u port [] v b = port.admits s u v b := by
  obtain ⟨body,q,path,lam,leaf⟩ := LexicalSubterm.binder_iff.mp bound
  have varAt : Source.subtermAt u.erase v = some (.var (q.count .body)) := by
    rw [path,LampingProjection.descend lam]; exact leaf
  obtain ⟨mv,hv⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total _ bound).1
  obtain ⟨mb,hb⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total _ bound).2
  simp [LampingJoinedPorts.accepts,LampingResidualOrigins.wire,run,FiniteSourceHistory.initial_erase,bound,guard,
    LampingResidualOrigins.parent,LampingResidualOrigins.initial_origin lam,LampingResidualOrigins.initial_origin varAt,hv,hb]

theorem first_event (ev : LampingJoinedPorts.events g s pair = some ((p,u),(q,z))) :
    event g s pair.1 = some (p,u) := by
  obtain ⟨x,hit,rest⟩ := Option.bind_eq_some_iff.mp ev
  obtain ⟨tag,found,tail⟩ := Option.bind_eq_some_iff.mp rest
  cases tag with
  | fork f => cases tail; exact hit
  | moving f => obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail; cases eq; exact hit
  | _ => contradiction

/-- When both auxiliary interpretations select the same substitution and
    there is no residual tail, the joined report is exactly the direct table,
    as ordered lists with unresolved and empty cells distinguished. -/
theorem table_eq (named : key r p n = some pair)
    (ev : LampingJoinedPorts.events r.initialNet s pair = some ((a,u),(a,u))) :
    LampingJoinedPorts.table r.initialNet s pair [] [] = LampingProducerPorts.table r p n s := by
  obtain ⟨px,ny⟩ := ProducerBindingTransport.key_iff.mp named
  funext i j
  simp only [LampingJoinedPorts.table,LampingProducerPorts.table,ev,px,ny,first_event ev,
    Option.bind_eq_bind,Option.bind_some,run,FiniteSourceHistory.initial_erase,beq_self_eq_true,guard]
  cases LampingProducerPorts.positive r.initialNet u pair.1 i <;> simp
  rename_i l
  cases LampingProducerPorts.negative r.initialNet s u pair.2 j <;> simp
  rename_i h
  change LampingJoinedPorts.boundRows u.erase _ = (addresses u).filterMap _
  unfold LampingJoinedPorts.boundRows
  rw [addresses_eq (FiniteSourceHistory.initial_erase u.erase)]
  apply congrArg (fun f => (addresses u).filterMap f)
  funext v
  cases bound : Source.binderAt u.erase v with
  | none => rfl
  | some b => simp [accepts_nil l bound,accepts_nil h bound]

/-- Resolving each auxiliary supplies the two independent filters on the
    lexical wires of the substituted term. This also determines the row order. -/
theorem direct_cell (named : key r p n = some pair)
    (ev : LampingJoinedPorts.events r.initialNet s pair = some ((a,u),(a,u)))
    (pos : LampingProducerPorts.positive r.initialNet u pair.1 i = some left)
    (neg : LampingProducerPorts.negative r.initialNet s u pair.2 j = some right) :
    LampingProducerPorts.table r p n s i j = some (LampingJoinedPorts.boundRows u.erase
      (fun v b => left.admits s u v b && right.admits s u v b)) := by
  rw [← table_eq named ev]
  simp [LampingJoinedPorts.table,ev,pos,neg,run,FiniteSourceHistory.initial_erase,guard]
  unfold LampingJoinedPorts.boundRows
  apply congrArg (fun f => (addresses (initial u.erase)).filterMap f)
  funext v
  cases bound : Source.binderAt u.erase v with
  | none => rfl
  | some b => simp [accepts_nil left bound,accepts_nil right bound]

/-- Replacing lexical positions by their dynamic marks preserves selection
    in the direct table. The lexical edge is checked before either mark is read. -/
theorem select_markings (named : key r p n = some pair)
    (one : event r.initialNet s pair.1 = some (a,u)) :
    BindingChoice.select (markings u (LampingProducerPorts.table r p n s)) =
      BindingChoice.select (LampingProducerPorts.table r p n s) := by
  apply LampingSourceTableReader.select_bound_rows
  rintro i j ws cell ⟨v,b⟩ mem
  obtain ⟨px,ny⟩ := ProducerBindingTransport.key_iff.mp named
  have hit := LampingProducerPorts.table_entry.mp ⟨ws,cell,mem⟩
  simp only [LampingProducerPorts.observe,px,ny,one,Option.bind_eq_bind,Option.bind_some] at hit
  cases left : LampingProducerPorts.positive r.initialNet u pair.1 i <;>
    cases right : LampingProducerPorts.negative r.initialNet s u pair.2 j <;>
    simp [LampingProducerPorts.query,left,right] at hit
  exact hit.2

/-- A single finite source prefix supplies a report in the existing public
    reader if the two reconstructed events coincide and the family has no
    remaining tail. Neither a patch nor any cell contents are assumed. -/
theorem report {t : Term} (named : key r p n = some pair)
    (legal : LampingContactAudit.Legal t prior)
    (ran : run (initial t) (prior.map address) = some s)
    (ev : LampingJoinedPorts.events r.initialNet s pair = some ((a,u),(a,u)))
    (family : familyAt (encode t) prior (a.map direction) = some F)
    (tail : LampingPrefixObservation.tail (encode s.erase) (a.map direction) (encode u.erase) F F = []) :
    combined t r p n (prior.map address ++ [a]) (markings u (LampingProducerPorts.table r p n s)) := by
  let st : Stage := ⟨s,u,u,[],[]⟩
  have built : LampingRebasedHistory.resume t [] prior r.initialNet pair = some st := by
    rw [LampingRebasedHistory.empty_split]
    simp [LampingPrefixObservation.stage,LampingPrefixObservation.stageAt,ran,ev,family,tail,st]
  have take := (LampingJoinedPorts.events_legal ev).1
  have ran' : run (initial t) (prior.map address ++ [a]) = some u := by
    simp [FiniteSourceHistory.run_append,ran,run,take]
  exact .inl (.inl ⟨pair,[],prior,st,a,a,_,u.erase,false,u,named,legal,.producers built ev,
    by simp [st,Stage.endpoint,run,FiniteSourceHistory.initial_erase,guard],rfl,ran',rfl,
    congrArg (markings u) (table_eq named ev).symm⟩)

end S8S10.PortOrigin.LampingCoincidentEvents
