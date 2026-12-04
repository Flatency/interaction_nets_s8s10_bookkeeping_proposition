import S8S10.ProducerShellPorts
import S8S10.SocketRowLamping
import S8S10.UniqueSourceUse

namespace S8S10.PortOrigin.ProducerShellRows

open Source (Addr binderAt)
open Development (Marked Mark)
open RepeatedSource (markAt)
open FiniteSourceHistory (addresses initial run check)
open CompletePortLamping (Ports table lexical transported)
open ProducerShellPorts (fromTree interpreted)
open LambdaSocketRows (Sockets Answer locate now cells marks)

private def wire (s : Marked) (left right : Addr → Addr → Bool) (v a : Addr) : Option (Mark × Mark) :=
  if left v a && right v a then do return (← markAt s v, ← markAt s a) else none

/-- A variable has at most one lexical owner. Traverse syntax addresses in
    the order of the public table, looking up that owner once per address. -/
def fastEntries (s : Marked) (left right : Addr → Addr → Bool) :=
  (addresses s).flatMap fun v => ((binderAt s.erase v).bind (wire s left right v)).toList

def fastTable (s : Marked) (p : Ports) : FanJointWitness.Cells :=
  fun i j => do return fastEntries s (← p.positive i) (← p.negative j)

private theorem single [DecidableEq α] (xs : List α) (distinct : xs.Nodup) (a : α) (f : α → Option β) :
    xs.filterMap (fun b => if a = b then f b else none) = if a ∈ xs then (f a).toList else [] := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp distinct
    by_cases eq : a = b
    · subst b
      cases e : f a <;> simp [ih tail,apart,e]
    · simp [eq,ih tail]

theorem fast_eq (s : Marked) (p : Ports) : table s (lexical s) p = fastTable s p := by
  have on (left right : Addr → Addr → Bool) :
      CompletePortLamping.entries s (lexical s) left right = fastEntries s left right := by
    classical
    unfold CompletePortLamping.entries fastEntries
    apply congrArg (fun f => (addresses s).flatMap f)
    funext v
    cases atVar : binderAt s.erase v with
    | none => simp [lexical,atVar]
    | some a =>
      obtain ⟨m,atOwner⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total s atVar).2
      have hit := SourceMarkWords.address_mem atOwner
      apply Eq.trans (b := (addresses s).filterMap (fun b => if a = b then wire s left right v b else none))
      · apply congrArg (fun f => (addresses s).filterMap f)
        funext b
        by_cases eq : a = b <;> simp [lexical,atVar,wire,eq]
      · rw [single _ (UniqueSourceUse.addresses_nodup s),if_pos hit]; rfl
  funext i j
  cases l : p.positive i <;> cases r : p.negative j <;> simp [table,fastTable,l,r,on]

/-- The two row cuts must both belong to the same successful source history.
    A row is ready when its source lambda shells can be located geometrically;
    the guard inspects neither variable ownership nor the selected patch. -/
def savedWith (edges : Term → List Addr → Marked → Addr → Addr → Prop)
    (t : Term) (tickets : Sockets) (xs : List Addr) (w : FanJointWitness.Cells) : Prop :=
  (∃ u, run (initial t) xs = some u) ∧ ∀ i, ∃ pre rest s row,
    xs = pre ++ rest ∧ run (initial t) pre = some s ∧ locate t s tickets i = some row ∧
    ∀ j, w i j = table s (edges t pre s) (interpreted t s tickets) i j

abbrev saved := savedWith transported

def reportsWith (edges : Term → List Addr → Marked → Addr → Addr → Prop) : CompleteKeyReference.Reports := fun t g k xs w =>
  ∃ tickets : Sockets, fromTree t g true k.1 = some tickets.positive ∧
    fromTree t g false k.2 = some tickets.negative ∧ savedWith edges t tickets xs w

abbrev reports := reportsWith transported

/-- Only legal cuts on this very script need agree on binding. Each row may
    use a different cut, with its own variable and binder marks. -/
theorem saved_congr {e f : Term → List Addr → Marked → Addr → Addr → Prop}
    (same : ∀ pre rest s, xs = pre ++ rest → run (initial t) pre = some s → e t pre s = f t pre s) :
    savedWith e t tickets xs w ↔ savedWith f t tickets xs w := by
  unfold savedWith
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply exists_congr
  intro pre
  apply exists_congr
  intro rest
  apply exists_congr
  intro s
  apply exists_congr
  intro row
  apply and_congr_right
  intro split
  apply and_congr_right
  intro ran
  rw [same pre rest s split ran]

theorem reports_iff (ct : t.Closed) : reports t g k xs w ↔ reportsWith (fun _ _ => lexical) t g k xs w := by
  apply exists_congr
  intro tickets
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact saved_congr fun _ _ _ _ ran => funext fun _ => funext fun _ => propext (AddressWireTransport.input ct ran)

/-- Compare complete ordered marks with the independent source-window reader
    at a single ready row. Partial snapshots never trigger this test. -/
def rowCheck (t : Term) (tickets : Sockets) (s : Marked) : Bool :=
  [false,true].all fun i => (locate t s tickets i).all fun row =>
    (now row s).any fun ans => [false,true].all fun j =>
      fastTable s (interpreted t s tickets) i j == some (marks ans j)

private theorem row_exact (ct : t.Closed) (ok : check (rowCheck t tickets) fuel (initial t) = true)
    (ran : run (initial t) ps = some s) (found : locate t s tickets i = some row) :
    ∃ ans, now row s = some ans ∧ ∀ j, table s (transported t ps s) (interpreted t s tickets) i j = some (marks ans j) := by
  have valid := FiniteSourceHistory.check_sound ok (FiniteSourceHistory.reach_of_run ran)
  have good := List.all_eq_true.mp valid i (by cases i <;> simp)
  simp only [found,Option.all_some] at good
  cases read : now row s with
  | none => simp [read] at good
  | some ans =>
    have same : transported t ps s = lexical s := funext fun v => funext fun a => propext (AddressWireTransport.input ct ran)
    refine ⟨ans,rfl,fun j => ?_⟩
    rw [same,fast_eq]
    simp only [read,Option.any_some,List.all_eq_true,beq_iff_eq] at good
    exact good j (by cases j <;> simp)

theorem saved_iff (ct : t.Closed) (ok : check (rowCheck t tickets) fuel (initial t) = true) :
    saved t tickets xs w ↔ (∃ u, run (initial t) xs = some u) ∧
      ∃ answers : Bool → Answer, (∀ i, SocketRowHistory.At t tickets xs i (answers i)) ∧ w = cells answers := by
  constructor
  · rintro ⟨end_,observed⟩
    have existsRow (i) : ∃ ans, SocketRowHistory.At t tickets xs i ans ∧ ∀ j, w i j = some (marks ans j) := by
      obtain ⟨pre,rest,s,row,split,ran,located,visible⟩ := observed i
      obtain ⟨ans,hit,exact_⟩ := row_exact ct ok ran located
      exact ⟨ans,⟨pre,rest,s,row,split,ran,located,hit⟩,fun j => (visible j).trans (exact_ j)⟩
    exact ⟨end_,fun i => (existsRow i).choose,fun i => (existsRow i).choose_spec.1,
      funext fun i => funext (existsRow i).choose_spec.2⟩
  · rintro ⟨end_,answers,all_,rfl⟩
    refine ⟨end_,fun i => ?_⟩
    obtain ⟨pre,rest,s,row,split,ran,located,hit⟩ := all_ i
    obtain ⟨ans,read,same⟩ := row_exact ct ok ran located
    refine ⟨pre,rest,s,row,split,ran,located,fun j => ?_⟩
    rw [cells,← Option.some.inj (read.symm.trans hit)]
    exact (same j).symm

/-- The named producer pair contributes only its separately decoded tickets.
    All four cell lists agree with the independent historical row reader,
    including their order and the exact copy records at the saved cuts. -/
theorem at_key (ct : t.Closed) (key : CompleteMeetingKeys.oldKey (SourcePlacementRecovery.fromGraph g) t g k = some prior)
    (decoded : SocketRowHistory.fromKey g prior = some tickets)
    (ok : check (rowCheck t tickets) fuel (initial t) = true) :
    reports t g k xs w ↔ SocketRowHistory.reports SocketRowHistory.At t g prior xs w := by
  obtain ⟨pos,neg⟩ := ProducerShellPorts.tickets_at key decoded
  constructor
  · rintro ⟨⟨p,n⟩,readP,readN,evidence⟩
    have same : (⟨p,n⟩ : Sockets) = tickets := by
      cases tickets
      cases Option.some.inj (readP.symm.trans pos)
      cases Option.some.inj (readN.symm.trans neg)
      rfl
    rw [same] at evidence
    obtain ⟨⟨u,ran⟩,rows,at_,eq⟩ := (saved_iff ct ok).mp evidence
    exact ⟨tickets,rows,u,decoded,ran,at_,eq⟩
  · rintro ⟨cs,rows,u,choose_,ran,at_,eq⟩
    cases Option.some.inj (choose_.symm.trans decoded)
    exact ⟨_,pos,neg,(saved_iff ct ok).mpr ⟨⟨u,ran⟩,rows,at_,eq⟩⟩

end S8S10.PortOrigin.ProducerShellRows
