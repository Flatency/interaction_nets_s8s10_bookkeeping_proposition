import S8S10.ProducerLinearity
import S8S10.NativeProducerJoin

namespace S8S10.PortOrigin.OnePrincipalCorrespondence

open SocketCausality (Tree atNode)
open ProducerLinearity (Used Touches)
open ProducerScheduleCoverage (Event events)
open FrontCopyFanHistory (compareRequests)
open Schedule (Trace Steps)

def principal (side : Polarity) (e : Event) : Option Tree :=
  match (if side = .pos then e.pos else e.neg) with
  | .core _ record => record.2
  | .manager _ impossible => nomatch impossible

private def entry (r : RefState) (f : Frame) : Event :=
  ⟨.core f.action.positive (ProducerHistoryMachine.labels r f.positiveId f.action.positive),
   .core f.action.negative (ProducerHistoryMachine.labels r f.negativeId f.action.negative),
   GroupedReferenceProjection.charge f⟩

private theorem cons_events (edge : RefFire o r f u) :
    events r.past (f :: fs) = entry r f :: events u.past fs := by
  have net : f.before = r.net := by cases edge; rfl
  have hist : u.past = f :: r.past := by cases edge; rfl
  simp [events,entry,net,hist]

private theorem touched (hit : principal side (entry r f) = some t) :
    Touches r.initialNet r.past f t := by
  cases side
  · exact .inl hit
  · exact .inr hit

private theorem unused (path : Trace (RefFire o) fs r u)
    (mem : e ∈ events r.past fs) (hit : principal side e = some t) : ¬ Used r.initialNet r.past t := by
  induction path with
  | nil => contradiction
  | @cons r f v fs u edge _ ih =>
    rw [cons_events edge] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · rcases touched hit with left | right
      · exact ProducerLinearity.fresh left
      · exact ProducerLinearity.fresh right
    · have bound := ih later
      have hist : v.past = f :: r.past := by cases edge; rfl
      rw [edge.initialNet_eq,hist] at bound
      exact fun used => bound (.inr used)

/-- A named principal can occur in at most one firing. Keep both polarities
    and the whole charged event in the conclusion. -/
theorem unique_event (path : Trace (RefFire o) fs r u) (left : e ∈ events r.past fs)
    (right : d ∈ events r.past fs) (a : principal pol e = some t) (b : principal pol' d = some t) : e = d := by
  induction path with
  | nil => contradiction
  | @cons r f v fs u edge tail ih =>
    rw [cons_events edge] at left right
    have noRepeat {x side} (mem : x ∈ events v.past fs) (hit : principal side x = some t)
        (now : Touches r.initialNet r.past f t) : False := by
      have fresh := unused tail mem hit
      have hist : v.past = f :: r.past := by cases edge; rfl
      rw [edge.initialNet_eq,hist] at fresh
      exact fresh (.inl now)
    rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | h
    · rfl
    · exact (noRepeat h b (touched a)).elim
    · exact (noRepeat l a (touched b)).elim
    · exact ih l h

/-- For two finite prefixes of the same compiled term, one identified
    principal determines the *entire* detailed firing on both schedules.
    The finite join supplies a common comparison even on divergent inputs. -/
theorem across (ct : t.Closed)
    (left : Trace (RefFire compareRequests) xs (refInit A t) r)
    (right : Trace (RefFire compareRequests) ys (refInit A t) u)
    (l : e ∈ events [] xs) (h : d ∈ events [] ys)
    (a : principal pol e = some tree) (b : principal pol' d = some tree) : e = d := by
  obtain ⟨fs,gs,_,_,afterL,afterR,_,perm,_,_⟩ := NativeProducerJoin.detailed ct left right
  have le : e ∈ events [] (xs ++ fs) := by
    change e ∈ events (refInit A t).past _
    rw [NativeProducerJoin.events_append left]; exact List.mem_append_left _ l
  have re : d ∈ events [] (ys ++ gs) := by
    change d ∈ events (refInit A t).past _
    rw [NativeProducerJoin.events_append right]; exact List.mem_append_left _ h
  exact unique_event (left.append afterL) le (perm.mem_iff.mpr re) a b

private def nextEvent (r : RefState) (p n : Nat) :=
  entry r (frameOf compareRequests r p n .dupPos .dupNeg)

private theorem fire_waiting (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) : ∃ fs u, Trace (RefFire compareRequests) fs (refInit A t) u ∧
      nextEvent r p n ∈ events [] fs := by
  obtain ⟨xs,path,_⟩ := pre.labels
  let move : Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  have edge := NativeCoverageTree.next_fire (o := compareRequests) (m := move) (r := r)
    ((First.mem_moves ..).mpr live)
  let f := frameOf compareRequests r p n .dupPos .dupNeg
  refine ⟨xs ++ [f],_,path.append (.cons edge .nil),?_⟩
  change nextEvent r p n ∈ events (refInit A t).past _
  rw [NativeProducerJoin.events_append path]
  exact List.mem_append_right _ (by rw [cons_events edge]; exact List.mem_cons_self)

def fanPrincipal (side : Polarity) (r : RefState) (p n : Nat) :=
  if side = .pos then atNode r p .dupPos else atNode r n .dupNeg

private theorem next_principal (side : Polarity) :
    principal side (nextEvent r p n) = fanPrincipal side r p n := by cases side <;> rfl

/-- The other principal and local choice are conclusions, even when the
    other principal's tree lookup fails on both executions. -/
theorem waiting (ct : t.Closed) (l : Steps (RefStep compareRequests) k (refInit A t) r)
    (h : Steps (RefStep compareRequests) j (refInit A t) u)
    (left : HistoryOracle.LiveFan r p n) (right : HistoryOracle.LiveFan u a b)
    (first : fanPrincipal side r p n = some tree) (second : fanPrincipal side u a b = some tree) :
    (∀ pol, fanPrincipal pol r p n = fanPrincipal pol u a b) ∧ compareRequests r p n = compareRequests u a b := by
  obtain ⟨xs,_,xp,x⟩ := fire_waiting l left
  obtain ⟨ys,_,yp,y⟩ := fire_waiting h right
  have same := across ct xp yp x y ((next_principal side).trans first) ((next_principal side).trans second)
  refine ⟨fun pol => (next_principal pol).symm.trans ((congrArg (principal pol) same).trans (next_principal pol)),?_⟩
  exact Option.some.inj (congrArg (fun e : Event => e.charge.commit.bind Action.pairing) same)

/-- One matching principal transfers every complete source table of a
    dynamic-binder or frozen-operand observation. The second tree exists
    because the source observation succeeded on the first run. -/
theorem source_table {c : SourceHistoryJoin.Contact} (ct : t.Closed)
    (l : Steps (RefStep compareRequests) k (refInit A t) c.state)
    (h : Steps (RefStep compareRequests) j (refInit A t) u)
    (left : HistoryOracle.LiveFan c.state c.positive c.negative) (right : HistoryOracle.LiveFan u a b)
    (first : fanPrincipal side c.state c.positive c.negative = some tree)
    (second : fanPrincipal side u a b = some tree)
    (rows : TraceBindingTables.Identifies c t xs table) :
    compareRequests u a b = c.answer ∧ TraceBindingTables.Identifies ⟨u,a,b,c.answer⟩ t xs table := by
  obtain ⟨both,_⟩ := waiting ct l h left right first second
  have seen := (TraceBindingTables.identifies_iff (RefState.source_of_steps ct l)).mp ⟨table,rows⟩
  obtain ⟨key,old⟩ := Option.isSome_iff_exists.mp (ProducerBindingTransport.named_of_seen seen)
  have ⟨p,n⟩ := ProducerBindingTransport.key_iff.mp old
  have found := ProducerBindingTransport.key_iff.mpr ⟨(both .pos).symm.trans p,(both .neg).symm.trans n⟩
  exact ProducerBindingTransport.transport ct h ((RefState.initialNet_steps l).trans (RefState.initialNet_steps h).symm)
    left right ⟨key,old,found⟩ rows

end S8S10.PortOrigin.OnePrincipalCorrespondence
