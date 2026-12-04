import S8S10.RepeatedMeetings

namespace S8S10.PortOrigin.Lineage

open Source (Addr)

/-- The order test below follows the actual wires of each native duplicator
    patch. Copies 0 and 1 inherit the object label. Each surviving front sees
    the moving request in its original order, including a front born by COMM. -/
private def standardSpread (obj : Tag) (q : Request) (data : Option Label) (n : Nat) :
    Option Label :=
  if n < 2 then data.map (copied (q.branch (n == 1)))
  else some (.front q (match obj, data with
    | .lam, some (.syntax m) => some (m, if n == 2 then .binder else .body)
    | _, _ => none))

private theorem node_bound (patch : Net Tag) (chosen : nativeRhs d a b = some patch)
    (present : (n,t) ∈ patch.nodes) : n < 4 := by
  have bound : (nativeRhs d a b).all (fun p => p.nodes.all fun nt => nt.1 < 4) = true := by
    cases a <;> cases b <;> cases d <;> decide +kernel
  rw [chosen] at bound
  exact of_decide_eq_true (List.all_eq_true.mp bound _ present)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem native_spread (patch : Net Tag) (chosen : nativeRhs d a b = some patch)
    (fan : (a == .dupPos || b == .dupNeg) = true)
    (erase : (a == .eraPos || b == .eraNeg) = false)
    (present : (n,t) ∈ patch.nodes) (q : Request) (data : Option Label) :
    spreadLabel patch (a == .dupPos) (if a == .dupPos then b else a) q data n =
      standardSpread (if a == .dupPos then b else a) q data n := by
  have bound := node_bound patch chosen present
  have hit : ((nativeRhs d a b).getD default).nodes.any (fun nt => nt.1 == n) = true := by
    rw [chosen]
    exact List.any_eq_true.mpr ⟨(n,t), present, by simp⟩
  have pp : patch = (nativeRhs d a b).getD default := by simp [chosen]
  rw [pp]
  clear present chosen pp patch
  cases a <;> cases b <;> first | contradiction | skip
  all_goals cases d <;>
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;>
    first | contradiction | rfl | cases data <;> rfl

/-- A constraint on a request's original binder and its ordered use sites.
    Copy ancestry is free to grow during transport. -/
def RequestProperty (P : Addr → Branches Addr → Prop) : Label → Prop
  | .syntax _ => True
  | .fork q | .front q _ => P q.binder.origin q.uses

instance {P : Addr → Branches Addr → Prop} [∀ o u, Decidable (P o u)] (label : Label) :
    Decidable (RequestProperty P label) := by
  cases label <;> unfold RequestProperty <;> infer_instance

def BookProperty (P : Addr → Branches Addr → Prop) (book : Labels) : Prop :=
  ∀ e ∈ book, RequestProperty P e.2

private theorem lookup_property (good : BookProperty P book) (hit : book.lookup k = some label) :
    RequestProperty P label := by
  obtain ⟨left, right, rfl, _⟩ := List.lookup_eq_some_iff.mp hit
  exact good (k,label) (by simp)

private theorem request_property (good : RequestProperty P label) (hit : label.request = some q) :
    P q.binder.origin q.uses := by
  cases label <;> simp_all [Label.request, RequestProperty]

private theorem standard_property (good : P q.binder.origin q.uses)
    (objGood : ∀ l, data = some l → RequestProperty P l)
    (hit : standardSpread obj q data n = some label) : RequestProperty P label := by
  unfold standardSpread at hit
  split at hit
  · obtain ⟨l, old, rfl⟩ := Option.map_eq_some_iff.mp hit
    have ok := objGood l old
    cases l <;> exact ok
  · cases hit
    exact good

private theorem newborn_property (good : BookProperty P book)
    (chosen : nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative = some patch)
    (present : (n,t) ∈ patch.nodes)
    (hit : newborn book f patch n = some label) : RequestProperty P label := by
  unfold newborn at hit
  dsimp only at hit
  split at hit
  · contradiction
  next er =>
    split at hit
    next fan =>
      have order := native_spread patch chosen fan (Bool.eq_false_iff.mpr er) present
      cases left : f.action.positive == Tag.dupPos <;> simp only [left,
        Bool.false_eq_true, if_true, if_false] at hit order <;>
        obtain ⟨q, moving, emitted⟩ := Option.bind_eq_some_iff.mp hit <;>
        obtain ⟨l, old, req⟩ := Option.bind_eq_some_iff.mp moving <;>
        rw [order q] at emitted <;>
        exact standard_property (request_property (lookup_property good old) req)
          (fun _ => lookup_property good) emitted
    next =>
      split at hit
      · exact lookup_property good hit
      split at hit
      · exact lookup_property good hit
      · contradiction

theorem history_property (I : Input) (P : Addr → Branches Addr → Prop)
    (seed : BookProperty P (inputLabels I)) (past : List Frame) :
    BookProperty P (history I past) := by
  induction past with
  | nil => exact seed
  | cons f fs ih =>
    intro e mem
    change e ∈ transport (history I fs) f at mem
    unfold transport at mem
    split at mem
    · exact ih e (List.mem_filter.mp mem).1
    next patch chosen =>
      rcases List.mem_append.mp mem with born | old
      · obtain ⟨⟨_,tag⟩, present, hit⟩ := List.mem_filterMap.mp born
        obtain ⟨label, newLabel, rfl⟩ := Option.map_eq_some_iff.mp hit
        exact newborn_property ih chosen present newLabel
      · exact ih e (List.mem_filter.mp old).1

theorem history_request_property (I : Input) (P : Addr → Branches Addr → Prop)
    (seed : BookProperty P (inputLabels I)) (past : List Frame)
    (hit : (history I past).lookup node = some label) (req : label.request = some q) :
    P q.binder.origin q.uses :=
  request_property (lookup_property (history_property I P seed past) hit) req

end S8S10.PortOrigin.Lineage

namespace S8S10.PortOrigin.RepeatedMeetings

open RepeatedSource (sharedInnerCut siteX)

private theorem input_order : Lineage.BookProperty
    (fun origin uses => origin = sharedInnerCut ++ [.fn] → uses = ⟨siteX false, siteX true⟩)
    (Lineage.inputLabels input) := by
  unfold Lineage.BookProperty
  decide +kernel

theorem history_request_uses (past : List Frame) {node label q}
    (hit : (Lineage.history input past).lookup node = some label) (req : label.request = some q)
    (origin : q.binder.origin = sharedInnerCut ++ [.fn]) :
    q.uses = ⟨siteX false, siteX true⟩ :=
  Lineage.history_request_property input _ input_order past hit req origin

end S8S10.PortOrigin.RepeatedMeetings
