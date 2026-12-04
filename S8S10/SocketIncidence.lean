import S8S10.FanNativeWires

namespace S8S10.ContractWire

open FanNativeWires (deg)

/-- A loop at the socket contributes two incidences and one entry in the
    remote list. Every other incident edge contributes one of each. -/
theorem incidence_remote (x : Joint) (ws : List Link) :
    deg x ws = (ws.filterMap (remote x)).length + (ws.filterMap (remote x)).count x := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [deg,remote,ha,hb,ih] <;> omega

private theorem off_socket (x y : Joint) (away : y ≠ x) (ws : List Link) :
    deg y ws = deg y (ws.filter (misses x)) + (ws.filterMap (remote x)).count y := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    by_cases ha : a = x <;> by_cases hb : b = x <;>
      simp [deg,remote,misses,ha,hb,ih,Ne.symm away,List.count_cons] <;>
      split <;> omega

private theorem misses_zero (x : Joint) (ws : List Link) : deg x (ws.filter (misses x)) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [misses,deg,ha,hb] at ih ⊢ <;> exact ih

/-- The actual suppress operation removes both incidences of a degree-two
    socket and preserves every other degree, including for closed loops. -/
theorem degree_suppress (double : deg (.socket k) ws = 2) (y : Joint) :
    deg y (suppress k ws) = if y = .socket k then 0 else deg y ws := by
  let x := Joint.socket k
  have count := incidence_remote x ws
  have absent := misses_zero x ws
  rw [show x = .socket k from rfl] at count absent
  rw [double] at count
  generalize he : ws.filterMap (remote (.socket k)) = rs at count
  cases rs with
  | nil => simp at count
  | cons a rest =>
    cases rest with
    | nil =>
      have isLoop : a = .socket k := by
        by_cases h : a = .socket k
        · exact h
        · simp [h] at count
      subst a
      by_cases eq : y = .socket k
      · simpa [suppress,he,eq] using absent
      · simpa [suppress,he,eq,Ne.symm eq] using (off_socket (.socket k) y eq ws).symm
    | cons b more =>
      have len : more.length = 0 := by simp only [List.length_cons] at count; omega
      have hnil := List.length_eq_zero_iff.mp len
      subst more
      have clear : a ≠ .socket k ∧ b ≠ .socket k := by
        by_cases ea : a = .socket k <;> by_cases eb : b = .socket k <;>
          simp [ea,eb] at count ⊢
      by_cases eq : y = .socket k
      · simp [suppress,he,deg,eq,clear.1,clear.2,absent]
      · have off := off_socket (.socket k) y eq ws
        rw [he] at off
        by_cases ha : a = y <;> by_cases hb : b = y <;>
          simp [suppress,he,eq,deg,ha,hb] at off ⊢ <;> omega

/-- Gluing a finite list of linear socket pairs preserves every unglued
    endpoint count. The statement includes closed wire components. -/
theorem degree_glue (sockets : List Nat) (unique : sockets.Nodup)
    (two : ∀ k ∈ sockets, deg (.socket k) ws = 2) (y : Joint) :
    deg y (sockets.foldl (fun links k => suppress k links) ws) =
      if y ∈ sockets.map Joint.socket then 0 else deg y ws := by
  induction sockets generalizing ws with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    have first := degree_suppress (two k (.head _))
    have rest (j : Nat) (inside : j ∈ ks) : deg (.socket j) (suppress k ws) = 2 := by
      have ne : j ≠ k := fun eq => fresh (eq ▸ inside)
      simpa [first,ne] using two j (.tail _ inside)
    rw [List.foldl_cons,ih tail rest,first]
    by_cases inTail : y ∈ ks.map Joint.socket <;> by_cases head : y = .socket k <;> simp [head,inTail]

private theorem outer_count (ws : List Link) (noneLeft : ∀ k, deg (.socket k) ws = 0) (e : Endpoint) :
    (FanNativeWires.ends (ws.filterMap leave)).count e = deg (.outer e) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    have tail (k : Nat) := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_of_eq (noneLeft k)))
    cases a with
    | socket k => have bad := noneLeft k; simp [deg] at bad
    | outer u =>
      cases b with
      | socket k => have bad := noneLeft k; simp [deg] at bad
      | outer v =>
        have rest := ih tail
        by_cases hu : u = e <;> by_cases hv : v = e <;>
          simp [leave,FanNativeWires.ends,deg,hu,hv] at rest ⊢ <;> omega

/-- With all socket degrees accounted for, the executable final `leave`
    pass discards no surviving endpoint. Counts cover disconnected wires
    as well as the component visible from the external interface. -/
theorem glued_endpoint_count (count : ∀ k, deg (.socket k) ws = if k < arity then 2 else 0)
    (e : Endpoint) :
    (FanNativeWires.ends (((List.range arity).foldl (fun links k => suppress k links) ws).filterMap leave)).count e =
      deg (.outer e) ws := by
  have all := degree_glue (ws := ws) (List.range arity) List.nodup_range
    (fun k h => by simpa [List.mem_range.mp h] using count k)
  rw [outer_count _ (fun k => by by_cases h : k < arity <;> simp [all,count,h]),all]
  simp

end S8S10.ContractWire
