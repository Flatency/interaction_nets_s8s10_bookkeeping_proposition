import S8S10.FanNativeModel

namespace S8S10.FanNativeWires

open ContractWire

/-- Forget the orientation of a link while retaining its multiplicity. -/
abbrev EdgeClass := Quot (fun a b : Link => a = b.swap)
def pack (e : Link) : EdgeClass := Quot.mk _ e
theorem flip (x y : Joint) : pack (x,y) = pack (y,x) := Quot.sound rfl
def Cong (xs ys : List Link) := (xs.map pack).Perm (ys.map pack)

private theorem remote_flip (v : Joint) (x y : Joint) : remote v (x,y) = remote v (y,x) := by
  simp only [remote,beq_iff_eq]
  split <;> split <;> simp_all

theorem remote_cong (h : Cong xs ys) (v : Joint) :
    (xs.filterMap (remote v)).Perm (ys.filterMap (remote v)) := by
  let observe : EdgeClass → Option Joint := Quot.lift (remote v) (by
    rintro _ ⟨a,b⟩ rfl
    exact remote_flip _ _ _)
  simpa [List.filterMap_map,observe,pack,Function.comp_def] using h.filterMap observe

private theorem misses_flip (v : Joint) (x y : Joint) : misses v (x,y) = misses v (y,x) := by
  simp [misses,Bool.and_comm]

private theorem keep_cong (h : Cong xs ys) (v : Joint) :
    Cong (xs.filter (misses v)) (ys.filter (misses v)) := by
  let test : EdgeClass → Bool := Quot.lift (misses v) (by
    rintro _ ⟨x,y⟩ rfl
    exact misses_flip _ _ _)
  simpa [Cong,List.filter_map,test,pack,Function.comp_def] using h.filter test

private def spliceEdge : List Joint → List EdgeClass
  | [a,b] => [pack (a,b)]
  | _ => []

private theorem splice_consistent {xs ys : List Joint} (h : xs.Perm ys) :
    spliceEdge xs = spliceEdge ys := by
  induction h with
  | nil => rfl
  | @cons a xs ys perm _ =>
    cases xs with
    | nil => obtain rfl := perm.symm.eq_nil; rfl
    | cons x xs =>
      cases xs with
      | nil =>
        have eq := perm.symm.mem_iff (a := x)
        have len := perm.length_eq
        cases ys with
        | nil => simp at len
        | cons y ys =>
          have := eq.mpr (List.mem_singleton_self x)
          have zero : ys = [] := by simpa using len.symm
          subst ys
          have xy : x = y := by simpa using this
          subst y; rfl
      | cons z xs =>
        have len := perm.length_eq
        cases ys with
        | nil => simp at len
        | cons y ys =>
          cases ys with
          | nil => simp at len
          | cons _ _ => rfl
  | swap a b xs =>
    cases xs with
    | nil => simp [spliceEdge,flip b a]
    | cons => rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem suppress_as (k : Nat) (xs : List Link) :
    (suppress k xs).map pack =
      spliceEdge (xs.filterMap (remote (.socket k))) ++ (xs.filter (misses (.socket k))).map pack := by
  simp only [suppress]
  generalize xs.filterMap (remote (.socket k)) = vs
  cases vs with
  | nil => rfl
  | cons a vs => cases vs with
    | nil => rfl
    | cons b vs => cases vs <;> rfl

private theorem suppress_cong (h : Cong xs ys) (k : Nat) :
    Cong (suppress k xs) (suppress k ys) := by
  unfold Cong
  rw [suppress_as,suppress_as,splice_consistent (remote_cong h (.socket k))]
  exact (keep_cong h _).append_left _

theorem fold_cong {xs ys : List Link} (h : Cong xs ys) (ks : List Nat) :
    Cong (ks.foldl (fun ws k => suppress k ws) xs) (ks.foldl (fun ws k => suppress k ws) ys) := by
  induction ks generalizing xs ys with
  | nil => exact h
  | cons k ks ih => exact ih (suppress_cong h k)

def replace (x y z : Joint) := if z = x then y else z
def relink (f : Joint → Joint) (w : Link) : Link := (f w.1,f w.2)
def deg (x : Joint) : List Link → Nat
  | [] => 0
  | (u,v)::ws => (if u = x then 1 else 0) + (if v = x then 1 else 0) + deg x ws

private theorem zero_deg (z : deg x ws = 0) :
    ws.filterMap (remote x) = [] ∧ ws.filter (misses x) = ws ∧
    ws.map (relink (replace x y)) = ws := by
  induction ws with
  | nil => simp
  | cons edge ws ih =>
    obtain ⟨a,b⟩ := edge
    simp only [deg, Nat.add_eq_zero_iff] at z
    have ax : a ≠ x := by intro e; simp [e] at z
    have bx : b ≠ x := by intro e; simp [e] at z
    obtain ⟨hr,hm,he⟩ := ih z.2
    simp [remote,misses,ax,bx,hr,hm,he,relink,replace]

/-- Suppressing a socket with one patch link replaces its endpoint in the frame.
    The frame can also omit the socket entirely. -/
private theorem pendant {q : Joint}
    (d : deg (.socket k) ws ≤ 1) :
    Cong (suppress k ((.socket k,q)::ws)) (ws.map (relink (replace (.socket k) q))) := by
  induction ws with
  | nil => simp [Cong,suppress,misses,remote]
  | cons edge ws ih =>
    obtain ⟨a,b⟩ := edge
    change (if a = Joint.socket k then 1 else 0) + (if b = Joint.socket k then 1 else 0) + deg (.socket k) ws ≤ 1 at d
    by_cases ax : a = Joint.socket k
    · subst a
      have bx : b ≠ Joint.socket k := by intro eq; simp [eq] at d; omega
      have zd : deg (.socket k) ws = 0 := by simp [bx] at d; omega
      obtain ⟨hr,hm,he⟩ := zero_deg (y := q) zd
      change Cong (suppress k ((.socket k,q)::(.socket k,b)::ws)) _
      simp [Cong,suppress,remote,misses,hr,hm,he, -List.map_map,
        relink,replace,bx]
    · by_cases bx : b = Joint.socket k
      · subst b
        have zd : deg (.socket k) ws = 0 := by simp [ax] at d; omega
        obtain ⟨hr,hm,he⟩ := zero_deg (y := q) zd
        simp [Cong,suppress,remote,misses,hr,hm,he, -List.map_map,relink,replace,ax,flip q a]
      · have bound : deg (.socket k) ws ≤ 1 := by simpa [ax,bx] using d
        have prev := ih bound
        unfold Cong at prev ⊢
        rw [suppress_as] at prev ⊢
        simp only [List.filterMap_cons, remote, beq_self_eq_true, if_true,
          List.filter_cons,misses,
          bne_self_eq_false,Bool.false_and, Bool.false_eq_true, reduceIte] at prev ⊢
        simp [ax,bx,relink,replace] at *
        exact (List.perm_middle).trans (prev.cons _)

abbrev Plug := Nat × Endpoint
def linkPlug (p : Plug) : Link := (.socket p.1,.outer p.2)
def plugSub (p : Plug) := replace (.socket p.1) (.outer p.2)
def plugAll (ps : List Plug) (x : Joint) := ps.foldl (fun v p => plugSub p v) x

private theorem deg_append (x : Joint) (us vs : List Link) :
    deg x (us ++ vs) = deg x us + deg x vs := by
  induction us with
  | nil => simp [deg]
  | cons a us ih => simp only [List.cons_append,deg,ih]; omega

private theorem deg_plugs {ps : List Plug} (h : k ∉ ps.map Prod.fst) : deg (.socket k) (ps.map linkPlug) = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [linkPlug,deg,Ne.symm h.1,ih h.2]

private theorem deg_replace (ws : List Link) (p : Plug) (k : Nat) :
    deg (.socket k) (ws.map (relink (plugSub p))) ≤ deg (.socket k) ws := by
  have count (j : Joint) :
      (if plugSub p j = .socket k then 1 else 0) ≤ (if j = .socket k then 1 else 0) := by
    unfold plugSub replace
    split <;> simp
  induction ws with
  | nil => simp [deg]
  | cons a ws ih =>
    obtain ⟨u,v⟩ := a
    simp only [List.map_cons,relink,deg]
    have := count u
    have := count v
    omega

/-- Eliminate distinct pendant plugs in order. Later sockets keep their degree bound,
    including when one frame edge initially joins two sockets. -/
theorem simple_fold (ps : List Plug) (uniq : (ps.map Prod.fst).Nodup)
    (frame : List Link) (bounds : ∀ k, deg (.socket k) frame ≤ 1) :
    Cong ((ps.map Prod.fst).foldl (fun ws k => suppress k ws) (frame ++ ps.map linkPlug))
      (frame.map (relink (plugAll ps))) := by
  induction ps generalizing frame with
  | nil => simp [Cong,show relink (plugAll []) = id from rfl]
  | cons p ps ih =>
    obtain ⟨skip,tail⟩ := List.nodup_cons.mp uniq
    let q := linkPlug p
    have perm : Cong (frame ++ q :: ps.map linkPlug) (q :: (frame ++ ps.map linkPlug)) := by
      exact List.perm_middle.map _
    have dp : deg (.socket p.1) (frame ++ ps.map linkPlug) ≤ 1 := by
      rw [deg_append,deg_plugs skip,Nat.add_zero]
      exact bounds _
    have first := (suppress_cong perm p.1).trans (pendant (q := .outer p.2) dp)
    have fixed : (ps.map linkPlug).map (relink (plugSub p)) = ps.map linkPlug := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro a ha
      have ne : a.1 ≠ p.1 := fun e => skip (e ▸ List.mem_map_of_mem (f := Prod.fst) ha)
      simp [Function.comp_apply,linkPlug,relink,plugSub,replace,ne]
    change Cong _ ((frame ++ ps.map linkPlug).map (relink (plugSub p))) at first
    rw [List.map_append,fixed] at first
    have rest := ih tail _ (fun k => Nat.le_trans (deg_replace frame p k) (bounds k))
    rw [List.map_map] at rest
    exact (fold_cong first _).trans rest

theorem deg_both (f : Endpoint → Option Joint) (x : Joint) (src : Endpoint)
    (ws : List Wire) (hit : ∀ e ∈ ends ws, f e = some x → e = src) :
    deg x (ws.filterMap (both f)) ≤ (ends ws).count src := by
  induction ws with
  | nil => simp [ends,deg]
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    have prior := ih fun e he => hit e (by simp [ends] at he ⊢; exact .inr (.inr he))
    have one (e : Endpoint) (j : Joint) (m : e ∈ [u,v]) (h : f e = some j) :
        (if j = x then 1 else 0) ≤ (if e = src then 1 else 0) := by
      by_cases eq : j = x
      · subst j
        have := hit e (by simp [ends] at *; grind) h
        simp [this]
      · simp [eq]
    simp only [ends,List.flatMap_cons,List.cons_append,List.nil_append,List.count_cons,beq_iff_eq]
    change _ ≤ ((ends ws).count src + (if v = src then 1 else 0)) + (if u = src then 1 else 0)
    cases hu : f u with
    | none => simp [both,hu]; omega
    | some ju =>
      cases hv : f v with
      | none => simp [both,hu,hv]; omega
      | some jv =>
        have := one _ _ (by simp) hu
        have := one _ _ (by simp) hv
        simp [both,hu,hv,deg]
        omega

private theorem arity_bound (reg : Regular g)
    (active : ActiveAt nativeSignature g p n a .dupNeg) (kind : a = .dupPos ∨ a = .lam)
    (mem : Endpoint.port i s ∈ ends g.wires) (consumed : i = p ∨ i = n) : s ≤ 2 := by
  have wire : ∃ d, g.HasWire (.port i s) d := by
    obtain ⟨⟨u,v⟩,w,h⟩ := List.mem_flatMap.mp mem
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨v,Or.inl w⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨u,Or.inr w⟩
  obtain ⟨d,edge⟩ := wire
  rcases consumed with rfl|rfl
  · have := slot_of_wire reg active.2.1 edge
    rcases kind with rfl|rfl <;> exact this
  · exact slot_of_wire reg active.2.2.1 edge

private theorem frame_simple (reg : Regular g)
    (active : ActiveAt nativeSignature g p n a .dupNeg) (kind : a = .dupPos ∨ a = .lam)
    (k : Nat) : deg (.socket k) (g.wires.filterMap (both (oldEnd p n 2))) ≤ 1 := by
  let src := if k < 2 then Endpoint.port p (k+1) else .port n (k-2+1)
  have once (l : List Endpoint) (nd : l.Nodup) : l.count src ≤ 1 := by
    induction l with
    | nil => simp
    | cons e es ih =>
      obtain ⟨skip,tail⟩ := List.nodup_cons.mp nd
      by_cases eq : e = src
      · subst e; simp [List.count_eq_zero.mpr skip]
      · simpa [List.count_cons,eq] using ih tail
  apply Nat.le_trans (deg_both _ _ src _ ?_) (once _ reg.unique)
  intro e mem eq
  cases e with
  | pin => simp [oldEnd] at eq
  | port i s =>
    by_cases ip : i = p
    · subst i
      have bound := arity_bound reg active kind mem (.inl rfl)
      simp [oldEnd] at eq
      have hk : k < 2 := by omega
      simp [src,hk]; omega
    · by_cases ineg : i = n
      · subst i
        have bound := arity_bound reg active kind mem (.inr rfl)
        simp [oldEnd,ip] at eq
        have hk : ¬ k < 2 := by omega
        simp [src,hk]; omega
      · simp [oldEnd,ip,ineg] at eq

private def plugs (a : Tag) (base : Nat) : List Plug :=
  if a = .dupPos then [(0,.port (base+0) 0),(1,.port (base+1) 0),
    (2,.port (base+2) 0),(3,.port (base+3) 0)]
  else [(0,.port (base+2) 0),(1,.port (base+3) 0),
    (2,.port (base+0) 0),(3,.port (base+1) 0)]

private def outerWire (w : Wire) : Link := (.outer w.1,.outer w.2)

private theorem patch_perm (kind : a = .dupPos ∨ a = .lam)
    (selected : nativeRhs false a .dupNeg = some rhs) (base : Nat) :
    (rhs.wires.map (fun w => (newEnd base w.1,newEnd base w.2))).Perm
      ((plugs a base).map linkPlug ++ (gridWires base).map outerWire) := by
  rcases kind with rfl|rfl
  · cases selected; exact .refl _
  · cases selected
    let u := ((plugs .lam base).map linkPlug).take 2
    let v := ((plugs .lam base).map linkPlug).drop 2
    exact (List.perm_append_comm (l₁ := v) (l₂ := u)).append_right ((gridWires base).map outerWire)

private theorem finish_end (reg : Regular g)
    (active : ActiveAt nativeSignature g p n a .dupNeg) (kind : a = .dupPos ∨ a = .lam)
    (e : Endpoint) (mem : e ∈ ends g.wires) :
    (oldEnd p n 2 e).map (plugAll (plugs a g.nextId)) =
      (route a p n g.nextId e).map Joint.outer := by
  cases e with
  | pin k => rcases kind with rfl|rfl <;> rfl
  | port i s =>
    by_cases ip : i = p
    · subst i
      have h := arity_bound reg active kind mem (.inl rfl)
      have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases this with rfl|rfl|rfl <;> rcases kind with rfl|rfl <;>
        simp [oldEnd,route,plugAll,plugs,plugSub,replace]
    · by_cases ineg : i = n
      · subst i
        have h := arity_bound reg active kind mem (.inr rfl)
        have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases this with rfl|rfl|rfl <;> rcases kind with rfl|rfl <;>
          simp [oldEnd,route,ip,plugAll,plugs,plugSub,replace]
      · rcases kind with rfl|rfl <;> simp [oldEnd,route,ip,ineg,plugAll,plugs,plugSub,replace]

private theorem finish_frame (reg : Regular g)
    (active : ActiveAt nativeSignature g p n a .dupNeg) (kind : a = .dupPos ∨ a = .lam) :
    (g.wires.filterMap (both (oldEnd p n 2))).map (relink (plugAll (plugs a g.nextId))) =
    (g.wires.filterMap (routedEdge (route a p n g.nextId))).map outerWire := by
  rw [List.map_filterMap,List.map_filterMap]
  have congrMap {f h : Wire → Option Link} {ws : List Wire} (eq : ∀ w ∈ ws, f w = h w) :
      ws.filterMap f = ws.filterMap h := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.filterMap_cons,eq w (by simp),ih (fun v hv => eq _ (by simp [hv]))]
  apply congrMap
  intro w mw
  obtain ⟨u,v⟩ := w
  have hu := finish_end reg active kind u (end_of_wire (Or.inl mw))
  have hv := finish_end reg active kind v (end_of_wire (Or.inr mw))
  cases iu : oldEnd p n 2 u <;> cases iv : oldEnd p n 2 v <;>
    cases ju : route a p n g.nextId u <;> cases jv : route a p n g.nextId v <;>
    simp_all [both,routedEdge,relink,outerWire]

private def joined (g : Net Tag) (p n : Nat) (rhs : Net Tag) : List Link :=
  [0,1,2,3].foldl (fun ws k => suppress k ws)
    (g.wires.filterMap (both (oldEnd p n 2)) ++ rhs.wires.map (fun w => (newEnd g.nextId w.1,newEnd g.nextId w.2)))

private theorem joined_model (reg : Regular g)
    (active : ActiveAt nativeSignature g p n a .dupNeg) (kind : a = .dupPos ∨ a = .lam)
    (selected : nativeRhs false a .dupNeg = some rhs) :
    Cong (joined g p n rhs) ((model g p n a).map outerWire) := by
  let frame := g.wires.filterMap (both (oldEnd p n 2))
  let grid := (gridWires g.nextId).map outerWire
  let ps := plugs a g.nextId
  have ids : ps.map Prod.fst = [0,1,2,3] := by rcases kind with rfl|rfl <;> rfl
  have order := ((patch_perm kind selected g.nextId).trans List.perm_append_comm).append_left frame
  rw [← List.append_assoc] at order
  have bound (k : Nat) : deg (.socket k) (frame ++ grid) ≤ 1 := by
    have z : deg (.socket k) grid = 0 := by simp [grid,gridWires,outerWire,deg]
    simpa [deg_append,z,frame] using frame_simple reg active kind k
  have normal := simple_fold ps (by rw [ids]; decide) (frame ++ grid) bound
  rw [ids,List.map_append] at normal
  have grid_map : grid.map (relink (plugAll ps)) = grid := by
    rcases kind with rfl|rfl <;> rfl
  rw [grid_map,show frame.map (relink (plugAll ps)) = _ from finish_frame reg active kind] at normal
  have done := (fold_cong (xs := _) (ys := _) (show Cong _ _ from order.map pack) [0,1,2,3]).trans normal
  simpa only [Cong,model,List.map_append] using done

private theorem physical_wires (kind : a = .dupPos ∨ a = .lam) :
    (contract nativeSignature g p n a .dupNeg rhs).wires = (joined g p n rhs).filterMap leave := by
  rcases kind with rfl|rfl <;> rfl

private theorem outer_leave (ws : List Wire) : (ws.map outerWire).filterMap leave = ws := by
  induction ws with
  | nil => rfl
  | cons a ws ih => simp [outerWire,leave,ih,-List.filterMap_map]

private def contribution (e : Endpoint) (w : Link) : Nat :=
  match leave w with
  | none => 0
  | some (u,v) => [u,v].count e

private theorem count_ends (ws : List Link) (e : Endpoint) :
    (ends (ws.filterMap leave)).count e = (ws.map (contribution e)).sum := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    cases out : leave a with
    | none => simp [out,contribution,ih]
    | some w =>
      obtain ⟨u,v⟩ := w
      simp [out,contribution,ends,List.count_cons] at *
      omega

private theorem contribution_flip (e : Endpoint) (u v : Joint) :
    contribution e (u,v) = contribution e (v,u) := by
  cases u <;> cases v <;> simp [contribution,leave,List.count_cons,Nat.add_comm]

/-- Socket suppression preserves the endpoint multiplicities of the routed model. -/
theorem model_end_perm (reg : Regular g) (active : ActiveAt nativeSignature g p n a .dupNeg)
    (kind : a = .dupPos ∨ a = .lam) (selected : nativeRhs false a .dupNeg = some rhs) :
    (ends (contract nativeSignature g p n a .dupNeg rhs).wires).Perm (ends (model g p n a)) := by
  rw [physical_wires kind,← outer_leave (model g p n a)]
  apply List.perm_iff_count.mpr
  intro e
  rw [count_ends,count_ends]
  let obs : EdgeClass → Nat := Quot.lift (contribution e) (by
    rintro _ ⟨x,y⟩ rfl
    exact contribution_flip _ _ _)
  have sum {us vs : List Nat} (h : us.Perm vs) : us.sum = vs.sum := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap _ _ _ => simp [Nat.add_left_comm]
    | trans _ _ a b => exact a.trans b
  have eq := sum ((joined_model reg active kind selected).map obs)
  simpa [List.map_map,Function.comp_def,obs,pack] using eq

theorem remote_mem (u v : Endpoint) (ws : List Link) :
    Joint.outer v ∈ ws.filterMap (remote (.outer u)) ↔
      (u,v) ∈ ws.filterMap leave ∨ (v,u) ∈ ws.filterMap leave := by
  have point (w : Link) : remote (.outer u) w = some (.outer v) ↔
      leave w = some (u,v) ∨ leave w = some (v,u) := by
    obtain ⟨x,y⟩ := w
    cases x with
    | socket i =>
      cases y with
      | socket => simp [remote,leave]
      | outer e => by_cases h : e = u <;> simp [remote,leave,h]
    | outer e =>
      cases y with
      | socket => by_cases h : e = u <;> simp [remote,leave,h]
      | outer f =>
        by_cases h : e = u <;> by_cases l : f = u <;> simp [remote,leave,h,l] <;> grind only
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨w,m,t⟩
    rcases (point w).mp t with a|b
    · exact .inl ⟨w,m,a⟩
    · exact .inr ⟨w,m,b⟩
  · rintro (⟨w,m,a⟩|⟨w,m,b⟩)
    · exact ⟨w,m,(point w).mpr (.inl a)⟩
    · exact ⟨w,m,(point w).mpr (.inr b)⟩

theorem wire_model (reg : Regular g) (active : ActiveAt nativeSignature g p n a .dupNeg)
    (kind : a = .dupPos ∨ a = .lam) (selected : nativeRhs false a .dupNeg = some rhs)
    (u v : Endpoint) :
    (contract nativeSignature g p n a .dupNeg rhs).HasWire u v ↔
      ((u,v) ∈ model g p n a ∨ (v,u) ∈ model g p n a) := by
  unfold Net.HasWire
  rw [physical_wires kind,← remote_mem,← outer_leave (model g p n a),← remote_mem]
  exact (remote_cong (joined_model reg active kind selected) _).mem_iff

/-- Every physical wire after the firing has an old edge or grid witness. -/
theorem wire_iff (reg : Regular g) (active : ActiveAt nativeSignature g p n a .dupNeg)
    (kind : a = .dupPos ∨ a = .lam) (selected : nativeRhs false a .dupNeg = some rhs)
    (u v : Endpoint) :
    (contract nativeSignature g p n a .dupNeg rhs).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ route a p n g.nextId e = some u ∧ route a p n g.nextId d = some v) ∨
      Grid g.nextId u v :=
  (wire_model reg active kind selected u v).trans (model_wire_iff g p n a u v)

end S8S10.FanNativeWires
