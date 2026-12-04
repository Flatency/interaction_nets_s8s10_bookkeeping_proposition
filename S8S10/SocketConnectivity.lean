import S8S10.SocketIncidence
import S8S10.ContractPresentation

namespace S8S10.ContractWire.Connectivity

open FanNativeWires (deg)

/-- Connectivity in the undirected joint graph, including a zero-length walk. -/
inductive Walk (ws : List Link) : Joint → Joint → Prop
  | refl (x) : Walk ws x x
  | edge : (x,y) ∈ ws → Walk ws x y
  | symm : Walk ws x y → Walk ws y x
  | trans : Walk ws x y → Walk ws y z → Walk ws x z

def Adj (ws : List Link) (u v : Joint) := (u,v) ∈ ws ∨ (v,u) ∈ ws

private theorem Adj.walk (h : Adj ws u v) : Walk ws u v :=
  h.elim Walk.edge (fun e => (Walk.edge e).symm)

theorem Walk.map (path : Walk xs x y) (f : Joint → Joint)
    (edge : ∀ u v, (u,v) ∈ xs → Walk ys (f u) (f v)) : Walk ys (f x) (f y) := by
  induction path with
  | refl => exact .refl _
  | edge h => exact edge _ _ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk

private theorem adjacent_iff (ws : List Link) (x y : Joint) :
    Adj ws x y ↔ y ∈ ws.filterMap (remote x) := by
  constructor
  · intro near
    rcases near with h | h
    · exact List.mem_filterMap.mpr ⟨_,h,by simp [remote]⟩
    · exact List.mem_filterMap.mpr ⟨_,h,by by_cases eq : y = x <;> simp [remote,eq]⟩
  · intro hit
    obtain ⟨⟨a,b⟩,live,link⟩ := List.mem_filterMap.mp hit
    simp only [remote,beq_iff_eq] at link
    split at link
    · exact Or.inl (by simp_all)
    · split at link
      · exact Or.inr (by simp_all)
      · contradiction

private theorem retained (m : e ∈ ws.filter (misses (.socket k))) : e ∈ suppress k ws := by
  simp only [suppress]
  split <;> simp_all

private theorem splice_reflect (h : Walk (suppress k ws) x y) : Walk ws x y := by
  apply h.map id
  intro u v mem
  simp only [suppress] at mem
  split at mem
  next a b eq =>
    rcases List.mem_cons.mp mem with pair | kept
    · cases pair
      have first := ((adjacent_iff _ _ u).mpr (by rw [eq]; simp)).walk
      have second := ((adjacent_iff _ _ v).mpr (by rw [eq]; simp)).walk
      exact first.symm.trans second
    · exact .edge (List.mem_filter.mp kept).1
  next => exact .edge (List.mem_filter.mp mem).1

private def representative (socket : Joint) (rs : List Joint) (x : Joint) : Joint :=
  if x = socket then rs.head?.getD socket else x

private theorem socket_to_neighbor (rs : ws.filterMap (remote (.socket k)) = ns)
    (short : ns.length ≤ 2) (live : v ∈ ns) :
    Walk (suppress k ws) (representative (.socket k) ns (.socket k)) (representative (.socket k) ns v) := by
  cases ns with
  | nil => simp at live
  | cons a rest =>
    cases rest with
    | nil =>
      obtain rfl := List.mem_singleton.mp live
      by_cases eq : v = .socket k <;> simp [representative,eq,Walk.refl]
    | cons b more =>
      have empty : more = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
      subst more
      rcases List.mem_cons.mp live with rfl | tail
      · by_cases eq : v = .socket k <;> simp [representative,eq,Walk.refl]
      · obtain rfl := List.mem_singleton.mp tail
        by_cases eq : v = .socket k
        · simp [representative,eq,Walk.refl]
        · simpa [representative,eq] using
            (Walk.edge (by simp [suppress,rs]) : Walk (suppress k ws) a v)

/-- Reflection uses the two original arms of a splice. Preservation
    contracts the socket to its first neighbor along the old walk. This
    works with coincident neighbors and a self-loop as well. -/
theorem suppress_iff (double : deg (.socket k) ws ≤ 2)
    (away : x ≠ .socket k) (away' : y ≠ .socket k) :
    Walk (suppress k ws) x y ↔ Walk ws x y := by
  refine ⟨splice_reflect,?_⟩
  intro path
  let s := Joint.socket k
  let ns := ws.filterMap (remote s)
  let f := representative s ns
  have short : ns.length ≤ 2 := by
    have := incidence_remote s ws
    change deg s ws ≤ 2 at double
    dsimp [ns]; omega
  have arm {z} (adj : Adj ws s z) : Walk (suppress k ws) (f s) (f z) :=
    socket_to_neighbor rfl short ((adjacent_iff ws s z).mp adj)
  have mapped := path.map f (ys := suppress k ws) (by
    intro u v mem
    by_cases hu : u = s
    · subst u; exact arm (Or.inl mem)
    · by_cases hv : v = s
      · subst v; exact (arm (Or.inr mem)).symm
      · have preserved := retained (List.mem_filter.mpr ⟨mem,by simpa [misses,s] using And.intro hu hv⟩)
        simpa [f,representative,hu,hv] using Walk.edge preserved)
  simpa [f,representative,s,away,away'] using mapped

theorem glue_iff (ks : List Nat) (fresh : ks.Nodup)
    (two : ∀ k ∈ ks, deg (.socket k) ws = 2)
    (away : x ∉ ks.map Joint.socket) (away' : y ∉ ks.map Joint.socket) :
    Walk (ks.foldl (fun zs k => suppress k zs) ws) x y ↔ Walk ws x y := by
  induction ks generalizing ws with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp fresh
    simp only [List.map_cons,List.mem_cons,not_or] at away away'
    have d := two k (.head _)
    refine (ih tail (fun j hj => ?_) away.2 away'.2).trans (suppress_iff (Nat.le_of_eq d) away.1 away'.1)
    have ne : j ≠ k := fun h => absent (h ▸ hj)
    simpa [degree_suppress d,ne] using two j (.tail _ hj)

private theorem matching (linear : ∀ j, deg j ws ≤ 1) (h : Walk ws u v) : u = v ∨ Adj ws u v := by
  induction h with
  | refl => exact Or.inl rfl
  | edge mem => exact Or.inr (Or.inl mem)
  | symm _ ih => rcases ih with rfl | a <;> first | exact .inl rfl | exact .inr a.symm
  | @trans x y z _ _ ih jk =>
    rcases ih with rfl | xy
    · exact jk
    rcases jk with rfl | yz
    · exact Or.inr xy
    have left := (adjacent_iff ws y x).mp xy.symm
    have right := (adjacent_iff ws y z).mp yz
    have count := incidence_remote y ws
    have lim := linear y
    generalize he : ws.filterMap (remote y) = rs at count left right
    cases rs with
    | nil => contradiction
    | cons w rest =>
      have eq := List.length_eq_zero_iff.mp (by simp at count; omega : rest.length = 0)
      subst rest
      exact Or.inl ((List.mem_singleton.mp left).trans (List.mem_singleton.mp right).symm)

private theorem leave_adj (ws : List Link) (u v : Endpoint) :
    Adj ws (.outer u) (.outer v) ↔ (u,v) ∈ ws.filterMap leave ∨ (v,u) ∈ ws.filterMap leave := by
  have one (a b : Endpoint) : (.outer a,.outer b) ∈ ws ↔ (a,b) ∈ ws.filterMap leave := by
    constructor
    · intro m; exact List.mem_filterMap.mpr ⟨_,m,rfl⟩
    · intro m
      obtain ⟨⟨s,t⟩,mem,how⟩ := List.mem_filterMap.mp m
      cases s <;> cases t <;> simp_all [leave]
  exact or_congr (one _ _) (one _ _)

/-- In a linear seam a wire in the actual output is characterized by
    connectivity in the original seam. The criterion does not mention
    the order of suppression. The endpoints must be distinct because a
    length-zero walk also exists at an unused pin. -/
theorem glued_wire_iff (ks : List Nat) (fresh : ks.Nodup)
    (count : ∀ k, deg (.socket k) ws = if k ∈ ks then 2 else 0)
    (linear : ∀ e, deg (.outer e) ws ≤ 1) (distinct : u ≠ v) :
    let result := (ks.foldl (fun zs k => suppress k zs) ws).filterMap leave
    ( (u,v) ∈ result ∨ (v,u) ∈ result ) ↔ Walk ws (.outer u) (.outer v) := by
  let glued := ks.foldl (fun zs k => suppress k zs) ws
  have two (k) (h : k ∈ ks) : deg (.socket k) ws = 2 := by simp [count,h]
  have conn := glue_iff (x := .outer u) (y := .outer v) ks fresh two (by simp) (by simp)
  have low (s : Joint) : deg s glued ≤ 1 := by
    rw [show deg s glued = _ from degree_glue ks fresh two s]
    cases s with
    | outer e => simpa using linear e
    | socket n => by_cases mem : n ∈ ks <;> simp [mem,count]
  dsimp only
  rw [← conn,← leave_adj]
  exact ⟨Adj.walk,fun path => (matching low path).resolve_left (fun same => distinct (Joint.outer.inj same))⟩

private theorem edge_degree (live : (x,y) ∈ ws) :
    1 + (if y = x then 1 else 0) ≤ deg x ws := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    rcases List.mem_cons.mp live with rfl | m
    · simp [deg]
    · have h := ih m
      simp only [deg]
      omega

open FanNativeWires (pack Cong EdgeClass)

noncomputable local instance : DecidableEq EdgeClass := fun _ _ => Classical.propDecidable _

private theorem multiplicity (w : Link) (ws : List Link) :
    (ws.map pack).count (pack w) ≤ deg w.1 ws := by
  classical
  induction ws with
  | nil => simp [deg]
  | cons h ws ih =>
    by_cases eq : pack h = pack w
    · rcases ContractPresentation.pack_cases eq with rfl | rfl <;>
        simp [eq,deg] <;> omega
    · simp [eq,deg]; omega

/-- For a matching, equality of the undirected neighbor relation already
    determines the multiset of unoriented wires, including multiplicities. -/
theorem congr_of_adj (hx : ∀ j, deg j xs ≤ 1) (hy : ∀ j, deg j ys ≤ 1)
    (same : ∀ a b, Adj xs a b ↔ Adj ys a b) : Cong xs ys := by
  classical
  apply List.perm_iff_count.mpr
  intro edge
  induction edge using Quot.ind with
  | _ w =>
    obtain ⟨x,y⟩ := w
    have occurs (zs : List Link) : pack (x,y) ∈ zs.map pack ↔ Adj zs x y := by
      constructor
      · intro m
        obtain ⟨w,mem,eq⟩ := List.mem_map.mp m
        rcases ContractPresentation.pack_cases eq with rfl | rfl <;> first | exact Or.inl mem | exact Or.inr mem
      · rintro (m | m)
        · exact List.mem_map.mpr ⟨_,m,rfl⟩
        · exact List.mem_map.mpr ⟨_,m,FanNativeWires.flip y x⟩
    change (xs.map pack).count (pack (x,y)) = (ys.map pack).count (pack (x,y))
    have xlim := Nat.le_trans (multiplicity (x,y) xs) (hx x)
    have ylim := Nat.le_trans (multiplicity (x,y) ys) (hy x)
    have pos := ((List.count_pos_iff.trans (occurs xs)).trans (same x y)).trans
      ((List.count_pos_iff.trans (occurs ys)).symm)
    omega

private theorem solved_degree (ks : List Nat) (fresh : ks.Nodup)
    (count : ∀ k, deg (.socket k) ws = if k ∈ ks then 2 else 0) (j : Joint) :
    deg j (ks.foldl (fun zs k => suppress k zs) ws) = match j with
      | .outer e => deg (.outer e) ws
      | .socket _ => 0 := by
  rw [degree_glue ks fresh (fun k h => by simp [count,h])]
  cases j with
  | outer => simp
  | socket k => by_cases mem : k ∈ ks <;> simp [count,mem]

/-- Any two complete enumerations of a linear seam produce equal multisets
    of unoriented joint edges. No suppression-square hypothesis is needed. -/
theorem glue_order {ks ls : List Nat} (order : ks.Perm ls) (uniq : ks.Nodup)
    (count : ∀ k, deg (.socket k) ws = if k ∈ ks then 2 else 0)
    (linear : ∀ e, deg (.outer e) ws ≤ 1) :
    Cong (ks.foldl (fun zs k => suppress k zs) ws) (ls.foldl (fun zs k => suppress k zs) ws) := by
  have uniq' := order.nodup_iff.mp uniq
  have count' (k : Nat) : deg (.socket k) ws = if k ∈ ls then 2 else 0 := by simp [count,order.mem_iff]
  have bounded {hs : List Nat} (u : hs.Nodup)
      (d : ∀ k, deg (.socket k) ws = if k ∈ hs then 2 else 0) (j : Joint) :
      deg j (hs.foldl (fun zs k => suppress k zs) ws) ≤ 1 := by
    rw [solved_degree hs u d]
    cases j <;> first | exact linear _ | exact Nat.zero_le _
  have characterize {hs : List Nat} (u : hs.Nodup)
      (d : ∀ k, deg (.socket k) ws = if k ∈ hs then 2 else 0) (x y : Joint) :
      Adj (hs.foldl (fun zs k => suppress k zs) ws) x y ↔
      match x,y with
      | .outer _,.outer _ => x ≠ y ∧ Walk ws x y
      | _,_ => False := by
    let endNet := hs.foldl (fun zs k => suppress k zs) ws
    have noSocket (k : Nat) {v} (a : Adj endNet (.socket k) v) : False := by
      have bound := solved_degree hs u d (.socket k)
      have cnt := incidence_remote (.socket k) endNet
      have mem := (adjacent_iff endNet _ _).mp a
      have len := List.length_pos_of_mem mem
      change deg (.socket k) endNet = 0 at bound
      omega
    cases x with
    | socket k => exact iff_false_intro (fun a => noSocket k a)
    | outer x =>
      cases y with
      | socket k => exact iff_false_intro (fun a => noSocket k a.symm)
      | outer y =>
        constructor
        · intro a
          have ne : Joint.outer x ≠ .outer y := by
            intro eq
            obtain rfl := Joint.outer.inj eq
            have self : (.outer x,.outer x) ∈ endNet := a.elim id id
            have bad := edge_degree self
            have lim := bounded u d (.outer x)
            change deg (.outer x) endNet ≤ 1 at lim
            simp at bad; omega
          exact ⟨ne,(glue_iff hs u (fun k h => by simp [d,h]) (by simp) (by simp)).mp a.walk⟩
        · rintro ⟨ne,path⟩
          have walk := (glue_iff hs u (fun k h => by simp [d,h]) (by simp) (by simp)).mpr path
          exact (matching (bounded u d) walk).resolve_left ne
  exact congr_of_adj (bounded uniq count) (bounded uniq' count')
    (fun x y => (characterize uniq count x y).trans (characterize uniq' count' x y).symm)

theorem glue_order_graph (nodes : List (Nat × α)) {ks ls : List Nat} (order : ks.Perm ls) (uniq : ks.Nodup)
    (count : ∀ k, deg (.socket k) ws = if k ∈ ks then 2 else 0)
    (linear : ∀ e, deg (.outer e) ws ≤ 1) :
    graphOf ⟨nodes,(ks.foldl (fun zs k => suppress k zs) ws).filterMap leave⟩ =
      graphOf ⟨nodes,(ls.foldl (fun zs k => suppress k zs) ws).filterMap leave⟩ :=
  ContractPresentation.leave_graph nodes [] (glue_order order uniq count linear)

/-- Neither end of an added wire touches a socket in the first seam. -/
def Avoids (extra : List Link) (hs : List Nat) : Prop :=
  ∀ w ∈ extra, ∀ k ∈ hs, w.1 ≠ .socket k ∧ w.2 ≠ .socket k

private theorem suppress_append (free : ∀ w ∈ extra, w.1 ≠ .socket k ∧ w.2 ≠ .socket k) :
    suppress k (ws ++ extra) = suppress k ws ++ extra := by
  have remoteNil : extra.filterMap (remote (.socket k)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hit
    obtain ⟨w,live,point⟩ := List.mem_filterMap.mp hit
    obtain ⟨left,right⟩ := free w live
    simp [remote,left,right] at point
  have keeps : extra.filter (misses (.socket k)) = extra := by
    apply List.filter_eq_self.mpr
    intro w live
    obtain ⟨left,right⟩ := free w live
    simp [misses,left,right]
  simp only [suppress,List.filterMap_append,List.filter_append,remoteNil,keeps,List.append_nil]
  split <;> rfl

/-- Staging the extra component produces exactly the same ordered links
    as adjoining it at the outset and suppressing in the concatenated
    order. Neither the socket counts nor edge order need be assumed equal. -/
theorem staged_eq (first second : List Nat) (free : Avoids extra first) :
    second.foldl (fun zs k => suppress k zs)
      (first.foldl (fun zs k => suppress k zs) ws ++ extra) =
      (first ++ second).foldl (fun zs k => suppress k zs) (ws ++ extra) := by
  rw [List.foldl_append]
  have early : first.foldl (fun zs k => suppress k zs) (ws ++ extra) =
      first.foldl (fun zs k => suppress k zs) ws ++ extra := by
    induction first generalizing ws with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.foldl_cons]
      rw [suppress_append (fun w hw => free w hw k (.head _))]
      exact ih (fun w hw j hj => free w hw j (.tail _ hj))
  rw [early]

/-- If the second attachment brings no wires to the first holes, its
    actual two-stage surgery and any interleaving of both socket lists
    give the same whole graph, including disconnected components. -/
theorem staged_graph (nodes : List (Nat × α)) (first second order : List Nat)
    (free : Avoids extra first) (perm : (first ++ second).Perm order)
    (unique : (first ++ second).Nodup)
    (count : ∀ k, deg (.socket k) (ws ++ extra) = if k ∈ first ++ second then 2 else 0)
    (linear : ∀ e, deg (.outer e) (ws ++ extra) ≤ 1) :
    graphOf ⟨nodes,(second.foldl (fun zs k => suppress k zs)
      (first.foldl (fun zs k => suppress k zs) ws ++ extra)).filterMap leave⟩ =
    graphOf ⟨nodes,(order.foldl (fun zs k => suppress k zs) (ws ++ extra)).filterMap leave⟩ := by
  rw [staged_eq first second free]
  exact glue_order_graph nodes perm unique count linear

end S8S10.ContractWire.Connectivity
