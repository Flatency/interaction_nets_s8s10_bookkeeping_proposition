import S8S10.Interaction

namespace S8S10.ContractWire.Signed

abbrev End := Joint × Polarity
abbrev Edge := End × End

def forget (w : Edge) : Link := (w.1.1,w.2.1)
def ends (es : List Edge) := es.flatMap fun w => [w.1,w.2]

/-- Give each wire incidence its own polarity; a socket may occur on both
    sides of the seam with opposite polarities. -/
structure Valid (sign : Endpoint → Option Polarity) (es : List Edge) : Prop where
  unique : (ends es).Nodup
  bipolar : ∀ w ∈ es, w.1.2.flip = w.2.2
  outer : ∀ {e p}, (.outer e,p) ∈ ends es → sign e = some p

def Polarized (sign : Endpoint → Option Polarity) (ws : List Link) : Prop :=
  ∃ es, es.map forget = ws ∧ Valid sign es

abbrev jointEnds (ws : List Link) := ws.flatMap (fun w => [w.1,w.2])

private def paintEdge (paint : Joint → Polarity) (w : Link) : Edge :=
  ((w.1,paint w.1),(w.2,paint w.2))

private theorem paint_ends (paint : Joint → Polarity) (ws : List Link) :
    ends (ws.map (paintEdge paint)) = (jointEnds ws).map (fun j => (j,paint j)) := by
  simp [ends,jointEnds,List.flatMap_map,List.map_flatMap,paintEdge]

/-- A context and patch each have linear unsigned ends. Their outer ends
    are disjoint; coincident sockets have dual polarities. These local
    facts give the signed incidence certificate for their actual seam. -/
theorem polarized_join (oldPaint newPaint : Joint → Polarity)
    (oldUniq : (jointEnds frame).Nodup) (newUniq : (jointEnds patch).Nodup)
    (disjoint : ∀ e, .outer e ∈ jointEnds frame → .outer e ∉ jointEnds patch)
    (seam : ∀ k, .socket k ∈ jointEnds frame → .socket k ∈ jointEnds patch →
      oldPaint (.socket k) ≠ newPaint (.socket k))
    (oldPol : ∀ w ∈ frame, (oldPaint w.1).flip = oldPaint w.2)
    (newPol : ∀ w ∈ patch, (newPaint w.1).flip = newPaint w.2)
    (oldOuter : ∀ e, .outer e ∈ jointEnds frame → sign e = some (oldPaint (.outer e)))
    (newOuter : ∀ e, .outer e ∈ jointEnds patch → sign e = some (newPaint (.outer e))) :
    Polarized sign (frame ++ patch) := by
  let es := frame.map (paintEdge oldPaint) ++ patch.map (paintEdge newPaint)
  have painted : ends es = (jointEnds frame).map (fun j => (j,oldPaint j)) ++
      (jointEnds patch).map (fun j => (j,newPaint j)) := by
    change ends (_ ++ _) = _
    rw [show ∀ a b, ends (a ++ b) = ends a ++ ends b from fun _ _ => List.flatMap_append ..,
      paint_ends,paint_ends]
  refine ⟨es,?_,?_,?_,?_⟩
  · simp [es,List.map_map,Function.comp_def,forget,paintEdge]
  · rw [painted,List.nodup_append]
    refine ⟨oldUniq.map _ (fun _ _ ne eq => ne (congrArg Prod.fst eq)),
      newUniq.map _ (fun _ _ ne eq => ne (congrArg Prod.fst eq)),?_⟩
    intro u hu v hv eq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    obtain ⟨rfl,same⟩ := Prod.mk.inj eq
    cases i with
    | outer e => exact disjoint e hi hj
    | socket k => exact seam k hi hj same
  · intro w inEdges
    rcases List.mem_append.mp inEdges with m | m
    · obtain ⟨_,hw,rfl⟩ := List.mem_map.mp m; exact oldPol _ hw
    · obtain ⟨_,hw,rfl⟩ := List.mem_map.mp m; exact newPol _ hw
  · intro e p mem
    rw [painted] at mem
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨_,hw,eq⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact oldOuter _ hw
    · obtain ⟨_,hw,eq⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact newOuter _ hw

/-- If an edge touches the socket, put its socket incidence first. As in
    `remote`, a loop takes the first arm. -/
private def touch (x : Joint) (w : Edge) : Option Edge :=
  if w.1.1 = x then some w else if w.2.1 = x then some w.swap else none

private def fringe (x : Joint) (es : List Edge) := es.filterMap (touch x)
private def kept (x : Joint) (es : List Edge) := es.filter fun w => (touch x w).isNone

private theorem remote_fringe (x : Joint) (es : List Edge) :
    (es.map forget).filterMap (remote x) = (fringe x es).map (fun w => w.2.1) := by
  induction es with
  | nil => rfl
  | cons w rest ih =>
    by_cases a : w.1.1 = x <;> by_cases b : w.2.1 = x <;>
      simp [fringe,forget,remote,touch,a,b] at ih ⊢ <;> exact ih

private theorem filter_kept (x : Joint) (es : List Edge) :
    (es.map forget).filter (misses x) = (kept x es).map forget := by
  induction es with
  | nil => rfl
  | cons w rest ih =>
    by_cases a : w.1.1 = x <;> by_cases b : w.2.1 = x <;>
      simp [kept,forget,misses,touch,a,b] at ih ⊢ <;> exact ih

private theorem partition (x : Joint) (es : List Edge) :
    (ends es).Perm (ends (fringe x es) ++ ends (kept x es)) := by
  induction es with
  | nil => rfl
  | cons w rest ih =>
    have prepend := (ih.cons w.2).cons w.1
    by_cases a : w.1.1 = x
    · simpa [fringe,kept,touch,ends,a] using prepend
    · by_cases b : w.2.1 = x
      · simpa [fringe,kept,touch,ends,a,b] using (prepend.trans (List.Perm.swap ..))
      · have move : (ends (fringe x rest) ++ w.1 :: w.2 :: ends (kept x rest)).Perm
              (w.1 :: w.2 :: (ends (fringe x rest) ++ ends (kept x rest))) :=
            List.perm_middle.trans (List.perm_middle.cons _)
        simpa [fringe,kept,touch,ends,a,b] using prepend.trans move.symm

private theorem fringe_edge (h : Valid sign es) (w : Edge) (mem : w ∈ fringe x es) :
    w.1.1 = x ∧ w.1.2.flip = w.2.2 := by
  obtain ⟨v,live,how⟩ := List.mem_filterMap.mp mem
  have pol := h.bipolar v live
  unfold touch at how
  split at how
  · cases how; exact ⟨by assumption,pol⟩
  · split at how
    · cases how
      exact ⟨by assumption,by change v.2.2.flip = v.1.2; rw [←pol]; cases v.1.2 <;> rfl⟩
    · contradiction

private theorem kept_valid (h : Valid sign es) (x : Joint) : Valid sign (kept x es) := by
  have perm := partition x es
  have sub : (ends (kept x es)).Sublist (ends (fringe x es) ++ ends (kept x es)) := List.sublist_append_right _ _
  exact ⟨sub.nodup (perm.nodup_iff.mp h.unique),fun w m => h.bipolar w (List.mem_filter.mp m).1,
    fun mem => h.outer (perm.symm.subset (sub.subset mem))⟩

theorem polarized_suppress (h : Polarized sign ws) (k : Nat) : Polarized sign (suppress k ws) := by
  obtain ⟨es,rfl,valid⟩ := h
  let x := Joint.socket k
  have keep := kept_valid valid x
  have perm := partition x es
  rw [suppress,remote_fringe,filter_kept]
  change Polarized sign (match (fringe x es).map (fun w => w.2.1) with
    | [u,v] => (u,v) :: (kept x es).map forget
    | _ => (kept x es).map forget)
  have fallback : Polarized sign ((kept x es).map forget) := ⟨_,rfl,keep⟩
  generalize eq : fringe x es = fs
  cases fs with
  | nil => exact fallback
  | cons u fs =>
    cases fs with
    | nil => exact fallback
    | cons v tail =>
      cases tail with
      | cons => exact fallback
      | nil =>
        obtain ⟨hu,pu⟩ := fringe_edge valid u (by rw [eq]; simp)
        obtain ⟨hv,pv⟩ := fringe_edge valid v (by rw [eq]; simp)
        rw [eq] at perm
        have nd := perm.nodup_iff.mp valid.unique
        have near : u.1 ≠ v.1 := by
          have absent := (List.nodup_cons.mp nd).1
          intro same
          exact absent (by simp [same])
        have opposite : u.2.2.flip = v.2.2 := by
          rw [← pu, ← pv]
          have diff : u.1.2 ≠ v.1.2 := fun same => near (Prod.ext (hu.trans hv.symm) same)
          revert diff
          generalize u.1.2 = p
          generalize v.1.2 = q
          cases p <;> cases q <;> decide
        let survivors := (u.2,v.2) :: kept x es
        have sub : (ends survivors).Sublist (ends [u,v] ++ ends (kept x es)) :=
          (((List.Sublist.refl _).cons₂ v.2).cons v.1 |>.cons₂ u.2).cons u.1
        refine ⟨survivors,rfl,sub.nodup nd,?_,fun mem => valid.outer (perm.symm.subset (sub.subset mem))⟩
        intro w mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact opposite
        · exact keep.bipolar _ rest

theorem polarized_glue (h : Polarized sign ws) (holes : List Nat) :
    ∀ {u v}, (u,v) ∈ (holes.foldl (fun links k => suppress k links) ws).filterMap leave →
      ∃ p, sign u = some p ∧ sign v = some p.flip := by
  induction holes generalizing ws with
  | nil =>
    intro u v mem
    obtain ⟨es,rfl,ok⟩ := h
    obtain ⟨_,ins,how⟩ := List.mem_filterMap.mp mem
    obtain ⟨⟨⟨a,p⟩,⟨b,q⟩⟩,live,rfl⟩ := List.mem_map.mp ins
    cases a <;> cases b <;> simp [forget,leave] at how
    obtain ⟨rfl,rfl⟩ := how
    rename_i u v
    have endsOf : ∀ z ∈ [(.outer u,p),(.outer v,q)], z ∈ ends es :=
      fun _ mz => List.mem_flatMap.mpr ⟨_,live,mz⟩
    exact ⟨p,ok.outer (endsOf _ (by simp)),(ok.bipolar _ live) ▸ ok.outer (endsOf _ (by simp))⟩
  | cons k rest ih => exact ih (polarized_suppress h k)

/-- Discharge the polarization clause of `Net.WellFormed` on the physical
    contractum from signed frame and patch incidences. The boundary may
    contain any number of pins. -/
theorem polarized_contract {s : Signature α} {g rhs : Net α} {a b : α} {i j : Nat}
    (boundary : List Polarity)
    (h : Polarized
      (fun e => ((contract s g i j a b rhs).portList s boundary).lookup e)
      (g.wires.filterMap (both (oldEnd i j (s.aux a).length)) ++
        rhs.wires.map fun (u,v) => (newEnd g.nextId u,newEnd g.nextId v))) :
    (contract s g i j a b rhs).polarized s boundary = true := by
  apply List.all_eq_true.mpr
  rintro ⟨u,v⟩ live
  obtain ⟨p,left,right⟩ := polarized_glue h (List.range ((s.aux a).length + (s.aux b).length)) live
  dsimp only
  rw [left,right]
  simp

end S8S10.ContractWire.Signed
