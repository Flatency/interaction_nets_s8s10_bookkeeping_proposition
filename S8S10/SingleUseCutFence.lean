import S8S10.RepeatedFirstCopyScope
namespace S8S10.PortOrigin.SingleUseCutFence
open Source (Addr)
open Development (Mark Marked)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run)
open RepeatedFirstCopyScope
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem stamp_read (t : Term) (base p : Addr)
    (hit : markAt (CompiledForkBeta.stamp base t) p = some m) : m = ⟨base ++ p,[]⟩ := by
  induction t generalizing base p with
  | var => cases p with
    | nil => cases hit; simp
    | cons d ds => cases d <;> cases hit
  | lam b ih => cases p with
    | nil => cases hit; simp
    | cons d ds => cases d <;> first | cases hit | simpa using ih _ _ hit
  | app f a hf ha => cases p with
    | nil => cases hit; simp
    | cons d ds => cases d <;> first | cases hit | simpa using hf _ _ hit | simpa using ha _ _ hit

private theorem initial_read (hit : markAt (initial t) p = some m) : m = ⟨p,[]⟩ := by
  have stamped : initial t = CompiledForkBeta.stamp [] t := by
    simpa [RepeatedLocalHistory.subtree,Source.subtermAt] using CompiledForkBeta.initial_subtree t []
  simpa using stamp_read t [] p (stamped ▸ hit)

/-- Two parents observed relative to the initial syntax force the first
copy coordinate of the actual live mark. -/
private theorem parent_head (ran : run (initial t) ps = some u)
    (hit : SourceEventOrigins.read (initial t) u p = some [use,obj]) :
    ∃ m tail, markAt u p = some m ∧ m.copies = use :: tail := by
  obtain ⟨m,atM,parents⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨parts,sites,_,joined,_,found,words⟩ := SourceMarkWords.total
    (.refl (initial t)) (FiniteSourceHistory.reach_of_run ran) atM
  cases Option.some.inj (found.symm.trans parents)
  simp only [SourceMarkWords.wordsAt,List.mapM_cons,List.mapM_nil,Option.pure_def] at words
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp words
  obtain ⟨b,hb,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  obtain ⟨am,atA,rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨c,hc,tail⟩ := Option.bind_eq_some_iff.mp hb
  change some [c] = some b at tail
  cases tail
  obtain ⟨bm,atB,rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [initial_read atA,initial_read atB] at joined
  simp only [SourceMarkWords.code,List.nil_append,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.singleton_append] at joined
  cases hc : m.copies with
  | nil => simp [hc] at joined
  | cons c cs =>
    have eq : c = use := (List.cons.inj (by simpa [hc] using joined.symm)).1
    exact ⟨m,cs,atM,eq ▸ hc⟩

/-- Intersecting subtree wires at one fresh source beta cannot select
separate substitution uses. No report completeness is required. -/
private theorem wires_common (ran : run (initial t) ps = some u)
    (left : (v,b) ∈ PropagatedSocket.wires (initial t) u p)
    (right : (v,b) ∈ PropagatedSocket.wires (initial t) u q) :
    ∃ use ∈ p.uses, use ∈ q.uses := by
  obtain ⟨_,_,lp,_,lb,lu,lmem,lo,_,lr⟩ := PropagatedSocket.mem_wires.mp left
  obtain ⟨_,_,rp,_,rb,ru,rmem,ro,_,rr⟩ := PropagatedSocket.mem_wires.mp right
  obtain ⟨lm,ls,lh,lhist⟩ := parent_head ran lr
  obtain ⟨rm,rs,rh,rhist⟩ := parent_head ran rr
  have eq := first_of_common ran lh rh (List.isPrefixOf_iff_prefix.mp lb)
    (List.isPrefixOf_iff_prefix.mp rb) lhist rhist
  exact ⟨lu,lmem,eq ▸ rmem⟩

def window (focus use₀ use₁ : Addr) : LampingBinderCut.Window :=
  let axis := Branches.mk (⟨[focus],[use₀]⟩ : PropagatedSocket.Socket)
    ⟨[focus],[use₁]⟩
  ⟨⟨axis,axis⟩,.subtree⟩

private theorem locate_origin (hit : LampingResidualSockets.locate s old = some p) :
    LampingResidualOrigins.originAt s p = some old := by
  unfold LampingResidualSockets.locate at hit
  split at hit <;> try contradiction
  cases hit
  rename_i _ fibre
  have mem : p ∈ (FiniteSourceHistory.addresses s).filter (fun q => LampingResidualOrigins.originAt s q == some old) :=
    fibre ▸ List.mem_singleton_self p
  exact beq_iff_eq.mp (List.mem_filter.mp mem).2

private theorem moved (h : ResidualInitialCut.move s (window focus use₀ use₁) = some w) :
    w.positive = .subtree ∧ ∃ obj lo hi,
      LampingResidualSockets.locate s (use₀) = some lo ∧
      LampingResidualSockets.locate s (use₁) = some hi ∧
      w.pins = ⟨⟨⟨[obj],[lo]⟩,⟨[obj],[hi]⟩⟩,⟨⟨[obj],[lo]⟩,⟨[obj],[hi]⟩⟩⟩ := by
  unfold ResidualInitialCut.move LampingResidualSockets.relocate at h
  dsimp [window] at h
  simp only [Option.bind_some,Option.bind_assoc] at h
  obtain ⟨p,hp,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,hq,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨p',hp',rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨q',hq',last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  cases Option.some.inj (hp.symm.trans hp')
  cases Option.some.inj (hq.symm.trans hq')
  have unpack {use : Addr} {pin : PropagatedSocket.Socket}
      (hit : (do
        let fs ← [focus].mapM (LampingResidualSockets.locate s)
        let us ← [use].mapM (LampingResidualSockets.locate s)
        pure (⟨fs,us⟩ : PropagatedSocket.Socket)) = some pin) :
      ∃ obj pos, LampingResidualSockets.locate s (focus) = some obj ∧
        LampingResidualSockets.locate s use = some pos ∧ pin = ⟨[obj],[pos]⟩ := by
    obtain ⟨fs,hf,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨us,hu,last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    obtain ⟨obj,ho,last⟩ := Option.bind_eq_some_iff.mp hf
    change some [obj] = some fs at last
    cases last
    obtain ⟨pos,hpos,last⟩ := Option.bind_eq_some_iff.mp hu
    change some [pos] = some us at last
    cases last
    exact ⟨obj,pos,ho,hpos,rfl⟩
  obtain ⟨obj,lo,atObj,atLo,rfl⟩ := unpack hp
  obtain ⟨obj',hi,atObj',atHi,rfl⟩ := unpack hq
  cases Option.some.inj (atObj.symm.trans atObj')
  exact ⟨rfl,obj,lo,hi,atLo,atHi,rfl⟩

/-- A successful residual-cut report with one shared object and two distinct
source uses cannot occupy an off-diagonal cell, on any source history. -/
theorem no_cross (actual_window : LampingBinderCut.window graph key = some (window focus use₀ use₁))
    (apart : use₀ ≠ use₁) :
    ¬ PositiveReportSupport.OffDiagonal LocalCutHistory.reports t graph key := by
  rintro ⟨ps,rows,⟨old,pre,s,e,found,_,_,read,_,rfl⟩,i,j,off,occupied⟩
  cases Option.some.inj (actual_window.symm.trans found)
  unfold ResidualInitialCut.read at read
  rw [actual_window] at read
  change (do
    let w ← ResidualInitialCut.move s (window focus use₀ use₁)
    let c ← w.pins.commonCut s.erase
    let u ← FiniteSourceHistory.step s c
    let v ← FiniteSourceHistory.step (initial s.erase) c
    pure (⟨w,c,u,v⟩ : ResidualInitialCut.Exposure s)) = some e at read
  obtain ⟨w,mov,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨c,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨u,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨fresh,fire,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  obtain ⟨role,obj,lo,hi,hl,hh,pins⟩ := moved mov
  obtain ⟨ws,cell,nonempty⟩ := markings_nonempty occupied
  simp only [ResidualInitialCut.Exposure.rows,LampingBinderCut.Window.rows,role,
    LampingCommonCut.Ports.rows,Option.some.injEq] at cell
  cases cell
  obtain ⟨⟨v,b⟩,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨left,right⟩ := List.mem_filter.mp mem
  have ran : run (initial s.erase) [c] = some fresh := by simp [run,fire]
  obtain ⟨x,l,r⟩ := wires_common ran left (List.contains_iff_mem.mp right)
  rw [pins] at l r
  cases i <;> cases j
  · exact off rfl
  · have eq : lo = hi := (List.mem_singleton.mp l).symm.trans (List.mem_singleton.mp r)
    have bad := Option.some.inj ((locate_origin hl).symm.trans (eq ▸ locate_origin hh))
    exact apart bad
  · have eq : lo = hi := (List.mem_singleton.mp r).symm.trans (List.mem_singleton.mp l)
    have bad := Option.some.inj ((locate_origin hl).symm.trans (eq ▸ locate_origin hh))
    exact apart bad
  · exact off rfl
end S8S10.PortOrigin.SingleUseCutFence
