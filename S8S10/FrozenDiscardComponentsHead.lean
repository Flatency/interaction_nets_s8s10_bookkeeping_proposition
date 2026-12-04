import S8S10.FrozenDiscardComponentsData
import S8S10.ContractWirePath

namespace S8S10.PortOrigin.FrozenDiscardComponents
open FrozenHeadBeta (base initial source rotated afterBeta)
open ContractWire ContractWire.Connectivity ContractWirePath

private theorem scoped_mono (t : Term) (h : d ≤ e) (s : t.Scoped d) : t.Scoped e := by
  induction t generalizing d e with
  | var i => exact Nat.lt_of_lt_of_le s h
  | lam b ih => exact ih (Nat.add_le_add_right h 1) s
  | app f x ih jh => exact ⟨ih h s.1,jh h s.2⟩

theorem closedSource (cb : b.Closed) (cx : x.Closed) : (source b x).Closed :=
  ⟨scoped_mono b (by decide : 0 ≤ 1) cb,cx⟩

private theorem retain (w : g.HasWire e f) (he : e.away i j) (hf : f.away i j) :
    (contract sig g i j a b rhs).HasWire e f :=
  w.elim (fun m => .inl (contract_retains_wire m he hf)) (fun m => .inr (contract_retains_wire m hf he))

private abbrev W (g : Net Tag) (i j : Nat) (a : Tag) (rhs : Net Tag) :=
  Walk (staged nativeSignature g i j a rhs)

private theorem oldWire (h : g.HasWire u v)
    (l : oldEnd i j (nativeSignature.aux a).length u = some x)
    (r : oldEnd i j (nativeSignature.aux a).length v = some y) : W g i j a rhs x y := by
  have one {u v} {x y : Joint} (m : (u,v) ∈ g.wires)
      (l : oldEnd i j (nativeSignature.aux a).length u = some x)
      (r : oldEnd i j (nativeSignature.aux a).length v = some y) : W g i j a rhs x y :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(u,v),m,by simp [both,l,r]⟩))
  exact h.elim (fun m => one m l r) (fun m => (one m r l).symm)

private theorem newWire (h : (u,v) ∈ rhs.wires) :
    W g i j a rhs (newEnd g.nextId u) (newEnd g.nextId v) :=
  .edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (u,v) => (newEnd g.nextId u,newEnd g.nextId v)) h))

private abbrev rotRhs := (nativeRhs false .lapp .nfrcNeg).getD default
private abbrev betaRhs := (nativeRhs false .lam .app).getD default

theorem eraser_bounds (f : Framing b x) : 3 ≤ eraser b ∧ eraser b < base b x := by
  obtain ⟨k,_,_,_,alloc,_⟩ := body_fragment b
  change eraser b = 3+k at alloc
  refine ⟨by omega,(initial b x).net.lt_nextId_of_mem (a := .eraNeg) ?_⟩
  rw [f.allNodes,List.mem_reverse]
  exact List.mem_append_right _ (List.mem_cons_self ..)

private theorem origEra (f : Framing b x) : (initial b x).net.HasWire (.port 2 1) (.port (eraser b) 0) := by
  left; rw [f.allWires,List.mem_reverse]; exact List.mem_append_right _ (List.mem_cons_self ..)

private theorem origRoot (f : Framing b x) : (initial b x).net.HasWire (.pin 0) (.port 0 1) := by
  left; rw [f.allWires,List.mem_reverse]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by decide)))

theorem internalWire (w : (initial b x).net.HasWire (.port i s) (.port j t))
    (il : 3 ≤ i) (ih : i < base b x) (jl : 3 ≤ j) (jh : j < base b x) :
    (afterBeta b x).net.HasWire (.port i s) (.port j t) :=
  retain (retain w ⟨by omega,by omega⟩ ⟨by omega,by omega⟩) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩

theorem rootWire (f : Framing b x) (c : (source b x).Closed) :
    (afterBeta b x).net.HasWire (.pin 0) (.port (base b x+1) 1) := by
  let n := base b x
  have bounds := eraser_bounds f
  have wf := compileRoot_wellFormed allLAPP (source b x) c
  have glue := hasWire_iff wf (FrozenHeadBeta.rotation_active b x) (nativeRhs_valid _ _ false rotRhs rfl)
  have w : (rotated b x).net.HasWire (.pin 0) (.port (n+1) 1) :=
    (glue ..).mpr ⟨by simp,(oldWire (origRoot f) rfl rfl).trans (newWire (rhs := rotRhs)
      (u := .pin 2) (v := .port 1 1) (by decide))⟩
  exact retain w trivial ⟨by dsimp [n]; omega,by dsimp [n]; omega⟩

theorem bodyWire (c : (source b x).Closed)
    (w : (initial b x).net.HasWire (.port 2 2) (.port i s))
    (il : 3 ≤ i) (ih : i < base b x) :
    (afterBeta b x).net.HasWire (.port (base b x+1) 0) (.port i s) := by
  let n := base b x
  change i < n at ih
  have wf := compileRoot_wellFormed allLAPP (source b x) c
  have glue := hasWire_iff wf (FrozenHeadBeta.rotation_active b x) (nativeRhs_valid _ _ false rotRhs rfl)
  have out : (rotated b x).net.HasWire (.port (n+1) 0) (.port n 2) :=
    (glue ..).mpr ⟨by simp,newWire (rhs := rotRhs) (u := .port 1 0) (v := .port 0 2) (by decide)⟩
  have body : (rotated b x).net.HasWire (.port 2 2) (.port i s) := retain w ⟨by decide,by decide⟩ ⟨by omega,by omega⟩
  have mid := (FrozenHeadBeta.two_firings (fun _ _ _ => false) c).1.wellFormed wf
  have bet := hasWire_iff mid (FrozenHeadBeta.beta_active c) (nativeRhs_valid _ _ false betaRhs rfl)
  apply Or.symm
  apply (bet ..).mpr
  refine ⟨by intro eq; have e := (Endpoint.port.inj eq).1; change i = n+1 at e; omega,?_⟩
  have l : oldEnd 2 n 2 (.port i s) = some (.outer (.port i s)) := by simp [oldEnd,show i ≠ 2 by omega,show i ≠ n by omega]
  have r : oldEnd 2 n 2 (.port (n+1) 0) = some (.outer (.port (n+1) 0)) := by simp [oldEnd]; omega
  have aux : oldEnd 2 n 2 (.port n 2) = some (.socket 3) := by simp [oldEnd,show n ≠ 2 by omega]
  exact (oldWire body.symm l rfl).trans ((newWire (rhs := betaRhs) (u := .pin 1)
    (v := .pin 3) (by decide)).trans (oldWire out.symm aux r))

theorem argWire (f : Framing b x) (c : (source b x).Closed)
    (w : (initial b x).net.HasWire (.port 1 1) (.port i s))
    (il : eraser b < i) (ih : i < base b x) :
    (afterBeta b x).net.HasWire (.port (eraser b) 0) (.port i s) := by
  let n := base b x
  change i < n at ih
  obtain ⟨el,eh⟩ := eraser_bounds f
  change eraser b < n at eh
  have wf := compileRoot_wellFormed allLAPP (source b x) c
  have rot := hasWire_iff wf (FrozenHeadBeta.rotation_active b x) (nativeRhs_valid _ _ false rotRhs rfl)
  have o : oldEnd 1 0 2 (.port i s) = some (.outer (.port i s)) :=
    by simp [oldEnd,show i ≠ 1 by omega,show i ≠ 0 by omega]
  have plug : W (initial b x).net 1 0 .lapp rotRhs (.socket 0) (.outer (.port n 1)) :=
    .edge (List.mem_append_right _ (List.mem_cons_self ..))
  have arg : (rotated b x).net.HasWire (.port n 1) (.port i s) :=
    (rot ..).mpr ⟨by intro eq; have e := (Endpoint.port.inj eq).1; change n = i at e; omega,
      plug.symm.trans (oldWire w rfl o)⟩
  have era : (rotated b x).net.HasWire (.port 2 1) (.port (eraser b) 0) :=
    retain (origEra f) ⟨by decide,by decide⟩ ⟨by omega,by omega⟩
  have mid := (FrozenHeadBeta.two_firings (fun _ _ _ => false) c).1.wellFormed wf
  have bet := hasWire_iff mid (FrozenHeadBeta.beta_active c) (nativeRhs_valid _ _ false betaRhs rfl)
  apply (bet ..).mpr
  refine ⟨by intro eq; have e := (Endpoint.port.inj eq).1; omega,?_⟩
  have l : oldEnd 2 n 2 (.port (eraser b) 0) = some (.outer (.port (eraser b) 0)) :=
    by simp [oldEnd,show eraser b ≠ 2 by omega,show eraser b ≠ n by omega]
  have r : oldEnd 2 n 2 (.port i s) = some (.outer (.port i s)) :=
    by simp [oldEnd,show i ≠ 2 by omega,show i ≠ n by omega]
  have aux : oldEnd 2 n 2 (.port n 1) = some (.socket 2) :=
    by simp [oldEnd,show n ≠ 2 by omega]
  exact (oldWire era.symm l rfl).trans ((newWire (rhs := betaRhs) (u := .pin 0)
    (v := .pin 2) (by decide)).trans (oldWire arg aux r))

end S8S10.PortOrigin.FrozenDiscardComponents

