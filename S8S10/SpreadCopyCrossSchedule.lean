import S8S10.SpreadCopyCrossing

namespace S8S10.PortOrigin.SpreadCopyCrossing

open Source (Addr)
open CompilerForkPath (linked first)
open Compiler.CompiledForks (rootLookup)
open Schedule (Steps)

/-- Coordinates in the source term and the two binder trees. They do not
    contain the current principals, either compiler fork ID, or any cells. -/
structure Address where
  cut : Addr
  owner : Addr
  outerPath : List Bool
  innerPath : List Bool
  deriving Repr, DecidableEq

def Names (A : Placement) (t : Term) (s : Site) (a : Address) : Prop :=
  s.cut = a.cut ∧ s.owner = a.owner ∧ s.pos.path.map Prod.snd = a.outerPath ∧
    ∃ path, path.map Prod.snd = a.innerPath ∧ linked (compileRoot A t) (rootLookup A t) path s.innerId = true ∧
      ForkChainMeeting.rootFork (compileRoot A t) t s.inner.owner = some (first path s.innerId)

theorem descriptors (ct : t.Closed) (a : Steps (RefStep o) k (refInit A t) r)
    (b : Steps (RefStep o') k' (refInit A t) r') (left : locate r p n = some x) (right : locate r' p' n' = some y)
    (ax : Names A t x addr) (ay : Names A t y addr) : x.outer = y.outer ∧ x.inner = y.inner := by
  obtain ⟨_,_,dx,ex,_,hx⟩ := located ct a left
  obtain ⟨_,_,dy,ey,_,hy⟩ := located ct b right
  obtain ⟨cx,ox,bx,px,ix,lx,rx⟩ := ax
  obtain ⟨cy,oy,by',py,iy,ly,ry⟩ := ay
  have wf := compileRoot_wellFormed A t ct
  have outer : x.outer.owner = y.outer.owner := by rw [hx.fn,hy.fn,cx,cy]
  have inner : x.inner.owner = y.inner.owner := by rw [hx.arg,hy.arg,cx,cy,ox,oy]
  have rx' := hx.root
  rw [outer] at rx'
  rw [inner] at rx
  have op := (ForkChainSchedule.path_unique wf hx.path hy.path (Option.some.inj (rx'.symm.trans hy.root)) (bx.trans by'.symm)).2
  have ip := (ForkChainSchedule.path_unique wf lx ly (Option.some.inj (rx.symm.trans ry)) (ix.trans iy.symm)).2
  exact ⟨Option.some.inj ((op ▸ dx).symm.trans dy),Option.some.inj ((ip ▸ ex).symm.trans ey)⟩

theorem across (ct : t.Closed) (a : Steps (RefStep o) k (refInit A t) r)
    (b : Steps (RefStep o') k' (refInit A t) r') (left : locate r p n = some x) (right : locate r' p' n' = some y)
    (ax : Names A t x addr) (ay : Names A t y addr) (u : Development.Marked) :
    read (FrontCopyReplay.decode r) x u p n = read (FrontCopyReplay.decode r') y u p' n' := by
  obtain ⟨outer,inner⟩ := descriptors ct a b left right ax ay
  rw [physical_table ct a left,physical_table ct b right]
  simp only [table,ax.1,ay.1,ax.2.1,ay.2.1,outer,inner]

end S8S10.PortOrigin.SpreadCopyCrossing
