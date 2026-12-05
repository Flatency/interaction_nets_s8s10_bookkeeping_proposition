import S8S10.NativeLamFrontierChunk
import S8S10.NativeLamEventSurvival
import S8S10.NativeLamGuardedEndpoint
import S8S10.NativeLamMarkedIdle
import S8S10.NativeLamChainPorts

/-! Source-history composition at a negative frontier consumed by actual
LAM-copy. Only the old retained prefix and its exterior terminal cursor
need physical guards. Producer key and branch preservation are derived. -/
namespace S8S10.PortOrigin.NativeLamFrontierComposition

open NativeLamFrontierChunk (Key)
open NativeLamCopyPorts (lambdaCopy)
open NativeRetainedFanNames (labelKey)
open NativeLamFanTrace (Events)
open NativeLamEventSurvival (Guarded)
open NativeLamFanWord (Marked Balanced)
open NativeRelationalRead (Point)
open FanContext (push)

/-- A marked finite prefix ending at the consumed request can be spliced
through the real copy. The old push/lambda becomes new lambda/push, both on
the actual request key. The two owner heads and routed body cursors are
shown explicitly; no old/new binder position equality is assumed. -/
theorem splice (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    {p z : Point Key} (prefixPath : Guarded r f (labelKey r f.negativeId .dupNeg) p owners word z)
    (b : Bool) (entry : r.net.HasWire z.cursor.1 (.port f.negativeId (b.toNat+1)))
    (away : z.cursor.1.away f.positiveId f.negativeId)
    (marked : Marked b (word ++ [.push b])) :
    Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      p (f.positiveId::owners) (word ++ [.push b,.idle])
      ⟨f.positiveId::z.env,(.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) b z.cursor.2)⟩ ∧
    Events u.net (labelKey u) (labelKey r f.negativeId .dupNeg)
      p ((f.before.nextId+b.toNat)::owners) (word ++ [.idle,.push b])
      ⟨(f.before.nextId+b.toNat)::z.env,
        (.port (f.before.nextId+3) 0,push (labelKey r f.negativeId .dupNeg) b z.cursor.2)⟩ ∧
    Marked b (word ++ [.push b,.idle]) ∧ Marked b (word ++ [.idle,.push b]) ∧
    FanNativeWires.route .lam f.positiveId f.negativeId f.before.nextId (.port f.positiveId 2) =
      some (.port (f.before.nextId+3) 0) := by
  obtain ⟨oldChunk,newChunk⟩ := NativeLamFrontierChunk.chunks closed pre fire act b entry away z.env z.cursor.2
  have oldPath := prefixPath.forget.trans oldChunk
  have newPath := (prefixPath.after_fire fire (reference_compiled_wellFormed closed pre)).trans newChunk
  refine ⟨by simpa only [List.singleton_append] using oldPath,
    by simpa only [List.singleton_append] using newPath,?_,
    NativeLamMarkedIdle.marked_before_final_push marked,NativeLamChainPorts.route_old_body f⟩
  simpa only [List.append_assoc,List.singleton_append,List.nil_append] using
    Marked.append marked (Marked.balanced (Balanced.idle Balanced.nil))

/-- The initial selected marker is restored at the routed body frontier.
Its head is a consequence of the old structural word and physical splice,
not a condition on the post-copy endpoint. Only this chosen key is claimed. -/
theorem restored_head (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    {p z : Point Key} (prefixPath : Guarded r f (labelKey r f.negativeId .dupNeg) p owners word z)
    (b : Bool) (entry : r.net.HasWire z.cursor.1 (.port f.negativeId (b.toNat+1)))
    (away : z.cursor.1.away f.positiveId f.negativeId)
    (marked : Marked b (word ++ [.push b]))
    (initial : p.cursor.2 (labelKey r f.negativeId .dupNeg) = b::tail) :
    (push (labelKey r f.negativeId .dupNeg) b z.cursor.2) (labelKey r f.negativeId .dupNeg) = b::tail := by
  obtain ⟨_,newPath,_,newMarked,_⟩ := splice closed pre fire act prefixPath b entry away marked
  have effect := newPath.effect
  rw [initial,newMarked.run tail] at effect
  exact (Option.some.inj effect).symm

/-- For every nonempty guarded prefix the terminal exterior-entry condition
is derived from its last actual recursive child. No independent terminal
cursor or branch guard is needed beyond the old inspected-wire guards. -/
theorem splice_nonempty (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    {p z : Point Key} (prefixPath : Guarded r f (labelKey r f.negativeId .dupNeg) p owners word z)
    (b : Bool) (entry : r.net.HasWire z.cursor.1 (.port f.negativeId (b.toNat+1)))
    (nonempty : word ≠ [])
    (marked : Marked b (word ++ [.push b])) :
    Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      p (f.positiveId::owners) (word ++ [.push b,.idle])
      ⟨f.positiveId::z.env,(.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) b z.cursor.2)⟩ ∧
    Events u.net (labelKey u) (labelKey r f.negativeId .dupNeg)
      p ((f.before.nextId+b.toNat)::owners) (word ++ [.idle,.push b])
      ⟨(f.before.nextId+b.toNat)::z.env,
        (.port (f.before.nextId+3) 0,push (labelKey r f.negativeId .dupNeg) b z.cursor.2)⟩ ∧
    Marked b (word ++ [.push b,.idle]) ∧ Marked b (word ++ [.idle,.push b]) ∧
    FanNativeWires.route .lam f.positiveId f.negativeId f.before.nextId (.port f.positiveId 2) =
      some (.port (f.before.nextId+3) 0) :=
  splice closed pre fire act prefixPath b entry
    (prefixPath.end_away_of_nonempty nonempty) marked

/-- Marked itself excludes the empty prefix here. Hence the user-facing
composition needs no extra terminal-away or nonempty assumption: the old
inspected-wire guards and old structural marker certificate suffice. -/
theorem splice_marked (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    {p z : Point Key} (prefixPath : Guarded r f (labelKey r f.negativeId .dupNeg) p owners word z)
    (b : Bool) (entry : r.net.HasWire z.cursor.1 (.port f.negativeId (b.toNat+1)))
    (marked : Marked b (word ++ [.push b])) :
    Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      p (f.positiveId::owners) (word ++ [.push b,.idle])
      ⟨f.positiveId::z.env,(.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) b z.cursor.2)⟩ ∧
    Events u.net (labelKey u) (labelKey r f.negativeId .dupNeg)
      p ((f.before.nextId+b.toNat)::owners) (word ++ [.idle,.push b])
      ⟨(f.before.nextId+b.toNat)::z.env,
        (.port (f.before.nextId+3) 0,push (labelKey r f.negativeId .dupNeg) b z.cursor.2)⟩ ∧
    Marked b (word ++ [.push b,.idle]) ∧ Marked b (word ++ [.idle,.push b]) ∧
    FanNativeWires.route .lam f.positiveId f.negativeId f.before.nextId (.port f.positiveId 2) =
      some (.port (f.before.nextId+3) 0) :=
  splice_nonempty closed pre fire act prefixPath b entry
    (NativeLamMarkedIdle.marked_before_push_nonempty marked) marked

end S8S10.PortOrigin.NativeLamFrontierComposition
