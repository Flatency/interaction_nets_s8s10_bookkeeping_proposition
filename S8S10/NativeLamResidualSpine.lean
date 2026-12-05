import S8S10.NativeLamReadSpine
import S8S10.NativeLamDynamicFrames
import S8S10.NativeRetainedFanNamesCore

/-! A complete unary-read class after actual residual continuation.
Only the terminal queried frame is aligned. Repeated copied owners and
arbitrary transparent fan events are allowed in the supplied real spines. -/
namespace S8S10.PortOrigin.NativeLamResidualSpine

open NativeLamReadSpine (Spine)
open NativeRelationalRead (read step)
open NativeLamFramePositions (Frames Selected)
open NativeLamDynamicFrames (Valid)
open NativeBalancedFanRead (rawMove)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)

/-- Actual terminal frame pairing determines the two lambda counts as well
as the selected variable positions. No target read, position equality or
owner-number renaming is assumed. Selection is only for this terminal query. -/
theorem paired_forward (old : Spine left p owners z) (new : Spine right q newOwners w)
    (initialDepth : p.env.length = q.env.length)
    (oldEnv : z.env = frames.map Prod.fst) (newEnv : w.env = frames.map Prod.snd)
    (selected : Selected frames owner newOwner)
    (oldBinder : step left z = (.binder owner,next))
    (newBinder : step right w = (.binder newOwner,newNext))
    (hit : read left fuel p = some term) :
    ∃ newFuel, read right newFuel q = some term := by
  have oldSize := congrArg List.length old.environment
  have newSize := congrArg List.length new.environment
  rw [oldEnv] at oldSize
  rw [newEnv] at newSize
  simp only [List.length_map,List.length_append] at oldSize newSize
  have count : owners.length = newOwners.length := by omega
  apply old.forward new count oldBinder newBinder _ hit
  rw [oldEnv,newEnv]
  exact NativeLamFramePositions.positions_eq selected

/-- For a genuine retained terminal binder, actual frame validity and
allocator freshness supply selection automatically. No request-stack
restoration or leaf-head condition is needed for this class. -/
theorem retained_forward (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (old : Spine (rawMove r.net (labelKey r)) p owners z)
    (new : Spine (rawMove u.net (labelKey u)) q newOwners w)
    (initialDepth : p.env.length = q.env.length)
    (oldEnv : z.env = frames.map Prod.fst) (newEnv : w.env = frames.map Prod.snd)
    (valid : Valid r f frames) (live : (owner,tag) ∈ r.net.nodes)
    (awayLam : owner ≠ f.positiveId) (awayRequest : owner ≠ f.negativeId)
    (oldBinder : step (rawMove r.net (labelKey r)) z = (.binder owner,next))
    (newBinder : step (rawMove u.net (labelKey u)) w = (.binder owner,newNext))
    (hit : read (rawMove r.net (labelKey r)) fuel p = some term) :
    ∃ newFuel, read (rawMove u.net (labelKey u)) newFuel q = some term :=
  paired_forward old new initialDepth oldEnv newEnv
    (NativeLamDynamicFrames.retained_query fire act valid live awayLam awayRequest)
    oldBinder newBinder hit

end S8S10.PortOrigin.NativeLamResidualSpine
