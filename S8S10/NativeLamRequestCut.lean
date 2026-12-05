import S8S10.NativeEventsFirstContact
import S8S10.NativeLamFirstContact
import S8S10.NativeLamGuardedLexical
import S8S10.NativeLamFrontierComposition

/-! First real request entry extracted from a successful old reader path.
The inspected-wire support guard and lexical freshness are outputs. -/
namespace S8S10.PortOrigin.NativeLamRequestCut

open NativeBalancedFanRead (rawMove positions)
open NativeRetainedFanNames (labelKey)
open NativeRelationalRead (Point read)
open NativeLamFanEvents (Event)
open NativeLamFanTrace (Events)
open NativeLamEventSurvival (Key Guarded)
open NativeLamFanWord (Marked)
open NativeEventsFirstContact (Contact)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamIdentityRead (ResidentEnv)
open FanContext (push)

/-- Data at the first actual request auxiliary. The complete old path is
factored, including its actual lexical-owner and event words. -/
structure Cut (r : RefState) (f : Frame) (p : Point Key)
    (owners : List Nat) (word : List Event) (z : Point Key) where
  point : Point Key
  beforeOwners : List Nat
  beforeWord : List Event
  afterOwners : List Nat
  afterWord : List Event
  branch : Bool
  prefixPath : Guarded r f (labelKey r f.negativeId .dupNeg)
    p beforeOwners beforeWord point
  suffixPath : Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
    point afterOwners afterWord z
  words : word = beforeWord ++ afterWord
  owners_eq : owners = afterOwners ++ beforeOwners
  away : point.cursor.1.away f.positiveId f.negativeId
  fresh : f.positiveId ∉ point.env
  mate : Readback.mate r.net point.cursor.1 =
    some (.port f.negativeId (branch.toNat+1))

/-- No prefix support certificate is assumed. An actual old successful
path, beginning outside the pair before its lambda has been bound, reaches
its first contact through a real request auxiliary. -/
theorem first_request (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    {p z : Point Key}
    (path : Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg) p owners word z)
    (initial : p.cursor.1.away f.positiveId f.negativeId)
    (fresh : f.positiveId ∉ p.env)
    (hit : read (rawMove r.net (labelKey r)) fuel p = some term)
    (terminal : Contact r f z.cursor.1) : Nonempty (Cut r f p owners word z) := by
  obtain ⟨c,bo,bw,ao,aw,prefixPath,touch,suffixPath,words,ownerWord,away⟩ :=
    NativeEventsFirstContact.first_contact path initial terminal
  obtain ⟨n,slot,mate,touching⟩ := touch
  obtain ⟨remaining,body,readable⟩ := prefixPath.forget.forget.readable hit
  have absent := prefixPath.positive_env_fresh fresh
  generalize move : rawMove r.net (labelKey r) c.cursor.1 c.cursor.2 = result
  obtain ⟨view,next⟩ := result
  obtain ⟨b,node,slotEq,_,_⟩ := NativeLamFirstContact.readable_request_contact
    fire act wf away mate touching move readable absent
  refine ⟨⟨c,bo,bw,ao,aw,b,prefixPath,suffixPath,words,ownerWord,away,absent,?_⟩⟩
  simpa only [node,slotEq] using mate

/-- A public pin with an empty lexical environment supplies the two initial
scope conditions automatically; source reachability supplies well-formedness. -/
theorem root_first_request (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (path : Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      ⟨[],(.pin pin,ctx)⟩ owners word z)
    (hit : read (rawMove r.net (labelKey r)) fuel ⟨[],(.pin pin,ctx)⟩ = some term)
    (terminal : Contact r f z.cursor.1) :
    Nonempty (Cut r f ⟨[],(.pin pin,ctx)⟩ owners word z) :=
  first_request fire act (reference_compiled_wellFormed closed pre) path
    (by simp [Endpoint.away]) (by simp) hit terminal

/-- The derived prefix retains only real residents. Its first old/new lambda
heads therefore have the same exact binder position, without assuming it. -/
theorem Cut.enter_owner_positions (cut : Cut r f p owners word z)
    (resident : ResidentEnv r.net p.env)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy) :
    positions (f.positiveId :: cut.point.env) f.positiveId = [0] ∧
    positions ((f.before.nextId+cut.branch.toNat) :: cut.point.env)
      (f.before.nextId+cut.branch.toNat) = [0] :=
  ⟨NativeLamIdentityEnvironment.head_positions cut.fresh,
    NativeLamIdentityEnvironment.head_positions
      (NativeLamIdentityRead.new_owner_fresh fire act
        (cut.prefixPath.resident_env resident) cut.branch)⟩

/-- For the actual direct identity-body subclass, the derived lexical
facts discharge the complete binder alignment: the old/new reads at the
first request both return lambda.0. This is a branch-entry result, not an
unrestricted whole-root transfer. -/
theorem Cut.identity_read (cut : Cut r f p owners word z)
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (identity : NativeLamIdentityRead.IdentityBody r f)
    (resident : ResidentEnv r.net p.env) :
    NativeBalancedFanRead.rawRead r.net (labelKey r) 3 cut.point.env
      cut.point.cursor.2 cut.point.cursor.1 = some (.lam (.var 0)) ∧
    NativeBalancedFanRead.rawRead u.net (labelKey u) 4 cut.point.env
      cut.point.cursor.2 cut.point.cursor.1 = some (.lam (.var 0)) :=
  NativeLamIdentityRead.reads_identity closed pre fire act identity
    (PassiveReadNormal.mate_wire cut.mate) cut.away cut.fresh
    (NativeLamIdentityRead.new_owner_fresh fire act
      (cut.prefixPath.resident_env resident) cut.branch) _ _

/-- Actual geometry transfers through the first request without any marker
restoration condition. The installer changes old push/lambda into new
lambda/push with the same complete context at the displayed body frontiers. -/
theorem Cut.splice (cut : Cut r f p owners word z)
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy) :
    Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      p (f.positiveId::cut.beforeOwners) (cut.beforeWord ++ [.push cut.branch,.idle])
      ⟨f.positiveId::cut.point.env,
        (.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) cut.branch cut.point.cursor.2)⟩ ∧
    Events u.net (labelKey u) (labelKey r f.negativeId .dupNeg)
      p ((f.before.nextId+cut.branch.toNat)::cut.beforeOwners)
      (cut.beforeWord ++ [.idle,.push cut.branch])
      ⟨(f.before.nextId+cut.branch.toNat)::cut.point.env,
        (.port (f.before.nextId+3) 0,
          push (labelKey r f.negativeId .dupNeg) cut.branch cut.point.cursor.2)⟩ := by
  obtain ⟨oldChunk,newChunk⟩ := NativeLamFrontierChunk.chunks closed pre fire act cut.branch
    (PassiveReadNormal.mate_wire cut.mate) cut.away cut.point.env cut.point.cursor.2
  exact ⟨by simpa only [List.singleton_append] using cut.prefixPath.forget.trans oldChunk,
    by simpa only [List.singleton_append] using
      (cut.prefixPath.after_fire fire (reference_compiled_wellFormed closed pre)).trans newChunk⟩

/-- Supported restoring class: the actual first-request word, including its
push, is marked. Full-path Marked is deliberately not substituted for this
local condition. All prefix support guards come from first_request. -/
theorem Cut.splice_marked (cut : Cut r f p owners word z)
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (marked : Marked cut.branch (cut.beforeWord ++ [.push cut.branch])) :
    Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      p (f.positiveId::cut.beforeOwners) (cut.beforeWord ++ [.push cut.branch,.idle])
      ⟨f.positiveId::cut.point.env,
        (.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) cut.branch cut.point.cursor.2)⟩ ∧
    Events u.net (labelKey u) (labelKey r f.negativeId .dupNeg)
      p ((f.before.nextId+cut.branch.toNat)::cut.beforeOwners)
      (cut.beforeWord ++ [.idle,.push cut.branch])
      ⟨(f.before.nextId+cut.branch.toNat)::cut.point.env,
        (.port (f.before.nextId+3) 0,
          push (labelKey r f.negativeId .dupNeg) cut.branch cut.point.cursor.2)⟩ ∧
    Marked cut.branch (cut.beforeWord ++ [.push cut.branch,.idle]) ∧
    Marked cut.branch (cut.beforeWord ++ [.idle,.push cut.branch]) ∧
    FanNativeWires.route .lam f.positiveId f.negativeId f.before.nextId (.port f.positiveId 2) =
      some (.port (f.before.nextId+3) 0) :=
  NativeLamFrontierComposition.splice_marked closed pre fire act cut.prefixPath cut.branch
    (PassiveReadNormal.mate_wire cut.mate) marked

/-- Exact request-stack restoration on the supported first-contact block.
This concerns the selected actual retained key, not every ambient stack. -/
theorem Cut.restored_head (cut : Cut r f p owners word z)
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (marked : Marked cut.branch (cut.beforeWord ++ [.push cut.branch]))
    (initial : p.cursor.2 (labelKey r f.negativeId .dupNeg) = cut.branch::tail) :
    (push (labelKey r f.negativeId .dupNeg) cut.branch cut.point.cursor.2)
      (labelKey r f.negativeId .dupNeg) = cut.branch::tail :=
  NativeLamFrontierComposition.restored_head closed pre fire act cut.prefixPath cut.branch
    (PassiveReadNormal.mate_wire cut.mate) cut.away marked initial

end S8S10.PortOrigin.NativeLamRequestCut
