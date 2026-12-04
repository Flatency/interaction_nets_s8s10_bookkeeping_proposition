import S8S10.OnePrincipalCorrespondence
import S8S10.SourceTableSearch
import S8S10.SourceTableQuietPrefix

namespace S8S10.PortOrigin.SourceTablePin

open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)
open SourceTableSemantics (Reader Compatible Fires)
open OnePrincipalCorrespondence (fanPrincipal)
open HistoryOracle (LiveFan)
open TraceSourceJoin (contacts)

/-- A reusable source observation names just one principal. The table
    contains actual ordered marks, and stores no proposed patch. -/
structure Window where
  side : Polarity
  producer : SocketCausality.Tree
  script : List Source.Addr
  rows : FanJointWitness.Cells

def Window.matches (w : Window) (r : RefState) (p n : Nat) :=
  fanPrincipal w.side r p n = some w.producer

/-- The witness may be prepared on a different finite schedule, or on
    the current schedule. No terminal or source normal form is needed. -/
def Window.Supported (w : Window) (R : Reader) (A : Placement) (t : Term) : Prop :=
  ∃ k r p n, Steps (RefStep compareRequests) k (refInit A t) r ∧ LiveFan r p n ∧
    w.matches r p n ∧ R t r p n w.script w.rows ∧ (BindingChoice.select w.rows).isSome = true

theorem Window.read (w : Window) (ok : Compatible R) (ct : t.Closed)
    (donor : w.Supported R A t) (pre : Steps (RefStep compareRequests) j (refInit A t) u)
    (live : LiveFan u a b) (pin : w.matches u a b) :
    R t u a b w.script w.rows ∧ BindingChoice.select w.rows = some (compareRequests u a b) := by
  obtain ⟨_,r,p,n,prior,waiting,named,read,chosen⟩ := donor
  obtain ⟨both,_⟩ := OnePrincipalCorrespondence.waiting ct prior pre waiting live named pin
  have moved := ok.transport ct prior pre waiting live (both .pos) (both .neg) read
  obtain ⟨bit,pick⟩ := Option.isSome_iff_exists.mp chosen
  exact ⟨moved,pick.trans (congrArg some (ok.agrees ct pre moved pick)).symm⟩

/-- At a live pair, bounded search succeeds exactly when one principal
    has a supported source window within budget. The right side does not
    require matching the other principal, the native bit or four rows. -/
theorem lookup_iff (s : SourceTableSearch.Search R) (ok : Compatible R) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) j (refInit A t) r) (live : LiveFan r p n) :
    (s.lookup m r p n).isSome = true ↔
      ∃ w : Window, w.Supported R A t ∧ w.matches r p n ∧ w.script.length ≤ m := by
  constructor
  · intro h
    obtain ⟨bit,pick⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨xs,rows,bound,read,sel⟩ := (s.exact_iff ct pre).mp pick
    obtain ⟨trees,named⟩ := Option.isSome_iff_exists.mp (ok.named ct pre read sel)
    let w : Window := ⟨.pos,trees.1,xs,rows⟩
    have pin : w.matches r p n := (ProducerBindingTransport.key_iff.mp named).1
    exact ⟨w,⟨j,r,p,n,pre,live,pin,read,Option.isSome_iff_exists.mpr ⟨bit,sel⟩⟩,pin,bound⟩
  · rintro ⟨w,supported,pin,bound⟩
    obtain ⟨read,sel⟩ := w.read ok ct supported pre live pin
    exact Option.isSome_iff_exists.mpr ⟨_,(s.exact_iff ct pre).mpr ⟨_,_,bound,read,sel⟩⟩

/-- A pool may contain windows from mutually different donor schedules.
    Each contact in the target interval chooses its own single pin.
    Ordinary frames impose no obligations. -/
def CoveredBy (pool : List Window) (r : RefState) (fs : List Frame) :=
  ∀ c ∈ contacts r.past fs, ∃ w ∈ pool, w.matches c.state c.positive c.negative

theorem replay (ok : Compatible R) (ct : t.Closed)
    (ready : ∀ w ∈ pool, Window.Supported w R A t)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u) (covered : CoveredBy pool r fs) :
    Trace (Fires R t) fs r u ∧ ∀ c ∈ contacts r.past fs, ∀ w ∈ pool,
      w.matches c.state c.positive c.negative →
        R t c.state c.positive c.negative w.script w.rows ∧ BindingChoice.select w.rows = some c.answer := by
  have transfer c (mem : c ∈ contacts r.past fs) w (inPool : w ∈ pool)
      (pin : Window.matches w c.state c.positive c.negative) :
      R t c.state c.positive c.negative w.script w.rows ∧ BindingChoice.select w.rows = some c.answer := by
    obtain ⟨_,here⟩ := TraceSourceJoin.reached pre path c mem
    obtain ⟨live,actual⟩ := TraceContactCommit.realized path c mem
    obtain ⟨read,sel⟩ := w.read ok ct (ready w inPool) here live pin
    exact And.intro read (sel.trans (congrArg some actual))
  refine ⟨SourceTableSemantics.realize path ?_,transfer⟩
  intro c mem
  obtain ⟨w,inPool,pin⟩ := covered c mem
  exact ⟨w.script,w.rows,transfer c mem w inPool pin⟩

end S8S10.PortOrigin.SourceTablePin
