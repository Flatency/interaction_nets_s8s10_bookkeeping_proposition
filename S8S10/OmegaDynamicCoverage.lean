import S8S10.OmegaDynamicSource
import S8S10.DynamicBinderAncestry

namespace S8S10.PortOrigin.OmegaDynamicCoverage

open ReferenceExamples (omega)
open DynamicBinderRecords (Describes Single described_copy unpack unpack_eq)
open SocketCausality (Tree atNode physical)
open OmegaDynamicSource (Parents call parents spread crossFork arm)
open GroupedRequestOrigins (Request History)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps)

open DynamicBinderAncestry (Derives)

def generation (A : Placement) (k : Nat) :=
  let g := compileRoot A ReferenceExamples.omega
  let c := call k
  let p := parents k
  Derives g p.request (.fork c.fn.ports) ∧ Derives g p.object (.object c.arg.ports.owner) ∧
    Derives g p.inner (.fork c.arg.ports)

theorem generated (A : Placement) (k : Nat) : generation A k := by
  induction k with
  | zero =>
    unfold generation
    refine ⟨.fork ?_ ?_,.lam _,.fork ?_ ?_⟩ <;> rw [OmegaSocketCoverage.input_eq A] <;>
      generalize A [] = a <;> generalize A [.fn,.body] = f <;> generalize A [.arg,.body] = x <;>
      cases a <;> cases f <;> cases x <;> decide +kernel
  | succ k ih =>
    obtain ⟨req,obj,inner⟩ := ih
    have pos := Derives.binder obj false req
    exact ⟨.copyFork pos false inner false,.copyLam obj false req true,.copyFork pos false inner true⟩

/-- A canonical producer depth can be read from the negative parent's
    ancestry alone. Equality of both trees subsequently validates it. -/
def depth : Tree → Nat
  | .input _ => 0
  | .output _ _ _ n => depth n + 1

theorem depth_inner (k : Nat) : depth (parents k).inner = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private instance (r : RefState) (p n : Nat) : Decidable (HistoryOracle.LiveFan r p n) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

def locate (r : RefState) (p n : Nat) : Option Nat := do
  guard (r.source? == some omega && decide (HistoryOracle.LiveFan r p n))
  let x ← atNode r p .dupPos
  let y ← atNode r n .dupNeg
  let k := depth y
  guard (x == spread (parents k) 2 && y == (parents k).inner)
  return k

theorem locate_iff : locate r p n = some k ↔
    r.source? = some omega ∧ HistoryOracle.LiveFan r p n ∧
    atNode r p .dupPos = some (spread (parents k) 2) ∧ atNode r n .dupNeg = some (parents k).inner := by
  constructor
  · intro hit
    simp only [locate,guard] at hit
    split at hit <;> try contradiction
    obtain ⟨src,live⟩ := Bool.and_eq_true_iff.mp (by assumption :
      (r.source? == some omega && decide (HistoryOracle.LiveFan r p n)) = true)
    change (atNode r p .dupPos >>= _) = _ at hit
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest <;> try contradiction
    cases rest
    obtain ⟨px,ny⟩ := Bool.and_eq_true_iff.mp (by assumption :
      (x == spread (parents (depth y)) 2 && y == (parents (depth y)).inner) = true)
    exact ⟨beq_iff_eq.mp src,of_decide_eq_true live,hx.trans (congrArg some (beq_iff_eq.mp px)),
      hy.trans (congrArg some (beq_iff_eq.mp ny))⟩
  · rintro ⟨src,live,hx,hy⟩
    simp [locate,src,live,hx,hy,depth_inner,guard]

def table (r : RefState) (p n k : Nat) (i j : Bool) := do
  let t ← r.source?
  let s ← FiniteSourceHistory.run (FiniteSourceHistory.initial t) (List.replicate k [])
  let x ← atNode r p .dupPos
  let y ← atNode r n .dupNeg
  DynamicBinderPorts.observe r.initialNet s [] [] x y i j

def query (r : RefState) (p n : Nat) : Option Bool := do
  let k ← locate r p n
  BindingChoice.select (table r p n k)

private structure Phase where
  fn : Request
  arg : Request

private def initialRequest (a : Source.Addr) : Request :=
  ⟨.source a,a ++ [.body,.arg],⟨[a ++ [.body,.fn]],[a ++ [.body,.arg]]⟩⟩

private def phase : Nat → Phase
  | 0 => ⟨initialRequest [.fn],initialRequest [.arg]⟩
  | k+1 =>
    let q := phase k
    ⟨{q.arg with owner := q.fn.through false q.arg.owner},{q.arg with owner := q.fn.through true q.arg.owner}⟩

private theorem different_uses (k : Nat) :
    (phase k).fn.uses.first ≠ (phase k).fn.uses.second ∧ (phase k).arg.uses.first ≠ (phase k).arg.uses.second := by
  induction k with
  | zero => decide
  | succ k ih => exact ⟨ih.2,ih.2⟩

private theorem different_owners (k : Nat) : (phase k).fn.owner ≠ (phase k).arg.owner := by
  cases k with
  | zero => decide
  | succ k =>
    intro eq
    exact (different_uses k).1 (History.copy.inj eq).2.1

private def Represents (read : Tree → GroupedRequestMachine.Record) (k : Nat) : Prop :=
  read (parents k).request = some (.fork (phase k).fn) ∧
  read (parents k).object = some (.syntax (phase k).arg.owner) ∧
  read (parents k).inner = some (.fork (phase k).arg)

private theorem seed (A : Placement) :
    let r := refInit A omega
    Represents (physical r.initialNet (FrontCopySeed.seed r)) 0 := by
  dsimp only
  have graph := OmegaSocketCoverage.input_eq A
  have same : (refInit A omega).initialNet = _ := graph
  rw [FrontCopySeed.seed_congr (s := ⟨_,[]⟩) same,same]
  generalize A [] = a
  generalize A [.fn,.body] = f
  generalize A [.arg,.body] = x
  unfold Represents
  cases a <;> cases f <;> cases x <;> decide +kernel

private theorem represented (A : Placement) (k : Nat) :
    let r := refInit A omega
    Represents (physical r.initialNet (FrontCopySeed.seed r)) k := by
  induction k with
  | zero => exact seed A
  | succ k ih =>
    rcases ih with ⟨req,obj,inner⟩
    refine ⟨?_,?_,?_⟩ <;> simp only [parents,Parents.next,crossFork,spread,physical,req,obj,inner] <;> rfl

private theorem describes (k : Nat) :
    Describes (phase k).fn (call k).fn.ports ∧ Describes (phase k).arg (call k).arg.ports ∧ Single (phase k).arg.owner := by
  induction k with
  | zero => exact ⟨⟨rfl,fun b => by cases b <;> rfl,fun b => by cases b <;> rfl⟩,
      ⟨rfl,fun b => by cases b <;> rfl,fun b => by cases b <;> rfl⟩,trivial⟩
  | succ k ih =>
    exact ⟨described_copy ih.1 ih.2.1 ih.2.2 false,described_copy ih.1 ih.2.1 ih.2.2 true,
      by change ((phase k).fn.uses.get true).length = 1; rw [ih.1.origins]; rfl⟩

abbrev physicalPorts := DynamicBinderRecords.physicalPorts

theorem native_ports (ct : t.Closed) (pre : Steps (RefStep o) l (refInit A t) r) (hit : locate r p n = some k) :
    physicalPorts (FrontCopyReplay.decode r) p n = some ((call k).arg.ports.owner,(call k).fn.ports,(call k).arg.ports) := by
  obtain ⟨src,live,hx,hy⟩ := locate_iff.mp hit
  obtain rfl := Option.some.inj ((RefState.source_of_steps ct pre).symm.trans src)
  have same : r.initialNet = (refInit A omega).initialNet := RefState.initialNet_of_steps pre
  obtain ⟨req,obj,inner⟩ := represented A k
  unfold physicalPorts DynamicBinderRecords.physicalPorts
  rw [ForkChainPhysical.lookup_node ct pre live.2.1,ForkChainPhysical.lookup_node ct pre live.2.2.1,
    SocketCausality.records hx,SocketCausality.records hy,FrontCopySeed.seed_congr same,same,inner]
  simp only [spread,physical,req,obj]
  change (match (phase k).arg.owner.marks with
    | [v] => do pure (v,← unpack (phase k).fn,← unpack (phase k).arg)
    | _ => none) = _
  rw [(describes k).2.1.marks,unpack_eq (describes k).1,unpack_eq (describes k).2.1]
  rfl

theorem observed (ct : t.Closed) (pre : Steps (RefStep o) l (refInit A t) r) (hit : locate r p n = some k) :
    (∀ i j, table r p n k i j = some [(arm i,arm j)]) ∧
    (∀ d, PreservesBinding (BindingChoice.binding (table r p n k)) d ↔ d = false) ∧
    query r p n = some false ∧ compareRequests r p n = false := by
  obtain ⟨src,live,hx,hy⟩ := locate_iff.mp hit
  obtain rfl := Option.some.inj ((RefState.source_of_steps ct pre).symm.trans src)
  have graph := RefState.initialNet_of_steps pre
  have read : table r p n k = OmegaDynamicSource.cells A k := by
    funext i j
    simp [table,src,hx,hy,OmegaDynamicSource.source_history,graph,OmegaDynamicSource.cells]
  have choice := read ▸ OmegaDynamicSource.choice A k
  refine ⟨fun i j => read ▸ (OmegaDynamicSource.four A k i j).1,((BindingChoice.select_eq_some_iff ..).mp choice).2,
    by simp [query,hit,choice],?_⟩
  have same : r.initialNet = (refInit A omega).initialNet := graph
  obtain ⟨req,obj,inner⟩ := represented A k
  rw [FrontCopyFanHistory.compare_eq ct pre live,FrontCopyReplay.oracle,SocketCausality.records hx,SocketCausality.records hy,
    FrontCopySeed.seed_congr same,same,inner]
  simp only [spread,physical,req,obj]
  change (((phase k).fn.owner == (phase k).arg.owner) && _) = false
  simp [different_owners]

theorem cross (ct : t.Closed) (pre : Steps (RefStep compareRequests) l (refInit A t) r) (hit : locate r p n = some k) :
    NestedSpreadReplay.Crosses r p n false (fun fallback u i j => (query u i j).getD (fallback u i j)) := by
  obtain ⟨_,_,source,phys⟩ := observed ct pre hit
  exact NestedSpreadReplay.cross_of_answer ct pre (locate_iff.mp hit).2.1 phys (fun _ => by simp [source])

end S8S10.PortOrigin.OmegaDynamicCoverage
