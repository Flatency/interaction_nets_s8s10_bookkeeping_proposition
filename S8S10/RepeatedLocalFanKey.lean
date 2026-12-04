import S8S10.RepeatedNextOriginTable
import S8S10.AmbientAddressRead
import S8S10.IdentityOperandCells

namespace S8S10.PortOrigin.RepeatedLocalFanKey

open GroupedRequestMachine (Record Node)
open RepeatedTrace (initial)
open RepeatedSource (source)
open RepeatedAllScheduleContacts (donor producer)
open HistoryOracle (LiveFan)
open FrontCopyFanHistory (compareRequests)
open SocketCausality (atNode)
open RepeatedNewbornPin (outputUse)
open Schedule (Steps Trace)

/-- Records carried by the two principals, plus the side of the positive
    fan's producing COMM when it is one of the two positive outputs. -/
structure Key where
  positive : Record
  negative : Record
  output : Option Bool
  deriving DecidableEq

def here (r : RefState) (p n : Nat) : Key :=
  ⟨FrontCopyReplay.records r p .dupPos, FrontCopyReplay.records r n .dupNeg,
    (atNode r p .dupPos).bind outputUse⟩

def sample (i : Fin 6) : Key := here (donor i).state (donor i).positive (donor i).negative

def index (catalog : Fin 6 → Key) (v : Key) : Option (Fin 6) :=
  (List.finRange 6).find? fun i => catalog i == v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_self : ∀ i, index sample (sample i) = some i := by decide +kernel

/- The two newborns have indistinguishable local record pairs and different
    positive producer outputs. Their source variable occurrences differ. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem newborn_collision : (sample 1).positive = (sample 2).positive ∧
    (sample 1).negative = (sample 2).negative ∧
    (sample 1).output = some true ∧ (sample 2).output = some false ∧
    (RepeatedNextOriginTable.newbornWire true false).1 ≠
      (RepeatedNextOriginTable.newbornWire false false).1 := by decide +kernel

theorem key_of_producer (pre : Steps (RefStep compareRequests) k initial r)
    (h : ProducerBindingTransport.key r p n = some (producer i)) : here r p n = sample i := by
  obtain ⟨_,other⟩ := RepeatedAllScheduleContacts.donor_reached i
  have base := (RefState.initialNet_steps pre).trans (RefState.initialNet_steps other).symm
  obtain ⟨px,nx⟩ := ProducerBindingTransport.key_iff.mp h
  obtain ⟨py,ny⟩ := ProducerBindingTransport.key_iff.mp (RepeatedAllScheduleContacts.named_at i)
  simp only [sample,here,SocketCausality.records px,SocketCausality.records nx,
    SocketCausality.records py,SocketCausality.records ny,FrontCopySeed.seed_congr base,base,px,py]

theorem total (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n) :
    ∃ i, here r p n = sample i ∧ index sample (here r p n) = some i := by
  obtain ⟨i,h,_⟩ := RepeatedAllScheduleContacts.live_class pre live
  exact ⟨i,key_of_producer pre h,(congrArg (index sample) (key_of_producer pre h)).trans (sample_self i)⟩

theorem index_iff (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n) :
    index sample (here r p n) = some i ↔ ProducerBindingTransport.key r p n = some (producer i) := by
  constructor
  · intro h
    obtain ⟨j,hj,_⟩ := RepeatedAllScheduleContacts.live_class pre live
    rw [key_of_producer pre hj,sample_self] at h
    cases h
    exact hj
  · intro h
    rw [key_of_producer pre h,sample_self]

/-- For the repeated program, equality of the compact keys transports every
    legal source script together with its exact four lists of marked bindings. -/
theorem read_iff (ok : SourceTableSemantics.Compatible R)
    (pre : Steps (RefStep compareRequests) k initial r) (live : LiveFan r p n)
    (other : Steps (RefStep compareRequests) j initial u) (next : LiveFan u a b)
    (same : here r p n = here u a b) :
    R source r p n xs rows ↔ R source u a b xs rows := by
  obtain ⟨i,_,hit⟩ := total pre live
  have hit' := same ▸ hit
  obtain ⟨px,nx⟩ := ProducerBindingTransport.key_iff.mp ((index_iff pre live).mp hit)
  obtain ⟨py,ny⟩ := ProducerBindingTransport.key_iff.mp ((index_iff other next).mp hit')
  have pos := px.trans py.symm
  have neg := nx.trans ny.symm
  exact ⟨ok.transport RepeatedCoverageFrontier.closed pre other live next pos neg,
    ok.transport RepeatedCoverageFrontier.closed other pre next live pos.symm neg.symm⟩

def rename (f : Source.Addr → Source.Addr) (v : Key) : Key :=
  ⟨FrontCopyAddressMap.record f v.positive,FrontCopyAddressMap.record f v.negative,v.output⟩

theorem rename_inj (inj : Function.Injective f) : Function.Injective (rename f) := by
  rintro ⟨p,n,s⟩ ⟨q,m,t⟩ h
  obtain ⟨hp,hn,hs⟩ := Key.mk.inj h
  exact Key.mk.injEq .. |>.mpr ⟨FrontCopyAddressMap.record_inj inj hp,FrontCopyAddressMap.record_inj inj hn,hs⟩

theorem index_rename (inj : Function.Injective f) (catalog : Fin 6 → Key) (v : Key) :
    index (rename f ∘ catalog) (rename f v) = index catalog v := by
  have eq (i : Fin 6) : (rename f (catalog i) == rename f v) = (catalog i == v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,(rename_inj inj).eq_iff]
  simp only [index,Function.comp_apply,eq]

/-- The first two fields are carried by the physical active pair. Renaming
    both records commutes with recognition even when the stored histories
    include nested copies. -/
theorem physical_pair (f : Source.Addr → Source.Addr) (live : LiveFan r p n) :
    let v := rename f (here r p n)
    ActiveAt (cellSignature Record Empty)
      ((FrontCopyReplay.decode r).mapLabels (FrontCopyAddressMap.node f)) p n
      (.core .dupPos v.positive) (.core .dupNeg v.negative) := by
  apply FrontCopyAddressReplay.forward_active (a := .core .dupPos (here r p n).positive)
    (b := .core .dupNeg (here r p n).negative) f
  exact ⟨live.1,List.mem_map.mpr ⟨(p,.dupPos),live.2.1,rfl⟩,
    List.mem_map.mpr ⟨(n,.dupNeg),live.2.2.1,rfl⟩,rfl,rfl,live.2.2.2.2.2⟩

/-- Recover the source observation and transport it to the canonical
    contact recognized by the compact key. Its variable and binder marks
    come from a legal source history. -/
theorem observed (path : Trace (RefFire compareRequests) fs initial r)
    (comm : ∃ f ∈ fs, f.action.pairing = some false) (live : LiveFan r p n) :
    ∃ i xs wire, index sample (here r p n) = some i ∧
      RepeatedNextOriginTable.Origin r p n xs wire ∧
      ExtendedSourceMachine.Read source r p n xs (RepeatedNextOriginTable.rows wire) ∧
      ExtendedSourceMachine.Read source (donor i).state (donor i).positive (donor i).negative
        xs (RepeatedNextOriginTable.rows wire) ∧
      (wire false).2 ≠ (wire true).2 ∧
      (∀ use, (here r p n).output = some use → ∀ side, wire side = RepeatedNextOriginTable.newbornWire use side) ∧
      BindingChoice.select (RepeatedNextOriginTable.rows wire) = some true := by
  obtain ⟨i,same,found⟩ := total path.steps live
  obtain ⟨_,before⟩ := RepeatedAllScheduleContacts.donor_reached i
  obtain ⟨xs,wire,origin,read,distinct,arms,pick⟩ := RepeatedNextOriginTable.recover path comm live
  exact ⟨i,xs,wire,found,origin,read,
    (read_iff ExtendedSourceMachine.compatible path.steps live before
      (RepeatedAllScheduleContacts.donor_live i) same).mp read,distinct,arms,pick⟩

/-- Relabel all source marks, including every intervening copy in order. -/
def mark (f : Source.Addr → Source.Addr) (m : Development.Mark) : Development.Mark :=
  ⟨f m.origin,m.copies.map f⟩

abbrev wireImage (f : Source.Addr → Source.Addr) := IdentityOperandCells.mapPair (mark f)

abbrev cellImage (f : Source.Addr → Source.Addr) := IdentityOperandCells.mapCells (mark f)

theorem rows_image (f : Source.Addr → Source.Addr) (wire : Bool → RepeatedNextOriginTable.Wire) :
    cellImage f (RepeatedNextOriginTable.rows wire) = RepeatedNextOriginTable.rows (wireImage f ∘ wire) := by
  funext i j
  by_cases eq : i = j <;> simp [RepeatedNextOriginTable.rows,cellImage,IdentityOperandCells.mapCells,eq]

theorem select_image (f : Source.Addr → Source.Addr) (q : FanJointWitness.Cells) :
    BindingChoice.select (cellImage f q) = BindingChoice.select q :=
  IdentityOperandCells.select_mapCells ..

/-- The absence of a positive COMM output, after the original crossing,
    recovers the enclosing lambda copy and its source request. -/
theorem identity_of_no_output (path : Trace (RefFire compareRequests) fs initial r)
    (comm : ∃ f ∈ fs, f.action.pairing = some false) (live : LiveFan r p n)
    (noneHere : (here r p n).output = none) :
    ∃ d obj req, atNode r p .dupPos = some (DynamicBinderAncestry.lamOut 2 obj req) ∧
      atNode r n .dupNeg = some (DynamicBinderAncestry.lamOut 3 obj req) ∧
      GeneralIdentityBindings.describe r.initialNet obj req = some d := by
  obtain ⟨_,_,origin,_⟩ := RepeatedNextOriginTable.recover path comm live
  cases origin with
  | newborn use pin found => exact Option.noConfusion (noneHere.symm.trans pin)
  | identity d obj req px nx found legal w fired =>
    exact ⟨d,(GeneralIdentityBindings.locate_iff.mp found).2⟩

/-- Relabeling the marks on a source residual commutes with actually
    looking up its variable and its lexical binder. The argument of this
    lookup is a path in the current term, not a source mark. -/
theorem source_wire (f : Source.Addr → Source.Addr) (s : Development.Marked) (p : Source.Addr) :
    IdentityOperandCells.wire (IdentityOperandMarks.mapMarks (mark f) s) p =
      (IdentityOperandCells.wire s p).map (wireImage f) := by
  have erase (u : Development.Marked) : (IdentityOperandMarks.mapMarks (mark f) u).erase = u.erase := by
    induction u <;> simp_all [IdentityOperandMarks.mapMarks,Development.Marked.erase]
  have lookup (u : Development.Marked) (q : Source.Addr) :
      RepeatedSource.markAt (IdentityOperandMarks.mapMarks (mark f) u) q =
        (RepeatedSource.markAt u q).map (mark f) := by
    induction u generalizing q with
    | var => cases q with | nil => rfl | cons d _ => cases d <;> rfl
    | lam _ b ih => cases q with | nil => rfl | cons d _ => cases d <;> first | rfl | exact ih _
    | app _ g a hg ha => cases q with | nil => rfl | cons d _ => cases d <;> first | rfl | exact hg _ | exact ha _
  simp only [IdentityOperandCells.wire,erase,lookup]
  cases bound : Source.binderAt s.erase p with
  | none => rfl
  | some b =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases RepeatedSource.markAt s p <;> cases RepeatedSource.markAt s b <;> rfl

theorem source_rows (f : Source.Addr → Source.Addr) (s : Development.Marked) (ps : IdentityOperandCells.Candidates) :
    IdentityOperandCells.read (IdentityOperandMarks.mapMarks (mark f) s) ps =
      cellImage f (IdentityOperandCells.read s ps) := by
  have one (vs : List Source.Addr) :
      IdentityOperandCells.cell (IdentityOperandMarks.mapMarks (mark f) s) vs =
        (IdentityOperandCells.cell s vs).map (List.map (wireImage f)) := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      unfold IdentityOperandCells.cell at *
      simp only [List.mapM_cons,source_wire,ih]
      cases IdentityOperandCells.wire s v <;> cases List.mapM (IdentityOperandCells.wire s) vs <;> rfl
  exact funext fun i => funext fun j => one (ps i j)

/-- Six contact checks suffice for the public coverage obligation on the
    repeated program, even for a different compatible source reader. -/
theorem covered_of_samples (ok : SourceTableSemantics.Compatible R)
    (checked : ∀ i, ∃ bit, SourceTableSemantics.Justifies R source
      (donor i).state (donor i).positive (donor i).negative bit) :
    SourceTableReference.Covered R RepeatedTrace.placement source := by
  intro fs r p n path live
  have pre := ((SourceTableSemantics.explained_iff ok RepeatedCoverageFrontier.closed (.nil (s := initial))).mp path).1.steps
  obtain ⟨i,same,_⟩ := total pre live
  obtain ⟨_,other⟩ := RepeatedAllScheduleContacts.donor_reached i
  obtain ⟨bit,xs,rows,read,pick⟩ := checked i
  exact ⟨bit,xs,rows,
    (read_iff ok pre live other (RepeatedAllScheduleContacts.donor_live i) same).mpr read,pick⟩

end S8S10.PortOrigin.RepeatedLocalFanKey
