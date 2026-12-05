import S8S10.PublicOriginalForkCommGate

namespace S8S10.PortOrigin.PublicCopiedSplitterGate
open FrozenSocketOrigins (Origin Object birth locate)
open GroupedRequestOrigins (Request route)
open SocketCausality (extract)
open ResidualRequests (Descriptor history advance born)
variable {id : Nat}

private theorem lookup_mem {ns : List (Nat × Tag)} (h : ns.lookup i = some a) : (i,a) ∈ ns := by
  induction ns with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨j,b⟩ := x
    by_cases eq : i = j
    · subst j; simp only [List.lookup_cons,beq_self_eq_true,Option.some.injEq] at h
      subst b; exact .head _
    · have tail : xs.lookup i = some a := by simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using h
      exact .tail _ (ih tail)

/-- Exhaust only the finite native RHS table, including its actual wires.
A negative copied-object output is necessarily a COMM row 0 or 1. -/
private theorem copy_table (a b : Tag) (bit : Bool) :
    (nativeRhs bit a b).all (fun rhs => rhs.nodes.all (fun (slot,tag) =>
      tag != .dupNeg || (route rhs (a == .dupPos) (if a == .dupPos then b else a) slot).all
        (fun | .copy side => a == .dupPos && b == .dupNeg && !bit && slot == side.toNat
             | .front _ _ => true))) = true := by
  cases a <;> cases b <;> cases bit <;> decide +kernel

theorem negative_copy_route (patch : nativeRhs bit a b = some rhs)
    (node : rhs.nodes.lookup slot = some .dupNeg)
    (routing : route rhs (a == .dupPos) (if a == .dupPos then b else a) slot = some (.copy side)) :
    a = .dupPos ∧ b = .dupNeg ∧ bit = false ∧ slot = side.toNat := by
  have all := copy_table a b bit
  rw [patch] at all
  have test := List.all_eq_true.mp all (slot,.dupNeg) (lookup_mem node)
  change (route rhs (a == .dupPos) (if a == .dupPos then b else a) slot).all
    (fun | .copy side => a == .dupPos && b == .dupNeg && !bit && slot == side.toNat
         | .front _ _ => true) = true at test
  rw [routing] at test
  simpa only [Option.all_some,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',and_assoc] using test

/-- Invert the original report's birth function, not a replacement decoder.
This recovers the negative parent and exact native row from a copied splitter. -/
theorem splitter_birth (patch : nativeRhs bit a b = some rhs)
    (node : rhs.nodes.lookup slot = some .dupNeg)
    (found : birth (actionOf a b bit) slot l r = some (.object (.splitter child))) :
    a = .dupPos ∧ b = .dupNeg ∧ bit = false ∧
      ∃ (side : Bool) (parent : Request), slot = side.toNat ∧ r = .object (.splitter parent) := by
  unfold birth at found
  dsimp only at found
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨q,_,found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> try contradiction
  rename_i obj passive
  obtain ⟨patch',native,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨way,routing,found⟩ := Option.bind_eq_some_iff.mp found
  cases way with
  | front => cases found
  | copy side =>
    obtain ⟨_,_,output⟩ := Option.bind_eq_some_iff.mp found
    have rule : nativeRhs bit a b = some patch' := by
      by_cases both : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := both; exact native
      · have nh : nativeRhs false a b = some patch' := by
          simpa [actionOf,show (a == .dupPos && b == .dupNeg) = false by simp_all] using native
        cases bit with
        | false => exact nh
        | true => exact (oracle_irrelevant_off_fans a b both).symm.trans nh
    have eq := Option.some.inj (patch.symm.trans rule)
    subst patch'
    obtain ⟨rfl,rfl,rfl,slotEq⟩ := negative_copy_route patch node routing
    have copied : obj.copied q side = .splitter child := Origin.object.inj (Option.some.inj output)
    have original : ∃ parent, obj = .splitter parent := by
      cases obj with
      | node => cases copied
      | splitter parent => exact ⟨parent,rfl⟩
    obtain ⟨parent,rfl⟩ := original
    exact ⟨rfl,rfl,rfl,side,parent,slotEq,by
      simpa only [actionOf,beq_self_eq_true,if_true] using passive⟩

private theorem action_rhs (a b : Tag) (bit : Bool) :
    nativeRhs ((actionOf a b bit).pairing.getD false) a b = nativeRhs bit a b := by
  by_cases both : a = .dupPos ∧ b = .dupNeg
  · obtain ⟨rfl,rfl⟩ := both; rfl
  · have off : (a == .dupPos && b == .dupNeg) = false := by simp_all
    simp only [actionOf,off,Bool.false_eq_true,if_false,Option.getD_none]
    cases bit with
    | false => rfl
    | true => exact oracle_irrelevant_off_fans a b both

/-- Actual logs carry native actions, rather than arbitrary malformed
Action values such as a fan/fan pair with no pairing field. -/
def NativeLog (fs : List Frame) : Prop :=
  ∀ f ∈ fs, ∃ a b bit, f.action = actionOf a b bit

private theorem log_step (fire : RefFire o r f u) (old : NativeLog r.past) : NativeLog u.past := by
  cases fire with
  | @fire i j a b rhs active patch =>
    intro frame mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact ⟨a,b,_,rfl⟩
    · exact old frame earlier

private theorem log_along (pre : Schedule.Steps (RefStep o) n r u) : NativeLog r.past → NativeLog u.past := by
  induction pre with
  | nil => exact id
  | cons first _ ih => exact fun old => ih (log_step first.choose_spec old)

theorem compiled_log (pre : Schedule.Steps (RefStep o) n (refInit A t) r) : NativeLog r.past :=
  log_along pre (by intro _ h; cases h)

/-- The exact original splitter decoder entails non-frontness in the
actual residual history, through arbitrarily many retained frames and
copied COMM rows. No equality of origin words and folded ForkKeys is used. -/
theorem splitter_history (shaped : NativeLog fs)
    (saved : extract g fs id .dupNeg = some tree)
    (located : locate g tree = some (.object (.splitter q)))
    (request : history base fs id = some d) : d.front = false := by
  induction fs generalizing id tree q d with
  | nil =>
    obtain ⟨initial,_,eq⟩ := Option.map_eq_some_iff.mp request
    cases eq
    rfl
  | cons f fs ih =>
    have older : NativeLog fs := fun a h => shaped a (.tail _ h)
    by_cases old : id < f.before.nextId
    · obtain ⟨away,prior⟩ := SocketCausality.old_input old saved
      apply ih older prior located
      simpa only [history,advance,if_pos old,if_neg (not_or_intro away.1 away.2)] using request
    · obtain ⟨rhs,p,n,native,node,hp,hn,treeEq⟩ := SocketCausality.born old saved
      subst tree
      obtain ⟨pos,atPos,rest⟩ := Option.bind_eq_some_iff.mp located
      obtain ⟨neg,atNeg,found⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨a,b,bit,act⟩ := shaped f (.head _)
      have patch : nativeRhs bit a b = some rhs := by
        change nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative = some rhs at native
        rw [act] at native
        change nativeRhs ((actionOf a b bit).pairing.getD false) a b = some rhs at native
        rw [action_rhs] at native
        exact native
      rw [act] at found hp hn
      obtain ⟨rfl,rfl,rfl,side,parent,slot,parentEq⟩ := splitter_birth patch node found
      have pair : f.action.pairing = some false := by rw [act]; rfl
      simp only [history,advance,if_neg old,pair] at request
      obtain ⟨outer,left,rest⟩ := Option.bind_eq_some_iff.mp request
      obtain ⟨inner,right,newborn⟩ := Option.bind_eq_some_iff.mp rest
      have nonfront := ih older hn (atNeg.trans (congrArg some parentEq)) right
      rw [slot] at newborn
      have same : d = outer.copied inner side := by
        cases side <;> exact (Option.some.inj newborn).symm
      rw [same]
      simp [Descriptor.copied,nonfront]

/-- Apply the source-decoder/history bridge to the actual retained
negative resident after a closed compiled prefix. -/
theorem negative_nonfront (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (live : (id,Tag.dupNeg) ∈ r.net.nodes)
    (saved : SocketCausality.atNode r id .dupNeg = some tree)
    (located : locate r.initialNet tree = some (.object (.splitter q))) :
    (ResidualRequests.requestAt r id).map (·.front) = some false := by
  obtain ⟨_,_,d,_,_,request,_⟩ := NativeRetainedFanNames.resident closed pre live (.inr rfl)
  have nonfront := splitter_history (compiled_log pre) saved located request
  rw [request,Option.map_some,nonfront]

/-- The class cannot accidentally include a front=true output. This
exclusion refers to the real retained request, not an independent flag. -/
theorem front_not_splitter (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (live : (id,Tag.dupNeg) ∈ r.net.nodes)
    (saved : SocketCausality.atNode r id .dupNeg = some tree)
    (front : (ResidualRequests.requestAt r id).map (·.front) = some true) :
    locate r.initialNet tree ≠ some (.object (.splitter q)) := by
  intro located
  rw [negative_nonfront closed pre live saved located] at front
  cases front

/-- Original birth-window decoding already provides the needed negative
origin. It need not be an input producer and no new decoder is substituted. -/
theorem birth_negative (decoded : BinderSocketBirth.decode t g k = some pins) :
    ∃ q, locate g k.2 = some (.object (.splitter q)) := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨neg,atNeg,h⟩ := Option.bind_eq_some_iff.mp h
  cases neg with
  | front => cases h
  | object obj => cases obj with
    | node => cases h
    | splitter q => exact ⟨q,atNeg⟩

open SourceTableSemantics (Fires)
open PublicOriginalForkCommGate (reader)

/-- Source crossing plus the unchanged copied-splitter origin supplies
Gate at an actual public contact, with no input-only producer restriction. -/
theorem gate (closed : t.Closed)
    (pre : Schedule.Trace (Fires reader t) fs (refInit A t) r)
    (edge : Fires reader t r f u)
    (positive : f.action.positive = .dupPos) (negative : f.action.negative = .dupNeg)
    (named : ProducerBindingTransport.key r f.positiveId f.negativeId = some k)
    (located : locate r.initialNet k.2 = some (.object (.splitter q)))
    (cross : PositiveReportSupport.OffDiagonal GeneralPortReference.raw t r.initialNet k) :
    NativeFanPublicTrace.Gate r f := by
  obtain ⟨o,prior,fire⟩ := NativeFanPublicTrace.replay_edge pre edge
  have live : (f.negativeId,Tag.dupNeg) ∈ r.net.nodes := by
    have h : (f.negativeId,f.action.negative) ∈ r.net.nodes := by cases fire; exact ‹ActiveAt _ _ _ _ _ _›.2.2.1
    simpa only [negative] using h
  exact NativeFanPublicTrace.gate_comm_nonfront
    (PublicOriginalForkCommGate.comm_of_raw_cross edge positive negative named cross)
    (negative_nonfront closed prior.steps live (ProducerBindingTransport.key_iff.mp named).2 located)

/-- Entire source-birth class, including any number of actual copied rows.
Permission still uses the original raw union and confirmation; actual finite
root reads may inspect the retiring fans and start with any fan context. -/
theorem birth_root_equiv (closed : t.Closed)
    (pre : Schedule.Trace (Fires reader t) fs (refInit A t) r)
    (edge : Fires reader t r f u)
    (positive : f.action.positive = .dupPos) (negative : f.action.negative = .dupNeg)
    (named : ProducerBindingTransport.key r f.positiveId f.negativeId = some k)
    (birth : BinderSocketBirth.computed t r.initialNet k xs rows)
    (select : BindingChoice.select rows = some false)
    (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    NativeCommReachableRoot.Reads r ctx term ↔ NativeCommReachableRoot.Reads u ctx term := by
  have cross := PositiveReportSupport.comm_off ⟨xs,rows,PublicOriginalForkCommGate.birth_raw birth,select⟩
  obtain ⟨_,pins,_,_,_,decoded,_⟩ := birth
  obtain ⟨q,located⟩ := birth_negative decoded
  exact NativeFanPublicTrace.root_equiv_step closed pre
    ⟨edge,gate closed pre edge positive negative named located cross⟩ ctx

end S8S10.PortOrigin.PublicCopiedSplitterGate
