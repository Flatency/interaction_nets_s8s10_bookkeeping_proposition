import S8S10.FanExchangeOccurrence

namespace S8S10.PortOrigin.FanResidualReplay

open FanChainTrace (Event Path Routed fanTag)
open FanPathSquare (Observed Sample sample)
open Lineage (Input Supported history)
open Lineage.Orders (Site)

/-- A selected birth splits the actual schedule into an executed prefix, the
    enabled producer, and the suffix from its immediate post-state. -/
structure ProducerCut (I : Input) (a : RefState) (sites : List Site) (endState : RefState)
    (e : Event) (before after : RefState) : Prop where
  split : ∃ prefixSites site suffixSites, sites = prefixSites ++ site :: suffixSites ∧
    Run I a prefixSites before ∧ Enabled I before site ∧ site.frame I before = e.frame ∧
    site.after I before = after ∧ Run I after suffixSites endState

private theorem cut_run (run : Run I a sites last) (located : last.past = later ++ f :: past)
    (inside : a.past.length ≤ past.length) :
    ∃ before after p site q, before.past = past ∧ sites = p ++ site :: q ∧
      Run I a p before ∧ Enabled I before site ∧ site.frame I before = f ∧
      site.after I before = after ∧ Run I after q last := by
  induction run generalizing later with
  | nil => have len := congrArg List.length located; simp at len; omega
  | @snoc sites r site prev on ih =>
    change site.frame I r :: r.past = _ at located
    cases later with
    | nil =>
      obtain ⟨head,tail⟩ := List.cons.inj located
      exact ⟨r,site.after I r,sites,site,[],tail,rfl,prev,on,head,rfl,.nil⟩
    | cons _ later =>
      obtain ⟨b,u,p,producer,q,old,eq,prefixRun,ena,frame,post,suffixRun⟩ := ih (List.cons.inj located).2
      exact ⟨b,u,p,producer,q ++ [site],old,by simp [eq,List.append_assoc],
        prefixRun,ena,frame,post,.snoc suffixRun on⟩

private theorem routed_patch (route : Routed e) :
    ∃ rhs, nativeRhs (e.frame.action.pairing.getD false) e.frame.action.positive e.frame.action.negative =
      some rhs ∧ (e.route.localId,fanTag e.route.child) ∈ rhs.nodes := by
  cases side : e.route.parent <;> simp only [Routed,side] at route <;>
    obtain ⟨_,_,rhs,sel,mem,_⟩ := route <;> exact ⟨rhs,sel,mem⟩

private theorem birth_info (sup : Supported I a) (reg : FanNativeWires.Regular a.net)
    (slice : ProducerCut I a sites last e before after) (route : Routed e) :
    ∃ rhs, nativeRhs (e.frame.action.pairing.getD false) e.frame.action.positive e.frame.action.negative =
        some rhs ∧
      (history I after.past).lookup e.output.id = Lineage.newborn (history I before.past) e.frame rhs e.route.localId ∧
      after.net.nodes.lookup e.output.id = some (fanTag e.route.child) := by
  obtain ⟨p,site,q,_,pre,on,frame,rfl,_⟩ := slice.split
  obtain ⟨rhs,sel,inside⟩ := routed_patch route
  rw [← frame] at sel ⊢
  have own := (Lineage.actual_patch ..).trans (site.selected on.ready)
  have same : site.rhs I before = rhs := Option.some.inj (own.symm.trans sel)
  have mem : (e.output.id,fanTag e.route.child) ∈ (site.after I before).net.nodes := by
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨_,same.symm ▸ inside,?_⟩
    simp [Event.output,← frame,Site.frame,frameOf]
  refine ⟨rhs,sel,?_,lookup_of_unique (regular_unique (on.regular (pre.regular reg))) mem⟩
  simpa only [Event.output,← frame] using
    Lineage.Square.birth_lookup (site.fire on.ready) (pre.support sup) sel inside

/-- The selected occurrence carries its preceding chain, the actual native
    RHS route, and the parent observations in its own pre-state. -/
structure SampledBirth (I : Input) (a : RefState) (sites : List Site) (last : RefState)
    (start : FanChainTrace.Cell) (earlier : List Event) (e : Event) (row : Sample)
    (before after : RefState) : Prop where
  cut : ProducerCut I a sites last e before after
  path : Path a.past before.past start e.input earlier
  routed : Routed e
  read : sample I before.past e = row

theorem SampledBirth.fire (birth : SampledBirth I a sites last start earlier e row before after) :
    RefFire (Lineage.oracle I) before e.frame after := by
  obtain ⟨_,site,_,_,_,on,frame,post,_⟩ := birth.cut.split
  simpa only [← frame,← post] using site.fire on.ready

private theorem sample_index (run : Run I a sites last)
    (obs : Observed I a.past last.past start finish es rows) (k : Nat) (hk : k < es.length) :
    ∃ row before after, rows[k]? = some row ∧
      SampledBirth I a sites last start (es.take k) es[k] row before after := by
  obtain ⟨row,l,p,pos,loc,path,route,read⟩ := locate_index obs k hk
  obtain ⟨older,eq⟩ := path.extension
  have inside : a.past.length ≤ p.length := by simp [eq]
  obtain ⟨b,u,prefixSites,site,q,rfl,sitesEq,prefixRun,on,frame,post,suffixRun⟩ := cut_run run loc inside
  exact ⟨row,b,u,pos,⟨⟨prefixSites,site,q,sitesEq,prefixRun,on,frame,post,suffixRun⟩,path,route,read⟩⟩

/-- Immediate post-state observations for two occurrences with equal actual
    parent samples; either source port may be absent. -/
private theorem ports_at_birth (sup : Supported I a) (reg : FanNativeWires.Regular a.net)
    (l : SampledBirth I a xs last start earlier e row b u)
    (r : SampledBirth I a ys last' start earlier' f row b' u') :
    (history I u.past).lookup e.output.id = (history I u'.past).lookup f.output.id ∧
    ∀ j, Lineage.atPort I ⟨u⟩ e.output.id j = Lineage.atPort I ⟨u'⟩ f.output.id j := by
  obtain ⟨patch,sel,left,tag⟩ := birth_info sup reg l.cut l.routed
  obtain ⟨patch',sel',right,tag'⟩ := birth_info sup reg r.cut r.routed
  have common := l.read.trans r.read.symm
  have action : e.frame.action = f.frame.action := congrArg Sample.action common
  have route : e.route = f.route := congrArg Sample.route common
  rw [action] at sel
  cases Option.some.inj (sel.symm.trans sel')
  have birth := Lineage.Square.newborn_congr (rhs := patch) e.route.localId
    (congrArg Sample.positive common) (congrArg Sample.negative common) action
  rw [← route] at right
  have labels := left.trans (birth.trans right.symm)
  exact ⟨labels,fun j => by simp only [Lineage.atPort,labels,tag,tag',route]⟩

/-- Both native steps and both immediate post-state observations at the
    same chronological index in the two producer chains. -/
def BirthAgreement (I : Input) (a : RefState) (xs ys : List Site) (l t : RefState)
    (start : FanChainTrace.Cell) (es fs : List Event) (k : Nat) (hk : k < es.length) : Prop :=
  ∃ (hk' : k < fs.length) (row : Sample) (b u b' u' : RefState),
      SampledBirth I a xs l start (es.take k) es[k] row b u ∧
      SampledBirth I a ys t start (fs.take k) fs[k] row b' u' ∧
      (history I u.past).lookup es[k].output.id = (history I u'.past).lookup fs[k].output.id ∧
      ∀ j, Lineage.atPort I ⟨u⟩ es[k].output.id j = Lineage.atPort I ⟨u'⟩ fs[k].output.id j

/-- Read both auxiliary ports immediately after birth, even if the child
    is consumed later in the tracked path. -/
theorem FiniteAgreement.producer_ports_at
    (agree : FiniteAgreement I a ws a.past start finish l t es fs)
    (supported : Supported I a) (reg : FanNativeWires.Regular a.net)
    (left : Run I a xs l) (right : Run I a ys t) (k : Nat) (hk : k < es.length) :
    BirthAgreement I a xs ys l t start es fs k hk := by
  obtain ⟨rows,seen,seen'⟩ := agree.reads
  have hk' : k < fs.length := (sample_count seen').symm.trans (sample_count seen) ▸ hk
  obtain ⟨row,b,u,pos,birth⟩ := sample_index left seen k hk
  obtain ⟨other,b',u',pos',birth'⟩ := sample_index right seen' k hk'
  cases Option.some.inj (pos.symm.trans pos')
  exact ⟨hk',row,b,u,b',u',birth,birth',ports_at_birth supported reg birth birth'⟩

/-- Finite independent exchanges give both terminal port agreement and
    port agreement at the instant of each selected child fan's production. -/
theorem finite_exchange_producer_ports (pre : Schedule.Steps (RefStep o) n ⟨I.net,[]⟩ a)
    (reg : FanNativeWires.Regular a.net) (edits : Exchanges I a xs ws ys)
    (left : Run I a xs l) (right : Run I a ys t) (path : Path a.past l.past start finish es) :
    ∃ fs, FiniteAgreement I a ws a.past start finish l t es fs ∧
      ∀ k (hk : k < es.length), BirthAgreement I a xs ys l t start es fs k hk := by
  obtain ⟨fs,agree⟩ := finite_exchange_from_start pre reg edits left right path
  exact ⟨fs,agree,agree.producer_ports_at (Lineage.supported_reachable pre) reg left right⟩

/-- Replaying the edits constructs one right-hand schedule for every path
    through the left. The caller supplies only the left execution. -/
theorem replay_producer_ports (pre : Schedule.Steps (RefStep o) n ⟨I.net,[]⟩ a)
    (reg : FanNativeWires.Regular a.net) (edits : Exchanges I a xs ws ys) (left : Run I a xs l) :
    let t := endpoint I a ys
    Run I a ys t ∧ ∀ {start finish es}, Path a.past l.past start finish es →
      ∃ fs, FiniteAgreement I a ws a.past start finish l t es fs ∧
        ∀ k (hk : k < es.length), BirthAgreement I a xs ys l t start es fs k hk := by
  obtain ⟨right,transport⟩ := finite_exchange pre reg edits left
  refine ⟨right,fun path => ?_⟩
  obtain ⟨fs,agree⟩ := transport (fun w _ => w.start_le_cut I a) path
  exact ⟨fs,agree,agree.producer_ports_at (Lineage.supported_reachable pre) reg left right⟩

end S8S10.PortOrigin.FanResidualReplay
