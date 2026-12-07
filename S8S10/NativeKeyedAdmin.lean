import S8S10.NativeKeyedSkeletonTransport
import S8S10.DemandSkeletonTransport
import S8S10.NativeRetainedFanKeyStability

/-! Actual fan-free administrative patches preserve finite keyed root
reads. They may rename binders and rotate APP/LAPP ports, but do not rename
any resident fan; their genuine retained producer keys therefore agree. -/
namespace S8S10.PortOrigin.NativeKeyedAdmin
open AffineAdminPatch (administrative shapePreserving unary syntaxTag)
open DemandSkeletonInventory (Visible Named Same)
open DemandSkeletonTransport (byName)
open DemandSkeletonCuts (residual)
open NativeBalancedFanRead (rawRead)
open NativeKeyedSkeletonTransport (FanKeys)

private theorem chosen (unique : Named g name) (live : Visible g n tag) :
    byName g name (name n) = n := by
  classical
  have exists_ : ∃ m, (∃ t, Visible g m t) ∧ name m = name n := ⟨n,⟨tag,live⟩,rfl⟩
  rw [byName,dif_pos exists_]
  obtain ⟨t,ht⟩ := exists_.choose_spec.1
  exact unique ht live exists_.choose_spec.2

private theorem no_fans (admin : administrative a b = true) :
    a ≠ .dupPos ∧ a ≠ .dupNeg ∧ b ≠ .dupPos ∧ b ≠ .dupNeg := by
  cases a <;> cases b <;> simp_all [administrative]

private theorem patch_no_fans (admin : administrative a b = true)
    (rule : nativeRhs bit a b = some rhs) :
    rhs.nodes.all (fun row => row.2 != .dupPos && row.2 != .dupNeg) = true := by
  cases a <;> cases b <;> first | contradiction | skip
  all_goals cases bit <;> cases rule <;> decide +kernel

/-- Administrative reallocation never consumes an existing fan. -/
theorem old_fan_away (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j a b) (admin : administrative a b = true)
    (node : (n,tag) ∈ g.nodes) (fan : tag = .dupPos ∨ tag = .dupNeg) : n ≠ i ∧ n ≠ j := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have no := no_fans admin
  constructor
  · intro eq
    subst n
    have same := reg.tag_eq live.2.1 node
    rcases fan with rfl|rfl
    · exact no.1 same
    · exact no.2.1 same
  · intro eq
    subst n
    have same := reg.tag_eq live.2.2.1 node
    rcases fan with rfl|rfl
    · exact no.2.2.1 same
    · exact no.2.2.2 same

/-- Nor does its actual patch create a fan. Every post-fan is literally
one retained pre-fan, not a clone whose provenance must be guessed. -/
theorem new_fan_old (admin : administrative a b = true) (rule : nativeRhs bit a b = some rhs)
    (node : (n,tag) ∈ (contract nativeSignature g i j a b rhs).nodes)
    (fan : tag = .dupPos ∨ tag = .dupNeg) : (n,tag) ∈ g.nodes ∧ n ≠ i ∧ n ≠ j := by
  rcases List.mem_append.mp node with old | born
  · obtain ⟨old,kept⟩ := List.mem_filter.mp old
    change (n != i && n != j) = true at kept
    simp only [Bool.and_eq_true,bne_iff_ne] at kept
    exact ⟨old,kept⟩
  · obtain ⟨⟨k,t⟩,mem,eq⟩ := List.mem_map.mp born
    cases eq
    have no := List.all_eq_true.mp (patch_no_fans admin rule) _ mem
    rcases fan with rfl|rfl <;> simp at no

private theorem fan_visible (node : (n,tag) ∈ g.nodes) (fan : tag = .dupPos ∨ tag = .dupNeg) : Visible g n tag := by
  rcases fan with rfl|rfl <;> exact ⟨_,node,rfl,rfl⟩

/-- Expose both relative physical-owner maps from the actual single step.
The old graph seeds logical names with its current IDs, not the IDs of
an earlier compiled or mixed-history graph. -/
theorem fire_simulations (wf : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire o r f s)
    (admin : administrative f.action.positive f.action.negative = true) :
    ∃ toOld toNew,
      DemandSkeletonRead.Simulation r.net s.net toNew ∧
      FanKeys r.net toNew (NativeRetainedFanNames.labelKey r) (NativeRetainedFanNames.labelKey s) ∧
      DemandSkeletonRead.Simulation s.net r.net toOld ∧
      FanKeys s.net toOld (NativeRetainedFanNames.labelKey s) (NativeRetainedFanNames.labelKey r) := by
  have wf' := step.wellFormed wf
  have keys := NativeRetainedFanNames.retained_labelKeys step
  cases step with
  | @fire i j a b rhs live rule =>
    let post := contract nativeSignature r.net i j a b rhs
    let name := residual r.net.nextId i j a rhs id
    have shape := AffineAdminPatch.shape_of_administrative admin
    have inv : Same r.net id post name :=
      DemandSkeletonInventory.step wf live shape rule id (fun _ _ eq => eq)
    have cuts := DemandSkeletonCuts.step wf live shape rule id
    have sim := DemandSkeletonTransport.simulation wf wf' inv cuts
    have backInv : Same post name r.net id := ⟨inv.right,inv.left,fun k t => (inv.occurs k t).symm⟩
    have back := DemandSkeletonTransport.simulation wf' wf backInv (fun vis => (cuts vis).symm)
    have stable {n tag} (old : (n,tag) ∈ r.net.nodes) : name n = n := by
      simp only [name,residual,if_pos (r.net.lt_nextId_of_mem old),id_eq]
    have forwardKeys : FanKeys r.net (fun n => byName post name n)
        (NativeRetainedFanNames.labelKey r)
        (NativeRetainedFanNames.labelKey ⟨post,frameOf o r i j a b :: r.past⟩) := by
      intro n tag old fan
      obtain ⟨ni,nj⟩ := old_fan_away wf live admin old fan
      have kept : (n,tag) ∈ post.nodes := contract_retains_node old ni nj
      have same : byName post name n = n := by
        simpa only [stable old] using chosen inv.right (fan_visible kept fan)
      simpa only [same] using keys n tag old ni nj
    have backwardKeys : FanKeys post (fun n => byName r.net id (name n))
        (NativeRetainedFanNames.labelKey ⟨post,frameOf o r i j a b :: r.past⟩)
        (NativeRetainedFanNames.labelKey r) := by
      intro n tag new fan
      obtain ⟨old,ni,nj⟩ := new_fan_old admin rule new fan
      have same : byName r.net id (name n) = n := by
        rw [stable old]
        exact chosen (fun _ _ eq => eq) (fan_visible old fan)
      simpa only [same] using (keys n tag old ni nj).symm
    exact ⟨_,_,sim,forwardKeys,back,backwardKeys⟩

/-- Entirely physical actual-event equivalence. The syntax simulation
renames lambda frames and maps APP/LAPP logical sockets; actual
fan keys agree because every fan is retained at its original physical ID. -/
theorem fire_root_equiv (wf : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire o r f s)
    (admin : administrative f.action.positive f.action.negative = true) :
    (∃ fuel, rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (NativeRetainedFanNames.labelKey s) fuel [] ctx (.pin 0) = some t) := by
  have wf' := step.wellFormed wf
  obtain ⟨_,_,sim,keys,back,backKeys⟩ := fire_simulations wf step admin
  constructor
  · rintro ⟨fuel,read⟩
    exact NativeKeyedSkeletonTransport.root_transport (.of_wellFormed wf) (.of_wellFormed wf') sim keys read
  · rintro ⟨fuel,read⟩
    exact NativeKeyedSkeletonTransport.root_transport (.of_wellFormed wf') (.of_wellFormed wf) back backKeys read

open NativeKeyedSkeletonTransport (SocketVisit socketVisit_transport)
open DemandSkeletonRead (Paired)
open NativeRetainedFanNames (labelKey)

/-- One pair of relative owner maps transports every finite cut of
the keyed root observation. No successful complete read is needed. -/
theorem fire_socket_visits (wf : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire o r f s)
    (admin : administrative f.action.positive f.action.negative = true) :
    ∃ toOld toNew,
      (∀ {ctx p frames target out}, SocketVisit r.net (labelKey r) (.pin 0,ctx) p frames target out →
        ∃ dest, DemandSkeletonRead.Paired r.net s.net toNew target dest ∧
          SocketVisit s.net (labelKey s) (.pin 0,ctx) p (frames.map toNew) dest out) ∧
      (∀ {ctx p frames target out}, SocketVisit s.net (labelKey s) (.pin 0,ctx) p frames target out →
        ∃ dest, DemandSkeletonRead.Paired s.net r.net toOld target dest ∧
          SocketVisit r.net (labelKey r) (.pin 0,ctx) p (frames.map toOld) dest out) := by
  have wf' := step.wellFormed wf
  obtain ⟨_,_,sim,keys,back,backKeys⟩ := fire_simulations wf step admin
  exact ⟨_,_,
    socketVisit_transport (.of_wellFormed wf) (.of_wellFormed wf') sim keys (.pin 0),
    socketVisit_transport (.of_wellFormed wf') (.of_wellFormed wf) back backKeys (.pin 0)⟩

/-- Concatenate relative administrative maps even after an arbitrary
prefix. The simulation seeds names at each step and combines only the
maps on paired live sockets; no global history decoder is used. -/
theorem trace_socket_visits (wf : r.net.WellFormed nativeSignature [.neg])
    (run : Schedule.Trace (RefFire o) fs r s)
    (only : ∀ f ∈ fs, administrative f.action.positive f.action.negative = true) :
    ∃ toOld toNew,
      (∀ {ctx p frames target out}, SocketVisit r.net (labelKey r) (.pin 0,ctx) p frames target out →
        ∃ dest, DemandSkeletonRead.Paired r.net s.net toNew target dest ∧
          SocketVisit s.net (labelKey s) (.pin 0,ctx) p (frames.map toNew) dest out) ∧
      (∀ {ctx p frames target out}, SocketVisit s.net (labelKey s) (.pin 0,ctx) p frames target out →
        ∃ dest, DemandSkeletonRead.Paired s.net r.net toOld target dest ∧
          SocketVisit r.net (labelKey r) (.pin 0,ctx) p (frames.map toOld) dest out) := by
  induction run with
  | nil =>
    refine ⟨id,id,?_,?_⟩ <;> intro ctx p frames target out visit <;>
      exact ⟨_,visit.paired_self,by simpa using visit⟩
  | cons fire tail ih =>
    have wf' := fire.wellFormed wf
    have regular := FanNativeWires.Regular.of_wellFormed wf'
    obtain ⟨prev,next,forward,back⟩ := fire_socket_visits wf fire (only _ (.head _))
    obtain ⟨prevs,nexts,forwards,backs⟩ := ih wf' (fun f mem => only f (.tail _ mem))
    refine ⟨prev ∘ prevs,nexts ∘ next,?_,?_⟩
    · intro ctx p frames target out visit
      obtain ⟨_,first,mid⟩ := forward visit
      obtain ⟨_,last,final⟩ := forwards mid
      exact ⟨_,first.compose regular last,by simpa only [List.map_map] using final⟩
    · intro ctx p frames target out visit
      obtain ⟨_,first,mid⟩ := backs visit
      obtain ⟨_,last,final⟩ := back mid
      exact ⟨_,first.compose regular last,by simpa only [List.map_map] using final⟩

/-- The requested three shared-geometry rules are direct instances. -/
theorem requested_rules (wf : r.net.WellFormed nativeSignature [.neg]) (step : RefFire o r f s)
    (rule : f.action = ⟨.lam,.frc,none⟩ ∨ f.action = ⟨.lapp,.app,none⟩ ∨ f.action = ⟨.lapp,.frc,none⟩) :
    (∃ fuel, rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (NativeRetainedFanNames.labelKey s) fuel [] ctx (.pin 0) = some t) := by
  apply fire_root_equiv wf step
  rcases rule with eq|eq|eq <;> rw [eq] <;> rfl

end S8S10.PortOrigin.NativeKeyedAdmin
