import S8S10.NestedSpreadTable
import S8S10.IdentityForkPhysicalPorts

namespace S8S10.PortOrigin.NestedSpreadPhysical

open FrontCopyReplay (records)
open GroupedRequestOrigins (Label Request)
open IdentityForkPhysicalPorts (seed_lam retained records_next)
open GroupedRequestMachine (rootRequest absoluteUses)
open NestedSpreadRecognition (locate Site)
open Schedule (Steps Trace)
open Source (Addr)

private theorem born (edge : RefFire o r f u) (lam : f.action.positive = .lam)
    (fan : f.action.negative = .dupNeg) (obj : records r f.positiveId .lam = some (.syntax (.source object)))
    (req : (records r f.negativeId .dupNeg).bind Label.request = some q) :
    ((f.before.nextId+2,Tag.dupPos) ∈ u.net.nodes ∧
      records u (f.before.nextId+2) .dupPos = some (.front q (some (.source object,.binder)))) ∧
    ((f.before.nextId+3,Tag.dupNeg) ∈ u.net.nodes ∧
      records u (f.before.nextId+3) .dupNeg = some (.front q (some (.source object,.body)))) := by
  have update := records_next edge
  have slots := IdentityNativeMeeting.front_labels req (some (.syntax (.source object)))
  cases edge with
  | @fire i j a b rhs pair rule =>
    change a = .lam at lam
    change b = .dupNeg at fan
    subst a; subst b
    cases Option.some.inj ((IdentityNativeMeeting.native_patch _).symm.trans rule)
    simp only [frameOf] at obj req slots update ⊢
    have mem {slot tag} (known : (slot,tag) ∈ IdentityNativeMeeting.nativePatch.nodes) :
        (r.net.nextId+slot,tag) ∈ (contract nativeSignature r.net i j .lam .dupNeg IdentityNativeMeeting.nativePatch).nodes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_,known,rfl⟩)
    refine ⟨⟨mem (by decide),?_⟩,⟨mem (by decide),?_⟩⟩ <;> rw [update]
    · simpa [FrontCopyReplay.advance,frameOf,actionOf,FrontCopyMachine.newborn,obj,IdentityNativeMeeting.native_patch,
        IdentityNativeMeeting.frontLabel,show ¬ r.net.nextId+2 < r.net.nextId by omega] using slots.1
    · simpa [FrontCopyReplay.advance,frameOf,actionOf,FrontCopyMachine.newborn,obj,IdentityNativeMeeting.native_patch,
        IdentityNativeMeeting.frontLabel,show ¬ r.net.nextId+3 < r.net.nextId by omega] using slots.2

/-- The replayed records contain the two different syntax anchors, their
    binder/body roles and the whole original use interval at either socket. -/
theorem anchors (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) :
    ∃ q, rootRequest A t m.span.first.negativeId = some q ∧
      records r p .dupPos = some (.front q (some (.source (m.cut ++ [.arg]),.binder))) ∧
      records r n .dupNeg = some (.front q (some (.source ((m.cut ++ [.arg]) ++ [.body]),.body))) ∧
      ∀ b, q.uses.get b = absoluteUses m.fork b := by
  obtain ⟨a,x,u,y,v,early,one,gap,two,tail⟩ := NestedSpreadRecognition.located ct pre hit
  have l := a.layout
  obtain ⟨outerMem,outerSeed⟩ := seed_lam a.outer
  obtain ⟨innerMem,innerSeed⟩ := seed_lam a.inner
  have forkMem := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,a.fork⟩)
  obtain ⟨q,req⟩ := Option.isSome_iff_exists.mp ((GroupedRequestMachine.rootRequest_domain ..).mpr forkMem)
  obtain ⟨d,look,_,_,groups⟩ := GroupedRequestMachine.rootRequest_lexical req
  have eq := Option.some.inj (look.symm.trans a.fork)
  subst d
  have start : records (refInit A t) = GroupedRequestMachine.seed A t := by
    rw [records,FrontCopySeed.seed_eq (r := refInit A t) rfl ct]; rfl
  have outer := (retained early outerMem l.outer).2.trans ((congrFun (congrFun start _) _).trans outerSeed)
  have inner := (retained (early.append (.cons one gap)) innerMem l.inner).2.trans
    ((congrFun (congrFun start _) _).trans innerSeed)
  have moving := (retained early forkMem l.fork).2
  have firstFork : records x m.span.first.negativeId .dupNeg = some (.fork q) := by
    simpa [start,GroupedRequestMachine.seed,req] using moving
  obtain ⟨hp,hf⟩ := born one l.lam₁ l.fan₁ outer (by rw [firstFork]; rfl)
  have follow : (records y m.span.second.negativeId .dupNeg).bind Label.request = some q := by
    rw [l.moving,(retained gap hf.1 l.transit).2,hf.2]; rfl
  have hn := (born two l.lam₂ l.fan₂ inner follow).2
  exact ⟨q,req,l.pos ▸ ((retained (gap.append (.cons two tail)) hp.1 l.binder).2.trans hp.2),
    l.neg ▸ ((retained tail hn.1 l.body).2.trans hn.2),fun b => (groups b).1⟩

end S8S10.PortOrigin.NestedSpreadPhysical
