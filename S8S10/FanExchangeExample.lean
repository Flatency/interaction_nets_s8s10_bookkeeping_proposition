import S8S10.FanResidualExchange
import S8S10.CopyChainPending
import S8S10.CopyChainTrace

namespace S8S10.PortOrigin.FanExchangeExample

open FanResidualReplay (Enabled Run ChainAgreement adjacent_exchange)
open HistoryOracle.CopyChainWitness (ready terminal pos neg)
open HistoryOracle.CopyChainPending (site)
open RepeatedEveryPrefix (sourceInput)
open CopyChainTrace (commEvent spreadEvent endpoint)

set_option maxRecDepth 30000

private theorem enabled (i : Bool) : Enabled sourceInput ready (site i) :=
  ⟨(HistoryOracle.CopyChainPending.pending i).active,rfl,.inr rfl⟩

private theorem regular : FanNativeWires.Regular ready.net :=
  FanNativeWires.Regular.of_wellFormed
    (show ready.net.WellFormed nativeSignature [.neg] by decide +kernel)

private theorem nil_end (h : Run I r sites t) : sites = [] → t = r := by
  cases h with
  | nil => simp
  | snoc => simp

/-- For each repeated call and each offspring polarity, extract the actual
    binder COMM followed by its lambda spread. The adjacent-exchange theorem
    matches that two-event path at the two recorded 23-step endpoints. -/
theorem repeated_two_firings (i : Bool) (side : Polarity) :
    ∃ older comm spread fs,
      ChainAgreement sourceInput ready (site false) (site true) older
        ⟨comm.negativeId,.neg⟩ ⟨endpoint (pos false i) (neg false i) side,side⟩
        (terminal false) (terminal true) [commEvent comm i,spreadEvent spread side] fs := by
  have pre := HistoryOracle.replay_verified HistoryOracle.CopyChainWitness.reachable (fun _ _ _ => false)
  have left : (site true).after sourceInput ((site false).after sourceInput ready) = terminal false :=
    HistoryOracle.CopyChainPending.endpoint false
  have right : (site false).after sourceInput ((site true).after sourceInput ready) = terminal true :=
    HistoryOracle.CopyChainPending.endpoint true
  have suffixRun : Run sourceInput ((site true).after sourceInput ((site false).after sourceInput ready))
      [] (terminal false) := by rw [left]; exact .nil
  obtain ⟨_,t,h,compare⟩ :=
    adjacent_exchange (I := sourceInput) pre regular (enabled false) (enabled true)
      (HistoryOracle.CopyChainPending.disjoint false) suffixRun
  have et : t = terminal true := (nil_end h rfl).trans right
  subst t
  obtain ⟨later,spread,between,comm,older,split,paths⟩ :=
    CopyChainTrace.paths (HistoryOracle.CopyChainWitness.chain false i)
  have len : (terminal false).past.length = ready.past.length + 2 := by rw [← left]; rfl
  have eq := congrArg List.length split
  simp only [List.length_append,List.length_cons] at eq
  obtain ⟨fs,cert⟩ := compare (older := older) (by omega) (paths side)
  exact ⟨older,comm,spread,fs,cert⟩

end S8S10.PortOrigin.FanExchangeExample
