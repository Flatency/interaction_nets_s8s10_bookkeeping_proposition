import S8S10.HiddenCutGap
import S8S10.AffinePlacements

namespace S8S10.PortOrigin.HiddenCutPlacements

open HiddenCutGap (source)

/-- Application addresses in the order of mask bits, starting with bit 0. -/
def addresses : List Source.Addr := [[],[.fn],[.fn,.arg,.body],[.arg,.body,.body]]

theorem application_addresses : AffinePlacements.appPaths [] source = addresses := rfl

def place (m : Fin 16) : Placement
  | [] => m.val.testBit 0
  | [.fn] => m.val.testBit 1
  | [.fn,.arg,.body] => m.val.testBit 2
  | [.arg,.body,.body] => m.val.testBit 3
  | _ => false

def pack (a b c d : Bool) : Fin 16 :=
  Fin.ofNat 16 (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat)

def mask (A : Placement) := pack (A []) (A [.fn]) (A [.fn,.arg,.body]) (A [.arg,.body,.body])

theorem unpack (a b c d : Bool) : addresses.map (place (pack a b c d)) = [a,b,c,d] := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem roundtrip (m : Fin 16) : mask (place m) = m := by
  revert m
  decide +kernel

theorem agree (A : Placement) : SourcePlacementRecovery.Agrees A (place (mask A)) [] source := by
  have h := unpack (A []) (A [.fn]) (A [.fn,.arg,.body]) (A [.arg,.body,.body])
  simpa [addresses,source,HiddenCutGap.operand,ReferenceExamples.idTerm,ReferenceExamples.dupTerm,
    SourcePlacementRecovery.Agrees,mask,and_assoc,eq_comm] using h

theorem compiled (A : Placement) : compileRoot A source = compileRoot (place (mask A)) source := by
  simp only [compileRoot,rootFragment,SourcePlacementRecovery.emit_eq source _ _ _ (agree A)]

theorem equivalent (A : Placement) : ∃ m : Fin 16, compileRoot A source = compileRoot (place m) source :=
  ⟨mask A,compiled A⟩

theorem seed (A : Placement) : refInit A source = refInit (place (mask A)) source := by
  simp only [refInit,compiled A]

end S8S10.PortOrigin.HiddenCutPlacements
