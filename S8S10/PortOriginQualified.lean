import S8S10.PortOriginRelation

namespace S8S10.PortOrigin.Qualified

open Source (Addr)
open Development (Mark Row)

def hasSegment (segment : List Addr) : List Addr → Bool
  | [] => segment.isEmpty
  | x :: xs => segment.isPrefixOf (x :: xs) || hasSegment segment xs

theorem hasSegment_iff (segment xs : List Addr) :
    hasSegment segment xs = true ↔ List.IsInfix segment xs := by
  induction xs with
  | nil => simp [hasSegment]
  | cons x xs ih => simp [hasSegment, List.infix_cons_iff, ih]

/-- Match the whole inherited context followed immediately by the requesting
use. Copies allocated outside this event may surround this segment. -/
def matchesUse (request : Mark) (row : Row) : Bool :=
  hasSegment (request.copies ++ [request.origin]) row.copies

theorem matchesUse_iff (request : Mark) (row : Row) :
    matchesUse request row = true ↔ List.IsInfix (request.copies ++ [request.origin]) row.copies :=
  hasSegment_iff ..

def qualifiedPaths (rows : List Row) (lambda : Addr) (side : LamSide) (request : Mark) : List Addr :=
  (rows.filter fun r =>
    decide (ComesFrom ⟨lambda, side, .useSite request.origin⟩ none r) &&
      matchesUse request r).map Row.atPath

end S8S10.PortOrigin.Qualified
