import S8S10.PortOriginDevelopment

namespace S8S10.PortOrigin.SourceMarkWords

open Source (Addr)
open Development (Marked Mark)

/-- Use addresses in insertion order, followed by the original node address. -/
def code (m : Mark) : List Addr := m.copies ++ [m.origin]

def words : Marked → List (List Addr)
  | .var m _ => [code m]
  | .lam m b => code m :: words b
  | .app m f a => code m :: (words f ++ words a)

def Independent (x y : List Addr) : Prop := ¬ x <+: y ∧ ¬ y <+: x
def Free (xs : List (List Addr)) := xs.Pairwise Independent

end S8S10.PortOrigin.SourceMarkWords
