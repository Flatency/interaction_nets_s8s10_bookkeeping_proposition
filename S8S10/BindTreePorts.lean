import S8S10.Translation

namespace S8S10.Compiler

/-- Each unresolved variable occurrence consumes a negative socket. -/
def negSockets (uses : List Endpoint) : List (Endpoint × Polarity) :=
  uses.map fun e => (e, .neg)

/-- A binder consumes its positive source and exactly the negative sockets of its
    uses. Other pending sockets survive both recursive branches, including when
    the uses are split into unequal halves. -/
theorem bindTree_transfer (P : Builder → List (Endpoint × Polarity) → Prop)
    (perm : ∀ {s xs ys}, P s xs → List.Perm xs ys → P s ys)
    (erase : ∀ {s src rest}, P s ((src,.pos) :: rest) →
      P ((s.cell .eraNeg).link src (.port s.next 0)) rest)
    (connect : ∀ {s src u rest}, P s ((src,.pos) :: (u,.neg) :: rest) →
      P (s.link src u) rest)
    (fork : ∀ {s src rest}, P s ((src,.pos) :: rest) →
      P ((s.cell .dupNeg).link src (.port s.next 0))
        ((.port s.next 1,.pos) :: (.port s.next 2,.pos) :: rest))
    {s source uses rest} (h : P s ((source,.pos) :: (negSockets uses ++ rest))) :
    P (bindTree s source uses) rest := by
  suffices aux : ∀ fuel st src ends (bound : ends.length ≤ fuel) tail,
      P st ((src,.pos) :: (negSockets ends ++ tail)) →
      P (bindTreeAux fuel st src ends bound) tail from aux _ _ _ _ _ _ h
  intro fuel st src ends bound
  induction fuel, st, src, ends, bound using bindTreeAux.induct with
  | case1 fuel st src bound =>
    intro tail ready
    simpa only [bindTreeAux] using erase ready
  | case2 fuel st src u bound =>
    intro tail ready
    simpa only [bindTreeAux] using connect ready
  | case3 fuel st src a b more bound ends mid forkId next lb rb afterLeft left right =>
    intro tail ready
    have split : negSockets ends ++ tail =
        negSockets (ends.take mid) ++ (negSockets (ends.drop mid) ++ tail) := by
      rw [← List.append_assoc, negSockets, negSockets, negSockets, ← List.map_append,
        List.take_append_drop]
    have branched := fork ready
    change P _ ((.port st.next 1,.pos) :: (.port st.next 2,.pos) :: (negSockets ends ++ tail))
      at branched
    rw [split] at branched
    exact right tail (left _ (perm branched (.cons _ List.perm_middle.symm)))

end S8S10.Compiler
