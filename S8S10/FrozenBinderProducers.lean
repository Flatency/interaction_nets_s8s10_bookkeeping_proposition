import S8S10.SocketCausality

namespace S8S10.PortOrigin.FrozenBinderProducers

open SocketCausality (Tree)

/- Shared subexpressions in the 18 producer pairs of the frozen Church
   witness. These are syntax origins and output slots of prior native
   interactions. The final pair has no requested answer field. The
   equality with the actual live ports is proved by FrozenBinderWitness.named.
   This cache is only used to keep kernel checks of source certificates small. -/
private def n0 : Tree := .input (.lambda [.arg,.body])
private def n1 : Tree := .input (.lambda [.arg])
private def n2 : Tree := .input (.fork [.fn] [.fn,.body,.body,.arg,.fn])
private def n3 : Tree := .output (actionOf .lam .dupNeg false) 3 n1 n2
private def n4 : Tree := .output (actionOf .lam .dupNeg false) 2 n0 n3
private def n5 : Tree := .input (.application [.arg,.body,.body,.arg,.arg])
private def n6 : Tree := .input (.application [.arg,.body,.body,.arg])
private def n7 : Tree := .input (.application [.arg,.body,.body])
private def n8 : Tree := .output (actionOf .lam .dupNeg false) 3 n0 n3
private def n9 : Tree := .output (actionOf .lapp .dupNeg false) 2 n7 n8
private def n10 : Tree := .output (actionOf .lapp .dupNeg false) 2 n6 n9
private def n11 : Tree := .output (actionOf .lapp .dupNeg false) 2 n5 n10
private def n12 : Tree := .output (actionOf .lam .dupNeg false) 2 n1 n2
private def n13 : Tree := .input (.fork [.arg] [.arg,.body,.body,.arg,.fn])
private def n14 : Tree := .output (actionOf .dupPos .dupNeg false) 3 n12 n13
private def n15 : Tree := .input (.fork [.arg] [.arg,.body,.body,.arg,.arg,.fn])
private def n16 : Tree := .output (actionOf .dupPos .dupNeg false) 3 n14 n15
private def n17 : Tree := .output (actionOf .lapp .dupNeg false) 3 n5 n10
private def n18 : Tree := .output (actionOf .dupPos .dupNeg false) 2 n14 n15
private def n19 : Tree := .output (actionOf .lapp .dupNeg false) 3 n6 n9
private def n20 : Tree := .output (actionOf .dupPos .dupNeg false) 2 n12 n13
private def n21 : Tree := .output (actionOf .lapp .dupNeg false) 3 n7 n8
private def n22 : Tree := .output (actionOf .lam .dupNeg false) 1 n0 n3
private def n23 : Tree := .output (actionOf .lam .dupNeg false) 1 n1 n2
private def n24 : Tree := .input (.application [.fn,.body,.body,.arg])
private def n25 : Tree := .output (actionOf .dupPos .dupNeg false) 0 n12 n13
private def n26 : Tree := .output (actionOf .lapp .dupNeg false) 3 n24 n25
private def n27 : Tree := .output (actionOf .lam .dupNeg false) 3 n23 n26
private def n28 : Tree := .output (actionOf .lam .dupNeg false) 2 n22 n27
private def n29 : Tree := .output (actionOf .lapp .dupNeg false) 1 n5 n10
private def n30 : Tree := .output (actionOf .lapp .dupNeg false) 1 n6 n9
private def n31 : Tree := .output (actionOf .lapp .dupNeg false) 1 n7 n8
private def n32 : Tree := .output (actionOf .lam .dupNeg false) 3 n22 n27
private def n33 : Tree := .output (actionOf .lapp .dupNeg false) 2 n31 n32
private def n34 : Tree := .output (actionOf .lapp .dupNeg false) 2 n30 n33
private def n35 : Tree := .output (actionOf .lapp .dupNeg false) 2 n29 n34
private def n36 : Tree := .output (actionOf .lam .dupNeg false) 1 n22 n27
private def n37 : Tree := .output (actionOf .lam .dupNeg false) 1 n23 n26
private def n38 : Tree := .output (actionOf .lapp .dupNeg false) 1 n24 n25
private def n39 : Tree := .output (actionOf .dupPos .dupNeg false) 0 n14 n15
private def n40 : Tree := .output (actionOf .lapp .dupNeg false) 3 n38 n39
private def n41 : Tree := .output (actionOf .lam .dupNeg false) 3 n37 n40
private def n42 : Tree := .output (actionOf .lam .dupNeg false) 2 n36 n41
private def n43 : Tree := .output (actionOf .lapp .dupNeg false) 1 n29 n34
private def n44 : Tree := .output (actionOf .lapp .dupNeg false) 1 n30 n33
private def n45 : Tree := .output (actionOf .lapp .dupNeg false) 1 n31 n32
private def n46 : Tree := .output (actionOf .lam .dupNeg false) 3 n36 n41
private def n47 : Tree := .output (actionOf .lapp .dupNeg false) 2 n45 n46
private def n48 : Tree := .output (actionOf .lapp .dupNeg false) 2 n44 n47
private def n49 : Tree := .output (actionOf .lapp .dupNeg false) 2 n43 n48
private def n50 : Tree := .output (actionOf .lam .dupNeg false) 2 n23 n26
private def n51 : Tree := .output (actionOf .dupPos .dupNeg false) 1 n12 n13
private def n52 : Tree := .output (actionOf .dupPos .dupNeg false) 3 n50 n51
private def n53 : Tree := .output (actionOf .dupPos .dupNeg false) 1 n14 n15
private def n54 : Tree := .output (actionOf .dupPos .dupNeg false) 3 n52 n53
private def n55 : Tree := .output (actionOf .lapp .dupNeg false) 3 n29 n34
private def n56 : Tree := .output (actionOf .dupPos .dupNeg false) 2 n52 n53
private def n57 : Tree := .output (actionOf .lapp .dupNeg false) 3 n30 n33
private def n58 : Tree := .output (actionOf .dupPos .dupNeg false) 2 n50 n51
private def n59 : Tree := .output (actionOf .lapp .dupNeg false) 3 n31 n32
private def n60 : Tree := .output (actionOf .lam .dupNeg false) 2 n37 n40
private def n61 : Tree := .output (actionOf .dupPos .dupNeg false) 1 n50 n51
private def n62 : Tree := .output (actionOf .dupPos .dupNeg false) 3 n60 n61
private def n63 : Tree := .output (actionOf .dupPos .dupNeg false) 1 n52 n53
private def n64 : Tree := .output (actionOf .dupPos .dupNeg false) 3 n62 n63
private def n65 : Tree := .output (actionOf .lapp .dupNeg false) 3 n43 n48
private def n66 : Tree := .output (actionOf .dupPos .dupNeg false) 2 n62 n63
private def n67 : Tree := .output (actionOf .lapp .dupNeg false) 3 n44 n47
private def n68 : Tree := .output (actionOf .dupPos .dupNeg false) 2 n60 n61
private def n69 : Tree := .output (actionOf .lapp .dupNeg false) 3 n45 n46

def keys := #[(n4,n11),
  (n12,n13),
  (n14,n15),
  (n16,n17),
  (n18,n19),
  (n20,n21),
  (n28,n35),
  (n42,n49),
  (n50,n51),
  (n52,n53),
  (n54,n55),
  (n56,n57),
  (n58,n59),
  (n60,n61),
  (n62,n63),
  (n64,n65),
  (n66,n67),
  (n68,n69)]
def get (i : Fin 18) := keys[i.val]'(by change i.val < 18; exact i.isLt)

end S8S10.PortOrigin.FrozenBinderProducers
