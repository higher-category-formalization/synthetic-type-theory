/-!
# A fragment of derived rules used by the two proofs of RS 5.5

The middle judgment is a contraction of the strict filling type at a
variable horn. Use in a new context permits substitution of that horn.
There is no primitive rule relating the two outside judgments.
-/
namespace RSTT.Simplicial.Split.Parameter

inductive Test where
  | segal
  | fillers
  | restriction

inductive Passage : Test → Test → Type where
  | id (i : Test) : Passage i i
  | spine : Passage .segal .fillers
  | compose : Passage .fillers .segal
  | projection : Passage .fillers .restriction
  | strict : Passage .restriction .fillers
  | seq {i j k : Test} : Passage i j → Passage j k → Passage i k

namespace Passage

def forward := spine.seq projection
def backward := strict.seq compose

end Passage
end RSTT.Simplicial.Split.Parameter
