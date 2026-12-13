module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Shared Definitions for Linear-Multiplicity Rulers

Byte-identical definitions block matching `Challenge.lean` and upstream
`FormalConjectures/Arxiv/2605.14229/LinearMultiplicityRulers.lean` verbatim.
-/

namespace Arxiv2605_14229

/-- The number of representations of $d$ as a positive difference of marks of $A$. -/
def differenceCount (A : Finset ℕ) (d : ℕ) : ℕ :=
  (A.filter fun x => x + d ∈ A).card

/-- Every positive difference $d$ occurs at most $d-1$ times. -/
def IsLMRuler (A : Finset ℕ) : Prop :=
  ∀ d ∈ Finset.Icc 1 (A.sup id), differenceCount A d ≤ d - 1

/-- Sum the first $n-1$ entries in the gap list $2,3,3,4,4,4,\ldots$. -/
def gapLowerBound (n : ℕ) : ℕ :=
  (((List.range n).flatMap fun i => List.replicate (i + 1) (i + 2)).take (n - 1)).sum

end Arxiv2605_14229
