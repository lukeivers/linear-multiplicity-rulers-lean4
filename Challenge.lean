module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Linear-Multiplicity Rulers — Gupta–O'Bryant (2026) Problem 7

Trusted statement surface for the unconditional resolution of Problem 7 (together with the
matching adjacent-gap lower bound) of A. Gupta and K. O'Bryant,
*Optimal Diameters of High Multiplicity g-Golomb Rulers* (`arXiv:2605.14229v2`, OEIS `A392517`).

All definitions below reproduce upstream `FormalConjectures/Arxiv/2605.14229/LinearMultiplicityRulers.lean`
verbatim under the canonical ASCII namespace `Arxiv2605_14229`.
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

/-- **Problem 7 (Gupta–O'Bryant, 2026).** Is the integer adjacent-gap lower bound for an LM ruler
attained for every positive number of marks? The rulers are translated so that their least mark
is zero. -/
theorem lm_diameter_attains_gap_bound :
    ∀ n : ℕ, 1 ≤ n → ∃ A : Finset ℕ,
      0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n := by
  sorry

/-- **Matching adjacent-gap lower bound.** Every LM ruler $A$ of cardinality $n \ge 1$ with
$0 \in A$ has diameter $A.\mathrm{sup}\;\mathrm{id} \ge \mathrm{gapLowerBound}(n)$. -/
theorem lm_diameter_ge_gap_bound :
    ∀ (A : Finset ℕ), 0 ∈ A → 1 ≤ A.card → IsLMRuler A →
      gapLowerBound A.card ≤ A.sup id := by
  sorry

end Arxiv2605_14229
