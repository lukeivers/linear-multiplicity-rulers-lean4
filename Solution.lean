module

public import LinearMultiplicityRulers

public section

/-!
# Proved Solutions for Linear-Multiplicity Rulers

Connects both advertised theorems in `Challenge.lean` — Problem 7 (`lm_diameter_attains_gap_bound`)
and the matching adjacent-gap lower bound (`lm_diameter_ge_gap_bound`) for Gupta–O'Bryant (2026,
`arXiv:2605.14229v2`, OEIS `A392517`) — to their complete, sorry-free Lean 4.36.0 proofs in
`LinearMultiplicityRulers`.
-/

namespace Arxiv2605_14229

theorem lm_diameter_attains_gap_bound :
    ∀ n : ℕ, 1 ≤ n → ∃ A : Finset ℕ,
      0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n :=
  LinearMultiplicityRulers.lm_diameter_attains_gap_bound

theorem lm_diameter_ge_gap_bound :
    ∀ (A : Finset ℕ), 0 ∈ A → 1 ≤ A.card → IsLMRuler A →
      gapLowerBound A.card ≤ A.sup id :=
  LinearMultiplicityRulers.lm_diameter_ge_gap_bound

end Arxiv2605_14229
