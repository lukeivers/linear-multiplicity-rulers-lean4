module

public import LinearMultiplicityRulers.Defs
import Mathlib.Tactic

/-!
# Matching Adjacent-Gap Lower Bound (`lm_diameter_ge_gap_bound`)

Proves the matching lower bound showing that `gapLowerBound n` is the exact optimal diameter of an
LM ruler on `n ≥ 1` marks:

  `∀ (A : Finset ℕ), 0 ∈ A → 1 ≤ A.card → IsLMRuler A → gapLowerBound A.card ≤ A.sup id`.

## Proof Outline

For `A.card = 1`, `gapLowerBound 1 = 0 ≤ A.sup id`. For `n = A.card ≥ 2`, write
`n = k * (k - 1) / 2 + 1 + r` with `k ≥ 2` and `0 ≤ r < k`, so `m := n - 1 = k * (k - 1) / 2 + r`.
Order the elements of `A` as `0 = a₀ < a₁ < ⋯ < aₘ ≤ A.sup id` via `A.orderIsoOfFin`, and let
`g i := a_{i+1} - a_i ≥ 1` be the `m` adjacent gaps. Then:
1. Telescoping gives `∑ i : Fin m, g i = aₘ ≤ A.sup id`.
2. For every `d ≥ 1`, `i ↦ a_i` injects `{i : Fin m | g i = d}` into `A.filter (· + d ∈ A)`, so
   `#{i | g i = d} ≤ d - 1` (using `IsLMRuler A` when `d ≤ A.sup id` and emptiness when
   `d > A.sup id`).
3. Summing `k + 1 ≤ g i + (k + 1 - g i)` over `i : Fin m` and grouping the second term by
   `d = g i ∈ {1, …, k}` yields
   `m * (k + 1) ≤ (∑ i, g i) + ∑_{d=1}^{k} (d - 1) * (k + 1 - d) = (∑ i, g i) + k*(k-1)*(k+1)/6`,
   which rearranges directly to
   `gapLowerBound n = k * (k - 1) * (k + 1) / 3 + r * (k + 1) ≤ ∑ i, g i ≤ A.sup id`.
-/

namespace LinearMultiplicityRulers

open Arxiv2605_14229

section LowerBoundHelpers

private lemma lb_two_dvd_mul_succ (k : ℕ) : 2 ∣ k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma lb_two_dvd_mul_pred (k : ℕ) : 2 ∣ k * (k - 1) := by
  cases k with
  | zero => simp
  | succ k' => simpa [Nat.mul_comm] using lb_two_dvd_mul_succ k'

private lemma lb_flatMap_replicate_length (k : ℕ) :
    ((List.range k).flatMap fun i => List.replicate (i + 1) (i + 2)).length =
      k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      List.flatMap_singleton, List.length_replicate]
    rcases lb_two_dvd_mul_succ k with ⟨q1, hq1⟩
    rcases lb_two_dvd_mul_succ (k + 1) with ⟨q2, hq2⟩
    have hq2' : (k + 1) * (k + 2) = 2 * q2 := by simpa [Nat.add_assoc] using hq2
    have hEq : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by ring
    omega

private lemma lb_flatMap_replicate_sum (k : ℕ) :
    ((List.range k).flatMap fun i => List.replicate (i + 1) (i + 2)).sum =
      k * (k + 1) * (k + 2) / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih,
      List.flatMap_singleton, List.sum_replicate, smul_eq_mul]
    have hdiv3 : 3 ∣ k * (k + 1) * (k + 2) := by
      have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with h0 | h1 | h2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _
      · have : (k + 2) % 3 = 0 := by omega
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) _
      · have : (k + 1) % 3 = 0 := by omega
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) _) _
    have hdiv3' : 3 ∣ (k + 1) * (k + 2) * (k + 3) := by
      have : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
      rcases this with h0 | h1 | h2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _
      · have : (k + 3) % 3 = 0 := by omega
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) _
      · have : (k + 2) % 3 = 0 := by omega
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) _) _
    rcases hdiv3 with ⟨q1, hq1⟩
    rcases hdiv3' with ⟨q2, hq2⟩
    have hEq : k * (k + 1) * (k + 2) + 3 * ((k + 1) * (k + 2)) = (k + 1) * (k + 2) * (k + 3) := by ring
    have hq1' : k * (k + 1) * (k + 2) / 3 = q1 := by omega
    have hq2' : (k + 1) * (k + 2) * (k + 3) / 3 = q2 := by omega
    rw [hq1', hq2']
    have hq3 : 3 * q1 + 3 * ((k + 1) * (k + 2)) = 3 * q2 := by linarith
    omega

private lemma lb_gapLowerBound_eq (k r : ℕ) (hk : 1 ≤ k) (hr : r < k) :
    gapLowerBound (k * (k - 1) / 2 + 1 + r) =
      k * (k - 1) * (k + 1) / 3 + r * (k + 1) := by
  unfold gapLowerBound
  set n := k * (k - 1) / 2 + 1 + r with hn_def
  have hn_sub : n - 1 = k * (k - 1) / 2 + r := by omega
  rw [hn_sub]
  have hk_le_n : k ≤ n := by
    rcases lb_two_dvd_mul_pred k with ⟨q, hq⟩
    have hq_eq : k * (k - 1) / 2 = q := by omega
    rw [hn_def, hq_eq]
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => omega
      | succ k'' =>
        cases k'' with
        | zero => omega
        | succ k''' =>
          simp only [Nat.add_sub_cancel] at hq
          nlinarith
  have hrange : List.range n = List.range (k - 1) ++ ([k - 1] ++
      (List.range (n - k)).map (fun x => k + x)) := by
    have h1 : List.range n = List.range k ++ (List.range (n - k)).map (fun x => k + x) := by
      have hkn : k + (n - k) = n := by omega
      conv_lhs => rw [← hkn]
      exact List.range_add
    have h2 : List.range k = List.range (k - 1) ++ [k - 1] := by
      cases k with
      | zero => omega
      | succ k' => simpa using List.range_succ
    rw [h1, h2, List.append_assoc]
  rw [hrange, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hlen1 : ((List.range (k - 1)).flatMap fun i => List.replicate (i + 1) (i + 2)).length =
      k * (k - 1) / 2 := by
    rw [lb_flatMap_replicate_length]
    have : k - 1 + 1 = k := by omega
    rw [this, Nat.mul_comm]
  rw [List.take_append, List.take_of_length_le (by omega), hlen1, Nat.add_sub_cancel_left]
  have hlen2 : (List.replicate (k - 1 + 1) (k - 1 + 2)).length = k := by
    rw [List.length_replicate]; omega
  rw [List.take_append]
  have htake2 : (List.replicate (k - 1 + 1) (k - 1 + 2)).take r = List.replicate r (k + 1) := by
    rw [List.take_replicate]
    have hmin : min r (k - 1 + 1) = r := by omega
    have hk2 : k - 1 + 2 = k + 1 := by omega
    rw [hmin, hk2]
  have hzero : r - (List.replicate (k - 1 + 1) (k - 1 + 2)).length = 0 := by omega
  rw [htake2, hzero, List.take_zero, List.append_nil, List.sum_append,
    lb_flatMap_replicate_sum, List.sum_replicate, smul_eq_mul]
  have h1 : k - 1 + 1 = k := by omega
  have h2 : k - 1 + 2 = k + 1 := by omega
  rw [h1, h2]
  have hmul : (k - 1) * k * (k + 1) = k * (k - 1) * (k + 1) := by ring
  rw [hmul]

private lemma lb_exists_kr_decomp (n : ℕ) (hn : 2 ≤ n) :
    ∃ k r : ℕ, 2 ≤ k ∧ r < k ∧ n = k * (k - 1) / 2 + 1 + r := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; exact ⟨2, 0, by omega, by omega, by decide⟩
    · obtain ⟨k, r, hk, hr, hEq⟩ := ih (by omega)
      by_cases hlast : r + 1 < k
      · exact ⟨k, r + 1, hk, hlast, by omega⟩
      · refine ⟨k + 1, 0, by omega, by omega, ?_⟩
        have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
          obtain ⟨q1, hq1⟩ := lb_two_dvd_mul_pred k
          obtain ⟨q2, hq2⟩ := lb_two_dvd_mul_succ k
          have hEq2 : (k + 1) * k = k * (k - 1) + 2 * k := by
            cases k with
            | zero => omega
            | succ k' =>
              simp only [Nat.add_sub_cancel]
              ring
          have hq2' : (k + 1) * k = 2 * q2 := by rw [Nat.mul_comm]; exact hq2
          omega
        have : (k + 1) - 1 = k := by omega
        rw [this, htri]
        omega

/-- Closed form `6 * ∑ d ∈ Icc 1 k, (d - 1) * (k + 1 - d) = k * (k - 1) * (k + 1)`. -/
private lemma six_mul_sum_gap_slack (k : ℕ) :
    6 * (∑ d ∈ Finset.Icc 1 k, (d - 1) * (k + 1 - d)) = k * (k - 1) * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hshift :
        ∑ d ∈ Finset.Icc 1 k, (d - 1) * (k + 1 + 1 - d) =
          (∑ d ∈ Finset.Icc 1 k, (d - 1) * (k + 1 - d)) +
          (∑ d ∈ Finset.Icc 1 k, (d - 1)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hsub : k + 1 + 1 - d = (k + 1 - d) + 1 := by omega
      rw [hsub, Nat.mul_add, Nat.mul_one]
    have htri : 2 * (∑ d ∈ Finset.Icc 1 k, (d - 1)) = k * (k - 1) := by
      clear ih hsplit hshift
      induction k with
      | zero => simp
      | succ j ihj =>
        have hs : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
        simp only [Nat.add_sub_cancel]
        cases j with
        | zero => simp
        | succ j' =>
          simp only [Nat.add_sub_cancel] at ihj ⊢
          nlinarith
    rw [hshift]
    have hlast : (k + 1 - 1) * (k + 1 + 1 - (k + 1)) = k := by simp
    rw [hlast]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel] at ih htri ⊢
      nlinarith

/-- Telescoping sum of adjacent differences of a monotone function `a : Fin (m + 1) → ℕ`. -/
private lemma sum_adj_gaps_eq {m : ℕ} (a : Fin (m + 1) → ℕ)
    (hmono : ∀ i j : Fin (m + 1), i ≤ j → a i ≤ a j) :
    (∑ i : Fin m, (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩)) + a ⟨0, by omega⟩ =
      a ⟨m, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i => a ⟨i.1, by omega⟩) (fun i j hij => hmono ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij)
    have hle : a ⟨m, by omega⟩ ≤ a ⟨m + 1, by omega⟩ :=
      hmono ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (by simp [Fin.le_def])
    dsimp only [Fin.val_castSucc, Fin.val_last] at hih ⊢
    omega

end LowerBoundHelpers

public section

/-- **Matching adjacent-gap lower bound:** every LM ruler `A` of cardinality `n ≥ 1` with `0 ∈ A`
has diameter `A.sup id ≥ gapLowerBound n`. -/
theorem lm_diameter_ge_gap_bound :
    ∀ (A : Finset ℕ), 0 ∈ A → 1 ≤ A.card → IsLMRuler A →
      gapLowerBound A.card ≤ A.sup id := by
  intro A h0 hcard hLM
  by_cases hn1 : A.card = 1
  · rw [hn1]
    simp [gapLowerBound]
  · obtain ⟨k, r, hk, hr, hn_eq⟩ := lb_exists_kr_decomp A.card (by omega)
    set m := A.card - 1 with hm_def
    have hm_eq : m = k * (k - 1) / 2 + r := by omega
    have hcard_eq : A.card = m + 1 := by omega
    let e : Fin (m + 1) ≃o A := A.orderIsoOfFin hcard_eq
    let a : Fin (m + 1) → ℕ := fun i => (e i : ℕ)
    have ha_mem : ∀ i : Fin (m + 1), a i ∈ A := fun i => (e i).2
    have ha_strict : StrictMono a := fun i j hij => e.strictMono hij
    have ha_mono : ∀ i j : Fin (m + 1), i ≤ j → a i ≤ a j :=
      fun i j hij => ha_strict.monotone hij
    have ha_zero : a ⟨0, by omega⟩ = 0 := by
      have h0le : a ⟨0, by omega⟩ ≤ 0 := by
        obtain ⟨i0, hi0⟩ := e.surjective ⟨0, h0⟩
        have hle := ha_mono ⟨0, by omega⟩ i0 (Nat.zero_le _)
        have : a i0 = 0 := congrArg Subtype.val hi0
        omega
      omega
    have ha_last_le : a ⟨m, by omega⟩ ≤ A.sup id :=
      Finset.le_sup (f := id) (ha_mem ⟨m, by omega⟩)
    let g : Fin m → ℕ := fun i => a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩
    have hg_pos : ∀ i : Fin m, 1 ≤ g i := by
      intro i
      have hlt : a ⟨i.1, by omega⟩ < a ⟨i.1 + 1, by omega⟩ :=
        ha_strict (by simp [Fin.lt_def])
      dsimp only [g]
      omega
    have hg_le_sup : ∀ i : Fin m, g i ≤ A.sup id := by
      intro i
      have hle : a ⟨i.1 + 1, by omega⟩ ≤ a ⟨m, by omega⟩ :=
        ha_mono ⟨i.1 + 1, by omega⟩ ⟨m, by omega⟩ (by simp [Fin.le_def])
      dsimp only [g]
      omega
    have hsum_g : ∑ i : Fin m, g i = a ⟨m, by omega⟩ := by
      have htel := sum_adj_gaps_eq a ha_mono
      rw [ha_zero, Nat.add_zero] at htel
      exact htel
    have hfreq : ∀ d : ℕ, 1 ≤ d → (Finset.univ.filter fun i : Fin m => g i = d).card ≤ d - 1 := by
      intro d hd1
      by_cases hdsup : d ≤ A.sup id
      · have hcard_le :
            (Finset.univ.filter fun i : Fin m => g i = d).card ≤ differenceCount A d := by
          unfold differenceCount
          apply Finset.card_le_card_of_injOn (fun i : Fin m => a ⟨i.1, by omega⟩)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            refine ⟨ha_mem ⟨i.1, by omega⟩, ?_⟩
            have hlt : a ⟨i.1, by omega⟩ < a ⟨i.1 + 1, by omega⟩ :=
              ha_strict (by simp [Fin.lt_def])
            have hadd : a ⟨i.1, by omega⟩ + d = a ⟨i.1 + 1, by omega⟩ := by
              dsimp only [g] at hi
              omega
            rw [hadd]
            exact ha_mem ⟨i.1 + 1, by omega⟩
          · intro i _ j _ hij
            have hfin : (⟨i.1, by omega⟩ : Fin (m + 1)) = ⟨j.1, by omega⟩ :=
              ha_strict.injective hij
            exact Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) hfin)
        exact le_trans hcard_le (hLM d (Finset.mem_Icc.2 ⟨hd1, hdsup⟩))
      · have hempty : (Finset.univ.filter fun i : Fin m => g i = d) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _ hgi
          have := hg_le_sup i
          omega
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
    have hdual : m * (k + 1) ≤ (∑ i : Fin m, g i) + (∑ i : Fin m, (k + 1 - g i)) := by
      have h1 : ∑ _i : Fin m, (k + 1) ≤ ∑ i : Fin m, (g i + (k + 1 - g i)) :=
        Finset.sum_le_sum fun i _ => by omega
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Finset.sum_add_distrib] at h1
      exact h1
    have hslack_eq :
        ∑ i : Fin m, (k + 1 - g i) =
          ∑ d ∈ Finset.Icc 1 k,
            (Finset.univ.filter fun i : Fin m => g i = d).card * (k + 1 - d) := by
      have hfilt :
          ∑ i : Fin m, (k + 1 - g i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => g i ∈ Finset.Icc 1 k), (k + 1 - g i) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hnot
        have hpos := hg_pos i
        omega
      rw [hfilt]
      have hfiber := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun i : Fin m => g i ∈ Finset.Icc 1 k))
        (t := Finset.Icc 1 k)
        (g := g)
        (f := fun i => k + 1 - g i)
        (fun i hi => (Finset.mem_filter.1 hi).2)
      rw [← hfiber]
      apply Finset.sum_congr rfl
      intro d hd
      have hset :
          (Finset.univ.filter (fun i : Fin m => g i ∈ Finset.Icc 1 k)).filter (fun i => g i = d) =
            Finset.univ.filter (fun i : Fin m => g i = d) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hd, h⟩⟩
      rw [hset]
      have hconst :
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => g i = d), (k + 1 - g i) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin m => g i = d), (k + 1 - d) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.1 hi).2]
      rw [hconst, Finset.sum_const, smul_eq_mul]
    have hslack_le :
        ∑ i : Fin m, (k + 1 - g i) ≤ ∑ d ∈ Finset.Icc 1 k, (d - 1) * (k + 1 - d) := by
      rw [hslack_eq]
      exact Finset.sum_le_sum fun d hd =>
        Nat.mul_le_mul_right (k + 1 - d) (hfreq d (Finset.mem_Icc.1 hd).1)
    have h6 := six_mul_sum_gap_slack k
    have hgap := lb_gapLowerBound_eq k r (by omega) hr
    rw [hn_eq, hgap]
    rcases lb_two_dvd_mul_pred k with ⟨q2, hq2⟩
    have hm_q2 : m = q2 + r := by omega
    have hdiv3 : 3 ∣ k * (k - 1) * (k + 1) := by
      have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with h0 | h1 | h2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _
      · have : (k - 1) % 3 = 0 := by omega
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) _) _
      · have : (k + 1) % 3 = 0 := by omega
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) _
    rcases hdiv3 with ⟨q3, hq3⟩
    have hq3_eq : k * (k - 1) * (k + 1) / 3 = q3 := by omega
    rw [hq3_eq]
    have h6_rel : 6 * q2 * (k + 1) = 3 * (k * (k - 1) * (k + 1)) := by
      have : 2 * q2 = k * (k - 1) := by omega
      nlinarith
    have h6_bound : 6 * m * (k + 1) ≤ 6 * A.sup id + k * (k - 1) * (k + 1) := by
      nlinarith [hdual, hslack_le, h6, hsum_g, ha_last_le]
    nlinarith [h6_bound, h6_rel, hm_q2, hq3]

end

end LinearMultiplicityRulers
