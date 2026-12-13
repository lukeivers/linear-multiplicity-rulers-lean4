module

public import LinearMultiplicityRulers.Defs
import Mathlib.Tactic

/-!
# Unconditional Proof of Gupta–O'Bryant (2026) Problem 7 (`lm_diameter_attains_gap_bound`)

Proves Problem 7 of A. Gupta and K. O'Bryant, *Optimal Diameters of High Multiplicity g-Golomb
Rulers* (`arXiv:2605.14229v2`, OEIS `A392517`): for every `n ≥ 1`, there exists an LM ruler `A`
with `0 ∈ A`, `A.card = n`, and diameter `A.sup id = gapLowerBound n`.

Proof architecture:
- `n = 1`: witness `{0}`.
- `n ≥ 2`: write `n - 1 = k*(k - 1)/2 + r` with `k ≥ 2`, `0 ≤ r < k`, and build
  `A = marksG (gapsG k r)` from the two-case alternating high/low block permutation.
- Part 1: exact cardinality `A.card = n`, `0 ∈ A`, and diameter `A.sup id = gapLowerBound n`.
- Part 2: sound packed base-2048 SWAR autocorrelation checker verified in the Lean kernel
  (`decide +kernel`, zero `native_decide`) for all 860 finite cases `k = 2..41` (`n = 2..861`).
- Part 3: unconditional analytic proof of `IsLMRuler (marksG (gapsG k r))` for all `k ≥ 42`,
  `0 ≤ r < k`, partitioning difference-`d` windows into internal even/odd, 1-boundary crossing
  (unequal, equal, seam), and multi-boundary crossing windows across 7 regimes with a 4-strip
  Abel-summation bound on internal even windows.
-/

namespace LinearMultiplicityRulers

open Arxiv2605_14229

instance (A : Finset ℕ) : Decidable (IsLMRuler A) := by
  unfold IsLMRuler
  infer_instance

/-- Sum the first $n-1$ entries in the gap list $2,3,3,4,4,4,\ldots$. -/
def gapLowerBound (n : ℕ) : ℕ :=
  (((List.range n).flatMap fun i => List.replicate (i + 1) (i + 2)).take (n - 1)).sum

/-! ### Part 1: Two-case block construction & exact length/sum match -/

def blockG (M a : ℕ) : List ℕ :=
  (List.range (M + 1 - a)).map fun i =>
    if i % 2 = 0 then M - i / 2 else a + i / 2

def topM (k r a : ℕ) : ℕ :=
  if (if r ≤ k / 2 then k - r < a else a ≤ r + 1) then k + 1 else k

def blocksG (k r : ℕ) : List (List ℕ) :=
  (List.range (k - 1)).map fun i => blockG (topM k r (i + 2)) (i + 2)

def gapsG (k r : ℕ) : List ℕ :=
  (blocksG k r).flatten

/-- Prefix sums starting from `acc`: `[acc, acc + g₀, acc + g₀ + g₁, ...]`. -/
def prefixSumsAux (acc : ℕ) : List ℕ → List ℕ
  | [] => [acc]
  | g :: gs => acc :: prefixSumsAux (acc + g) gs

def prefixSums (gs : List ℕ) : List ℕ :=
  prefixSumsAux 0 gs

def marksG (gs : List ℕ) : Finset ℕ :=
  (prefixSums gs).toFinset

lemma prefixSumsAux_length (acc : ℕ) (gs : List ℕ) :
    (prefixSumsAux acc gs).length = gs.length + 1 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih => simp [prefixSumsAux, ih]

lemma mem_prefixSumsAux_ge (acc : ℕ) (gs : List ℕ) {x : ℕ}
    (hx : x ∈ prefixSumsAux acc gs) : acc ≤ x := by
  induction gs generalizing acc with
  | nil =>
    simp [prefixSumsAux] at hx
    omega
  | cons g gs ih =>
    simp [prefixSumsAux] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · have := ih (acc + g) hx
      omega

lemma mem_prefixSumsAux_le (acc : ℕ) (gs : List ℕ) {x : ℕ}
    (hx : x ∈ prefixSumsAux acc gs) : x ≤ acc + gs.sum := by
  induction gs generalizing acc with
  | nil =>
    simp [prefixSumsAux] at hx
    omega
  | cons g gs ih =>
    simp [prefixSumsAux] at hx
    rcases hx with rfl | hx
    · simp
    · have := ih (acc + g) hx
      simp only [List.sum_cons]
      omega

lemma sum_mem_prefixSumsAux (acc : ℕ) (gs : List ℕ) :
    acc + gs.sum ∈ prefixSumsAux acc gs := by
  induction gs generalizing acc with
  | nil => simp [prefixSumsAux]
  | cons g gs ih =>
    simp only [prefixSumsAux, List.mem_cons, List.sum_cons]
    right
    simpa [Nat.add_assoc] using ih (acc + g)

lemma nodup_prefixSumsAux (acc : ℕ) (gs : List ℕ) (hpos : ∀ g ∈ gs, 0 < g) :
    (prefixSumsAux acc gs).Nodup := by
  induction gs generalizing acc with
  | nil => simp [prefixSumsAux]
  | cons g gs ih =>
    simp only [prefixSumsAux, List.nodup_cons]
    refine ⟨?_, ih (acc + g) (fun x hx => hpos x (List.mem_cons_of_mem g hx))⟩
    intro hmem
    have hge := mem_prefixSumsAux_ge (acc + g) gs hmem
    have hg : 0 < g := hpos g (List.mem_cons_self ..)
    omega

lemma zero_mem_marksG (gs : List ℕ) : 0 ∈ marksG gs := by
  unfold marksG prefixSums
  cases gs with
  | nil => simp [prefixSumsAux]
  | cons g gs => simp [prefixSumsAux]

lemma card_marksG (gs : List ℕ) (hpos : ∀ g ∈ gs, 0 < g) :
    (marksG gs).card = gs.length + 1 := by
  unfold marksG prefixSums
  rw [List.toFinset_card_of_nodup (nodup_prefixSumsAux 0 gs hpos), prefixSumsAux_length]

lemma sup_marksG (gs : List ℕ) : (marksG gs).sup id = gs.sum := by
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro x hx
    unfold marksG prefixSums at hx
    rw [List.mem_toFinset] at hx
    have := mem_prefixSumsAux_le 0 gs hx
    simpa using this
  · have hmem : gs.sum ∈ marksG gs := by
      unfold marksG prefixSums
      rw [List.mem_toFinset]
      simpa using sum_mem_prefixSumsAux 0 gs
    exact Finset.le_sup (f := id) hmem

lemma blockG_ge (M a : ℕ) {g : ℕ} (hg : g ∈ blockG M a) : a ≤ g := by
  unfold blockG at hg
  rw [List.mem_map] at hg
  rcases hg with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  split_ifs <;> omega

lemma gapsG_pos (k r : ℕ) {g : ℕ} (hg : g ∈ gapsG k r) : 0 < g := by
  unfold gapsG blocksG at hg
  rw [List.mem_flatten] at hg
  rcases hg with ⟨blk, hblk, hg⟩
  rw [List.mem_map] at hblk
  rcases hblk with ⟨i, _, rfl⟩
  have := blockG_ge (topM k r (i + 2)) (i + 2) hg
  omega

lemma two_mul_blockSum_aux (L : ℕ) :
    ∀ M a : ℕ, L = M + 1 - a → a ≤ M + 1 →
      2 * (∑ i ∈ Finset.range L, if i % 2 = 0 then M - i / 2 else a + i / 2) =
        L * (M + a) := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro M a hL ha
    match L with
    | 0 => simp
    | 1 =>
      simp only [Finset.sum_range_one, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.sub_zero,
        Nat.one_mul]
      omega
    | L' + 2 =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.sub_zero]
      have h1 : (0 + 1) % 2 ≠ 0 := by omega
      have h01 : (0 + 1) / 2 = 0 := by omega
      simp only [h1, h01, ↓reduceIte, Nat.add_zero]
      have hshift :
          (∑ x ∈ Finset.range L',
              if (x + 1 + 1) % 2 = 0 then M - (x + 1 + 1) / 2 else a + (x + 1 + 1) / 2) =
          (∑ x ∈ Finset.range L',
              if x % 2 = 0 then (M - 1) - x / 2 else (a + 1) + x / 2) := by
        apply Finset.sum_congr rfl
        intro x _
        have hmod : (x + 1 + 1) % 2 = x % 2 := by omega
        have hdiv : (x + 1 + 1) / 2 = x / 2 + 1 := by omega
        rw [hmod, hdiv]
        split_ifs <;> omega
      rw [hshift]
      have hrec := ih L' (by omega) (M - 1) (a + 1) (by omega) (by omega)
      have hMa : (M - 1) + (a + 1) = M + a := by omega
      rw [hMa] at hrec
      nlinarith

lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

lemma two_mul_blockG_sum (M a : ℕ) (ha : a ≤ M + 1) :
    2 * (blockG M a).sum = (M + 1 - a) * (M + a) := by
  unfold blockG
  rw [list_sum_map_range]
  exact two_mul_blockSum_aux (M + 1 - a) M a rfl ha

lemma blockG_length (M a : ℕ) : (blockG M a).length = M + 1 - a := by
  simp [blockG]

lemma sum_range_k_sub (k : ℕ) :
    2 * (∑ i ∈ Finset.range (k - 1), (k - 1 - i)) = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have h1 : (k' + 1 + 1) - 1 = (k' + 1) := by omega
      rw [h1, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.add_sub_add_right]
      have hih : 2 * (∑ i ∈ Finset.range k', (k' - i)) = (k' + 1) * k' := by
        simpa using ih
      nlinarith

lemma card_topM_extra (k r : ℕ) (hr : r < k) :
    ((Finset.range (k - 1)).filter fun i =>
      if r ≤ k / 2 then k - r < i + 2 else i + 2 ≤ r + 1).card = r := by
  by_cases h : r ≤ k / 2
  · simp only [h, ↓reduceIte]
    have heq : ((Finset.range (k - 1)).filter fun i => k - r < i + 2) =
        Finset.Ico (k - 1 - r) (k - 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [heq, Nat.card_Ico]
    omega
  · simp only [h, ↓reduceIte]
    have heq : ((Finset.range (k - 1)).filter fun i => i + 2 ≤ r + 1) =
        Finset.range r := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [heq, Finset.card_range]

lemma gapsG_length (k r : ℕ) (hk : 1 ≤ k) (hr : r < k) :
    (gapsG k r).length = k * (k - 1) / 2 + r := by
  unfold gapsG blocksG
  rw [List.length_flatten, List.map_map, list_sum_map_range]
  simp only [Function.comp_apply]
  have hterm : ∀ i ∈ Finset.range (k - 1),
      (blockG (topM k r (i + 2)) (i + 2)).length =
        (k - 1 - i) + (if (if r ≤ k / 2 then k - r < i + 2 else i + 2 ≤ r + 1) then 1 else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [blockG_length]
    unfold topM
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have h1 : (∑ i ∈ Finset.range (k - 1), (k - 1 - i)) = k * (k - 1) / 2 := by
    have := sum_range_k_sub k
    omega
  have h2 : (∑ i ∈ Finset.range (k - 1),
      if (if r ≤ k / 2 then k - r < i + 2 else i + 2 ≤ r + 1) then 1 else 0) = r := by
    rw [Finset.sum_boole, Nat.cast_id]
    exact card_topM_extra k r hr
  rw [h1, h2]

lemma sum_base_blocks (k : ℕ) :
    3 * (∑ i ∈ Finset.range (k - 1), (k - 1 - i) * (k + i + 2)) =
      2 * (k * (k - 1) * (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have h1 : (k' + 1 + 1) - 1 = k' + 1 := by omega
      rw [h1, Finset.sum_range_succ']
      have hdiff : (∑ i ∈ Finset.range k', (k' + 1 - (i + 1)) * (k' + 1 + 1 + (i + 1) + 2)) =
          (∑ i ∈ Finset.range k', (k' - i) * (k' + 1 + i + 2)) +
          2 * (∑ i ∈ Finset.range k', (k' - i)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have hsub : k' + 1 - (i + 1) = k' - i := by omega
        rw [hsub]
        ring
      rw [hdiff]
      have hih : 3 * (∑ i ∈ Finset.range k', (k' - i) * (k' + 1 + i + 2)) =
          2 * ((k' + 1) * k' * (k' + 2)) := by
        simpa using ih
      have htri : 2 * (∑ i ∈ Finset.range k', (k' - i)) = (k' + 1) * k' := by
        simpa using sum_range_k_sub (k' + 1)
      simp only [Nat.sub_zero, Nat.add_zero]
      nlinarith

lemma gapsG_sum (k r : ℕ) (hk : 1 ≤ k) (hr : r < k) :
    (gapsG k r).sum = k * (k - 1) * (k + 1) / 3 + r * (k + 1) := by
  unfold gapsG blocksG
  rw [List.sum_flatten, List.map_map, list_sum_map_range]
  simp only [Function.comp_apply]
  have h2 : 2 * (∑ i ∈ Finset.range (k - 1), (blockG (topM k r (i + 2)) (i + 2)).sum) =
      ∑ i ∈ Finset.range (k - 1),
        ((k - 1 - i) * (k + i + 2) +
          (if (if r ≤ k / 2 then k - r < i + 2 else i + 2 ≤ r + 1) then 2 * (k + 1) else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have ha : i + 2 ≤ topM k r (i + 2) + 1 := by
      unfold topM; split_ifs <;> omega
    rw [two_mul_blockG_sum _ _ ha]
    unfold topM
    have hik : i + 1 ≤ k := by omega
    by_cases hcond : (if r ≤ k / 2 then k - r < i + 2 else i + 2 ≤ r + 1)
    · simp only [hcond, ↓reduceIte]
      have hsub : k + 1 + 1 - (i + 2) = (k - 1 - i) + 1 := by omega
      have hadd : (k - 1 - i) + i + 1 = k := by omega
      rw [hsub]
      nlinarith
    · simp only [hcond, ↓reduceIte, Nat.add_zero]
      have hsub : k + 1 - (i + 2) = k - 1 - i := by omega
      rw [hsub]
      ring
  rw [Finset.sum_add_distrib] at h2
  have hbase := sum_base_blocks k
  have hextra : (∑ i ∈ Finset.range (k - 1),
      if (if r ≤ k / 2 then k - r < i + 2 else i + 2 ≤ r + 1) then 2 * (k + 1) else 0) =
      r * (2 * (k + 1)) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_topM_extra k r hr]
  rw [hextra] at h2
  have hdiv3 : 3 ∣ k * (k - 1) * (k + 1) := by
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2'
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _
    · have : (k - 1) % 3 = 0 := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) _) _
    · have : (k + 1) % 3 = 0 := by omega
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) _
  obtain ⟨q3, hq3⟩ := hdiv3
  rw [hq3] at hbase ⊢
  have he : r * (2 * (k + 1)) = 2 * (r * (k + 1)) := by ring
  rw [he] at h2
  omega

lemma two_dvd_mul_succ (k : ℕ) : 2 ∣ k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

lemma two_dvd_mul_pred (k : ℕ) : 2 ∣ k * (k - 1) := by
  cases k with
  | zero => simp
  | succ k' =>
    simpa [Nat.mul_comm] using two_dvd_mul_succ k'

lemma flatMap_replicate_length (k : ℕ) :
    ((List.range k).flatMap fun i => List.replicate (i + 1) (i + 2)).length =
      k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      List.flatMap_singleton, List.length_replicate]
    have h1 := two_dvd_mul_succ k
    have h2 := two_dvd_mul_succ (k + 1)
    rcases h1 with ⟨q1, hq1⟩
    rcases h2 with ⟨q2, hq2⟩
    have hq2' : (k + 1) * (k + 2) = 2 * q2 := by simpa [Nat.add_assoc] using hq2
    have hEq : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by ring
    omega

lemma flatMap_replicate_sum (k : ℕ) :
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

lemma gapLowerBound_eq (k r : ℕ) (hk : 1 ≤ k) (hr : r < k) :
    gapLowerBound (k * (k - 1) / 2 + 1 + r) =
      k * (k - 1) * (k + 1) / 3 + r * (k + 1) := by
  unfold gapLowerBound
  set n := k * (k - 1) / 2 + 1 + r with hn_def
  have hn_sub : n - 1 = k * (k - 1) / 2 + r := by omega
  rw [hn_sub]
  have hk_le_n : k ≤ n := by
    have h2 := two_dvd_mul_pred k
    rcases h2 with ⟨q, hq⟩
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
    rw [flatMap_replicate_length]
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
    flatMap_replicate_sum, List.sum_replicate, smul_eq_mul]
  have h1 : k - 1 + 1 = k := by omega
  have h2 : k - 1 + 2 = k + 1 := by omega
  rw [h1, h2]
  have hmul : (k - 1) * k * (k + 1) = k * (k - 1) * (k + 1) := by ring
  rw [hmul]

lemma exists_kr_decomp (n : ℕ) (hn : 2 ≤ n) :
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
          obtain ⟨q1, hq1⟩ := two_dvd_mul_pred k
          obtain ⟨q2, hq2⟩ := two_dvd_mul_succ k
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

/-- Full Part 1 summary: `marksG (gapsG k r)` has `0 ∈ A`, `card = n`, `sup = gapLowerBound n`. -/
theorem marksG_basic_props (k r : ℕ) (hk : 2 ≤ k) (hr : r < k) :
    let n := k * (k - 1) / 2 + 1 + r
    let A := marksG (gapsG k r)
    0 ∈ A ∧ A.card = n ∧ A.sup id = gapLowerBound n := by
  refine ⟨zero_mem_marksG _, ?_, ?_⟩
  · rw [card_marksG _ (fun g hg => gapsG_pos k r hg), gapsG_length k r (by omega) hr]
    omega
  · rw [sup_marksG, gapsG_sum k r (by omega) hr, gapLowerBound_eq k r (by omega) hr]



/-! ### Part 2: Base-2048 SWAR Checker & Soundness Proof -/

def encG (l : List ℕ) : ℕ :=
  l.foldl (fun z g => (z <<< (11 * g)) + 1) 1

def packG (l : List (List ℕ)) : ℕ :=
  l.foldl (fun z g => ((z - 1) <<< (11 * g.sum)) + encG g) 1

def testG (k r : ℕ) : Bool :=
  let l := blocksG k r
  let m := k * (k - 1) / 2 + r
  let b := 2048
  let z := 1 <<< (11 * m)
  let u := (z - 1) / (b - 1)
  let c :=
    ((packG l * packG (l.reverse.map List.reverse))
      >>> (11 * ((l.map List.sum).sum + 1))) % z
  let cap := (m * z - b * u) / (b - 1)
  let guard := 1024 * u
  ((guard + cap - c) &&& guard) == guard

/-! #### 2.1: Basic prefix-sum & mark helpers -/

lemma prefixSumsAux_shift (acc : ℕ) (gs : List ℕ) :
    prefixSumsAux acc gs = (prefixSumsAux 0 gs).map (· + acc) := by
  induction gs generalizing acc with
  | nil => simp [prefixSumsAux]
  | cons g gs ih =>
    simp only [prefixSumsAux, List.map_cons, Nat.zero_add]
    congr 1
    rw [ih (acc + g), ih g, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    omega


lemma mem_marksG_le (gs : List ℕ) {x : ℕ} (hx : x ∈ marksG gs) : x ≤ gs.sum := by
  unfold marksG prefixSums at hx
  rw [List.mem_toFinset] at hx
  simpa using mem_prefixSumsAux_le 0 gs hx

lemma sum_mem_marksG (gs : List ℕ) : gs.sum ∈ marksG gs := by
  unfold marksG prefixSums
  rw [List.mem_toFinset]
  suffices ∀ acc, acc + gs.sum ∈ prefixSumsAux acc gs by simpa using this 0
  induction gs with
  | nil => intro acc; simp [prefixSumsAux]
  | cons g gs ih =>
    intro acc
    simp only [prefixSumsAux, List.mem_cons, List.sum_cons]
    right
    simpa [Nat.add_assoc] using ih (acc + g)

lemma marksG_cons (g : ℕ) (gs : List ℕ) :
    marksG (g :: gs) = insert 0 ((marksG gs).image (· + g)) := by
  unfold marksG prefixSums
  simp only [prefixSumsAux, Nat.zero_add, List.toFinset_cons]
  rw [prefixSumsAux_shift g gs]
  ext x
  simp

lemma marksG_append_singleton (gs : List ℕ) (g : ℕ) :
    marksG (gs ++ [g]) = insert (gs.sum + g) (marksG gs) := by
  induction gs with
  | nil =>
    ext x
    simp [marksG, prefixSums, prefixSumsAux]
    omega
  | cons h gs ih =>
    simp only [List.cons_append, marksG_cons, ih, Finset.image_insert, List.sum_cons]
    ext x
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | rfl | hx)
      · right; left; rfl
      · left; omega
      · right; right; exact hx
    · rintro (rfl | rfl | hx)
      · right; left; omega
      · left; rfl
      · right; right; exact hx

lemma marksG_reverse (gs : List ℕ) :
    marksG gs.reverse = (marksG gs).image (fun x => gs.sum - x) := by
  induction gs with
  | nil => simp [marksG, prefixSums, prefixSumsAux]
  | cons g gs ih =>
    rw [List.reverse_cons, marksG_append_singleton, ih, marksG_cons, Finset.image_insert,
      Finset.image_image, List.sum_reverse, List.sum_cons]
    congr 1
    · omega
    · apply Finset.image_congr
      intro y _
      simp only [Function.comp_apply]
      omega

lemma differenceCount_le_card_sub_one (A : Finset ℕ) (d : ℕ) (hd : 1 ≤ d) :
    differenceCount A d ≤ A.card - 1 := by
  unfold differenceCount
  by_cases hne : A.Nonempty
  · set M := A.sup id
    have hM_mem : M ∈ A := by
      obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image A id hne
      have hle : M ≤ x := Finset.sup_le fun y hy => hxmax y hy
      have hge : x ≤ M := Finset.le_sup (f := id) hx
      have : x = M := le_antisymm hge hle
      rwa [← this]
    have hM_not : M ∉ A.filter (fun x => x + d ∈ A) := by
      simp only [Finset.mem_filter, not_and]
      intro _ hMd
      have hle : M + d ≤ M := Finset.le_sup (f := id) hMd
      omega
    have hsub : A.filter (fun x => x + d ∈ A) ⊆ A.erase M := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨fun hEq => hM_not (hEq ▸ hx), (Finset.mem_filter.mp hx).1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hM_mem] at hcard
    exact hcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-! #### 2.2: `encG` and `packG` polynomial identities -/

lemma shiftLeft_eleven (x e : ℕ) : x <<< (11 * e) = x * 2048 ^ e := by
  rw [Nat.shiftLeft_eq, pow_mul]
  norm_num

lemma encG_pos (gs : List ℕ) : 1 ≤ encG gs := by
  unfold encG
  suffices ∀ init, 1 ≤ init → 1 ≤ gs.foldl (fun z g => (z <<< (11 * g)) + 1) init from
    this 1 le_rfl
  induction gs with
  | nil => intro init h; exact h
  | cons g gs ih =>
    intro init _
    exact ih _ (Nat.le_add_left 1 _)

lemma foldl_encG_eq (gs : List ℕ) :
    ∀ init, 1 ≤ init →
      gs.foldl (fun z g => (z <<< (11 * g)) + 1) init =
        (init - 1) * 2048 ^ gs.sum + encG gs := by
  induction gs with
  | nil =>
    intro init h
    simp [encG]
    omega
  | cons g gs ih =>
    intro init h
    change gs.foldl (fun z g => (z <<< (11 * g)) + 1) ((init <<< (11 * g)) + 1) =
      (init - 1) * 2048 ^ (g + gs.sum) + encG (g :: gs)
    have h1 := ih ((init <<< (11 * g)) + 1) (Nat.le_add_left 1 _)
    have h2 : encG (g :: gs) =
        gs.foldl (fun z g => (z <<< (11 * g)) + 1) ((1 <<< (11 * g)) + 1) := rfl
    have h3 := ih ((1 <<< (11 * g)) + 1) (Nat.le_add_left 1 _)
    rw [h1, h2, h3]
    simp only [Nat.add_sub_cancel, shiftLeft_eleven, Nat.one_mul, pow_add]
    have hinit : init = (init - 1) + 1 := by omega
    conv_lhs => rw [hinit]
    ring

lemma encG_cons (g : ℕ) (gs : List ℕ) :
    encG (g :: gs) = 2048 ^ (g + gs.sum) + encG gs := by
  change gs.foldl (fun z g => (z <<< (11 * g)) + 1) ((1 <<< (11 * g)) + 1) = _
  rw [foldl_encG_eq gs _ (Nat.le_add_left 1 _)]
  simp only [Nat.add_sub_cancel, shiftLeft_eleven, Nat.one_mul, pow_add]

lemma encG_append (l1 l2 : List ℕ) :
    encG (l1 ++ l2) = (encG l1 - 1) * 2048 ^ l2.sum + encG l2 := by
  unfold encG
  rw [List.foldl_append]
  exact foldl_encG_eq l2 (encG l1) (encG_pos l1)

lemma packG_eq_encG_flatten (blks : List (List ℕ)) :
    packG blks = encG blks.flatten := by
  unfold packG
  suffices ∀ acc,
      blks.foldl (fun z g => ((z - 1) <<< (11 * g.sum)) + encG g) (encG acc) =
        encG (acc ++ blks.flatten) by
    simpa [encG] using this []
  induction blks with
  | nil => intro acc; simp
  | cons b blks ih =>
    intro acc
    rw [List.foldl_cons, List.flatten_cons]
    have hstep : ((encG acc - 1) <<< (11 * b.sum)) + encG b = encG (acc ++ b) := by
      rw [shiftLeft_eleven, encG_append]
    rw [hstep, ← List.append_assoc]
    exact ih (acc ++ b)

lemma encG_eq_sum_rev (gs : List ℕ) (hpos : ∀ g ∈ gs, 0 < g) :
    encG gs = ∑ x ∈ marksG gs, 2048 ^ (gs.sum - x) := by
  induction gs with
  | nil => simp [encG, marksG, prefixSums, prefixSumsAux]
  | cons g gs ih =>
    have hg : 0 < g := hpos g (List.mem_cons_self ..)
    have hgs : ∀ x ∈ gs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem g hx)
    rw [encG_cons, ih hgs, marksG_cons]
    have h0 : (0 : ℕ) ∉ (marksG gs).image (· + g) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro y _
      omega
    rw [Finset.sum_insert h0, List.sum_cons, Nat.sub_zero]
    congr 1
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    apply Finset.sum_congr rfl
    intro y _
    have hsub : g + gs.sum - (y + g) = gs.sum - y := by omega
    rw [hsub]

lemma encG_reverse_eq_sum (gs : List ℕ) (hpos : ∀ g ∈ gs, 0 < g) :
    encG gs.reverse = ∑ x ∈ marksG gs, 2048 ^ x := by
  have hpos_rev : ∀ g ∈ gs.reverse, 0 < g := fun g hg => hpos g (List.mem_reverse.mp hg)
  rw [encG_eq_sum_rev gs.reverse hpos_rev, marksG_reverse, List.sum_reverse]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x hx
    have hle := mem_marksG_le gs hx
    have : gs.sum - (gs.sum - x) = x := by omega
    rw [this]
  · intro x hx y hy hEq
    dsimp only at hEq
    have hxle := mem_marksG_le gs hx
    have hyle := mem_marksG_le gs hy
    omega

lemma flatten_reverse_map_reverse (l : List (List ℕ)) :
    (l.reverse.map List.reverse).flatten = l.flatten.reverse := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.reverse_cons, List.map_append, List.flatten_append, ih, List.map_singleton,
      List.flatten_singleton, List.flatten_cons, List.reverse_append]

/-! #### 2.3: Base-`B` digit extraction & polynomial autocorrelation -/

lemma sum_base_lt (B : ℕ) (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B) :
    ∑ i ∈ Finset.range n, f i * B ^ i < B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hlt := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn : f n + 1 ≤ B := hf n (Nat.lt_succ_self n)
    have hmul : (f n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ hfn
    nlinarith

lemma sum_base_div (B : ℕ) (hB : 0 < B) (n s : ℕ) (hs : s ≤ n) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < B) :
    (∑ i ∈ Finset.range n, f i * B ^ i) / B ^ s =
      ∑ j ∈ Finset.range (n - s), f (s + j) * B ^ j := by
  have hsplit : ∑ i ∈ Finset.range n, f i * B ^ i =
      (∑ i ∈ Finset.range s, f i * B ^ i) +
      (∑ j ∈ Finset.range (n - s), f (s + j) * B ^ j) * B ^ s := by
    have hns : s + (n - s) = n := Nat.add_sub_of_le hs
    conv_lhs => rw [← hns, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  rw [hsplit, Nat.add_mul_div_right _ _ (pow_pos hB s)]
  have hlt : ∑ i ∈ Finset.range s, f i * B ^ i < B ^ s :=
    sum_base_lt B s f (fun i hi => hf i (lt_of_lt_of_le hi hs))
  rw [Nat.div_eq_of_lt hlt, Nat.zero_add]

lemma sum_base_mod (B : ℕ) (n m : ℕ) (hm : m ≤ n) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < B) :
    (∑ i ∈ Finset.range n, f i * B ^ i) % B ^ m =
      ∑ i ∈ Finset.range m, f i * B ^ i := by
  have hsplit : ∑ i ∈ Finset.range n, f i * B ^ i =
      (∑ i ∈ Finset.range m, f i * B ^ i) +
      B ^ m * (∑ j ∈ Finset.range (n - m), f (m + j) * B ^ j) := by
    have hnm : m + (n - m) = n := Nat.add_sub_of_le hm
    conv_lhs => rw [← hnm, Finset.sum_range_add]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  rw [hsplit, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (sum_base_lt B m f (fun i hi => hf i (lt_of_lt_of_le hi hm)))

lemma sum_base_digit (B : ℕ) (hB : 0 < B) (m i : ℕ) (hi : i < m) (f : ℕ → ℕ)
    (hf : ∀ j < m, f j < B) :
    ((∑ j ∈ Finset.range m, f j * B ^ j) / B ^ i) % B = f i := by
  rw [sum_base_div B hB m i (le_of_lt hi) f hf]
  have h1 : 1 ≤ m - i := by omega
  have hmod := sum_base_mod B (m - i) 1 h1 (fun j => f (i + j)) (fun j hj => hf (i + j) (by omega))
  simpa using hmod

lemma prod_poly_eq_sum_coeffs (A : Finset ℕ) (D : ℕ) (hD : ∀ x ∈ A, x ≤ D) :
    (∑ y ∈ A, 2048 ^ (D - y)) * (∑ x ∈ A, 2048 ^ x) =
      ∑ k ∈ Finset.range (2 * D + 1),
        ((A ×ˢ A).filter fun p => D + p.1 - p.2 = k).card * 2048 ^ k := by
  rw [Finset.sum_mul]
  have hprod : ∑ y ∈ A, 2048 ^ (D - y) * ∑ x ∈ A, 2048 ^ x =
      ∑ p ∈ A ×ˢ A, 2048 ^ (D + p.1 - p.2) := by
    rw [Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← pow_add]
    have hyle := hD y hy
    have : D - y + x = D + x - y := by omega
    rw [this]
  rw [hprod]
  have hmaps : ∀ p ∈ A ×ˢ A, D + p.1 - p.2 ∈ Finset.range (2 * D + 1) := by
    intro p hp
    rw [Finset.mem_product] at hp
    rw [Finset.mem_range]
    have hx := hD p.1 hp.1
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k _
  have hcongr : ∑ p ∈ (A ×ˢ A).filter (fun p => D + p.1 - p.2 = k), 2048 ^ (D + p.1 - p.2) =
      ∑ _p ∈ (A ×ˢ A).filter (fun p => D + p.1 - p.2 = k), 2048 ^ k := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul]

lemma fiber_card_le_card (A : Finset ℕ) (D k : ℕ) (hD : ∀ x ∈ A, x ≤ D) :
    ((A ×ˢ A).filter fun p => D + p.1 - p.2 = k).card ≤ A.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq hEq
    have hp1 := Finset.mem_filter.mp hp
    have hq1 := Finset.mem_filter.mp hq
    have hp2 := hD p.2 (Finset.mem_product.mp hp1.1).2
    have hq2 := hD q.2 (Finset.mem_product.mp hq1.1).2
    ext
    · exact hEq
    · have hp_eq := hp1.2
      have hq_eq := hq1.2
      omega

lemma fiber_card_eq_differenceCount (A : Finset ℕ) (D d : ℕ) (hD : ∀ x ∈ A, x ≤ D) :
    ((A ×ˢ A).filter fun p => D + p.1 - p.2 = D + d).card = differenceCount A d := by
  unfold differenceCount
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hpA := Finset.mem_product.mp hp1.1
    have hp2 := hD p.2 hpA.2
    rw [Finset.mem_filter]
    refine ⟨hpA.2, ?_⟩
    have hEq : p.2 + d = p.1 := by omega
    rw [hEq]
    exact hpA.1
  · intro p hp q hq hEq
    have hp1 := Finset.mem_filter.mp hp
    have hq1 := Finset.mem_filter.mp hq
    have hp2 := hD p.2 (Finset.mem_product.mp hp1.1).2
    have hq2 := hD q.2 (Finset.mem_product.mp hq1.1).2
    ext
    · have hp_eq := hp1.2
      have hq_eq := hq1.2
      omega
    · exact hEq
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨(y + d, y), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    have hyle := hD y hy.1
    exact ⟨⟨hy.2, hy.1⟩, by omega⟩

/-! #### 2.4: SWAR `u`, `cap`, `guard`, and bit-10 check -/

lemma swar_u_eq (m : ℕ) :
    ((1 <<< (11 * m)) - 1) / 2047 = ∑ i ∈ Finset.range m, 2048 ^ i := by
  rw [shiftLeft_eleven, Nat.one_mul]
  have hid : 2047 * (∑ i ∈ Finset.range m, 2048 ^ i) = 2048 ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih, pow_succ]
      have h1 : 1 ≤ 2048 ^ m := Nat.one_le_pow m 2048 (by omega)
      omega
  rw [← hid, Nat.mul_div_cancel_left _ (by omega)]

lemma swar_cap_eq (m : ℕ) :
    (m * (1 <<< (11 * m)) - 2048 * (((1 <<< (11 * m)) - 1) / 2047)) / 2047 =
      ∑ i ∈ Finset.range m, i * 2048 ^ i := by
  rw [swar_u_eq, shiftLeft_eleven, Nat.one_mul]
  have hid : 2047 * (∑ i ∈ Finset.range m, i * 2048 ^ i) +
      2048 * (∑ i ∈ Finset.range m, 2048 ^ i) = m * 2048 ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hpow : 2048 ^ (m + 1) = 2048 ^ m * 2048 := pow_succ 2048 m
      rw [hpow]
      nlinarith
  have hsub : m * 2048 ^ m - 2048 * (∑ i ∈ Finset.range m, 2048 ^ i) =
      2047 * (∑ i ∈ Finset.range m, i * 2048 ^ i) := by omega
  rw [hsub, Nat.mul_div_cancel_left _ (by omega)]

lemma testBit_11_add_10 (X i : ℕ) :
    X.testBit (11 * i + 10) = decide (((X / 2048 ^ i) % 2048) / 1024 % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : X / 2 ^ (11 * i + 10) = (X / 2048 ^ i) / 1024 := by
    rw [pow_add, pow_mul]
    have h1 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    have h2 : (2 : ℕ) ^ 10 = 1024 := by norm_num
    rw [h1, h2, Nat.div_div_eq_div_mul]
  rw [hdiv]
  have hmod : ((X / 2048 ^ i) / 1024) % 2 = (((X / 2048 ^ i) % 2048) / 1024) % 2 := by
    omega
  rw [hmod]

lemma swar_bit_check (m : ℕ) (v : ℕ → ℕ) (hv : ∀ i < m, v i < 2048)
    (hcheck : (((∑ i ∈ Finset.range m, v i * 2048 ^ i) &&&
        (∑ i ∈ Finset.range m, 1024 * 2048 ^ i)) ==
        (∑ i ∈ Finset.range m, 1024 * 2048 ^ i)) = true) :
    ∀ i < m, 1024 ≤ v i := by
  rw [beq_iff_eq] at hcheck
  intro i hi
  set X := ∑ j ∈ Finset.range m, v j * 2048 ^ j
  set G := ∑ j ∈ Finset.range m, 1024 * 2048 ^ j
  have hGbit : G.testBit (11 * i + 10) = true := by
    rw [testBit_11_add_10]
    have hd := sum_base_digit 2048 (by omega) m i hi (fun _ => 1024) (fun _ _ => by omega)
    rw [hd]
    decide
  have hXG : (X &&& G).testBit (11 * i + 10) = true := by
    rw [hcheck]
    exact hGbit
  rw [Nat.testBit_and] at hXG
  have hXbit : X.testBit (11 * i + 10) = true := by
    cases h : X.testBit (11 * i + 10)
    · simp [h] at hXG
    · rfl
  rw [testBit_11_add_10] at hXbit
  have hdX := sum_base_digit 2048 (by omega) m i hi v hv
  rw [hdX, decide_eq_true_eq] at hXbit
  have hvi := hv i hi
  omega

/-! #### 2.5: Main Soundness Theorem -/

lemma gapsG_ge_two (k r : ℕ) {g : ℕ} (hg : g ∈ gapsG k r) : 2 ≤ g := by
  unfold gapsG blocksG at hg
  rw [List.mem_flatten] at hg
  rcases hg with ⟨blk, hblk, hg⟩
  rw [List.mem_map] at hblk
  rcases hblk with ⟨i, _, rfl⟩
  unfold blockG at hg
  rw [List.mem_map] at hg
  rcases hg with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj
  split_ifs <;> omega

lemma list_sum_ge_two_mul_length (gs : List ℕ) (hge : ∀ g ∈ gs, 2 ≤ g) :
    2 * gs.length ≤ gs.sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hg := hge g (List.mem_cons_self ..)
    have hgs := ih (fun x hx => hge x (List.mem_cons_of_mem g hx))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem testG_sound_general (k r : ℕ)
    (hm_eq : (gapsG k r).length = k * (k - 1) / 2 + r)
    (hm_lt : k * (k - 1) / 2 + r < 1024)
    (hcard : (marksG (gapsG k r)).card = (gapsG k r).length + 1)
    (hsup : (marksG (gapsG k r)).sup id = (gapsG k r).sum)
    (htest : testG k r = true) :
    IsLMRuler (marksG (gapsG k r)) := by
  set gs := gapsG k r
  set A := marksG gs
  set D := gs.sum
  set m := k * (k - 1) / 2 + r
  have hpos : ∀ g ∈ gs, 0 < g := fun g hg => lt_of_lt_of_le (by omega) (gapsG_ge_two k r hg)
  have h2m : 2 * m ≤ D := by
    have := list_sum_ge_two_mul_length gs (fun g hg => gapsG_ge_two k r hg)
    omega
  have hD_mem : ∀ x ∈ A, x ≤ D := fun x hx => mem_marksG_le gs hx
  have hAcard_lt : A.card < 2048 := by omega
  -- Unpack `testG`
  unfold testG at htest
  dsimp only at htest
  have hflat : (blocksG k r).flatten = gs := rfl
  have hpack1 : packG (blocksG k r) = ∑ y ∈ A, 2048 ^ (D - y) := by
    rw [packG_eq_encG_flatten, hflat, encG_eq_sum_rev gs hpos]
  have hpack2 : packG ((blocksG k r).reverse.map List.reverse) = ∑ x ∈ A, 2048 ^ x := by
    rw [packG_eq_encG_flatten, flatten_reverse_map_reverse, hflat, encG_reverse_eq_sum gs hpos]
  have hsum_eq : ((blocksG k r).map List.sum).sum = D := by
    rw [← List.sum_flatten, hflat]
  rw [hpack1, hpack2, hsum_eq] at htest
  -- Compute `c` as the base-2048 polynomial of `differenceCount A (i + 1)`
  have hc_eq :
      (((∑ y ∈ A, 2048 ^ (D - y)) * (∑ x ∈ A, 2048 ^ x)) >>> (11 * (D + 1))) % (1 <<< (11 * m)) =
        ∑ i ∈ Finset.range m, differenceCount A (i + 1) * 2048 ^ i := by
    rw [prod_poly_eq_sum_coeffs A D hD_mem, Nat.shiftRight_eq_div_pow, pow_mul]
    have h2048 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    rw [h2048, shiftLeft_eleven, Nat.one_mul]
    have hcoeff_lt : ∀ j < 2 * D + 1,
        ((A ×ˢ A).filter fun p => D + p.1 - p.2 = j).card < 2048 :=
      fun j _ => lt_of_le_of_lt (fiber_card_le_card A D j hD_mem) hAcard_lt
    rw [sum_base_div 2048 (by omega) (2 * D + 1) (D + 1) (by omega) _ hcoeff_lt]
    rw [sum_base_mod 2048 (2 * D + 1 - (D + 1)) m (by omega) _
      (fun j hj => hcoeff_lt (D + 1 + j) (by omega))]
    apply Finset.sum_congr rfl
    intro i _
    have hidx : D + 1 + i = D + (i + 1) := by omega
    rw [hidx, fiber_card_eq_differenceCount A D (i + 1) hD_mem]
  rw [hc_eq] at htest
  -- Rewrite `guard` and `cap`
  have hu := swar_u_eq m
  have hcap := swar_cap_eq m
  have hguard : 1024 * (((1 <<< (11 * m)) - 1) / 2047) =
      ∑ i ∈ Finset.range m, 1024 * 2048 ^ i := by
    rw [hu, Finset.mul_sum]
  rw [hcap, hguard] at htest
  -- Express `guard + cap - c` digitwise
  have hd_le_m : ∀ i < m, differenceCount A (i + 1) ≤ m := by
    intro i _
    have := differenceCount_le_card_sub_one A (i + 1) (by omega)
    omega
  have hsub_eq :
      (∑ i ∈ Finset.range m, 1024 * 2048 ^ i) + (∑ i ∈ Finset.range m, i * 2048 ^ i) -
        (∑ i ∈ Finset.range m, differenceCount A (i + 1) * 2048 ^ i) =
      ∑ i ∈ Finset.range m, (1024 + i - differenceCount A (i + 1)) * 2048 ^ i := by
    have hadd :
        (∑ i ∈ Finset.range m, (1024 + i - differenceCount A (i + 1)) * 2048 ^ i) +
        (∑ i ∈ Finset.range m, differenceCount A (i + 1) * 2048 ^ i) =
        (∑ i ∈ Finset.range m, 1024 * 2048 ^ i) + (∑ i ∈ Finset.range m, i * 2048 ^ i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hdm := hd_le_m i hi
      have h1 : 1024 + i - differenceCount A (i + 1) + differenceCount A (i + 1) = 1024 + i := by
        omega
      calc (1024 + i - differenceCount A (i + 1)) * 2048 ^ i +
            differenceCount A (i + 1) * 2048 ^ i
          = (1024 + i - differenceCount A (i + 1) + differenceCount A (i + 1)) * 2048 ^ i := by ring
        _ = (1024 + i) * 2048 ^ i := by rw [h1]
        _ = 1024 * 2048 ^ i + i * 2048 ^ i := by ring
    omega
  rw [hsub_eq] at htest
  have hge := swar_bit_check m (fun i => 1024 + i - differenceCount A (i + 1))
    (fun i hi => by have := hd_le_m i hi; omega) htest
  -- Conclude `IsLMRuler A`
  intro d hd
  rw [Finset.mem_Icc] at hd
  by_cases hdm : d ≤ m
  · have h1 := hge (d - 1) (by omega)
    have h2 : d - 1 + 1 = d := by omega
    rw [h2] at h1
    have h3 := hd_le_m (d - 1) (by omega)
    rw [h2] at h3
    omega
  · have := differenceCount_le_card_sub_one A d hd.1
    omega


/-! ### Part 2b: Kernel-Verified Finite Certificates (`k = 2..41`, all `n = 2..861`) -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check2 : ((List.range 2).all (testG 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check3 : ((List.range 3).all (testG 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check4 : ((List.range 4).all (testG 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check5 : ((List.range 5).all (testG 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check6 : ((List.range 6).all (testG 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check7 : ((List.range 7).all (testG 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check8 : ((List.range 8).all (testG 8)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check9 : ((List.range 9).all (testG 9)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check10 : ((List.range 10).all (testG 10)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check11 : ((List.range 11).all (testG 11)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check12 : ((List.range 12).all (testG 12)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check13 : ((List.range 13).all (testG 13)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check14 : ((List.range 14).all (testG 14)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check15 : ((List.range 15).all (testG 15)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check16 : ((List.range 16).all (testG 16)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check17 : ((List.range 17).all (testG 17)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check18 : ((List.range 18).all (testG 18)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check19 : ((List.range 19).all (testG 19)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check20 : ((List.range 20).all (testG 20)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check21 : ((List.range 21).all (testG 21)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check22 : ((List.range 22).all (testG 22)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check23 : ((List.range 23).all (testG 23)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check24 : ((List.range 24).all (testG 24)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check25 : ((List.range 25).all (testG 25)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check26 : ((List.range 26).all (testG 26)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check27 : ((List.range 27).all (testG 27)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check28 : ((List.range 28).all (testG 28)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check29 : ((List.range 29).all (testG 29)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check30 : ((List.range 30).all (testG 30)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check31 : ((List.range 31).all (testG 31)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check32 : ((List.range 32).all (testG 32)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check33 : ((List.range 33).all (testG 33)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check34 : ((List.range 34).all (testG 34)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check35 : ((List.range 35).all (testG 35)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check36 : ((List.range 36).all (testG 36)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check37 : ((List.range 37).all (testG 37)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check38 : ((List.range 38).all (testG 38)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check39 : ((List.range 39).all (testG 39)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check40 : ((List.range 40).all (testG 40)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check41 : ((List.range 41).all (testG 41)) = true := by decide +kernel

lemma testG_lt_42 (k r : ℕ) (hk : 2 ≤ k) (hklt : k < 42) (hr : r < k) :
    testG k r = true := by
  interval_cases k
  · exact List.all_eq_true.mp check2 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check3 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check4 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check5 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check6 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check7 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check8 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check9 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check10 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check11 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check12 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check13 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check14 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check15 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check16 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check17 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check18 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check19 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check20 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check21 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check22 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check23 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check24 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check25 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check26 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check27 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check28 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check29 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check30 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check31 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check32 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check33 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check34 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check35 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check36 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check37 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check38 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check39 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check40 r (List.mem_range.mpr hr)
  · exact List.all_eq_true.mp check41 r (List.mem_range.mpr hr)

theorem lm_ruler_of_lt_42 (k r : ℕ) (hk : 2 ≤ k) (hklt : k < 42) (hr : r < k) :
    IsLMRuler (marksG (gapsG k r)) := by
  have hlen := gapsG_length k r (by omega) hr
  have hpos : ∀ g ∈ gapsG k r, 0 < g := fun g hg => gapsG_pos k r hg
  have hcard := card_marksG (gapsG k r) hpos
  have hsup := sup_marksG (gapsG k r)
  have hlt : k * (k - 1) / 2 + r < 1024 := by
    have : k * (k - 1) ≤ 41 * 40 := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact testG_sound_general k r hlen hlt hcard hsup (testG_lt_42 k r hk hklt hr)

/-! #### 3a.1: Block coordinate definitions -/

def Mblk (k r b : ℕ) : ℕ := topM k r (b + 2)
def Lblk (k r b : ℕ) : ℕ := Mblk k r b + 1 - (b + 2)
def Pblk (k r b : ℕ) : ℕ := Mblk k r b + (b + 2)

def gapVal (k r b i : ℕ) : ℕ :=
  if i % 2 = 0 then Mblk k r b - i / 2 else (b + 2) + i / 2

def blockPref (k r b j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, gapVal k r b i

def blockSum (k r b : ℕ) : ℕ :=
  blockPref k r b (Lblk k r b)

def blockStart (k r b : ℕ) : ℕ :=
  ∑ c ∈ Finset.range b, blockSum k r c

def blockSuff (k r b j : ℕ) : ℕ :=
  blockSum k r b - blockPref k r b (Lblk k r b - j)

lemma Mblk_bounds (k r b : ℕ) : k ≤ Mblk k r b ∧ Mblk k r b ≤ k + 1 := by
  unfold Mblk topM; split_ifs <;> omega

lemma Lblk_pos (k r b : ℕ) (hb : b < k - 1) : 1 ≤ Lblk k r b := by
  have := Mblk_bounds k r b
  unfold Lblk; omega

lemma gapVal_bounds (k r b i : ℕ) (hi : i < Lblk k r b) :
    b + 2 ≤ gapVal k r b i ∧ gapVal k r b i ≤ Mblk k r b := by
  unfold gapVal Lblk at *
  split_ifs <;> omega

lemma gapVal_pos (k r b i : ℕ) (hi : i < Lblk k r b) : 0 < gapVal k r b i := by
  have := gapVal_bounds k r b i hi; omega

lemma gapVal_ge_two (k r b i : ℕ) (hi : i < Lblk k r b) : 2 ≤ gapVal k r b i := by
  have := gapVal_bounds k r b i hi; omega

lemma gapVal_inj (k r b i₁ i₂ : ℕ) (h1 : i₁ < Lblk k r b) (h2 : i₂ < Lblk k r b)
    (heq : gapVal k r b i₁ = gapVal k r b i₂) : i₁ = i₂ := by
  unfold gapVal Lblk at *
  split_ifs at heq <;> omega

lemma blockPref_strictMono (k r b : ℕ) {i₁ i₂ : ℕ} (h12 : i₁ < i₂) (h2 : i₂ ≤ Lblk k r b) :
    blockPref k r b i₁ < blockPref k r b i₂ := by
  have hsplit : blockPref k r b i₂ = blockPref k r b i₁ +
      ∑ t ∈ Finset.range (i₂ - i₁), gapVal k r b (i₁ + t) := by
    unfold blockPref
    have hadd : i₁ + (i₂ - i₁) = i₂ := by omega
    conv_lhs => rw [← hadd, Finset.sum_range_add]
  rw [hsplit]
  have hpos : 0 < ∑ t ∈ Finset.range (i₂ - i₁), gapVal k r b (i₁ + t) := by
    have h0 : 0 ∈ Finset.range (i₂ - i₁) := Finset.mem_range.mpr (by omega)
    have hg : 0 < gapVal k r b (i₁ + 0) := gapVal_pos k r b (i₁ + 0) (by omega)
    exact lt_of_lt_of_le hg (Finset.single_le_sum (f := fun t => gapVal k r b (i₁ + t)) (fun _ _ => Nat.zero_le _) h0)
  omega

lemma blockPref_mono (k r b : ℕ) {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (h2 : i₂ ≤ Lblk k r b) :
    blockPref k r b i₁ ≤ blockPref k r b i₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (blockPref_strictMono k r b hlt h2)

lemma blockSum_pos (k r b : ℕ) (hb : b < k - 1) : 0 < blockSum k r b := by
  unfold blockSum
  have h := blockPref_strictMono k r b (Lblk_pos k r b hb) le_rfl
  simp only [blockPref, Finset.sum_range_zero] at h
  exact h

lemma blockStart_strictMono (k r : ℕ) {b₁ b₂ : ℕ} (h12 : b₁ < b₂) (h2 : b₂ ≤ k - 1) :
    blockStart k r b₁ < blockStart k r b₂ := by
  have hsplit : blockStart k r b₂ = blockStart k r b₁ +
      ∑ t ∈ Finset.range (b₂ - b₁), blockSum k r (b₁ + t) := by
    unfold blockStart
    have hadd : b₁ + (b₂ - b₁) = b₂ := by omega
    conv_lhs => rw [← hadd, Finset.sum_range_add]
  rw [hsplit]
  have h0 : 0 ∈ Finset.range (b₂ - b₁) := Finset.mem_range.mpr (by omega)
  have hg : 0 < blockSum k r (b₁ + 0) := blockSum_pos k r (b₁ + 0) (by omega)
  have hpos : 0 < ∑ t ∈ Finset.range (b₂ - b₁), blockSum k r (b₁ + t) :=
    lt_of_lt_of_le hg (Finset.single_le_sum (f := fun t => blockSum k r (b₁ + t)) (fun _ _ => Nat.zero_le _) h0)
  omega

lemma blockStart_succ (k r b : ℕ) :
    blockStart k r (b + 1) = blockStart k r b + blockSum k r b := by
  unfold blockStart
  rw [Finset.sum_range_succ]

/-! #### 3a.2: Closed-form prefix, internal-difference, and suffix formulas -/

lemma blockPref_even (k r b j : ℕ) (hj : 2 * j ≤ Lblk k r b) :
    blockPref k r b (2 * j) = j * Pblk k r b := by
  induction j with
  | zero => simp [blockPref]
  | succ j ih =>
    have h2 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    unfold blockPref
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hih : ∑ i ∈ Finset.range (2 * j), gapVal k r b i = j * Pblk k r b :=
      ih (by omega)
    rw [hih]
    have hg1 : gapVal k r b (2 * j) = Mblk k r b - j := by
      unfold gapVal
      have hm : (2 * j) % 2 = 0 := by omega
      have hd : (2 * j) / 2 = j := by omega
      simp [hm, hd]
    have hg2 : gapVal k r b (2 * j + 1) = (b + 2) + j := by
      unfold gapVal
      have hd : (2 * j + 1) / 2 = j := by omega
      simp [hd]
    rw [hg1, hg2]
    unfold Pblk Lblk at *
    have hle : j ≤ Mblk k r b := by omega
    have hmul : (j + 1) * (Mblk k r b + (b + 2)) = j * (Mblk k r b + (b + 2)) + (Mblk k r b + (b + 2)) := by ring
    omega

lemma blockPref_odd (k r b j : ℕ) (hj : 2 * j + 1 ≤ Lblk k r b) :
    blockPref k r b (2 * j + 1) = j * (Pblk k r b - 1) + Mblk k r b := by
  unfold blockPref
  rw [Finset.sum_range_succ]
  have hev : ∑ i ∈ Finset.range (2 * j), gapVal k r b i = j * Pblk k r b :=
    blockPref_even k r b j (by omega)
  rw [hev]
  have hg : gapVal k r b (2 * j) = Mblk k r b - j := by
    unfold gapVal
    have hm : (2 * j) % 2 = 0 := by omega
    have hd : (2 * j) / 2 = j := by omega
    simp [hm, hd]
  rw [hg]
  unfold Pblk Lblk at *
  have h1 : 1 ≤ Mblk k r b + (b + 2) := by omega
  have h2 : j ≤ Mblk k r b := by omega
  have h3 : j * (Mblk k r b + (b + 2) - 1) + j = j * (Mblk k r b + (b + 2)) := by
    have : Mblk k r b + (b + 2) = (Mblk k r b + (b + 2) - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  omega

lemma two_mul_blockSum (k r b : ℕ) (_hb : b < k - 1) :
    2 * blockSum k r b = Lblk k r b * Pblk k r b := by
  unfold blockSum
  rcases Nat.even_or_odd (Lblk k r b) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2m : Lblk k r b = 2 * m := by omega
    rw [h2m, blockPref_even k r b m (by omega)]
    ring
  · rw [hm, blockPref_odd k r b m (by omega)]
    have hMb := Mblk_bounds k r b
    unfold Lblk Pblk at *
    have hM2 : 2 * Mblk k r b = (Mblk k r b + (b + 2)) + (2 * m) := by omega
    have h1 : 1 ≤ Mblk k r b + (b + 2) := by omega
    have hsub : 2 * (m * (Mblk k r b + (b + 2) - 1)) + 2 * m =
        2 * m * (Mblk k r b + (b + 2)) := by
      have : Mblk k r b + (b + 2) = (Mblk k r b + (b + 2) - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    have hmul : (2 * m + 1) * (Mblk k r b + (b + 2)) =
        2 * m * (Mblk k r b + (b + 2)) + (Mblk k r b + (b + 2)) := by ring
    omega

lemma blockPref_sub_even_even (k r b u q : ℕ) (h : 2 * u + 2 * q ≤ Lblk k r b) :
    blockPref k r b (2 * u + 2 * q) - blockPref k r b (2 * u) = q * Pblk k r b := by
  have h1 : 2 * u + 2 * q = 2 * (u + q) := by omega
  rw [h1, blockPref_even k r b (u + q) (by omega), blockPref_even k r b u (by omega)]
  have : (u + q) * Pblk k r b = u * Pblk k r b + q * Pblk k r b := by ring
  omega

lemma blockPref_sub_odd_odd (k r b u q : ℕ) (h : 2 * u + 1 + 2 * q ≤ Lblk k r b) :
    blockPref k r b (2 * u + 1 + 2 * q) - blockPref k r b (2 * u + 1) = q * (Pblk k r b - 1) := by
  have h1 : 2 * u + 1 + 2 * q = 2 * (u + q) + 1 := by omega
  rw [h1, blockPref_odd k r b (u + q) (by omega), blockPref_odd k r b u (by omega)]
  have : (u + q) * (Pblk k r b - 1) = u * (Pblk k r b - 1) + q * (Pblk k r b - 1) := by ring
  omega

lemma blockPref_sub_even_odd (k r b u q : ℕ) (h : 2 * u + 2 * q + 1 ≤ Lblk k r b) :
    blockPref k r b (2 * u + 2 * q + 1) - blockPref k r b (2 * u) =
      q * (Pblk k r b - 1) + (Mblk k r b - u) := by
  have h1 : 2 * u + 2 * q + 1 = 2 * (u + q) + 1 := by omega
  rw [h1, blockPref_odd k r b (u + q) (by omega), blockPref_even k r b u (by omega)]
  unfold Pblk Lblk at *
  have h1' : 1 ≤ Mblk k r b + (b + 2) := by omega
  have h2 : u ≤ Mblk k r b := by omega
  have h3 : u * (Mblk k r b + (b + 2) - 1) + u = u * (Mblk k r b + (b + 2)) := by
    have : Mblk k r b + (b + 2) = (Mblk k r b + (b + 2) - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  have h4 : (u + q) * (Mblk k r b + (b + 2) - 1) =
      u * (Mblk k r b + (b + 2) - 1) + q * (Mblk k r b + (b + 2) - 1) := by ring
  omega

lemma blockPref_sub_odd_even (k r b u q : ℕ) (h : 2 * u + 2 * q + 2 ≤ Lblk k r b) :
    blockPref k r b (2 * u + 2 * q + 2) - blockPref k r b (2 * u + 1) =
      q * Pblk k r b + ((b + 2) + u) := by
  have h1 : 2 * u + 2 * q + 2 = 2 * (u + q + 1) := by omega
  rw [h1, blockPref_even k r b (u + q + 1) (by omega), blockPref_odd k r b u (by omega)]
  unfold Pblk Lblk at *
  have h1' : 1 ≤ Mblk k r b + (b + 2) := by omega
  have h3 : u * (Mblk k r b + (b + 2) - 1) + u = u * (Mblk k r b + (b + 2)) := by
    have : Mblk k r b + (b + 2) = (Mblk k r b + (b + 2) - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  have h4 : (u + q + 1) * (Mblk k r b + (b + 2)) =
      u * (Mblk k r b + (b + 2)) + q * (Mblk k r b + (b + 2)) + (Mblk k r b + (b + 2)) := by ring
  omega

/-! #### Suffix sum closed forms (4 parity cases) -/

lemma blockSuff_evenL_even (k r b m u : ℕ) (hL : Lblk k r b = 2 * m) (hu : u ≤ m) :
    blockSuff k r b (2 * u) = u * Pblk k r b := by
  unfold blockSuff blockSum
  have hsub : Lblk k r b - 2 * u = 2 * (m - u) := by omega
  rw [hsub, hL, blockPref_even k r b m (by omega), blockPref_even k r b (m - u) (by omega)]
  have : (m - u) * Pblk k r b + u * Pblk k r b = m * Pblk k r b := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hu]
  omega

lemma blockSuff_evenL_odd (k r b m u : ℕ) (hL : Lblk k r b = 2 * m) (hu : 2 * u + 1 ≤ 2 * m) :
    2 * blockSuff k r b (2 * u + 1) = (2 * u + 1) * (Pblk k r b - 1) := by
  have hle : blockPref k r b (2 * (m - 1 - u) + 1) ≤ blockPref k r b (2 * m) :=
    blockPref_mono k r b (by omega) (by omega)
  rw [blockPref_odd k r b (m - 1 - u) (by omega), blockPref_even k r b m (by omega)] at hle
  unfold blockSuff blockSum
  have hsub : Lblk k r b - (2 * u + 1) = 2 * (m - 1 - u) + 1 := by omega
  rw [hsub, hL, blockPref_even k r b m (by omega), blockPref_odd k r b (m - 1 - u) (by omega)]
  unfold Pblk Lblk at *
  have hP1 : 1 ≤ Mblk k r b + (b + 2) := by omega
  have hM : 2 * Mblk k r b = (Mblk k r b + (b + 2) - 1) + 2 * m := by omega
  have hsplit : (m - 1 - u) * (Mblk k r b + (b + 2) - 1) + (u + 1) * (Mblk k r b + (b + 2) - 1) =
      m * (Mblk k r b + (b + 2) - 1) := by
    rw [← Nat.add_mul]
    have : m - 1 - u + (u + 1) = m := by omega
    rw [this]
  have hmul : m * (Mblk k r b + (b + 2) - 1) + m = m * (Mblk k r b + (b + 2)) := by
    have : Mblk k r b + (b + 2) = (Mblk k r b + (b + 2) - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  have h2u : (2 * u + 1) * (Mblk k r b + (b + 2) - 1) =
      2 * ((u + 1) * (Mblk k r b + (b + 2) - 1)) - (Mblk k r b + (b + 2) - 1) := by
    have : 2 * ((u + 1) * (Mblk k r b + (b + 2) - 1)) =
        (2 * u + 1) * (Mblk k r b + (b + 2) - 1) + (Mblk k r b + (b + 2) - 1) := by ring
    omega
  omega

lemma blockSuff_oddL_even (k r b m u : ℕ) (hL : Lblk k r b = 2 * m + 1) (hu : u ≤ m) :
    blockSuff k r b (2 * u) = u * (Pblk k r b - 1) := by
  unfold blockSuff blockSum
  have hsub : Lblk k r b - 2 * u = 2 * (m - u) + 1 := by omega
  rw [hsub, hL, blockPref_odd k r b m (by omega), blockPref_odd k r b (m - u) (by omega)]
  have : (m - u) * (Pblk k r b - 1) + u * (Pblk k r b - 1) = m * (Pblk k r b - 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hu]
  omega

lemma blockSuff_oddL_odd (k r b m u : ℕ) (hL : Lblk k r b = 2 * m + 1) (hu : u ≤ m) :
    2 * blockSuff k r b (2 * u + 1) = (2 * u + 1) * Pblk k r b := by
  have hle : blockPref k r b (2 * (m - u)) ≤ blockPref k r b (2 * m + 1) :=
    blockPref_mono k r b (by omega) (by omega)
  rw [blockPref_even k r b (m - u) (by omega), blockPref_odd k r b m (by omega)] at hle
  unfold blockSuff blockSum
  have hsub : Lblk k r b - (2 * u + 1) = 2 * (m - u) := by omega
  rw [hsub, hL, blockPref_odd k r b m (by omega), blockPref_even k r b (m - u) (by omega)]
  unfold Pblk Lblk at *
  have hP1 : 1 ≤ Mblk k r b + (b + 2) := by omega
  have hM : 2 * Mblk k r b = (Mblk k r b + (b + 2)) + 2 * m := by omega
  have hsplit : (m - u) * (Mblk k r b + (b + 2)) + u * (Mblk k r b + (b + 2)) =
      m * (Mblk k r b + (b + 2)) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hu]
  have hmul : m * (Mblk k r b + (b + 2) - 1) + m = m * (Mblk k r b + (b + 2)) := by
    have : Mblk k r b + (b + 2) = (Mblk k r b + (b + 2) - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  have h2u : (2 * u + 1) * (Mblk k r b + (b + 2)) =
      2 * (u * (Mblk k r b + (b + 2))) + (Mblk k r b + (b + 2)) := by ring
  omega

/-! #### 3a.3: Exact link between `marksG (gapsG k r)` and `(b, i)` coordinates -/

lemma blockG_sum_eq (k r b : ℕ) :
    (blockG (topM k r (b + 2)) (b + 2)).sum = blockSum k r b := by
  unfold blockG blockSum blockPref Lblk gapVal Mblk
  rw [list_sum_map_range]

lemma gapsG_sum_eq_blockStart (k r : ℕ) :
    (gapsG k r).sum = blockStart k r (k - 1) := by
  unfold gapsG blocksG blockStart
  rw [List.sum_flatten, List.map_map, list_sum_map_range]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Function.comp_apply, blockG_sum_eq]

lemma mem_prefixSumsAux_iff (acc : ℕ) (gs : List ℕ) (x : ℕ) :
    x ∈ prefixSumsAux acc gs ↔ ∃ j ≤ gs.length, x = acc + (gs.take j).sum := by
  induction gs generalizing acc with
  | nil =>
    simp [prefixSumsAux]
  | cons g gs ih =>
    simp only [prefixSumsAux, List.mem_cons, List.length_cons]
    constructor
    · rintro (rfl | hx)
      · exact ⟨0, Nat.zero_le _, by simp⟩
      · obtain ⟨j, hj, rfl⟩ := (ih (acc + g)).mp hx
        exact ⟨j + 1, Nat.succ_le_succ hj, by simp [List.take_succ_cons, Nat.add_assoc]⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; simp
      | succ j =>
        right
        rw [ih (acc + g)]
        exact ⟨j, by omega, by simp [List.take_succ_cons, Nat.add_assoc]⟩

lemma mem_prefixSums_blockG_iff (k r b x : ℕ) :
    (∃ j ≤ (blockG (topM k r (b + 2)) (b + 2)).length,
      x = ((blockG (topM k r (b + 2)) (b + 2)).take j).sum) ↔
    ∃ j ≤ Lblk k r b, x = blockPref k r b j := by
  have hlen : (blockG (topM k r (b + 2)) (b + 2)).length = Lblk k r b := by
    simp [blockG, Lblk, Mblk]
  have htake : ∀ j ≤ Lblk k r b,
      ((blockG (topM k r (b + 2)) (b + 2)).take j).sum = blockPref k r b j := by
    intro j hj
    unfold blockG blockPref gapVal Lblk Mblk at *
    rw [← List.map_take, List.take_range, min_eq_left hj, list_sum_map_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : j ≤ Lblk k r b := by omega
    exact ⟨j, hj', htake j hj'⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by omega, (htake j hj).symm⟩

lemma flatten_take_decomp (blks : List (List ℕ)) (j : ℕ) (hj : j ≤ blks.flatten.length) :
    ∃ b i, (∃ hb : b < blks.length, i ≤ (blks[b]'hb).length ∧
        (blks.flatten.take j).sum =
          ((blks.take b).map List.sum).sum + ((blks[b]'hb).take i).sum) ∨
      (b = blks.length ∧ i = 0 ∧ (blks.flatten.take j).sum = (blks.map List.sum).sum) := by
  induction blks generalizing j with
  | nil =>
    simp at hj
    subst hj
    exact ⟨0, 0, Or.inr ⟨rfl, rfl, by simp⟩⟩
  | cons hd tl ih =>
    by_cases hle : j ≤ hd.length
    · refine ⟨0, j, Or.inl ⟨Nat.zero_lt_succ _, hle, ?_⟩⟩
      simp [List.take_append_of_le_length hle]
    · have hlt : hd.length < j := by omega
      have hlen : j - hd.length ≤ tl.flatten.length := by
        simp [List.length_flatten] at hj ⊢; omega
      obtain ⟨b, i, hcase⟩ := ih (j - hd.length) hlen
      have htake : ((hd :: tl).flatten.take j).sum =
          hd.sum + (tl.flatten.take (j - hd.length)).sum := by
        simp only [List.flatten_cons, List.take_append, List.take_of_length_le (le_of_lt hlt),
          List.sum_append]
      rcases hcase with ⟨hb, hi, hsum⟩ | ⟨rfl, rfl, hsum⟩
      · refine ⟨b + 1, i, Or.inl ⟨Nat.succ_lt_succ hb, hi, ?_⟩⟩
        rw [htake, hsum]
        simp [List.take_succ_cons, Nat.add_assoc]
      · refine ⟨tl.length + 1, 0, Or.inr ⟨rfl, rfl, ?_⟩⟩
        rw [htake, hsum]
        simp

lemma mem_marksG_coords_start (k r x : ℕ) (_hk : 2 ≤ k)
    (hx : x ∈ marksG (gapsG k r)) (hlt : x < (gapsG k r).sum) :
    ∃ b < k - 1, ∃ i < Lblk k r b, x = blockStart k r b + blockPref k r b i := by
  unfold marksG prefixSums at hx
  rw [List.mem_toFinset, mem_prefixSumsAux_iff] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  simp only [Nat.zero_add] at hlt ⊢
  obtain ⟨b, i, hcase⟩ := flatten_take_decomp (blocksG k r) j hj
  have hblen : (blocksG k r).length = k - 1 := by simp [blocksG]
  have hsum_take : ∀ c ≤ k - 1, (((blocksG k r).take c).map List.sum).sum = blockStart k r c := by
    intro c hc
    unfold blocksG blockStart
    rw [← List.map_take, List.take_range, min_eq_left hc, List.map_map, list_sum_map_range]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Function.comp_apply, blockG_sum_eq]
  rcases hcase with ⟨hb, hi, hsum⟩ | ⟨hb, _, hsum⟩
  · have hb' : b < k - 1 := by omega
    have hget : (blocksG k r)[b]'hb = blockG (topM k r (b + 2)) (b + 2) := by
      simp [blocksG]
    rw [hget] at hi hsum
    have hi' : i ≤ Lblk k r b := by simpa [blockG, Lblk, Mblk] using hi
    have hpref : ((blockG (topM k r (b + 2)) (b + 2)).take i).sum = blockPref k r b i := by
      unfold blockG blockPref gapVal Lblk Mblk at *
      rw [← List.map_take, List.take_range, min_eq_left hi', list_sum_map_range]
    have hsum' : ((gapsG k r).take j).sum = blockStart k r b + blockPref k r b i := by
      unfold gapsG; rw [hsum, hsum_take b (le_of_lt hb'), hpref]
    rw [hsum'] at hlt ⊢
    by_cases hlt_i : i < Lblk k r b
    · exact ⟨b, hb', i, hlt_i, rfl⟩
    · have hi_eq : i = Lblk k r b := by omega
      subst hi_eq
      change blockStart k r b + blockSum k r b < (gapsG k r).sum at hlt
      rw [← blockStart_succ] at hlt
      have hb1 : b + 1 < k - 1 := by
        rw [gapsG_sum_eq_blockStart] at hlt
        by_contra hge
        have : b + 1 = k - 1 := by omega
        rw [this] at hlt; omega
      exact ⟨b + 1, hb1, 0, Lblk_pos k r (b + 1) hb1, by
        rw [blockStart_succ]; simp [blockPref, blockSum]⟩
  · have hsum' : ((gapsG k r).take j).sum = (gapsG k r).sum := by
      unfold gapsG; rw [hsum, ← List.sum_flatten]
    rw [hsum'] at hlt
    exact absurd hlt (lt_irrefl _)

lemma mem_marksG_coords_end (k r y : ℕ) (hk : 2 ≤ k)
    (hy : y ∈ marksG (gapsG k r)) (hpos : 0 < y) :
    ∃ b < k - 1, ∃ i, 1 ≤ i ∧ i ≤ Lblk k r b ∧ y = blockStart k r b + blockPref k r b i := by
  unfold marksG prefixSums at hy
  rw [List.mem_toFinset, mem_prefixSumsAux_iff] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  simp only [Nat.zero_add] at hpos ⊢
  obtain ⟨b, i, hcase⟩ := flatten_take_decomp (blocksG k r) j hj
  have hblen : (blocksG k r).length = k - 1 := by simp [blocksG]
  have hsum_take : ∀ c ≤ k - 1, (((blocksG k r).take c).map List.sum).sum = blockStart k r c := by
    intro c hc
    unfold blocksG blockStart
    rw [← List.map_take, List.take_range, min_eq_left hc, List.map_map, list_sum_map_range]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Function.comp_apply, blockG_sum_eq]
  rcases hcase with ⟨hb, hi, hsum⟩ | ⟨hb, _, hsum⟩
  · have hb' : b < k - 1 := by omega
    have hget : (blocksG k r)[b]'hb = blockG (topM k r (b + 2)) (b + 2) := by
      simp [blocksG]
    rw [hget] at hi hsum
    have hi' : i ≤ Lblk k r b := by simpa [blockG, Lblk, Mblk] using hi
    have hpref : ((blockG (topM k r (b + 2)) (b + 2)).take i).sum = blockPref k r b i := by
      unfold blockG blockPref gapVal Lblk Mblk at *
      rw [← List.map_take, List.take_range, min_eq_left hi', list_sum_map_range]
    have hsum' : ((gapsG k r).take j).sum = blockStart k r b + blockPref k r b i := by
      unfold gapsG; rw [hsum, hsum_take b (le_of_lt hb'), hpref]
    rw [hsum'] at hpos ⊢
    by_cases hi0 : 1 ≤ i
    · exact ⟨b, hb', i, hi0, hi', rfl⟩
    · have hi_eq : i = 0 := by omega
      subst hi_eq
      simp only [blockPref, Finset.sum_range_zero, Nat.add_zero] at hpos ⊢
      have hbpos : 1 ≤ b := by
        by_contra hb0
        have : b = 0 := by omega
        subst this
        simp [blockStart] at hpos
      refine ⟨b - 1, by omega, Lblk k r (b - 1), Lblk_pos k r (b - 1) (by omega), le_rfl, ?_⟩
      change blockStart k r b = blockStart k r (b - 1) + blockSum k r (b - 1)
      rw [← blockStart_succ]
      congr 1; omega
  · have hsum' : ((gapsG k r).take j).sum = (gapsG k r).sum := by
      unfold gapsG; rw [hsum, ← List.sum_flatten]
    rw [hsum', gapsG_sum_eq_blockStart]
    refine ⟨k - 2, by omega, Lblk k r (k - 2), Lblk_pos k r (k - 2) (by omega), le_rfl, ?_⟩
    change blockStart k r (k - 1) = blockStart k r (k - 2) + blockSum k r (k - 2)
    rw [← blockStart_succ]
    congr 1; omega

/-! #### 3a.4: The finite window set `Win k r d` and injection from `differenceCount` -/

def winSpace (k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (k - 1) ×ˢ (Finset.range (k + 1) ×ˢ (Finset.range (k - 1) ×ˢ Finset.range (k + 1)))

def Win (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (winSpace k).filter fun w =>
    let b₁ := w.1; let i₁ := w.2.1; let b₂ := w.2.2.1; let i₂ := w.2.2.2
    b₁ ≤ b₂ ∧ i₁ < Lblk k r b₁ ∧ 1 ≤ i₂ ∧ i₂ ≤ Lblk k r b₂ ∧
    (b₁ = b₂ → i₁ < i₂) ∧
    blockStart k r b₁ + blockPref k r b₁ i₁ + d = blockStart k r b₂ + blockPref k r b₂ i₂

lemma Lblk_le_k (k r b : ℕ) : Lblk k r b ≤ k := by
  have := Mblk_bounds k r b
  unfold Lblk; omega

lemma differenceCount_le_win_card (k r d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    differenceCount (marksG (gapsG k r)) d ≤ (Win k r d).card := by
  unfold differenceCount
  -- Map each `x ∈ A.filter (x + d ∈ A)` to a canonical window `(b₁, i₁, b₂, i₂) ∈ Win k r d`!
  have hmem_le : ∀ x ∈ marksG (gapsG k r), x ≤ (gapsG k r).sum := by
    intro x hx
    unfold marksG prefixSums at hx
    rw [List.mem_toFinset, mem_prefixSumsAux_iff] at hx
    obtain ⟨j, _, rfl⟩ := hx
    simp only [Nat.zero_add]
    have := List.take_append_drop j (gapsG k r)
    have hsum : ((gapsG k r).take j).sum + ((gapsG k r).drop j).sum = (gapsG k r).sum := by
      rw [← List.sum_append, this]
    omega
  have hex : ∀ x ∈ (marksG (gapsG k r)).filter (fun x => x + d ∈ marksG (gapsG k r)),
      ∃ w ∈ Win k r d, blockStart k r w.1 + blockPref k r w.1 w.2.1 = x := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hxlt : x < (gapsG k r).sum := by
      have := hmem_le (x + d) hx.2; omega
    obtain ⟨b₁, hb₁, i₁, hi₁, hx_eq⟩ := mem_marksG_coords_start k r x hk hx.1 hxlt
    obtain ⟨b₂, hb₂, i₂, hi₂1, hi₂2, hy_eq⟩ := mem_marksG_coords_end k r (x + d) hk hx.2 (by omega)
    have hb12 : b₁ ≤ b₂ := by
      by_contra hlt
      have hb21 : b₂ + 1 ≤ b₁ := by omega
      have h1 : blockStart k r b₂ + blockPref k r b₂ i₂ ≤ blockStart k r (b₂ + 1) := by
        rw [blockStart_succ]
        exact Nat.add_le_add_left (blockPref_mono k r b₂ hi₂2 le_rfl) _
      have h2 : blockStart k r (b₂ + 1) ≤ blockStart k r b₁ := by
        rcases eq_or_lt_of_le hb21 with hEq | hLt
        · rw [hEq]
        · exact le_of_lt (blockStart_strictMono k r hLt (by omega))
      omega
    have hi12 : b₁ = b₂ → i₁ < i₂ := by
      intro hEq; subst hEq
      by_contra hge
      have hle := blockPref_mono k r b₁ (by omega : i₂ ≤ i₁) (le_of_lt hi₁)
      omega
    refine ⟨(b₁, i₁, b₂, i₂), ?_, hx_eq.symm⟩
    unfold Win winSpace
    rw [Finset.mem_filter]
    dsimp only
    refine ⟨?_, hb12, hi₁, hi₂1, hi₂2, hi12, by omega⟩
    simp only [Finset.mem_product, Finset.mem_range]
    have hL1 := Lblk_le_k k r b₁
    have hL2 := Lblk_le_k k r b₂
    omega
  choose f hf_mem hf_eq using fun x (hx : x ∈ (marksG (gapsG k r)).filter (fun x => x + d ∈ marksG (gapsG k r))) =>
    hex x hx
  classical
  let F : ℕ → ℕ × ℕ × ℕ × ℕ := fun x =>
    if hx : x ∈ (marksG (gapsG k r)).filter (fun x => x + d ∈ marksG (gapsG k r)) then f x hx else (0, 0, 0, 0)
  apply Finset.card_le_card_of_injOn F
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    simp only [F, hx, ↓reduceDIte]
    exact hf_mem x hx
  · intro x hx y hy hEq
    rw [Finset.mem_coe] at hx hy
    simp only [F, hx, hy, ↓reduceDIte] at hEq
    have hx' := hf_eq x hx
    have hy' := hf_eq y hy
    rw [hEq] at hx'
    omega

/-! #### 3a.5: Easy `d` ranges (`d ≤ k` and `d = k + 1`) -/

lemma two_step_ge_k_add_one (k r b i : ℕ) (_ : i + 2 ≤ Lblk k r b) :
    k + 1 ≤ gapVal k r b i + gapVal k r b (i + 1) := by
  have hM := Mblk_bounds k r b
  unfold gapVal Lblk at *
  split_ifs <;> omega

lemma two_step_ge_k_add_two_of_ne_case1 (k r b i : ℕ) (_ : i + 2 ≤ Lblk k r b)
    (hne : ¬ (b = 0 ∧ Mblk k r 0 = k ∧ i % 2 = 1)) :
    k + 2 ≤ gapVal k r b i + gapVal k r b (i + 1) := by
  have hM := Mblk_bounds k r b
  by_cases hb0 : b = 0
  · subst hb0
    unfold gapVal Lblk at *
    split_ifs <;> omega
  · unfold gapVal Lblk at *
    split_ifs <;> omega

lemma boundary_two_gap_ge (k r b : ℕ) (hb : b + 1 < k - 1) :
    (3 * k + 2) / 2 ≤ gapVal k r b (Lblk k r b - 1) + gapVal k r (b + 1) 0 := by
  have hM1 := Mblk_bounds k r b
  have hM2 := Mblk_bounds k r (b + 1)
  have hL1 := Lblk_pos k r b (by omega)
  unfold gapVal Lblk at *
  split_ifs <;> omega

lemma blockPref_sub_ge_two_steps (k r b i₁ i₂ : ℕ) (h12 : i₁ + 2 ≤ i₂) (h2 : i₂ ≤ Lblk k r b) :
    gapVal k r b i₁ + gapVal k r b (i₁ + 1) ≤ blockPref k r b i₂ - blockPref k r b i₁ := by
  have h1 : blockPref k r b (i₁ + 2) = blockPref k r b i₁ + gapVal k r b i₁ + gapVal k r b (i₁ + 1) := by
    unfold blockPref
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h2' : blockPref k r b (i₁ + 2) ≤ blockPref k r b i₂ := blockPref_mono k r b h12 h2
  omega

lemma cross_window_ge_boundary (k r b₁ i₁ b₂ i₂ : ℕ)
    (hb : b₁ < b₂) (hb2 : b₂ < k - 1) (hi₁ : i₁ < Lblk k r b₁) (hi₂1 : 1 ≤ i₂) (hi₂2 : i₂ ≤ Lblk k r b₂) :
    gapVal k r b₁ (Lblk k r b₁ - 1) + gapVal k r (b₁ + 1) 0 ≤
      (blockStart k r b₂ + blockPref k r b₂ i₂) - (blockStart k r b₁ + blockPref k r b₁ i₁) := by
  have hL1 := Lblk_pos k r b₁ (by omega)
  have h1 : blockPref k r b₁ i₁ + gapVal k r b₁ (Lblk k r b₁ - 1) ≤ blockSum k r b₁ := by
    have hle : blockPref k r b₁ i₁ ≤ blockPref k r b₁ (Lblk k r b₁ - 1) :=
      blockPref_mono k r b₁ (by omega) (by omega)
    have hsucc : blockSum k r b₁ = blockPref k r b₁ (Lblk k r b₁ - 1) + gapVal k r b₁ (Lblk k r b₁ - 1) := by
      unfold blockSum blockPref
      have hEq : Lblk k r b₁ = (Lblk k r b₁ - 1) + 1 := by omega
      conv_lhs => rw [hEq, Finset.sum_range_succ]
    omega
  have h2 : blockStart k r (b₁ + 1) + gapVal k r (b₁ + 1) 0 ≤ blockStart k r b₂ + blockPref k r b₂ i₂ := by
    rcases eq_or_lt_of_le (show b₁ + 1 ≤ b₂ by omega) with hEq | hLt
    · subst hEq
      have hp1 : gapVal k r (b₁ + 1) 0 = blockPref k r (b₁ + 1) 1 := by
        simp [blockPref]
      have hmono := blockPref_mono k r (b₁ + 1) hi₂1 hi₂2
      omega
    · have hp1 : gapVal k r (b₁ + 1) 0 ≤ blockSum k r (b₁ + 1) := by
        have h1' : gapVal k r (b₁ + 1) 0 = blockPref k r (b₁ + 1) 1 := by simp [blockPref]
        have h2' := blockPref_mono k r (b₁ + 1) (Lblk_pos k r (b₁ + 1) (by omega)) le_rfl
        unfold blockSum; omega
      have hst : blockStart k r (b₁ + 2) ≤ blockStart k r b₂ := by
        rcases eq_or_lt_of_le (show b₁ + 2 ≤ b₂ by omega) with hE | hL
        · rw [hE]
        · exact le_of_lt (blockStart_strictMono k r hL (by omega))
      rw [blockStart_succ] at hst
      omega
  rw [blockStart_succ] at h2
  omega

/-- For `1 ≤ d ≤ k`, `differenceCount (marksG (gapsG k r)) d ≤ d - 1`. -/
theorem lm_bound_le_k (k r d : ℕ) (hk : 2 ≤ k) (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    differenceCount (marksG (gapsG k r)) d ≤ d - 1 := by
  calc differenceCount (marksG (gapsG k r)) d
      ≤ (Win k r d).card := differenceCount_le_win_card k r d hk hd1
    _ ≤ (Finset.range (d - 1)).card := by
        apply Finset.card_le_card_of_injOn (fun w => w.1)
        · intro w hw
          rw [Finset.mem_coe] at hw ⊢
          unfold Win winSpace at hw
          rw [Finset.mem_filter] at hw
          rcases hw with ⟨hwS, hb12, hi1, hi21, hi22, hi12, hEq⟩
          simp only [Finset.mem_product, Finset.mem_range] at hwS
          have hsame : w.1 = w.2.2.1 := by
            by_contra hne
            have hlt : w.1 < w.2.2.1 := by omega
            have hcr := cross_window_ge_boundary k r w.1 w.2.1 w.2.2.1 w.2.2.2 hlt hwS.2.2.1 hi1 hi21 hi22
            have hbd := boundary_two_gap_ge k r w.1 (by omega)
            omega
          have hstep1 : w.2.2.2 = w.2.1 + 1 := by
            have hlt := hi12 hsame
            rw [← hsame] at hEq hi22
            by_contra hne
            have h2 := blockPref_sub_ge_two_steps k r w.1 w.2.1 w.2.2.2 (by omega) hi22
            have hk1 := two_step_ge_k_add_one k r w.1 w.2.1 (by omega)
            omega
          rw [← hsame, hstep1] at hEq
          have hgap : gapVal k r w.1 w.2.1 = d := by
            unfold blockPref at hEq
            rw [Finset.sum_range_succ] at hEq
            omega
          have hge := (gapVal_bounds k r w.1 w.2.1 hi1).1
          dsimp only; rw [Finset.mem_range]; omega
        · intro w₁ hw₁ w₂ hw₂ hEqB
          dsimp only at hEqB
          rw [Finset.mem_coe] at hw₁ hw₂
          unfold Win winSpace at hw₁ hw₂
          rw [Finset.mem_filter] at hw₁ hw₂
          rcases hw₁ with ⟨hwS₁, hb12₁, hi1₁, hi21₁, hi22₁, hi12₁, hEq₁⟩
          rcases hw₂ with ⟨hwS₂, hb12₂, hi1₂, hi21₂, hi22₂, hi12₂, hEq₂⟩
          simp only [Finset.mem_product, Finset.mem_range] at hwS₁ hwS₂
          have hs₁ : w₁.1 = w₁.2.2.1 := by
            by_contra hne
            have := cross_window_ge_boundary k r w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (by omega) hwS₁.2.2.1 hi1₁ hi21₁ hi22₁
            have := boundary_two_gap_ge k r w₁.1 (by omega); omega
          have hs₂ : w₂.1 = w₂.2.2.1 := by
            by_contra hne
            have := cross_window_ge_boundary k r w₂.1 w₂.2.1 w₂.2.2.1 w₂.2.2.2 (by omega) hwS₂.2.2.1 hi1₂ hi21₂ hi22₂
            have := boundary_two_gap_ge k r w₂.1 (by omega); omega
          have hst₁ : w₁.2.2.2 = w₁.2.1 + 1 := by
            have := hi12₁ hs₁
            rw [← hs₁] at hEq₁ hi22₁
            by_contra hne
            have := blockPref_sub_ge_two_steps k r w₁.1 w₁.2.1 w₁.2.2.2 (by omega) hi22₁
            have := two_step_ge_k_add_one k r w₁.1 w₁.2.1 (by omega)
            omega
          have hst₂ : w₂.2.2.2 = w₂.2.1 + 1 := by
            have := hi12₂ hs₂
            rw [← hs₂] at hEq₂ hi22₂
            by_contra hne
            have := blockPref_sub_ge_two_steps k r w₂.1 w₂.2.1 w₂.2.2.2 (by omega) hi22₂
            have := two_step_ge_k_add_one k r w₂.1 w₂.2.1 (by omega)
            omega
          rw [← hs₁, hst₁] at hEq₁
          rw [← hs₂, hst₂] at hEq₂
          have hg₁ : gapVal k r w₁.1 w₁.2.1 = d := by
            unfold blockPref at hEq₁; rw [Finset.sum_range_succ] at hEq₁; omega
          have hg₂ : gapVal k r w₂.1 w₂.2.1 = d := by
            unfold blockPref at hEq₂; rw [Finset.sum_range_succ] at hEq₂; omega
          have hiEq : w₁.2.1 = w₂.2.1 := by
            rw [hEqB] at hg₁ hi1₁
            exact gapVal_inj k r w₂.1 w₁.2.1 w₂.2.1 hi1₁ hi1₂ (by omega)
          rcases w₁ with ⟨a1, b1, c1, d1⟩
          rcases w₂ with ⟨a2, b2, c2, d2⟩
          dsimp at hEqB hs₁ hs₂ hst₁ hst₂ hiEq
          subst hEqB; subst hiEq
          have : c1 = c2 := by omega
          have : d1 = d2 := by omega
          subst_vars; rfl
    _ = d - 1 := Finset.card_range (d - 1)

/-- For `d = k + 1` (`k ≥ 4`, `r < k`), `differenceCount (marksG (gapsG k r)) (k + 1) ≤ k`. -/
theorem lm_bound_k_add_one (k r : ℕ) (hk : 4 ≤ k) (hr : r < k) :
    differenceCount (marksG (gapsG k r)) (k + 1) ≤ k := by
  calc differenceCount (marksG (gapsG k r)) (k + 1)
      ≤ (Win k r (k + 1)).card := differenceCount_le_win_card k r (k + 1) (by omega) (by omega)
    _ ≤ ((Win k r (k + 1)).filter (fun w => w.2.2.2 = w.2.1 + 1)).card +
        ((Win k r (k + 1)).filter (fun w => w.2.2.2 ≠ w.2.1 + 1)).card := by
        rw [Finset.card_filter_add_card_filter_not]
    _ ≤ k := by
        -- 1-step windows: `Mblk k r b = k + 1` and `i₁ = 0` → at most `r`!
        have h1step : ((Win k r (k + 1)).filter (fun w => w.2.2.2 = w.2.1 + 1)).card ≤ r := by
          have hcard_r : ((Finset.range (k - 1)).filter fun i =>
              if r ≤ k / 2 then k - r < i + 2 else i + 2 ≤ r + 1).card = r := by
            by_cases h : r ≤ k / 2
            · simp only [h, ↓reduceIte]
              have heq : ((Finset.range (k - 1)).filter fun i => k - r < i + 2) =
                  Finset.Ico (k - 1 - r) (k - 1) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
              rw [heq, Nat.card_Ico]; omega
            · simp only [h, ↓reduceIte]
              have heq : ((Finset.range (k - 1)).filter fun i => i + 2 ≤ r + 1) =
                  Finset.range r := by
                ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [heq, Finset.card_range]
          calc ((Win k r (k + 1)).filter (fun w => w.2.2.2 = w.2.1 + 1)).card
              ≤ ((Finset.range (k - 1)).filter fun i =>
                  if r ≤ k / 2 then k - r < i + 2 else i + 2 ≤ r + 1).card := by
                apply Finset.card_le_card_of_injOn (fun w => w.1)
                · intro w hw
                  rw [Finset.mem_coe] at hw ⊢
                  rw [Finset.mem_filter] at hw
                  rcases hw with ⟨hwW, hst⟩
                  unfold Win winSpace at hwW
                  rw [Finset.mem_filter] at hwW
                  rcases hwW with ⟨hwS, hb12, hi1, hi21, hi22, hi12, hEq⟩
                  simp only [Finset.mem_product, Finset.mem_range] at hwS
                  have hsame : w.1 = w.2.2.1 := by
                    by_contra hne
                    have := cross_window_ge_boundary k r w.1 w.2.1 w.2.2.1 w.2.2.2 (by omega) hwS.2.2.1 hi1 hi21 hi22
                    have := boundary_two_gap_ge k r w.1 (by omega); omega
                  rw [← hsame, hst] at hEq
                  have hgap : gapVal k r w.1 w.2.1 = k + 1 := by
                    unfold blockPref at hEq; rw [Finset.sum_range_succ] at hEq; omega
                  have hle := (gapVal_bounds k r w.1 w.2.1 hi1).2
                  rw [Finset.mem_filter, Finset.mem_range]
                  refine ⟨hwS.1, ?_⟩
                  unfold Mblk topM at hle
                  by_contra hnot
                  simp only [hnot, ↓reduceIte] at hle; omega
                · intro w₁ hw₁ w₂ hw₂ hEqB
                  dsimp only at hEqB
                  rw [Finset.mem_coe] at hw₁ hw₂
                  rw [Finset.mem_filter] at hw₁ hw₂
                  rcases hw₁ with ⟨hwW₁, hst₁⟩; rcases hw₂ with ⟨hwW₂, hst₂⟩
                  unfold Win winSpace at hwW₁ hwW₂
                  rw [Finset.mem_filter] at hwW₁ hwW₂
                  rcases hwW₁ with ⟨hwS₁, hb12₁, hi1₁, hi21₁, hi22₁, hi12₁, hEq₁⟩
                  rcases hwW₂ with ⟨hwS₂, hb12₂, hi1₂, hi21₂, hi22₂, hi12₂, hEq₂⟩
                  simp only [Finset.mem_product, Finset.mem_range] at hwS₁ hwS₂
                  have hs₁ : w₁.1 = w₁.2.2.1 := by
                    by_contra hne
                    have := cross_window_ge_boundary k r w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (by omega) hwS₁.2.2.1 hi1₁ hi21₁ hi22₁
                    have := boundary_two_gap_ge k r w₁.1 (by omega); omega
                  have hs₂ : w₂.1 = w₂.2.2.1 := by
                    by_contra hne
                    have := cross_window_ge_boundary k r w₂.1 w₂.2.1 w₂.2.2.1 w₂.2.2.2 (by omega) hwS₂.2.2.1 hi1₂ hi21₂ hi22₂
                    have := boundary_two_gap_ge k r w₂.1 (by omega); omega
                  rw [← hs₁, hst₁] at hEq₁; rw [← hs₂, hst₂] at hEq₂
                  have hg₁ : gapVal k r w₁.1 w₁.2.1 = k + 1 := by
                    unfold blockPref at hEq₁; rw [Finset.sum_range_succ] at hEq₁; omega
                  have hg₂ : gapVal k r w₂.1 w₂.2.1 = k + 1 := by
                    unfold blockPref at hEq₂; rw [Finset.sum_range_succ] at hEq₂; omega
                  have hiEq : w₁.2.1 = w₂.2.1 := by
                    rw [hEqB] at hg₁ hi1₁
                    exact gapVal_inj k r w₂.1 w₁.2.1 w₂.2.1 hi1₁ hi1₂ (by omega)
                  rcases w₁ with ⟨a1, b1, c1, d1⟩; rcases w₂ with ⟨a2, b2, c2, d2⟩
                  dsimp at hEqB hs₁ hs₂ hst₁ hst₂ hiEq
                  subst hEqB; subst hiEq
                  have : c1 = c2 := by omega
                  have : d1 = d2 := by omega
                  subst_vars; rfl
            _ = r := hcard_r
        -- Multi-step windows for `d = k + 1`: ONLY in `b = 0` when `r ≤ k / 2`, odd `i₁`, step `2`!
        have h2step : ((Win k r (k + 1)).filter (fun w => w.2.2.2 ≠ w.2.1 + 1)).card ≤
            if r ≤ k / 2 then k / 2 else 0 := by
          by_cases hcase : r ≤ k / 2
          · simp only [hcase, ↓reduceIte]
            calc ((Win k r (k + 1)).filter (fun w => w.2.2.2 ≠ w.2.1 + 1)).card
                ≤ (Finset.range (k / 2)).card := by
                  apply Finset.card_le_card_of_injOn (fun w => w.2.1 / 2)
                  · intro w hw
                    rw [Finset.mem_coe] at hw ⊢
                    rw [Finset.mem_filter] at hw
                    rcases hw with ⟨hwW, hnst⟩
                    unfold Win winSpace at hwW
                    rw [Finset.mem_filter] at hwW
                    rcases hwW with ⟨hwS, hb12, hi1, hi21, hi22, hi12, hEq⟩
                    simp only [Finset.mem_product, Finset.mem_range] at hwS
                    have hsame : w.1 = w.2.2.1 := by
                      by_contra hne
                      have := cross_window_ge_boundary k r w.1 w.2.1 w.2.2.1 w.2.2.2 (by omega) hwS.2.2.1 hi1 hi21 hi22
                      have := boundary_two_gap_ge k r w.1 (by omega); omega
                    have hlt := hi12 hsame
                    have hge2 : w.2.1 + 2 ≤ w.2.2.2 := by omega
                    have hL0 : Lblk k r 0 ≤ k - 1 := by
                      unfold Lblk Mblk topM
                      simp only [hcase, ↓reduceIte]
                      split_ifs <;> omega
                    rw [← hsame] at hEq hi22
                    have h2s := blockPref_sub_ge_two_steps k r w.1 w.2.1 w.2.2.2 hge2 hi22
                    have hcond : w.1 = 0 ∧ Mblk k r 0 = k ∧ w.2.1 % 2 = 1 := by
                      by_contra hnot
                      have := two_step_ge_k_add_two_of_ne_case1 k r w.1 w.2.1 (by omega) hnot
                      omega
                    dsimp only; rw [Finset.mem_range]
                    rw [hcond.1] at hi22
                    omega
                  · intro w₁ hw₁ w₂ hw₂ hdiv
                    dsimp only at hdiv
                    rw [Finset.mem_coe] at hw₁ hw₂
                    rw [Finset.mem_filter] at hw₁ hw₂
                    rcases hw₁ with ⟨hwW₁, hnst₁⟩; rcases hw₂ with ⟨hwW₂, hnst₂⟩
                    unfold Win winSpace at hwW₁ hwW₂
                    rw [Finset.mem_filter] at hwW₁ hwW₂
                    rcases hwW₁ with ⟨hwS₁, hb12₁, hi1₁, hi21₁, hi22₁, hi12₁, hEq₁⟩
                    rcases hwW₂ with ⟨hwS₂, hb12₂, hi1₂, hi21₂, hi22₂, hi12₂, hEq₂⟩
                    simp only [Finset.mem_product, Finset.mem_range] at hwS₁ hwS₂
                    have hs₁ : w₁.1 = w₁.2.2.1 := by
                      by_contra hne
                      have := cross_window_ge_boundary k r w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (by omega) hwS₁.2.2.1 hi1₁ hi21₁ hi22₁
                      have := boundary_two_gap_ge k r w₁.1 (by omega); omega
                    have hs₂ : w₂.1 = w₂.2.2.1 := by
                      by_contra hne
                      have := cross_window_ge_boundary k r w₂.1 w₂.2.1 w₂.2.2.1 w₂.2.2.2 (by omega) hwS₂.2.2.1 hi1₂ hi21₂ hi22₂
                      have := boundary_two_gap_ge k r w₂.1 (by omega); omega
                    have hlt₁ := hi12₁ hs₁; have hlt₂ := hi12₂ hs₂
                    rw [← hs₁] at hEq₁ hi22₁; rw [← hs₂] at hEq₂ hi22₂
                    have h2s₁ := blockPref_sub_ge_two_steps k r w₁.1 w₁.2.1 w₁.2.2.2 (by omega) hi22₁
                    have h2s₂ := blockPref_sub_ge_two_steps k r w₂.1 w₂.2.1 w₂.2.2.2 (by omega) hi22₂
                    have hc₁ : w₁.1 = 0 ∧ Mblk k r 0 = k ∧ w₁.2.1 % 2 = 1 := by
                      by_contra hnot
                      have := two_step_ge_k_add_two_of_ne_case1 k r w₁.1 w₁.2.1 (by omega) hnot; omega
                    have hc₂ : w₂.1 = 0 ∧ Mblk k r 0 = k ∧ w₂.2.1 % 2 = 1 := by
                      by_contra hnot
                      have := two_step_ge_k_add_two_of_ne_case1 k r w₂.1 w₂.2.1 (by omega) hnot; omega
                    have hiEq : w₁.2.1 = w₂.2.1 := by omega
                    have hst₁ : w₁.2.2.2 = w₁.2.1 + 2 := by
                      by_contra hne
                      have h3 : w₁.2.1 + 3 ≤ w₁.2.2.2 := by omega
                      have hle := blockPref_mono k r w₁.1 h3 hi22₁
                      have hsum3 : blockPref k r w₁.1 (w₁.2.1 + 3) =
                          blockPref k r w₁.1 w₁.2.1 + gapVal k r w₁.1 w₁.2.1 +
                          gapVal k r w₁.1 (w₁.2.1 + 1) + gapVal k r w₁.1 (w₁.2.1 + 2) := by
                        unfold blockPref; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
                      have hk1 := two_step_ge_k_add_one k r w₁.1 w₁.2.1 (by omega)
                      have hp3 := gapVal_pos k r w₁.1 (w₁.2.1 + 2) (by omega)
                      omega
                    have hst₂ : w₂.2.2.2 = w₂.2.1 + 2 := by
                      by_contra hne
                      have h3 : w₂.2.1 + 3 ≤ w₂.2.2.2 := by omega
                      have hle := blockPref_mono k r w₂.1 h3 hi22₂
                      have hsum3 : blockPref k r w₂.1 (w₂.2.1 + 3) =
                          blockPref k r w₂.1 w₂.2.1 + gapVal k r w₂.1 w₂.2.1 +
                          gapVal k r w₂.1 (w₂.2.1 + 1) + gapVal k r w₂.1 (w₂.2.1 + 2) := by
                        unfold blockPref; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
                      have hk1 := two_step_ge_k_add_one k r w₂.1 w₂.2.1 (by omega)
                      have hp3 := gapVal_pos k r w₂.1 (w₂.2.1 + 2) (by omega)
                      omega
                    rcases w₁ with ⟨a1, b1, c1, d1⟩; rcases w₂ with ⟨a2, b2, c2, d2⟩
                    dsimp at hs₁ hs₂ hc₁ hc₂ hiEq hst₁ hst₂
                    have : a1 = a2 := by omega
                    have : c1 = c2 := by omega
                    have : d1 = d2 := by omega
                    subst_vars; rfl
                _ = k / 2 := Finset.card_range (k / 2)
          · simp only [hcase, ↓reduceIte]
            rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w hwW hnst
            unfold Win winSpace at hwW
            rw [Finset.mem_filter] at hwW
            rcases hwW with ⟨hwS, hb12, hi1, hi21, hi22, hi12, hEq⟩
            simp only [Finset.mem_product, Finset.mem_range] at hwS
            have hsame : w.1 = w.2.2.1 := by
              by_contra hne
              have := cross_window_ge_boundary k r w.1 w.2.1 w.2.2.1 w.2.2.2 (by omega) hwS.2.2.1 hi1 hi21 hi22
              have := boundary_two_gap_ge k r w.1 (by omega); omega
            have hlt := hi12 hsame
            rw [← hsame] at hEq hi22
            have h2s := blockPref_sub_ge_two_steps k r w.1 w.2.1 w.2.2.2 (by omega) hi22
            have hM0 : Mblk k r 0 = k + 1 := by
              unfold Mblk topM
              simp only [hcase, ↓reduceIte]
              have : 2 ≤ r + 1 := by omega
              simp [this]
            have hnot : ¬ (w.1 = 0 ∧ Mblk k r 0 = k ∧ w.2.1 % 2 = 1) := by omega
            have := two_step_ge_k_add_two_of_ne_case1 k r w.1 w.2.1 (by omega) hnot
            omega
        split_ifs at h2step <;> omega

/-! ### Part 3b.1: Window Partition & Counting Bounds for `WinE`, `WinO`, `WinC1s`, `WinC2` -/

def isSeam (k r b : ℕ) : Prop := Mblk k r b ≠ Mblk k r (b + 1)
instance (k r b : ℕ) : Decidable (isSeam k r b) := by unfold isSeam; infer_instance

def isSeamDup (k r b : ℕ) : Prop := ¬ (r ≤ k / 2) ∧ b + 2 = r + 2
instance (k r b : ℕ) : Decidable (isSeamDup k r b) := by unfold isSeamDup; infer_instance

def isEqualStep (k r : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (Lblk k r w.1 % 2 = 0 ∧ (Lblk k r w.1 - w.2.1) % 2 = 0 ∧ w.2.2.2 % 2 = 1) ∨
  (Lblk k r w.1 % 2 = 1 ∧ (Lblk k r w.1 - w.2.1) % 2 = 1 ∧ w.2.2.2 % 2 = 1)
instance (k r : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Decidable (isEqualStep k r w) := by
  unfold isEqualStep; infer_instance

def WinE (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Win k r d).filter fun w => w.1 = w.2.2.1 ∧ (w.2.2.2 - w.2.1) % 2 = 0

def WinO (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Win k r d).filter fun w => w.1 = w.2.2.1 ∧ (w.2.2.2 - w.2.1) % 2 = 1

def WinC1s (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Win k r d).filter fun w => w.2.2.1 = w.1 + 1 ∧ isSeam k r w.1

def WinC1e (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Win k r d).filter fun w => w.2.2.1 = w.1 + 1 ∧ ¬ isSeam k r w.1 ∧ isEqualStep k r w

def WinC1u (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Win k r d).filter fun w => w.2.2.1 = w.1 + 1 ∧ ¬ isSeam k r w.1 ∧ ¬ isEqualStep k r w

def WinC2 (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Win k r d).filter fun w => w.1 + 2 ≤ w.2.2.1

/-! #### Basic structural lemmas on `Win`, `isSeam`, `Pblk` -/

lemma mem_Win_iff {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ} :
    w ∈ Win k r d ↔
      w.1 < k - 1 ∧ w.2.2.1 < k - 1 ∧ w.1 ≤ w.2.2.1 ∧
      w.2.1 < Lblk k r w.1 ∧ 1 ≤ w.2.2.2 ∧ w.2.2.2 ≤ Lblk k r w.2.2.1 ∧
      (w.1 = w.2.2.1 → w.2.1 < w.2.2.2) ∧
      blockStart k r w.1 + blockPref k r w.1 w.2.1 + d =
        blockStart k r w.2.2.1 + blockPref k r w.2.2.1 w.2.2.2 := by
  unfold Win winSpace
  rw [Finset.mem_filter]
  simp only [Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, _, h3, _⟩, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨h1, h3, h4, h5, h6, h7, h8, h9⟩
    have hL1 := Lblk_le_k k r w.1
    have hL2 := Lblk_le_k k r w.2.2.1
    exact ⟨⟨h1, by omega, h3, by omega⟩, h4, h5, h6, h7, h8, h9⟩

lemma win_card_partition (k r d : ℕ) :
    (Win k r d).card ≤ (WinE k r d).card + (WinO k r d).card +
      (WinC1u k r d).card + (WinC1e k r d).card + (WinC1s k r d).card + (WinC2 k r d).card := by
  have hsub : Win k r d ⊆ WinE k r d ∪ WinO k r d ∪ WinC1u k r d ∪ WinC1e k r d ∪ WinC1s k r d ∪ WinC2 k r d := by
    intro w hw
    have h1 := (mem_Win_iff.mp hw).2.2.1
    simp only [Finset.mem_union, WinE, WinO, WinC1u, WinC1e, WinC1s, WinC2, Finset.mem_filter]
    by_cases hsame : w.1 = w.2.2.1
    · by_cases hp : (w.2.2.2 - w.2.1) % 2 = 0
      · left; left; left; left; left; exact ⟨hw, hsame, hp⟩
      · left; left; left; left; right; exact ⟨hw, hsame, by omega⟩
    · by_cases hnext : w.2.2.1 = w.1 + 1
      · by_cases hs : isSeam k r w.1
        · left; right; exact ⟨hw, hnext, hs⟩
        · by_cases heq : isEqualStep k r w
          · left; left; right; exact ⟨hw, hnext, hs, heq⟩
          · left; left; left; right; exact ⟨hw, hnext, hs, heq⟩
      · right; exact ⟨hw, by omega⟩
  calc (Win k r d).card
      ≤ (WinE k r d ∪ WinO k r d ∪ WinC1u k r d ∪ WinC1e k r d ∪ WinC1s k r d ∪ WinC2 k r d).card :=
        Finset.card_le_card hsub
    _ ≤ _ := by
        have := Finset.card_union_le (WinE k r d ∪ WinO k r d ∪ WinC1u k r d ∪ WinC1e k r d ∪ WinC1s k r d) (WinC2 k r d)
        have := Finset.card_union_le (WinE k r d ∪ WinO k r d ∪ WinC1u k r d ∪ WinC1e k r d) (WinC1s k r d)
        have := Finset.card_union_le (WinE k r d ∪ WinO k r d ∪ WinC1u k r d) (WinC1e k r d)
        have := Finset.card_union_le (WinE k r d ∪ WinO k r d) (WinC1u k r d)
        have := Finset.card_union_le (WinE k r d) (WinO k r d)
        omega

lemma win_card_partition_cut (k r d b_cut : ℕ) :
    (Win k r d).card ≤
      ((WinE k r d).filter fun w => w.2.2.1 ≤ b_cut).card +
      ((WinO k r d).filter fun w => w.2.2.1 ≤ b_cut).card +
      ((WinC1u k r d).filter fun w => w.2.2.1 ≤ b_cut).card +
      ((WinC1e k r d).filter fun w => w.2.2.1 ≤ b_cut).card +
      ((WinC1s k r d).filter fun w => w.2.2.1 ≤ b_cut).card +
      ((WinC2 k r d).filter fun w => w.2.2.1 ≤ b_cut).card +
      ((Win k r d).filter fun w => b_cut < w.2.2.1).card := by
  have hsplit : (Win k r d).card =
      ((Win k r d).filter fun w => w.2.2.1 ≤ b_cut).card +
      ((Win k r d).filter fun w => ¬ w.2.2.1 ≤ b_cut).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hgt : ((Win k r d).filter fun w => ¬ w.2.2.1 ≤ b_cut) =
      (Win k r d).filter fun w => b_cut < w.2.2.1 := by
    ext w; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [hgt] at hsplit
  have hsub : (Win k r d).filter (fun w => w.2.2.1 ≤ b_cut) ⊆
      ((WinE k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪
      ((WinO k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪
      ((WinC1u k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪
      ((WinC1e k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪
      ((WinC1s k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪
      ((WinC2 k r d).filter fun w => w.2.2.1 ≤ b_cut) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rcases hw with ⟨hwW, hle⟩
    have h1 := (mem_Win_iff.mp hwW).2.2.1
    simp only [Finset.mem_union, Finset.mem_filter, WinE, WinO, WinC1u, WinC1e, WinC1s, WinC2]
    by_cases hsame : w.1 = w.2.2.1
    · by_cases hp : (w.2.2.2 - w.2.1) % 2 = 0
      · left; left; left; left; left; exact ⟨⟨hwW, hsame, hp⟩, hle⟩
      · left; left; left; left; right; exact ⟨⟨hwW, hsame, by omega⟩, hle⟩
    · by_cases hnext : w.2.2.1 = w.1 + 1
      · by_cases hs : isSeam k r w.1
        · left; right; exact ⟨⟨hwW, hnext, hs⟩, hle⟩
        · by_cases heq : isEqualStep k r w
          · left; left; right; exact ⟨⟨hwW, hnext, hs, heq⟩, hle⟩
          · left; left; left; right; exact ⟨⟨hwW, hnext, hs, heq⟩, hle⟩
      · right; exact ⟨⟨hwW, by omega⟩, hle⟩
  have hc := Finset.card_le_card hsub
  have := Finset.card_union_le (((WinE k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪ ((WinO k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪ ((WinC1u k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪ ((WinC1e k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪ ((WinC1s k r d).filter fun w => w.2.2.1 ≤ b_cut)) ((WinC2 k r d).filter fun w => w.2.2.1 ≤ b_cut)
  have := Finset.card_union_le (((WinE k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪ ((WinO k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪ ((WinC1u k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪ ((WinC1e k r d).filter fun w => w.2.2.1 ≤ b_cut)) ((WinC1s k r d).filter fun w => w.2.2.1 ≤ b_cut)
  have := Finset.card_union_le (((WinE k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪ ((WinO k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪ ((WinC1u k r d).filter fun w => w.2.2.1 ≤ b_cut)) ((WinC1e k r d).filter fun w => w.2.2.1 ≤ b_cut)
  have := Finset.card_union_le (((WinE k r d).filter fun w => w.2.2.1 ≤ b_cut) ∪ ((WinO k r d).filter fun w => w.2.2.1 ≤ b_cut)) ((WinC1u k r d).filter fun w => w.2.2.1 ≤ b_cut)
  have := Finset.card_union_le ((WinE k r d).filter fun w => w.2.2.1 ≤ b_cut) ((WinO k r d).filter fun w => w.2.2.1 ≤ b_cut)
  omega

lemma isSeam_iff (k r b : ℕ) :
    isSeam k r b ↔ (if r ≤ k / 2 then b + 2 = k - r else b + 2 = r + 1) := by
  unfold isSeam Mblk topM
  by_cases h : r ≤ k / 2
  · simp only [h, ↓reduceIte]
    split_ifs <;> omega
  · simp only [h, ↓reduceIte]
    split_ifs <;> omega

lemma isSeam_props (k r b : ℕ) (hs : isSeam k r b) :
    (k + 1) / 2 ≤ b + 2 ∧ Lblk k r b ≤ k / 2 + 1 ∧ Lblk k r (b + 1) ≤ k / 2 + 1 := by
  rw [isSeam_iff] at hs
  unfold Lblk Mblk topM
  by_cases h : r ≤ k / 2
  · simp only [h, ↓reduceIte] at hs ⊢
    split_ifs <;> omega
  · simp only [h, ↓reduceIte] at hs ⊢
    split_ifs <;> omega

lemma not_isSeam_Pblk (k r b : ℕ) (hns : ¬ isSeam k r b) :
    Mblk k r (b + 1) = Mblk k r b ∧ Pblk k r (b + 1) = Pblk k r b + 1 := by
  unfold isSeam at hns
  push Not at hns
  refine ⟨hns.symm, ?_⟩
  unfold Pblk; omega

lemma Pblk_inj_nondup (k r b₁ b₂ : ℕ)
    (h1 : ¬ isSeamDup k r b₁) (h2 : ¬ isSeamDup k r b₂)
    (heq : Pblk k r b₁ = Pblk k r b₂) : b₁ = b₂ := by
  unfold isSeamDup at h1 h2
  unfold Pblk Mblk topM at heq
  by_cases h : r ≤ k / 2
  · simp only [h, ↓reduceIte] at heq
    split_ifs at heq <;> omega
  · simp only [h, ↓reduceIte] at heq
    split_ifs at heq <;> omega

lemma Pblk_inj_nonseam (k r b₁ b₂ : ℕ)
    (h1 : ¬ isSeam k r b₁) (h2 : ¬ isSeam k r b₂)
    (heq : Pblk k r b₁ = Pblk k r b₂) : b₁ = b₂ := by
  rw [isSeam_iff] at h1 h2
  unfold Pblk Mblk topM at heq
  by_cases h : r ≤ k / 2
  · simp only [h, ↓reduceIte] at h1 h2 heq
    split_ifs at heq <;> omega
  · simp only [h, ↓reduceIte] at h1 h2 heq
    split_ifs at heq <;> omega

lemma Pblk_bounds (k r b : ℕ) (hb : b < k - 1) :
    k + 2 ≤ Pblk k r b ∧ Pblk k r b ≤ 2 * k + 1 := by
  have hM := Mblk_bounds k r b
  unfold Pblk; omega

lemma Lblk_eq_two_M_sub_P (k r b : ℕ) (hb : b < k - 1) :
    Lblk k r b + Pblk k r b = 2 * Mblk k r b + 1 := by
  have hM := Mblk_bounds k r b
  unfold Lblk Pblk; omega

lemma Win_internal_ge_two_steps {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ}
    (hw : w ∈ Win k r d) (hd : k + 2 ≤ d) (hsame : w.1 = w.2.2.1) :
    w.2.1 + 2 ≤ w.2.2.2 := by
  obtain ⟨_, _, _, hi1, _, hi22, hi12, hEq⟩ := mem_Win_iff.mp hw
  have hlt := hi12 hsame
  by_contra h1
  have hst : w.2.2.2 = w.2.1 + 1 := by omega
  rw [← hsame, hst] at hEq
  have hg : gapVal k r w.1 w.2.1 = d := by
    unfold blockPref at hEq; rw [Finset.sum_range_succ] at hEq; omega
  have hle := (gapVal_bounds k r w.1 w.2.1 hi1).2
  have hM := Mblk_bounds k r w.1
  omega

/-! #### Group 2: Internal Odd Windows (`WinO`) -/

lemma WinO_eq_formula {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ}
    (hw : w ∈ WinO k r d) (hd : k + 2 ≤ d) :
    let b := w.1
    let q := (w.2.2.2 - w.2.1) / 2
    1 ≤ q ∧
    ((w.2.1 % 2 = 0 ∧ d = q * (Pblk k r b - 1) + (Mblk k r b - w.2.1 / 2) ∧
        w.2.1 + 2 * q + 1 ≤ Lblk k r b) ∨
     (w.2.1 % 2 = 1 ∧ d = q * Pblk k r b + ((b + 2) + w.2.1 / 2) ∧
        w.2.1 + 2 * q + 1 ≤ Lblk k r b)) := by
  rw [WinO, Finset.mem_filter] at hw
  rcases hw with ⟨hwW, hsame, hodd⟩
  have hge2 := Win_internal_ge_two_steps hwW hd hsame
  obtain ⟨hb1, _, _, hi1, _, hi22, _, hEq⟩ := mem_Win_iff.mp hwW
  rw [← hsame] at hi22 hEq
  set b := w.1
  set q := (w.2.2.2 - w.2.1) / 2
  have hq1 : 1 ≤ q := by omega
  have hi2_eq : w.2.2.2 = w.2.1 + 2 * q + 1 := by omega
  have hle : blockPref k r b w.2.1 ≤ blockPref k r b w.2.2.2 :=
    blockPref_mono k r b (by omega) hi22
  have hd_eq : d = blockPref k r b w.2.2.2 - blockPref k r b w.2.1 := by omega
  refine ⟨hq1, ?_⟩
  by_cases hp : w.2.1 % 2 = 0
  · left
    set u := w.2.1 / 2
    have hu : w.2.1 = 2 * u := by omega
    have hi2' : w.2.2.2 = 2 * u + 2 * q + 1 := by omega
    rw [hi2'] at hd_eq hi22
    rw [hu] at hd_eq
    rw [blockPref_sub_even_odd k r b u q hi22] at hd_eq
    exact ⟨hp, hd_eq, by omega⟩
  · right
    have hp1 : w.2.1 % 2 = 1 := by omega
    set u := w.2.1 / 2
    have hu : w.2.1 = 2 * u + 1 := by omega
    have hi2' : w.2.2.2 = 2 * u + 2 * q + 2 := by omega
    rw [hi2'] at hd_eq hi22
    rw [hu] at hd_eq
    rw [blockPref_sub_odd_even k r b u q hi22] at hd_eq
    exact ⟨hp1, hd_eq, by omega⟩

lemma WinO_block_inj {k r d : ℕ} (hd : k + 2 ≤ d)
    {w₁ w₂ : ℕ × ℕ × ℕ × ℕ} (h1 : w₁ ∈ WinO k r d) (h2 : w₂ ∈ WinO k r d)
    (hb : w₁.1 = w₂.1) : w₁ = w₂ := by
  have h1' := h1; have h2' := h2
  rw [WinO, Finset.mem_filter] at h1 h2
  have hW1 := mem_Win_iff.mp h1.1
  set b := w₁.1
  have hMb := Mblk_bounds k r b
  have hPb := Pblk_bounds k r b hW1.1
  have hdecomp : ∀ (w : ℕ × ℕ × ℕ × ℕ), w ∈ WinO k r d → w.1 = b →
      ∃ rem, d = ((w.2.2.2 - w.2.1) / 2) * (Pblk k r b - 1) + rem ∧
        0 < rem ∧ rem < Pblk k r b - 1 ∧
        ((w.2.1 % 2 = 0 ∧ Pblk k r b ≤ 2 * rem ∧ rem = Mblk k r b - w.2.1 / 2) ∨
         (w.2.1 % 2 = 1 ∧ 2 * rem < Pblk k r b ∧ rem = (b + 2) + w.2.1 / 2 + (w.2.2.2 - w.2.1) / 2)) := by
    intro w hw hwb
    have hf := WinO_eq_formula hw hd
    dsimp only at hf
    rw [hwb] at hf
    rcases hf with ⟨hq, ⟨hp, hdq, hL⟩ | ⟨hp, hdq, hL⟩⟩
    · refine ⟨Mblk k r b - w.2.1 / 2, hdq, ?_, ?_, Or.inl ⟨hp, ?_, rfl⟩⟩
      all_goals (unfold Pblk Lblk at *; omega)
    · set q := (w.2.2.2 - w.2.1) / 2
      have hqP : q * Pblk k r b = q * (Pblk k r b - 1) + q := by
        have hP1 : Pblk k r b = (Pblk k r b - 1) + 1 := by omega
        calc q * Pblk k r b = q * ((Pblk k r b - 1) + 1) := by rw [← hP1]
          _ = q * (Pblk k r b - 1) + q := by ring
      refine ⟨(b + 2) + w.2.1 / 2 + q, by omega, ?_, ?_, Or.inr ⟨hp, ?_, rfl⟩⟩
      all_goals (unfold Pblk Lblk at *; omega)
  obtain ⟨r₁, hd₁, hr₁0, hr₁lt, hc₁⟩ := hdecomp w₁ h1' rfl
  obtain ⟨r₂, hd₂, hr₂0, hr₂lt, hc₂⟩ := hdecomp w₂ h2' hb.symm
  have hq_eq : (w₁.2.2.2 - w₁.2.1) / 2 = (w₂.2.2.2 - w₂.2.1) / 2 := by
    have h1q : d / (Pblk k r b - 1) = (w₁.2.2.2 - w₁.2.1) / 2 := by
      rw [hd₁, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr₁lt, Nat.add_zero]
    have h2q : d / (Pblk k r b - 1) = (w₂.2.2.2 - w₂.2.1) / 2 := by
      rw [hd₂, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr₂lt, Nat.add_zero]
    omega
  have hr_eq : r₁ = r₂ := by rw [hq_eq] at hd₁; omega
  have hi₁_eq : w₁.2.1 = w₂.2.1 := by
    rcases hc₁ with ⟨hp₁, hge₁, he₁⟩ | ⟨hp₁, hlt₁, he₁⟩ <;>
    rcases hc₂ with ⟨hp₂, hge₂, he₂⟩ | ⟨hp₂, hlt₂, he₂⟩
    · have hM1 : w₁.2.1 / 2 ≤ Mblk k r b := by
        have := (mem_Win_iff.mp h1.1).2.2.2.1; unfold Lblk at this; omega
      have hM2 : w₂.2.1 / 2 ≤ Mblk k r b := by
        have := (mem_Win_iff.mp h2.1).2.2.2.1; rw [← hb] at this; unfold Lblk at this; omega
      omega
    · omega
    · omega
    · omega
  have hi₂_eq : w₁.2.2.2 = w₂.2.2.2 := by
    have h1o := h1.2.2; have h2o := h2.2.2
    have h1lt := (mem_Win_iff.mp h1.1).2.2.2.2.2.2.1 h1.2.1
    have h2lt := (mem_Win_iff.mp h2.1).2.2.2.2.2.2.1 h2.2.1
    omega
  have hc12 : w₁.2.2.1 = w₂.2.2.1 := by have := h1.2.1; have := h2.2.1; omega
  rcases w₁ with ⟨a1, b1, c1, d1⟩; rcases w₂ with ⟨a2, b2, c2, d2⟩
  dsimp at hb hi₁_eq hi₂_eq hc12
  subst_vars; rfl

lemma card_WinO_le (k r d : ℕ) (hd : k + 2 ≤ d) : (WinO k r d).card ≤ k - 1 := by
  calc (WinO k r d).card ≤ (Finset.range (k - 1)).card := by
        apply Finset.card_le_card_of_injOn (fun w => w.1)
        · intro w hw
          rw [Finset.mem_coe] at hw ⊢
          dsimp only; rw [Finset.mem_range]
          exact (mem_Win_iff.mp (Finset.mem_filter.mp hw).1).1
        · intro w₁ hw₁ w₂ hw₂ hEq
          rw [Finset.mem_coe] at hw₁ hw₂
          exact WinO_block_inj hd hw₁ hw₂ hEq
    _ = k - 1 := Finset.card_range _

lemma card_WinO_bef_le (k r d b_cut : ℕ) (hd : k + 2 ≤ d) :
    ((WinO k r d).filter fun w => w.2.2.1 ≤ b_cut).card ≤ b_cut + 1 := by
  calc ((WinO k r d).filter fun w => w.2.2.1 ≤ b_cut).card ≤ (Finset.range (b_cut + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun w => w.1)
        · intro w hw
          rw [Finset.mem_coe] at hw ⊢
          rw [Finset.mem_filter] at hw
          have hsame := (Finset.mem_filter.mp hw.1).2.1
          dsimp only; rw [Finset.mem_range]; omega
        · intro w₁ hw₁ w₂ hw₂ hEq
          rw [Finset.mem_coe] at hw₁ hw₂
          exact WinO_block_inj hd (Finset.mem_filter.mp hw₁).1 (Finset.mem_filter.mp hw₂).1 hEq
    _ = b_cut + 1 := Finset.card_range _

lemma WinO_q_bounds {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (hw : w ∈ WinO k r d) (hd : k + 2 ≤ d) :
    let q := (w.2.2.2 - w.2.1) / 2
    q * (k - 1) + (q + 1) * (w.1 + 2) ≤ d ∧ d ≤ (q + 1) * (k + 1) + q * (w.1 + 2) := by
  have hf := WinO_eq_formula hw hd
  rw [WinO, Finset.mem_filter] at hw
  have hMb := Mblk_bounds k r w.1
  set b := w.1
  set q := (w.2.2.2 - w.2.1) / 2
  have h1 : q * (k + b + 1) ≤ q * (Pblk k r b - 1) := by
    apply Nat.mul_le_mul_left; unfold Pblk; omega
  have h2 : q * Pblk k r b ≤ q * (k + b + 3) := by
    apply Nat.mul_le_mul_left; unfold Pblk; omega
  have hk1 : 1 ≤ k := by have := (mem_Win_iff.mp hw.1).1; omega
  rcases hf with ⟨hq, ⟨_, hdq, hL⟩ | ⟨_, hdq, hL⟩⟩
  · have hMlo : b + 2 ≤ Mblk k r b - w.2.1 / 2 := by unfold Lblk at hL; omega
    have hMhi : Mblk k r b - w.2.1 / 2 ≤ k + 1 := by omega
    have hmul1 : q * (k + b + 1) + (b + 2) = q * (k - 1) + (q + 1) * (b + 2) := by
      cases k with
      | zero => omega
      | succ k' => simp only [Nat.add_sub_cancel]; ring
    have hmul2 : q * (Pblk k r b - 1) ≤ q * (k + b + 2) := by
      apply Nat.mul_le_mul_left; unfold Pblk; omega
    have hmul3 : q * (k + b + 2) + (k + 1) + q = (q + 1) * (k + 1) + q * (b + 2) := by ring
    omega
  · have hmul1 : q * (k + b + 2) + (b + 2) = q * (k - 1) + (q + 1) * (b + 2) + q := by
      cases k with
      | zero => omega
      | succ k' => simp only [Nat.add_sub_cancel]; ring
    have hqP_lo : q * (k + b + 2) ≤ q * Pblk k r b := by
      apply Nat.mul_le_mul_left; unfold Pblk; omega
    have hmul2 : (q + 1) * (k + 1) + q * (b + 2) = q * (k + b + 3) + (k + 1) := by ring
    have hle_M : (b + 2) + w.2.1 / 2 ≤ k + 1 := by
      unfold Lblk at hL; omega
    omega

lemma card_WinO_R1 (k r d : ℕ) (hk : 42 ≤ k) (hd1 : k + 2 ≤ d) (hd2 : d ≤ 2 * k + 1) :
    (WinO k r d).card ≤ (d - k - 1) / 2 := by
  calc (WinO k r d).card ≤ (Finset.range ((d - k - 1) / 2)).card := by
        apply Finset.card_le_card_of_injOn (fun w => w.1)
        · intro w hw
          rw [Finset.mem_coe] at hw ⊢
          have hqb := WinO_q_bounds hw hd1
          have hq1 := (WinO_eq_formula hw hd1).1
          have hqeq : (w.2.2.2 - w.2.1) / 2 = 1 := by
            by_contra hne
            have hq2 : 2 ≤ (w.2.2.2 - w.2.1) / 2 := by omega
            have hmul : 2 * (k - 1) + 3 * 2 ≤ (w.2.2.2 - w.2.1) / 2 * (k - 1) + ((w.2.2.2 - w.2.1) / 2 + 1) * (w.1 + 2) := by
              have h1 := Nat.mul_le_mul_right (k - 1) hq2
              have h2 := Nat.mul_le_mul (show 3 ≤ (w.2.2.2 - w.2.1) / 2 + 1 by omega) (show 2 ≤ w.1 + 2 by omega)
              omega
            omega
          rw [hqeq] at hqb
          dsimp only; rw [Finset.mem_range]; omega
        · intro w₁ hw₁ w₂ hw₂ hEq
          rw [Finset.mem_coe] at hw₁ hw₂
          exact WinO_block_inj hd1 hw₁ hw₂ hEq
    _ = (d - k - 1) / 2 := Finset.card_range _

lemma card_WinO_R2 (k r d : ℕ) (hk : 42 ≤ k) (hd1 : 2 * k + 2 ≤ d) (hd2 : d ≤ 3 * k + 2) :
    (WinO k r d).card ≤
      (min k ((d - k + 1) / 2) + 1 - max 2 (d - 2 * (k + 1))) + ((d - 2 * k + 2) / 3 - 1) := by
  have hsplit : (WinO k r d).card =
      ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 = 1).card +
      ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 ≠ 1).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have h1 : ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 = 1).card ≤
      min k ((d - k + 1) / 2) + 1 - max 2 (d - 2 * (k + 1)) := by
    calc ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 = 1).card
        ≤ (Finset.Icc (max 2 (d - 2 * (k + 1))) (min k ((d - k + 1) / 2))).card := by
          apply Finset.card_le_card_of_injOn (fun w => w.1 + 2)
          · intro w hw
            rw [Finset.mem_coe] at hw ⊢
            rw [Finset.mem_filter] at hw
            have hqb := WinO_q_bounds hw.1 (by omega)
            rw [hw.2] at hqb
            have hb := (mem_Win_iff.mp (Finset.mem_filter.mp hw.1).1).1
            dsimp only; rw [Finset.mem_Icc]; omega
          · intro w₁ hw₁ w₂ hw₂ hEq
            rw [Finset.mem_coe] at hw₁ hw₂
            dsimp only at hEq
            exact WinO_block_inj (by omega) (Finset.mem_filter.mp hw₁).1 (Finset.mem_filter.mp hw₂).1 (by omega)
      _ = min k ((d - k + 1) / 2) + 1 - max 2 (d - 2 * (k + 1)) := Nat.card_Icc _ _
  have h2 : ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 ≠ 1).card ≤ (d - 2 * k + 2) / 3 - 1 := by
    calc ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 ≠ 1).card
        ≤ (Finset.Icc 2 ((d - 2 * k + 2) / 3)).card := by
          apply Finset.card_le_card_of_injOn (fun w => w.1 + 2)
          · intro w hw
            rw [Finset.mem_coe] at hw ⊢
            rw [Finset.mem_filter] at hw
            have hqb := WinO_q_bounds hw.1 (by omega)
            have hq1 := (WinO_eq_formula hw.1 (by omega)).1
            have hq2 : (w.2.2.2 - w.2.1) / 2 = 2 := by
              by_contra hne
              have hq3 : 3 ≤ (w.2.2.2 - w.2.1) / 2 := by omega
              have hmul : 3 * (k - 1) + 4 * 2 ≤ (w.2.2.2 - w.2.1) / 2 * (k - 1) + ((w.2.2.2 - w.2.1) / 2 + 1) * (w.1 + 2) := by
                have := Nat.mul_le_mul_right (k - 1) hq3
                have := Nat.mul_le_mul (show 4 ≤ (w.2.2.2 - w.2.1) / 2 + 1 by omega) (show 2 ≤ w.1 + 2 by omega)
                omega
              omega
            rw [hq2] at hqb
            dsimp only; rw [Finset.mem_Icc]; omega
          · intro w₁ hw₁ w₂ hw₂ hEq
            rw [Finset.mem_coe] at hw₁ hw₂
            dsimp only at hEq
            exact WinO_block_inj (by omega) (Finset.mem_filter.mp hw₁).1 (Finset.mem_filter.mp hw₂).1 (by omega)
      _ = (d - 2 * k + 2) / 3 + 1 - 2 := Nat.card_Icc _ _
      _ ≤ (d - 2 * k + 2) / 3 - 1 := by omega
  omega

lemma card_WinO_R3 (k r d : ℕ) (hk : 42 ≤ k) (hd1 : 3 * k + 3 ≤ d) (hd2 : d ≤ 4 * k + 3) :
    (WinO k r d).card ≤ ((d - 2 * k + 2) / 3 - 1) + ((d - 3 * k + 3) / 4 - 1) + 2 := by
  have hsplit : (WinO k r d).card =
      ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 = 2).card +
      ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 ≠ 2).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have h1 : ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 = 2).card ≤ (d - 2 * k + 2) / 3 - 1 := by
    calc ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 = 2).card
        ≤ (Finset.Icc 2 ((d - 2 * k + 2) / 3)).card := by
          apply Finset.card_le_card_of_injOn (fun w => w.1 + 2)
          · intro w hw
            rw [Finset.mem_coe] at hw ⊢; rw [Finset.mem_filter] at hw
            have hqb := WinO_q_bounds hw.1 (by omega)
            rw [hw.2] at hqb
            dsimp only; rw [Finset.mem_Icc]; omega
          · intro w₁ hw₁ w₂ hw₂ hEq
            rw [Finset.mem_coe] at hw₁ hw₂; dsimp only at hEq
            exact WinO_block_inj (by omega) (Finset.mem_filter.mp hw₁).1 (Finset.mem_filter.mp hw₂).1 (by omega)
      _ = (d - 2 * k + 2) / 3 + 1 - 2 := Nat.card_Icc _ _
      _ ≤ (d - 2 * k + 2) / 3 - 1 := by omega
  have h2 : ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 ≠ 2).card ≤ (d - 3 * k + 3) / 4 - 1 := by
    calc ((WinO k r d).filter fun w => (w.2.2.2 - w.2.1) / 2 ≠ 2).card
        ≤ (Finset.Icc 2 ((d - 3 * k + 3) / 4)).card := by
          apply Finset.card_le_card_of_injOn (fun w => w.1 + 2)
          · intro w hw
            rw [Finset.mem_coe] at hw ⊢; rw [Finset.mem_filter] at hw
            have hqb := WinO_q_bounds hw.1 (by omega)
            have hq1 := (WinO_eq_formula hw.1 (by omega)).1
            have hb := (mem_Win_iff.mp (Finset.mem_filter.mp hw.1).1).1
            have hq_ne1 : (w.2.2.2 - w.2.1) / 2 ≠ 1 := by
              intro hEq1; rw [hEq1] at hqb; omega
            have hq3 : (w.2.2.2 - w.2.1) / 2 = 3 := by
              by_contra hne
              have hq4 : 4 ≤ (w.2.2.2 - w.2.1) / 2 := by omega
              have hmul : 4 * (k - 1) + 5 * 2 ≤ (w.2.2.2 - w.2.1) / 2 * (k - 1) + ((w.2.2.2 - w.2.1) / 2 + 1) * (w.1 + 2) := by
                have := Nat.mul_le_mul_right (k - 1) hq4
                have := Nat.mul_le_mul (show 5 ≤ (w.2.2.2 - w.2.1) / 2 + 1 by omega) (show 2 ≤ w.1 + 2 by omega)
                omega
              omega
            rw [hq3] at hqb
            dsimp only; rw [Finset.mem_Icc]; omega
          · intro w₁ hw₁ w₂ hw₂ hEq
            rw [Finset.mem_coe] at hw₁ hw₂; dsimp only at hEq
            exact WinO_block_inj (by omega) (Finset.mem_filter.mp hw₁).1 (Finset.mem_filter.mp hw₂).1 (by omega)
      _ = (d - 3 * k + 3) / 4 + 1 - 2 := Nat.card_Icc _ _
      _ ≤ (d - 3 * k + 3) / 4 - 1 := by omega
  omega

/-! #### Group 3: Seam 1-Boundary Windows (`WinC1s`) -/

lemma card_WinC1s_general (k r d : ℕ) (hk : 42 ≤ k) (hd2 : 2 * d < k * (k + 1)) :
    (WinC1s k r d).card ≤ 2 * (d / k) ∧ (WinC1s k r d).card ≤ k / 2 + 1 := by
  have hinj : ∀ w₁ ∈ WinC1s k r d, ∀ w₂ ∈ WinC1s k r d,
      Lblk k r w₁.1 - w₁.2.1 = Lblk k r w₂.1 - w₂.2.1 → w₁ = w₂ := by
    intro w₁ h1 w₂ h2 hEqS
    rw [WinC1s, Finset.mem_filter] at h1 h2
    have hs1 := h1.2.2; have hs2 := h2.2.2
    rw [isSeam_iff] at hs1 hs2
    have hb_eq : w₁.1 = w₂.1 := by split_ifs at hs1 hs2 <;> omega
    have hi1_eq : w₁.2.1 = w₂.2.1 := by
      have hi1_1 := (mem_Win_iff.mp h1.1).2.2.2.1
      have hi1_2 := (mem_Win_iff.mp h2.1).2.2.2.1
      rw [hb_eq] at hEqS hi1_1; omega
    have hb2_eq : w₁.2.2.1 = w₂.2.2.1 := by have := h1.2.1; have := h2.2.1; omega
    have hi2_eq : w₁.2.2.2 = w₂.2.2.2 := by
      have hW1 := mem_Win_iff.mp h1.1; have hW2 := mem_Win_iff.mp h2.1
      have he1 := hW1.2.2.2.2.2.2.2; have he2 := hW2.2.2.2.2.2.2.2
      rw [hb_eq, hi1_eq, hb2_eq] at he1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := blockPref_strictMono k r w₂.2.2.1 hlt hW2.2.2.2.2.2.1; omega
      · have := blockPref_strictMono k r w₂.2.2.1 hgt (hb2_eq ▸ hW1.2.2.2.2.2.1); omega
    rcases w₁ with ⟨a1, b1, c1, d1⟩; rcases w₂ with ⟨a2, b2, c2, d2⟩
    dsimp at hb_eq hi1_eq hb2_eq hi2_eq; subst_vars; rfl
  have hsuff_ge : ∀ w ∈ WinC1s k r d, (Lblk k r w.1 - w.2.1) * (k / 2) + k ≤ d := by
    intro w hw
    rw [WinC1s, Finset.mem_filter] at hw
    obtain ⟨_, _, _, hi1, hi21, hi22, _, hEq⟩ := mem_Win_iff.mp hw.1
    have hsp := isSeam_props k r w.1 hw.2.2
    have hb2 := hw.2.1
    rw [hb2, blockStart_succ] at hEq
    -- Suffix sum ≥ `(L - i₁) * (k / 2)`
    have hsuff_lb : (Lblk k r w.1 - w.2.1) * (k / 2) ≤ blockSum k r w.1 - blockPref k r w.1 w.2.1 := by
      have hsplit : blockSum k r w.1 = blockPref k r w.1 w.2.1 +
          ∑ t ∈ Finset.range (Lblk k r w.1 - w.2.1), gapVal k r w.1 (w.2.1 + t) := by
        unfold blockSum blockPref
        have hadd : w.2.1 + (Lblk k r w.1 - w.2.1) = Lblk k r w.1 := by omega
        conv_lhs => rw [← hadd, Finset.sum_range_add]
      have hsum_lb : (Lblk k r w.1 - w.2.1) * (k / 2) ≤
          ∑ t ∈ Finset.range (Lblk k r w.1 - w.2.1), gapVal k r w.1 (w.2.1 + t) := by
        calc (Lblk k r w.1 - w.2.1) * (k / 2)
            = ∑ _t ∈ Finset.range (Lblk k r w.1 - w.2.1), (k / 2) := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ ≤ ∑ t ∈ Finset.range (Lblk k r w.1 - w.2.1), gapVal k r w.1 (w.2.1 + t) := by
              apply Finset.sum_le_sum
              intro t ht
              rw [Finset.mem_range] at ht
              have hg := (gapVal_bounds k r w.1 (w.2.1 + t) (by omega)).1
              omega
      omega
    -- Prefix sum ≥ `k`
    have hpref_lb : k ≤ blockPref k r (w.1 + 1) w.2.2.2 := by
      have h1 : blockPref k r (w.1 + 1) 1 ≤ blockPref k r (w.1 + 1) w.2.2.2 :=
        blockPref_mono k r (w.1 + 1) hi21 (hb2 ▸ hi22)
      have h2 : blockPref k r (w.1 + 1) 1 = Mblk k r (w.1 + 1) := by
        simp [blockPref, gapVal]
      have hM := Mblk_bounds k r (w.1 + 1)
      omega
    have hmono : blockPref k r w.1 w.2.1 ≤ blockSum k r w.1 :=
      blockPref_mono k r w.1 (le_of_lt hi1) le_rfl
    omega
  constructor
  · calc (WinC1s k r d).card ≤ (Finset.Icc 1 (2 * (d / k))).card := by
          apply Finset.card_le_card_of_injOn (fun w => Lblk k r w.1 - w.2.1)
          · intro w hw
            rw [Finset.mem_coe] at hw ⊢
            have hlb := hsuff_ge w hw
            have hi1 := (mem_Win_iff.mp (Finset.mem_filter.mp hw).1).2.2.2.1
            dsimp only; rw [Finset.mem_Icc]
            refine ⟨by omega, ?_⟩
            by_contra hgt
            push Not at hgt
            have hq_le : d / k ≤ k / 2 := by
              have h1 : (d / k) * k ≤ d := Nat.div_mul_le_self d k
              have h2 : 2 * (d / k) ≤ k := by nlinarith only [h1, hd2, hk]
              omega
            have h1 : (2 * (d / k) + 1) * (k / 2) ≤ (Lblk k r w.1 - w.2.1) * (k / 2) :=
              Nat.mul_le_mul_right _ hgt
            have hdiv : d < (d / k + 1) * k := by
              have := Nat.lt_div_mul_add (a := d) (b := k) (by omega)
              nlinarith only [this]
            have h2k : k - 1 ≤ 2 * (k / 2) := by omega
            have hprod : (d / k) * (k - 1) ≤ (d / k) * (2 * (k / 2)) := Nat.mul_le_mul_left _ h2k
            have hsub : (d / k) * (k - 1) + (d / k) = (d / k) * k := by
              cases k with
              | zero => omega
              | succ k' => simp only [Nat.add_sub_cancel]; ring
            nlinarith only [hlb, h1, hdiv, hprod, hsub, hq_le, hk]
          · intro w₁ hw₁ w₂ hw₂ hEq
            rw [Finset.mem_coe] at hw₁ hw₂
            exact hinj w₁ hw₁ w₂ hw₂ hEq
      _ = 2 * (d / k) := by rw [Nat.card_Icc]; omega
  · calc (WinC1s k r d).card ≤ (Finset.Icc 1 (k / 2 + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun w => Lblk k r w.1 - w.2.1)
          · intro w hw
            rw [Finset.mem_coe] at hw ⊢
            have hsp := isSeam_props k r w.1 (Finset.mem_filter.mp hw).2.2
            have hi1 := (mem_Win_iff.mp (Finset.mem_filter.mp hw).1).2.2.2.1
            dsimp only; rw [Finset.mem_Icc]; omega
          · intro w₁ hw₁ w₂ hw₂ hEq
            rw [Finset.mem_coe] at hw₁ hw₂
            exact hinj w₁ hw₁ w₂ hw₂ hEq
      _ = k / 2 + 1 := by rw [Nat.card_Icc]; omega

lemma card_WinC1s_R1b (k r d : ℕ) (hk : 42 ≤ k) (hd2 : d ≤ 2 * k + 1) :
    (WinC1s k r d).card ≤ 1 := by
  calc (WinC1s k r d).card ≤ (Finset.range 1).card := by
        apply Finset.card_le_card_of_injOn (fun _ => 0)
        · intro _ _; simp
        · intro w₁ h1 w₂ h2 _
          rw [Finset.mem_coe] at h1 h2
          -- Prove `L - i₁ = 1` for both `w₁, w₂`
          have hsuff1 : ∀ w ∈ WinC1s k r d, Lblk k r w.1 - w.2.1 = 1 := by
            intro w hw
            rw [WinC1s, Finset.mem_filter] at hw
            obtain ⟨_, _, _, hi1, hi21, hi22, _, hEq⟩ := mem_Win_iff.mp hw.1
            have hsp := isSeam_props k r w.1 hw.2.2
            have hb2 := hw.2.1
            rw [hb2, blockStart_succ] at hEq
            by_contra hne
            have hge2 : w.2.1 + 2 ≤ Lblk k r w.1 := by omega
            have h2s : gapVal k r w.1 w.2.1 + gapVal k r w.1 (w.2.1 + 1) ≤
                blockSum k r w.1 - blockPref k r w.1 w.2.1 :=
              blockPref_sub_ge_two_steps k r w.1 w.2.1 (Lblk k r w.1) hge2 le_rfl
            have hg1 := (gapVal_bounds k r w.1 w.2.1 hi1).1
            have hg2 := (gapVal_bounds k r w.1 (w.2.1 + 1) (by omega)).1
            -- Actually last 2 gaps in `w.1` sum to ≥ `P - 1 ≥ k + k/2 - 1`!
            have h2p : k + k / 2 - 1 ≤ gapVal k r w.1 w.2.1 + gapVal k r w.1 (w.2.1 + 1) := by
              have hM := Mblk_bounds k r w.1
              unfold gapVal Lblk at *
              split_ifs <;> omega
            have hpref_lb : k ≤ blockPref k r (w.1 + 1) w.2.2.2 := by
              have h1' : blockPref k r (w.1 + 1) 1 ≤ blockPref k r (w.1 + 1) w.2.2.2 :=
                blockPref_mono k r (w.1 + 1) hi21 (hb2 ▸ hi22)
              have h2' : blockPref k r (w.1 + 1) 1 = Mblk k r (w.1 + 1) := by simp [blockPref, gapVal]
              have hM := Mblk_bounds k r (w.1 + 1)
              omega
            have hmono := blockPref_mono k r w.1 (le_of_lt hi1) le_rfl
            omega
          have hs1 := hsuff1 w₁ h1; have hs2 := hsuff1 w₂ h2
          rw [WinC1s, Finset.mem_filter] at h1 h2
          have hse1 := h1.2.2; have hse2 := h2.2.2
          rw [isSeam_iff] at hse1 hse2
          have hb_eq : w₁.1 = w₂.1 := by split_ifs at hse1 hse2 <;> omega
          have hi1_eq : w₁.2.1 = w₂.2.1 := by
            have hi1_1 := (mem_Win_iff.mp h1.1).2.2.2.1
            have hi1_2 := (mem_Win_iff.mp h2.1).2.2.2.1
            rw [hb_eq] at hs1 hi1_1; omega
          have hb2_eq : w₁.2.2.1 = w₂.2.2.1 := by have := h1.2.1; have := h2.2.1; omega
          have hi2_eq : w₁.2.2.2 = w₂.2.2.2 := by
            have hW1 := mem_Win_iff.mp h1.1; have hW2 := mem_Win_iff.mp h2.1
            have he1 := hW1.2.2.2.2.2.2.2; have he2 := hW2.2.2.2.2.2.2.2
            rw [hb_eq, hi1_eq, hb2_eq] at he1
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := blockPref_strictMono k r w₂.2.2.1 hlt hW2.2.2.2.2.2.1; omega
            · have := blockPref_strictMono k r w₂.2.2.1 hgt (hb2_eq ▸ hW1.2.2.2.2.2.1); omega
          rcases w₁ with ⟨a1, b1, c1, d1⟩; rcases w₂ with ⟨a2, b2, c2, d2⟩
          dsimp at hb_eq hi1_eq hb2_eq hi2_eq; subst_vars; rfl
    _ = 1 := Finset.card_range 1

lemma card_WinC1s_bef_zero (k r d y : ℕ) (hy : k / 2 < y) :
    ((WinC1s k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hle
  rw [WinC1s, Finset.mem_filter] at hw
  have hsp := isSeam_props k r w.1 hw.2.2
  have hb2 := hw.2.1
  omega

lemma card_cross_R1a_zero (k r d : ℕ) (hd : d < (3 * k + 2) / 2) :
    (WinC1u k r d).card = 0 ∧ (WinC1e k r d).card = 0 ∧
    (WinC1s k r d).card = 0 ∧ (WinC2 k r d).card = 0 := by
  have hno : ∀ w ∈ Win k r d, ¬ w.1 < w.2.2.1 := by
    intro w hw hlt
    obtain ⟨_, hb2, _, hi1, hi21, hi22, _, hEq⟩ := mem_Win_iff.mp hw
    have hcr := cross_window_ge_boundary k r w.1 w.2.1 w.2.2.1 w.2.2.2 hlt hb2 hi1 hi21 hi22
    have hbd := boundary_two_gap_ge k r w.1 (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold WinC1u; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw hc; exact hno w hw (by omega)
  · unfold WinC1e; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw hc; exact hno w hw (by omega)
  · unfold WinC1s; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw hc; exact hno w hw (by omega)
  · unfold WinC2; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw hc; exact hno w hw (by omega)

/-! #### Group 6: Multi-Boundary Windows (`WinC2`) & Tail Cutoff `tailY` -/

def tailY (k d : ℕ) : ℕ :=
  ((Finset.range k).filter fun y => 2 ≤ y ∧ 2 * k * (y + 2) ≤ 2 * d + y * y + 1).sup id

lemma tailY_spec (k d : ℕ) :
    tailY k d = 0 ∨ (2 ≤ tailY k d ∧ tailY k d < k ∧
      2 * k * (tailY k d + 2) ≤ 2 * d + tailY k d * tailY k d + 1) := by
  unfold tailY
  set S := (Finset.range k).filter fun y => 2 ≤ y ∧ 2 * k * (y + 2) ≤ 2 * d + y * y + 1
  by_cases hne : S.Nonempty
  · right
    obtain ⟨y, hyS, hymax⟩ := Finset.exists_max_image S id hne
    have hEq : S.sup id = y := le_antisymm (Finset.sup_le fun z hz => hymax z hz) (Finset.le_sup (f := id) hyS)
    rw [hEq]
    rw [Finset.mem_filter, Finset.mem_range] at hyS
    exact ⟨hyS.2.1, hyS.1, hyS.2.2⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

lemma le_tailY {k d y : ℕ} (hy1 : 2 ≤ y) (hy2 : y < k)
    (hineq : 2 * k * (y + 2) ≤ 2 * d + y * y + 1) : y ≤ tailY k d := by
  unfold tailY
  have hmem : y ∈ (Finset.range k).filter fun y => 2 ≤ y ∧ 2 * k * (y + 2) ≤ 2 * d + y * y + 1 := by
    rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hy2, hy1, hineq⟩
  exact Finset.le_sup (f := id) hmem

lemma WinC2_end_gt_cut {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (hw : w ∈ WinC2 k r d) :
    k - 1 - tailY k d < w.2.2.1 := by
  rw [WinC2, Finset.mem_filter] at hw
  obtain ⟨hb1, hb2, _, hi1, hi21, hi22, _, hEq⟩ := mem_Win_iff.mp hw.1
  have hgap : w.1 + 2 ≤ w.2.2.1 := hw.2
  set bm := w.1 + 1
  set y' := k - 1 - bm
  have hy'1 : 2 ≤ y' := by omega
  have hy'2 : y' < k := by omega
  -- Lower bound `2 * d`: last gap of `w.1` + full `blockSum bm` + first gap of `w.2.2.1`
  have hlast : k + w.1 + 1 ≤ 2 * gapVal k r w.1 (Lblk k r w.1 - 1) := by
    have hM := Mblk_bounds k r w.1
    have hL := Lblk_pos k r w.1 hb1
    unfold gapVal Lblk at *
    split_ifs <;> omega
  have hmid : y' * (2 * k + 1 - y') ≤ 2 * blockSum k r bm := by
    rw [two_mul_blockSum k r bm (by omega)]
    have hM := Mblk_bounds k r bm
    have hL : y' ≤ Lblk k r bm := by unfold Lblk; omega
    have hP : 2 * k + 1 - y' ≤ Pblk k r bm := by unfold Pblk; omega
    exact Nat.mul_le_mul hL hP
  have hfirst : k ≤ gapVal k r w.2.2.1 0 := by
    have hM := Mblk_bounds k r w.2.2.1
    simp [gapVal]; omega
  -- Sum lower bound:
  have hsum_d : gapVal k r w.1 (Lblk k r w.1 - 1) + blockSum k r bm + gapVal k r w.2.2.1 0 ≤ d := by
    have hL1 := Lblk_pos k r w.1 hb1
    have h1 : blockPref k r w.1 w.2.1 + gapVal k r w.1 (Lblk k r w.1 - 1) ≤ blockSum k r w.1 := by
      have hle := blockPref_mono k r w.1 (show w.2.1 ≤ Lblk k r w.1 - 1 by omega) (by omega)
      have hs : blockSum k r w.1 = blockPref k r w.1 (Lblk k r w.1 - 1) + gapVal k r w.1 (Lblk k r w.1 - 1) := by
        unfold blockSum blockPref
        have : Lblk k r w.1 = (Lblk k r w.1 - 1) + 1 := by omega
        conv_lhs => rw [this, Finset.sum_range_succ]
      omega
    have h2 : blockStart k r (bm + 1) ≤ blockStart k r w.2.2.1 := by
      rcases eq_or_lt_of_le (show bm + 1 ≤ w.2.2.1 by omega) with hE | hL
      · rw [hE]
      · exact le_of_lt (blockStart_strictMono k r hL (by omega))
    have h3 : gapVal k r w.2.2.1 0 ≤ blockPref k r w.2.2.1 w.2.2.2 := by
      have hp1 : blockPref k r w.2.2.1 1 = gapVal k r w.2.2.1 0 := by simp [blockPref]
      have hmono := blockPref_mono k r w.2.2.1 hi21 hi22
      omega
    rw [blockStart_succ, blockStart_succ] at h2
    omega
  have hineq : 2 * k * (y' + 2) ≤ 2 * d + y' * y' + 1 := by
    have hmul : y' * (2 * k + 1 - y') + y' * y' = 2 * k * y' + y' := by
      have : y' * (2 * k + 1 - y') + y' * y' = y' * ((2 * k + 1 - y') + y') := by ring
      rw [this, Nat.sub_add_cancel (by omega)]; ring
    have hw1_y' : k + w.1 + 1 = 2 * k - 1 - y' := by omega
    have h2k : 2 * k * (y' + 2) = 2 * k * y' + 4 * k := by ring
    omega
  have hle_y := le_tailY hy'1 hy'2 hineq
  omega

lemma card_Win_after_cut_le (k r d y : ℕ) (hy : y < k) :
    ((Win k r d).filter fun w => k - 1 - y < w.2.2.1).card ≤ y * (y + 1) / 2 := by
  -- Every window is uniquely determined by its endpoint `(w.2.2.1, w.2.2.2)`!
  have hinj : ∀ w₁ ∈ Win k r d, ∀ w₂ ∈ Win k r d,
      w₁.2.2.1 = w₂.2.2.1 → w₁.2.2.2 = w₂.2.2.2 → w₁ = w₂ := by
    intro w₁ h1 w₂ h2 hb2 hi2
    have hW1 := mem_Win_iff.mp h1; have hW2 := mem_Win_iff.mp h2
    have hx_eq : blockStart k r w₁.1 + blockPref k r w₁.1 w₁.2.1 =
        blockStart k r w₂.1 + blockPref k r w₂.1 w₂.2.1 := by
      have e1 := hW1.2.2.2.2.2.2.2; have e2 := hW2.2.2.2.2.2.2.2
      rw [hb2, hi2] at e1; omega
    have hb1 : w₁.1 = w₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt1 : blockStart k r w₁.1 + blockPref k r w₁.1 w₁.2.1 < blockStart k r (w₁.1 + 1) := by
          rw [blockStart_succ]
          exact Nat.add_lt_add_left (blockPref_strictMono k r w₁.1 hW1.2.2.2.1 le_rfl) _
        have hle2 : blockStart k r (w₁.1 + 1) ≤ blockStart k r w₂.1 := by
          rcases eq_or_lt_of_le (show w₁.1 + 1 ≤ w₂.1 by omega) with hE | hL
          · rw [hE]
          · exact le_of_lt (blockStart_strictMono k r hL (by omega))
        omega
      · have hlt2 : blockStart k r w₂.1 + blockPref k r w₂.1 w₂.2.1 < blockStart k r (w₂.1 + 1) := by
          rw [blockStart_succ]
          exact Nat.add_lt_add_left (blockPref_strictMono k r w₂.1 hW2.2.2.2.1 le_rfl) _
        have hle1 : blockStart k r (w₂.1 + 1) ≤ blockStart k r w₁.1 := by
          rcases eq_or_lt_of_le (show w₂.1 + 1 ≤ w₁.1 by omega) with hE | hL
          · rw [hE]
          · exact le_of_lt (blockStart_strictMono k r hL (by omega))
        omega
    have hi1 : w₁.2.1 = w₂.2.1 := by
      rw [hb1] at hx_eq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := blockPref_strictMono k r w₂.1 hlt (le_of_lt hW2.2.2.2.1); omega
      · have := blockPref_strictMono k r w₂.1 hgt (le_of_lt (hb1 ▸ hW1.2.2.2.1)); omega
    rcases w₁ with ⟨a1, b1, c1, d1⟩; rcases w₂ with ⟨a2, b2, c2, d2⟩
    dsimp at hb1 hi1 hb2 hi2; subst_vars; rfl
  -- Map `(b₂, i₂)` into `Sigma` set `∑_{b₂ ∈ Ico (k - y) (k - 1)} Lblk k r b₂ ≤ y * (y + 1) / 2`!
  set T : Finset (ℕ × ℕ) := (Finset.Ico (k - y) (k - 1)).biUnion fun b =>
    (Finset.Icc 1 (k - b)).map ⟨fun i => (b, i), fun _ _ h => (Prod.mk.inj h).2⟩
  have hT_card : T.card ≤ y * (y + 1) / 2 := by
    calc T.card ≤ ∑ b ∈ Finset.Ico (k - y) (k - 1),
            ((Finset.Icc 1 (k - b)).map ⟨fun i => (b, i), fun _ _ h => (Prod.mk.inj h).2⟩).card :=
          Finset.card_biUnion_le
      _ = ∑ b ∈ Finset.Ico (k - y) (k - 1), (k - b) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.card_map, Nat.card_Icc]; omega
      _ ≤ y * (y + 1) / 2 := by
          -- Reindex `u = k - b ∈ Icc 2 y`: `2 * ∑_{b ∈ Ico (k - y) (k - 1)} (k - b) ≤ y * (y + 1)`
          have h2 : 2 * ∑ b ∈ Finset.Ico (k - y) (k - 1), (k - b) ≤ y * (y + 1) := by
            have hsum_eq : ∑ b ∈ Finset.Ico (k - y) (k - 1), (k - b) =
                ∑ t ∈ Finset.range (y - 1), (y - t) := by
              by_cases hy0 : y = 0
              · subst hy0; simp
              · have h1 : Finset.Ico (k - y) (k - 1) =
                    (Finset.range (y - 1)).map (addLeftEmbedding (k - y)) := by
                  ext b
                  simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
                    addLeftEmbedding_apply]
                  constructor
                  · intro ⟨h1, h2⟩; exact ⟨b - (k - y), by omega, by omega⟩
                  · rintro ⟨t, ht, rfl⟩; omega
                rw [h1, Finset.sum_map]
                apply Finset.sum_congr rfl
                intro t ht; rw [Finset.mem_range] at ht
                simp only [addLeftEmbedding_apply]; omega
            rw [hsum_eq]
            have htri : ∀ m : ℕ, 2 * ∑ t ∈ Finset.range m, (m + 1 - t) ≤ (m + 1) * (m + 2) := by
              intro m
              induction m with
              | zero => simp
              | succ m ih =>
                rw [Finset.sum_range_succ']
                simp only [Nat.sub_zero]
                have hshift : ∑ t ∈ Finset.range m, (m + 1 + 1 - (t + 1)) =
                    ∑ t ∈ Finset.range m, (m + 1 - t) := by
                  apply Finset.sum_congr rfl; intro t _; omega
                rw [hshift]; nlinarith
            cases y with
            | zero => simp
            | succ y' =>
              have := htri y'
              simpa [Nat.add_sub_cancel] using this
          omega
  calc ((Win k r d).filter fun w => k - 1 - y < w.2.2.1).card ≤ T.card := by
        apply Finset.card_le_card_of_injOn (fun w => (w.2.2.1, w.2.2.2))
        · intro w hw
          rw [Finset.mem_coe] at hw ⊢
          rw [Finset.mem_filter] at hw
          obtain ⟨_, hb2, _, _, hi21, hi22, _, _⟩ := mem_Win_iff.mp hw.1
          have hL : Lblk k r w.2.2.1 ≤ k - w.2.2.1 := by
            have hM := Mblk_bounds k r w.2.2.1; unfold Lblk; omega
          dsimp only [T]
          rw [Finset.mem_biUnion]
          refine ⟨w.2.2.1, ?_, ?_⟩
          · rw [Finset.mem_Ico]; omega
          · rw [Finset.mem_map]
            exact ⟨w.2.2.2, Finset.mem_Icc.mpr ⟨hi21, by omega⟩, rfl⟩
        · intro w₁ hw₁ w₂ hw₂ hEq
          rw [Finset.mem_coe] at hw₁ hw₂
          dsimp only at hEq
          exact hinj w₁ (Finset.mem_filter.mp hw₁).1 w₂ (Finset.mem_filter.mp hw₂).1
            (Prod.mk.inj hEq).1 (Prod.mk.inj hEq).2
    _ ≤ y * (y + 1) / 2 := hT_card

lemma card_WinC2_le_tail (k r d : ℕ) (hk : 2 ≤ k) :
    (WinC2 k r d).card ≤ tailY k d * (tailY k d + 1) / 2 := by
  have hy_lt : tailY k d < k := by
    rcases tailY_spec k d with h0 | ⟨_, hlt, _⟩
    · omega
    · exact hlt
  have hsub : WinC2 k r d ⊆ (Win k r d).filter fun w => k - 1 - tailY k d < w.2.2.1 := by
    intro w hw
    rw [Finset.mem_filter]
    exact ⟨(Finset.mem_filter.mp hw).1, WinC2_end_gt_cut hw⟩
  exact le_trans (Finset.card_le_card hsub) (card_Win_after_cut_le k r d (tailY k d) hy_lt)

lemma card_WinC2_bef_zero (k r d : ℕ) :
    ((WinC2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - tailY k d).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hle
  have := WinC2_end_gt_cut hw
  omega

lemma card_WinC2_R2_zero (k r d : ℕ) (hk : 42 ≤ k) (hd2 : d ≤ 3 * k + 2) :
    (WinC2 k r d).card = 0 := by
  have hy0 : tailY k d = 0 := by
    rcases tailY_spec k d with h0 | ⟨hy1, hy2, hineq⟩
    · exact h0
    · exfalso; nlinarith only [hk, hd2, hy1, hy2, hineq]
  have := card_WinC2_le_tail k r d (by omega)
  rw [hy0] at this; omega

lemma card_WinC2_R3_le (k r d : ℕ) (hk : 42 ≤ k) (hd2 : d ≤ 4 * k + 3) :
    (WinC2 k r d).card ≤ 3 := by
  have hy2 : tailY k d ≤ 2 := by
    rcases tailY_spec k d with h0 | ⟨hy1, hylt, hineq⟩
    · omega
    · by_contra hgt; push Not at hgt; nlinarith only [hk, hd2, hylt, hineq, hgt]
  have h1 := card_WinC2_le_tail k r d (by omega)
  have h2 : tailY k d * (tailY k d + 1) / 2 ≤ 3 := by
    set y := tailY k d
    interval_cases y <;> norm_num
  omega

/-! #### Group 1: Internal Even Windows (`WinE`) -/

lemma WinE_eq_formula {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ}
    (hw : w ∈ WinE k r d) (hd : k + 2 ≤ d) :
    let b := w.1
    let q := (w.2.2.2 - w.2.1) / 2
    1 ≤ q ∧
    ((w.2.1 % 2 = 0 ∧ d = q * Pblk k r b ∧ w.2.1 + 2 * q ≤ Lblk k r b) ∨
     (w.2.1 % 2 = 1 ∧ d = q * (Pblk k r b - 1) ∧ w.2.1 + 2 * q ≤ Lblk k r b)) := by
  rw [WinE, Finset.mem_filter] at hw
  rcases hw with ⟨hwW, hsame, heven⟩
  have hge2 := Win_internal_ge_two_steps hwW hd hsame
  obtain ⟨_, _, _, _, _, hi22, _, hEq⟩ := mem_Win_iff.mp hwW
  rw [← hsame] at hi22 hEq
  set b := w.1
  set q := (w.2.2.2 - w.2.1) / 2
  have hq1 : 1 ≤ q := by omega
  have hi2_eq : w.2.2.2 = w.2.1 + 2 * q := by omega
  have hle := blockPref_mono k r b (by omega : w.2.1 ≤ w.2.2.2) hi22
  have hd_eq : d = blockPref k r b w.2.2.2 - blockPref k r b w.2.1 := by omega
  refine ⟨hq1, ?_⟩
  by_cases hp : w.2.1 % 2 = 0
  · left
    set u := w.2.1 / 2
    have hu : w.2.1 = 2 * u := by omega
    have hi2' : w.2.2.2 = 2 * u + 2 * q := by omega
    rw [hi2'] at hd_eq hi22
    rw [hu] at hd_eq
    rw [blockPref_sub_even_even k r b u q hi22] at hd_eq
    exact ⟨hp, hd_eq, by omega⟩
  · right
    have hp1 : w.2.1 % 2 = 1 := by omega
    set u := w.2.1 / 2
    have hu : w.2.1 = 2 * u + 1 := by omega
    have hi2' : w.2.2.2 = 2 * u + 1 + 2 * q := by omega
    rw [hi2'] at hd_eq hi22
    rw [hu] at hd_eq
    rw [blockPref_sub_odd_odd k r b u q hi22] at hd_eq
    exact ⟨hp1, hd_eq, by omega⟩

/-- Inside ONE block `b`, at most ONE `(q, parity)` can occur (since `P * (P - 1) > k*(k+1)/2 ≥ d`)! -/
lemma WinE_single_block_same_parity {k r d b : ℕ} (_hk : 2 ≤ k) (hd1 : k + 2 ≤ d)
    (hd2 : 2 * d ≤ k * (k + 1)) (hb : b < k - 1)
    {w₁ w₂ : ℕ × ℕ × ℕ × ℕ}
    (h1 : w₁ ∈ WinE k r d) (h2 : w₂ ∈ WinE k r d) (hb1 : w₁.1 = b) (hb2 : w₂.1 = b) :
    w₁.2.1 % 2 = w₂.2.1 % 2 ∧ (w₁.2.2.2 - w₁.2.1) / 2 = (w₂.2.2.2 - w₂.2.1) / 2 := by
  have hf1 := WinE_eq_formula h1 hd1; rw [hb1] at hf1
  have hf2 := WinE_eq_formula h2 hd1; rw [hb2] at hf2
  have hPb := Pblk_bounds k r b hb
  have hno : ¬ (Pblk k r b ∣ d ∧ (Pblk k r b - 1) ∣ d) := by
    rintro ⟨hP, hP1⟩
    have hcop : Nat.Coprime (Pblk k r b) (Pblk k r b - 1) := by
      have : Pblk k r b = (Pblk k r b - 1) + 1 := by omega
      rw [this]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    have hdvd : Pblk k r b * (Pblk k r b - 1) ∣ d := hcop.mul_dvd_of_dvd_of_dvd hP hP1
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hmul : (k + 2) * (k + 1) ≤ Pblk k r b * (Pblk k r b - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hle, hmul, hd2]
  rcases hf1 with ⟨hq1, ⟨hp1, hdq1, _⟩ | ⟨hp1, hdq1, _⟩⟩ <;>
  rcases hf2 with ⟨hq2, ⟨hp2, hdq2, _⟩ | ⟨hp2, hdq2, _⟩⟩
  · refine ⟨by omega, ?_⟩
    have hmul : (w₁.2.2.2 - w₁.2.1) / 2 * Pblk k r b = (w₂.2.2.2 - w₂.2.1) / 2 * Pblk k r b := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  · exact absurd ⟨⟨_, by rw [Nat.mul_comm]; exact hdq1⟩, ⟨_, by rw [Nat.mul_comm]; exact hdq2⟩⟩ hno
  · exact absurd ⟨⟨_, by rw [Nat.mul_comm]; exact hdq2⟩, ⟨_, by rw [Nat.mul_comm]; exact hdq1⟩⟩ hno
  · refine ⟨by omega, ?_⟩
    have hmul : (w₁.2.2.2 - w₁.2.1) / 2 * (Pblk k r b - 1) = (w₂.2.2.2 - w₂.2.1) / 2 * (Pblk k r b - 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

/-- Cardinality of `WinE` inside ONE block `b`! -/
lemma card_WinE_single_block (k r d b : ℕ) (hk : 2 ≤ k) (hd1 : k + 2 ≤ d)
    (hd2 : 2 * d ≤ k * (k + 1)) (hb : b < k - 1) :
    ((WinE k r d).filter fun w => w.1 = b).card ≤
      (if (WinE k r d).filter (fun w => w.1 = b) = ∅ then 0
       else (Lblk k r b + 2 - 2 * (d / Pblk k r b)) / 2) := by
  set S := (WinE k r d).filter fun w => w.1 = b
  by_cases hem : S = ∅
  · simp [hem]
  · simp only [hem, ↓reduceIte]
    obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    have hw0W := (Finset.mem_filter.mp hw0).1
    have hw0b := (Finset.mem_filter.mp hw0).2
    have hf0 := WinE_eq_formula hw0W hd1; rw [hw0b] at hf0
    set q0 := (w0.2.2.2 - w0.2.1) / 2
    have hq0_ge : d / Pblk k r b ≤ q0 := by
      have hPb := Pblk_bounds k r b hb
      rcases hf0.2 with ⟨_, hdq, _⟩ | ⟨_, hdq, _⟩
      · rw [hdq, Nat.mul_div_cancel _ (by omega)]
      · have hle : q0 * (Pblk k r b - 1) ≤ q0 * Pblk k r b := Nat.mul_le_mul_left _ (by omega)
        have : d ≤ q0 * Pblk k r b := by omega
        exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact this)
    calc S.card ≤ (Finset.range ((Lblk k r b + 2 - 2 * q0) / 2)).card := by
          apply Finset.card_le_card_of_injOn (fun w => w.2.1 / 2)
          · intro w hw
            rw [Finset.mem_coe] at hw ⊢
            have hwW := (Finset.mem_filter.mp hw).1
            have hwb := (Finset.mem_filter.mp hw).2
            have hsp := WinE_single_block_same_parity hk hd1 hd2 hb hwW hw0W hwb hw0b
            have hf := WinE_eq_formula hwW hd1; rw [hwb] at hf
            have hqeq : (w.2.2.2 - w.2.1) / 2 = q0 := hsp.2
            dsimp only; rw [Finset.mem_range]
            rcases hf.2 with ⟨hp, _, hL⟩ | ⟨hp, _, hL⟩ <;> omega
          · intro w₁ hw₁ w₂ hw₂ hEq
            rw [Finset.mem_coe] at hw₁ hw₂; dsimp only at hEq
            have hW1 := (Finset.mem_filter.mp hw₁).1; have hb1 := (Finset.mem_filter.mp hw₁).2
            have hW2 := (Finset.mem_filter.mp hw₂).1; have hb2 := (Finset.mem_filter.mp hw₂).2
            have hsp := WinE_single_block_same_parity hk hd1 hd2 hb hW1 hW2 hb1 hb2
            have hs1 := (Finset.mem_filter.mp hW1).2; have hs2 := (Finset.mem_filter.mp hW2).2
            have hlt1 := (mem_Win_iff.mp (Finset.mem_filter.mp hW1).1).2.2.2.2.2.2.1 hs1.1
            have hlt2 := (mem_Win_iff.mp (Finset.mem_filter.mp hW2).1).2.2.2.2.2.2.1 hs2.1
            have hi1 : w₁.2.1 = w₂.2.1 := by omega
            have hi2 : w₁.2.2.2 = w₂.2.2.2 := by omega
            have ha12 : w₁.1 = w₂.1 := by omega
            have hc12 : w₁.2.2.1 = w₂.2.2.1 := by omega
            rcases w₁ with ⟨a1, b1, c1, d1⟩; rcases w₂ with ⟨a2, b2, c2, d2⟩
            dsimp at ha12 hc12 hi1 hi2
            subst_vars; rfl
      _ = (Lblk k r b + 2 - 2 * q0) / 2 := Finset.card_range _
      _ ≤ (Lblk k r b + 2 - 2 * (d / Pblk k r b)) / 2 := Nat.div_le_div_right (by omega)

/-- Seam-dup block `WinE` bound: `≤ (k + 1) / 4 + 1` ALWAYS, and `0` when `d < 3*k/2 + 1` or `2*k + 2 ≤ d < 3*k + 2`! -/
lemma card_WinE_dup_le (k r d : ℕ) (hk : 42 ≤ k) (hr : r < k) (hd1 : k + 2 ≤ d)
    (hd2 : 2 * d ≤ k * (k + 1)) :
    ((WinE k r d).filter fun w => isSeamDup k r w.1).card ≤ (k + 1) / 4 + 1 := by
  by_cases hcase : r ≤ k / 2
  · have hemp : (WinE k r d).filter (fun w => isSeamDup k r w.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ hdup; exact hdup.1 hcase
    rw [hemp, Finset.card_empty]; omega
  · have hsub : (WinE k r d).filter (fun w => isSeamDup k r w.1) ⊆
        (WinE k r d).filter (fun w => w.1 = r) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, by have := hw.2.2; omega⟩
    by_cases hrb : r < k - 1
    · calc ((WinE k r d).filter fun w => isSeamDup k r w.1).card
          ≤ ((WinE k r d).filter fun w => w.1 = r).card := Finset.card_le_card hsub
        _ ≤ _ := card_WinE_single_block k r d r (by omega) hd1 hd2 hrb
        _ ≤ (k + 1) / 4 + 1 := by
            have hL : Lblk k r r ≤ (k - 1) / 2 := by
              unfold Lblk Mblk topM
              simp only [hcase, ↓reduceIte]
              have : ¬ (r + 2 ≤ r + 1) := by omega
              simp only [this, ↓reduceIte]; omega
            split_ifs <;> omega
    · have hemp : (WinE k r d).filter (fun w => isSeamDup k r w.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hw hdup
        have hb := (mem_Win_iff.mp (Finset.mem_filter.mp hw).1).1
        have := hdup.2; omega
      rw [hemp, Finset.card_empty]; omega

lemma card_WinE_dup_zero_of_lt (k r d : ℕ) (hk : 42 ≤ k) (hd1 : k + 2 ≤ d)
    (hcond : d < 3 * k / 2 + 1 ∨ (2 * k + 2 ≤ d ∧ d < 3 * k + 2)) :
    ((WinE k r d).filter fun w => isSeamDup k r w.1).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hdup
  have hf := WinE_eq_formula hw hd1
  have hP : k + k / 2 + 3 ≤ Pblk k r w.1 ∧ Pblk k r w.1 ≤ 2 * k := by
    unfold isSeamDup at hdup
    unfold Pblk Mblk topM
    simp only [hdup.1, ↓reduceIte]
    have hnot : ¬ (w.1 + 2 ≤ r + 1) := by omega
    simp only [hnot, ↓reduceIte]
    have hb := (mem_Win_iff.mp (Finset.mem_filter.mp hw).1).1
    omega
  set q := (w.2.2.2 - w.2.1) / 2
  have hq1 := hf.1
  rcases hf.2 with ⟨_, hdq, _⟩ | ⟨_, hdq, _⟩
  · rcases hcond with hlt | ⟨hlo, hhi⟩
    · have : 1 * Pblk k r w.1 ≤ q * Pblk k r w.1 := Nat.mul_le_mul_right _ hq1
      omega
    · by_cases hqeq : q = 1
      · rw [hqeq] at hdq; omega
      · have hq2 : 2 ≤ q := by omega
        have : 2 * Pblk k r w.1 ≤ q * Pblk k r w.1 := Nat.mul_le_mul_right _ hq2
        omega
  · rcases hcond with hlt | ⟨hlo, hhi⟩
    · have : 1 * (Pblk k r w.1 - 1) ≤ q * (Pblk k r w.1 - 1) := Nat.mul_le_mul_right _ hq1
      omega
    · by_cases hqeq : q = 1
      · rw [hqeq] at hdq; omega
      · have hq2 : 2 ≤ q := by omega
        have : 2 * (Pblk k r w.1 - 1) ≤ q * (Pblk k r w.1 - 1) := Nat.mul_le_mul_right _ hq2
        omega

/-- Non-dup fixed-`q` bound for `WinE`: at most `2 * k + 4 - d / q - 2 * q` when `q ∣ d` and `q * (k + 1) ≤ d`, else `0`! -/
lemma card_WinE_nondup_q (k r d q : ℕ) (_hk : 42 ≤ k) (hd1 : k + 2 ≤ d) (hq : 1 ≤ q) :
    ((WinE k r d).filter fun w => ¬ isSeamDup k r w.1 ∧ (w.2.2.2 - w.2.1) / 2 = q).card ≤
      if q ∣ d ∧ q * (k + 1) ≤ d then 2 * k + 4 - d / q - 2 * q else 0 := by
  set S := (WinE k r d).filter fun w => ¬ isSeamDup k r w.1 ∧ (w.2.2.2 - w.2.1) / 2 = q
  by_cases hqk : q ∣ d ∧ q * (k + 1) ≤ d
  · simp only [hqk]
    have hsplit : S.card = (S.filter fun w => w.2.1 % 2 = 0).card + (S.filter fun w => w.2.1 % 2 ≠ 0).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hev : (S.filter fun w => w.2.1 % 2 = 0).card ≤ (2 * k + 5 - d / q - 2 * q) / 2 := by
      calc (S.filter fun w => w.2.1 % 2 = 0).card
          ≤ (Finset.range ((2 * k + 5 - d / q - 2 * q) / 2)).card := by
            apply Finset.card_le_card_of_injOn (fun w => w.2.1 / 2)
            · intro w hw
              rw [Finset.mem_coe] at hw ⊢
              rw [Finset.mem_filter] at hw
              have hS := Finset.mem_filter.mp hw.1
              have hf := WinE_eq_formula hS.1 hd1
              have hb := (mem_Win_iff.mp (Finset.mem_filter.mp hS.1).1).1
              have hLP := Lblk_eq_two_M_sub_P k r w.1 hb
              have hM := Mblk_bounds k r w.1
              rcases hf.2 with ⟨_, hdq, hL⟩ | ⟨hp1, _, _⟩
              · rw [hS.2.2] at hdq hL
                have hPeq : Pblk k r w.1 = d / q := by rw [hdq, Nat.mul_div_cancel_left _ (by omega)]
                dsimp only; rw [Finset.mem_range]; omega
              · omega
            · intro w₁ hw₁ w₂ hw₂ hEq
              rw [Finset.mem_coe] at hw₁ hw₂; dsimp only at hEq
              rw [Finset.mem_filter] at hw₁ hw₂
              have hS1 := Finset.mem_filter.mp hw₁.1; have hS2 := Finset.mem_filter.mp hw₂.1
              have hf1 := WinE_eq_formula hS1.1 hd1; have hf2 := WinE_eq_formula hS2.1 hd1
              have hP1 : Pblk k r w₁.1 = d / q := by
                rcases hf1.2 with ⟨_, hdq, _⟩ | ⟨hp1, _, _⟩
                · rw [hS1.2.2] at hdq; rw [hdq, Nat.mul_div_cancel_left _ (by omega)]
                · omega
              have hP2 : Pblk k r w₂.1 = d / q := by
                rcases hf2.2 with ⟨_, hdq, _⟩ | ⟨hp1, _, _⟩
                · rw [hS2.2.2] at hdq; rw [hdq, Nat.mul_div_cancel_left _ (by omega)]
                · omega
              have hb_eq := Pblk_inj_nondup k r w₁.1 w₂.1 hS1.2.1 hS2.2.1 (by omega)
              have hs1 := (Finset.mem_filter.mp hS1.1).2; have hs2 := (Finset.mem_filter.mp hS2.1).2
              have hi1 : w₁.2.1 = w₂.2.1 := by omega
              have hi2 : w₁.2.2.2 = w₂.2.2.2 := by have := hS1.2.2; have := hS2.2.2; omega
              rcases w₁ with ⟨a1, b1, c1, d1⟩; rcases w₂ with ⟨a2, b2, c2, d2⟩
              dsimp at hb_eq hs1 hs2 hi1 hi2
              have : c1 = c2 := by omega
              subst_vars; rfl
        _ = (2 * k + 5 - d / q - 2 * q) / 2 := Finset.card_range _
    have hodd : (S.filter fun w => w.2.1 % 2 ≠ 0).card ≤ (2 * k + 3 - d / q - 2 * q) / 2 := by
      calc (S.filter fun w => w.2.1 % 2 ≠ 0).card
          ≤ (Finset.range ((2 * k + 3 - d / q - 2 * q) / 2)).card := by
            apply Finset.card_le_card_of_injOn (fun w => w.2.1 / 2)
            · intro w hw
              rw [Finset.mem_coe] at hw ⊢
              rw [Finset.mem_filter] at hw
              have hS := Finset.mem_filter.mp hw.1
              have hf := WinE_eq_formula hS.1 hd1
              have hb := (mem_Win_iff.mp (Finset.mem_filter.mp hS.1).1).1
              have hLP := Lblk_eq_two_M_sub_P k r w.1 hb
              have hM := Mblk_bounds k r w.1
              have hPb := Pblk_bounds k r w.1 hb
              rcases hf.2 with ⟨hp0, _, _⟩ | ⟨hp1, hdq, hL⟩
              · exact absurd hp0 hw.2
              · rw [hS.2.2] at hdq hL
                have hPeq : Pblk k r w.1 - 1 = d / q := by rw [hdq, Nat.mul_div_cancel_left _ (by omega)]
                dsimp only; rw [Finset.mem_range]; omega
            · intro w₁ hw₁ w₂ hw₂ hEq
              rw [Finset.mem_coe] at hw₁ hw₂; dsimp only at hEq
              rw [Finset.mem_filter] at hw₁ hw₂
              have hS1 := Finset.mem_filter.mp hw₁.1; have hS2 := Finset.mem_filter.mp hw₂.1
              have hf1 := WinE_eq_formula hS1.1 hd1; have hf2 := WinE_eq_formula hS2.1 hd1
              have hP1 : Pblk k r w₁.1 - 1 = d / q := by
                rcases hf1.2 with ⟨hp0, _, _⟩ | ⟨_, hdq, _⟩
                · exact absurd hp0 hw₁.2
                · rw [hS1.2.2] at hdq; rw [hdq, Nat.mul_div_cancel_left _ (by omega)]
              have hP2 : Pblk k r w₂.1 - 1 = d / q := by
                rcases hf2.2 with ⟨hp0, _, _⟩ | ⟨_, hdq, _⟩
                · exact absurd hp0 hw₂.2
                · rw [hS2.2.2] at hdq; rw [hdq, Nat.mul_div_cancel_left _ (by omega)]
              have hPb1 := Pblk_bounds k r w₁.1 (mem_Win_iff.mp (Finset.mem_filter.mp hS1.1).1).1
              have hPb2 := Pblk_bounds k r w₂.1 (mem_Win_iff.mp (Finset.mem_filter.mp hS2.1).1).1
              have hb_eq := Pblk_inj_nondup k r w₁.1 w₂.1 hS1.2.1 hS2.2.1 (by omega)
              have hs1 := (Finset.mem_filter.mp hS1.1).2; have hs2 := (Finset.mem_filter.mp hS2.1).2
              have hlt1 := (mem_Win_iff.mp (Finset.mem_filter.mp hS1.1).1).2.2.2.2.2.2.1 hs1.1
              have hlt2 := (mem_Win_iff.mp (Finset.mem_filter.mp hS2.1).1).2.2.2.2.2.2.1 hs2.1
              have hi1 : w₁.2.1 = w₂.2.1 := by omega
              have hi2 : w₁.2.2.2 = w₂.2.2.2 := by have := hS1.2.2; have := hS2.2.2; omega
              have hc12 : w₁.2.2.1 = w₂.2.2.1 := by omega
              rcases w₁ with ⟨a1, b1, c1, d1⟩; rcases w₂ with ⟨a2, b2, c2, d2⟩
              dsimp at hb_eq hc12 hi1 hi2
              subst_vars; rfl
        _ = (2 * k + 3 - d / q - 2 * q) / 2 := Finset.card_range _
    set R := d / q + 2 * q
    have hR1 : 2 * k + 5 - d / q - 2 * q = 2 * k + 5 - R := by omega
    have hR2 : 2 * k + 3 - d / q - 2 * q = 2 * k + 3 - R := by omega
    have hR3 : 2 * k + 4 - d / q - 2 * q = 2 * k + 4 - R := by omega
    rw [hR1] at hev; rw [hR2] at hodd; rw [hR3]
    change S.card ≤ 2 * k + 4 - R
    omega
  · simp only [hqk, ↓reduceIte]
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hcond
    have hf := WinE_eq_formula hw hd1
    have hPb := Pblk_bounds k r w.1 (mem_Win_iff.mp (Finset.mem_filter.mp hw).1).1
    rcases hf.2 with ⟨_, hdq, _⟩ | ⟨_, hdq, _⟩
    · rw [hcond.2] at hdq
      have hdvd : q ∣ d := ⟨Pblk k r w.1, hdq⟩
      have hle : q * (k + 1) ≤ d := by
        have := Nat.mul_le_mul_left q (show k + 1 ≤ Pblk k r w.1 by omega); omega
      exact hqk ⟨hdvd, hle⟩
    · rw [hcond.2] at hdq
      have hdvd : q ∣ d := ⟨Pblk k r w.1 - 1, hdq⟩
      have hle : q * (k + 1) ≤ d := by
        have := Nat.mul_le_mul_left q (show k + 1 ≤ Pblk k r w.1 - 1 by omega); omega
      exact hqk ⟨hdvd, hle⟩

/-- Sum of `WinE` over all `q` in `Ioc (d / (2*(k+1))) (d / (k+1))` for non-dup blocks! -/
lemma card_WinE_nondup_sum_Ioc (k r d : ℕ) (hk : 42 ≤ k) (hd1 : k + 2 ≤ d) :
    ((WinE k r d).filter fun w => ¬ isSeamDup k r w.1).card ≤
      ∑ q ∈ Finset.Ioc (d / (2 * (k + 1))) (d / (k + 1)),
        (if q ∣ d then 2 * k + 4 - d / q - 2 * q else 0) := by
  set T := (WinE k r d).filter fun w => ¬ isSeamDup k r w.1
  have hmaps : ∀ w ∈ T, (w.2.2.2 - w.2.1) / 2 ∈ Finset.Ioc (d / (2 * (k + 1))) (d / (k + 1)) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hf := WinE_eq_formula hw.1 hd1
    have hPb := Pblk_bounds k r w.1 (mem_Win_iff.mp (Finset.mem_filter.mp hw.1).1).1
    set q := (w.2.2.2 - w.2.1) / 2
    rw [Finset.mem_Ioc]
    rcases hf.2 with ⟨_, hdq, _⟩ | ⟨_, hdq, _⟩
    · constructor
      · by_contra hle; push Not at hle
        have h1 : q * (2 * (k + 1)) ≤ d := by
          have := Nat.div_mul_le_self d (2 * (k + 1))
          have := Nat.mul_le_mul_right (2 * (k + 1)) hle
          omega
        have h2 : q * Pblk k r w.1 < q * (2 * (k + 1)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
          have := Nat.mul_le_mul_left q (show k + 1 ≤ Pblk k r w.1 by omega); omega)
    · constructor
      · by_contra hle; push Not at hle
        have h1 : q * (2 * (k + 1)) ≤ d := by
          have := Nat.div_mul_le_self d (2 * (k + 1))
          have := Nat.mul_le_mul_right (2 * (k + 1)) hle
          omega
        have h2 : q * (Pblk k r w.1 - 1) < q * (2 * (k + 1)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
          have := Nat.mul_le_mul_left q (show k + 1 ≤ Pblk k r w.1 - 1 by omega); omega)
  have hfib : T.card = ∑ q ∈ Finset.Ioc (d / (2 * (k + 1))) (d / (k + 1)),
      (T.filter fun w => (w.2.2.2 - w.2.1) / 2 = q).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hw; exact ⟨_, hmaps w hw, hw, rfl⟩
      · rintro ⟨_, _, hw, _⟩; exact hw
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hfib]
  apply Finset.sum_le_sum
  intro q hq
  rw [Finset.mem_Ioc] at hq
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hq.1)
  have hqk : q * (k + 1) ≤ d := (Nat.le_div_iff_mul_le (by omega)).mp hq.2
  have hEqF : (T.filter fun w => (w.2.2.2 - w.2.1) / 2 = q) =
      (WinE k r d).filter fun w => ¬ isSeamDup k r w.1 ∧ (w.2.2.2 - w.2.1) / 2 = q := by
    ext w; simp only [T, Finset.mem_filter, and_assoc]
  rw [hEqF]
  have hbd := card_WinE_nondup_q k r d q hk hd1 hq1
  by_cases hdvd : q ∣ d
  · simp only [hdvd, hqk, and_self, ↓reduceIte] at hbd ⊢; exact hbd
  · simp only [hdvd, false_and, ↓reduceIte] at hbd ⊢; exact hbd

/-- 4-strip Abel summation bound for `WinE` (covers BOTH `alg_R4s` and `alg_R4L`!) -/
lemma card_WinE_abel (k r d : ℕ) (hk : 42 ≤ k) (hr : r < k) (hd1 : 7 * k ≤ d)
    (hd2 : 2 * d ≤ k * (k + 1)) :
    ((WinE k r d).card : ℚ) ≤
      ((d : ℚ) / (8 * ((k + 1 : ℕ) : ℚ))) *
        (max 0 ((2 / 5 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
         ((2 / 3 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (5 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
         ((6 / 7 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (6 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
         (((k + 1 : ℕ) : ℚ) + 2 - (7 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ))) +
      (((k + 1 : ℕ) : ℚ) + 2 - (7 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
      (((k + 1 : ℕ) : ℚ) / 4 + 1) := by
  have hsplit : (WinE k r d).card =
      ((WinE k r d).filter fun w => isSeamDup k r w.1).card +
      ((WinE k r d).filter fun w => ¬ isSeamDup k r w.1).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hdup := card_WinE_dup_le k r d hk hr (by omega) hd2
  have hnd := card_WinE_nondup_sum_Ioc k r d hk (by omega)
  set B := k + 1
  set f : ℕ → ℕ := fun q => if q ∣ d then 2 * k + 4 - d / q - 2 * q else 0
  set Q0 := 4 * d / (8 * B)
  set Q1 := 5 * d / (8 * B)
  set Q2 := 6 * d / (8 * B)
  set Q3 := 7 * d / (8 * B)
  set Q4 := 8 * d / (8 * B)
  have hQ0_eq : Q0 = d / (2 * B) := by
    change 4 * d / (8 * B) = d / (2 * B)
    have : 8 * B = 4 * (2 * B) := by ring
    rw [this, Nat.mul_div_mul_left _ _ (by omega)]
  have hQ4_eq : Q4 = d / B := by
    change 8 * d / (8 * B) = d / B
    rw [Nat.mul_div_mul_left _ _ (by omega)]
  have hQ01 : Q0 ≤ Q1 := Nat.div_le_div_right (by omega)
  have hQ12 : Q1 ≤ Q2 := Nat.div_le_div_right (by omega)
  have hQ23 : Q2 ≤ Q3 := Nat.div_le_div_right (by omega)
  have hQ34 : Q3 ≤ Q4 := Nat.div_le_div_right (by omega)
  have hIoc_split : ∀ a b c : ℕ, a ≤ b → b ≤ c →
      ∑ q ∈ Finset.Ioc a c, f q = (∑ q ∈ Finset.Ioc a b, f q) + (∑ q ∈ Finset.Ioc b c, f q) := by
    intro a b c hab hbc
    have hun : Finset.Ioc a c = Finset.Ioc a b ∪ Finset.Ioc b c := by
      ext q; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
      rw [Finset.disjoint_left]; intro q h1 h2; rw [Finset.mem_Ioc] at h1 h2; omega
    rw [hun, Finset.sum_union hdisj]
  have hQ04_split : ∑ q ∈ Finset.Ioc Q0 Q4, f q =
      (∑ q ∈ Finset.Ioc Q0 Q1, f q) + (∑ q ∈ Finset.Ioc Q1 Q2, f q) +
      (∑ q ∈ Finset.Ioc Q2 Q3, f q) + (∑ q ∈ Finset.Ioc Q3 Q4, f q) := by
    rw [hIoc_split Q0 Q3 Q4 (le_trans (le_trans hQ01 hQ12) hQ23) hQ34,
        hIoc_split Q0 Q2 Q3 (le_trans hQ01 hQ12) hQ23,
        hIoc_split Q0 Q1 Q2 hQ01 hQ12]
  have hBq : (0 : ℚ) < (B : ℚ) := by positivity
  have hB_eq : (B : ℚ) = (k : ℚ) + 1 := by simp [B]
  -- Pointwise bound on strip `(c_lo, c_hi)`!
  have hpt : ∀ (c_lo c_hi : ℕ) (hc_hi : 1 ≤ c_hi) (q : ℕ),
      q ∈ Finset.Ioc (c_lo * d / (8 * B)) (c_hi * d / (8 * B)) →
      (f q : ℚ) ≤ max 0 ((2 - 8 / (c_hi : ℚ)) * (B : ℚ) + 2 - (c_lo : ℚ) / 4 * (d : ℚ) / (B : ℚ)) := by
    intro c_lo c_hi hc_hi q hq
    rw [Finset.mem_Ioc] at hq
    dsimp only [f]
    split_ifs with hdvd
    · by_cases hpos : d / q + 2 * q < 2 * k + 4
      · have hsub : ((2 * k + 4 - d / q - 2 * q : ℕ) : ℚ) =
            2 * (k : ℚ) + 4 - ((d / q : ℕ) : ℚ) - 2 * (q : ℚ) := by
          have h1 : d / q + 2 * q ≤ 2 * k + 4 := by omega
          have h2 : 2 * k + 4 - d / q - 2 * q = 2 * k + 4 - (d / q + 2 * q) := by omega
          rw [h2, Nat.cast_sub h1]; push_cast; ring
        rw [hsub]
        apply le_trans _ (le_max_right _ _)
        have hq_pos_nat : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq.1
        have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos_nat
        have hq_hi : (q : ℚ) * (8 * (B : ℚ)) ≤ (c_hi : ℚ) * (d : ℚ) := by
          have h1 : q * (8 * B) ≤ c_hi * d := (Nat.le_div_iff_mul_le (by omega)).mp hq.2
          exact_mod_cast h1
        have hq_lo : (c_lo : ℚ) * (d : ℚ) < (q : ℚ) * (8 * (B : ℚ)) := by
          have h1 : c_lo * d < q * (8 * B) := by
            have := Nat.lt_div_mul_add (a := c_lo * d) (b := 8 * B) (by omega)
            have hle : c_lo * d / (8 * B) + 1 ≤ q := hq.1
            have hmul := Nat.mul_le_mul_right (8 * B) hle
            nlinarith only [this, hmul]
          exact_mod_cast h1
        have hdq_eq : ((d / q : ℕ) : ℚ) = (d : ℚ) / (q : ℚ) := by
          obtain ⟨m, rfl⟩ := hdvd
          rw [Nat.mul_div_cancel_left m hq_pos_nat]
          push_cast
          field_simp [ne_of_gt hq_pos]
        have h1 : (8 / (c_hi : ℚ)) * (B : ℚ) ≤ (d : ℚ) / (q : ℚ) := by
          have hcpos : (0 : ℚ) < (c_hi : ℚ) := by exact_mod_cast hc_hi
          rw [le_div_iff₀ hq_pos]
          have : (8 / (c_hi : ℚ)) * (B : ℚ) * (q : ℚ) = ((q : ℚ) * (8 * (B : ℚ))) / (c_hi : ℚ) := by ring
          rw [this, div_le_iff₀ hcpos]; linarith
        have h2 : (c_lo : ℚ) / 4 * (d : ℚ) / (B : ℚ) ≤ 2 * (q : ℚ) := by
          have : (c_lo : ℚ) / 4 * (d : ℚ) / (B : ℚ) = ((c_lo : ℚ) * (d : ℚ)) / (4 * (B : ℚ)) := by ring
          rw [this, div_le_iff₀ (by positivity : (0 : ℚ) < 4 * (B : ℚ))]
          linarith
        rw [hdq_eq]; linarith [hB_eq]
      · have : 2 * k + 4 - d / q - 2 * q = 0 := by omega
        rw [this, Nat.cast_zero]; exact le_max_left _ _
    · rw [Nat.cast_zero]; exact le_max_left _ _
  -- Strip helper
  have hstrip : ∀ (a b : ℕ) (hab : a ≤ b) (H : ℚ),
      (∀ q ∈ Finset.Ioc a b, (f q : ℚ) ≤ H) →
      ((∑ q ∈ Finset.Ioc a b, f q : ℕ) : ℚ) ≤ ((b : ℚ) - (a : ℚ)) * H := by
    intro a b hab H hle
    push_cast
    calc ∑ q ∈ Finset.Ioc a b, (f q : ℚ) ≤ ∑ _q ∈ Finset.Ioc a b, H := Finset.sum_le_sum hle
      _ = ((Finset.Ioc a b).card : ℚ) * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((b : ℚ) - (a : ℚ)) * H := by rw [Nat.card_Ioc, Nat.cast_sub hab]
  set H0 : ℚ := max 0 ((2 / 5 : ℚ) * (B : ℚ) + 2 - (d : ℚ) / (B : ℚ))
  set H1 : ℚ := (2 / 3 : ℚ) * (B : ℚ) + 2 - (5 / 4 : ℚ) * (d : ℚ) / (B : ℚ)
  set H2 : ℚ := (6 / 7 : ℚ) * (B : ℚ) + 2 - (6 / 4 : ℚ) * (d : ℚ) / (B : ℚ)
  set H3 : ℚ := (B : ℚ) + 2 - (7 / 4 : ℚ) * (d : ℚ) / (B : ℚ)
  have hd_ratio : 2 * ((d : ℚ) / (B : ℚ)) ≤ (k : ℚ) := by
    rw [mul_div_assoc', div_le_iff₀ hBq, hB_eq]
    exact_mod_cast hd2
  have hH0_nn : 0 ≤ H0 := le_max_left _ _
  have hH1_nn : 0 ≤ H1 := by
    dsimp only [H1]
    have : (5 / 4 : ℚ) * (d : ℚ) / (B : ℚ) = (5 / 8 : ℚ) * (2 * ((d : ℚ) / (B : ℚ))) := by ring
    linarith
  have hH2_nn : 0 ≤ H2 := by
    dsimp only [H2]
    have : (6 / 4 : ℚ) * (d : ℚ) / (B : ℚ) = (3 / 4 : ℚ) * (2 * ((d : ℚ) / (B : ℚ))) := by ring
    linarith
  have hH3_nn : 0 ≤ H3 := by
    dsimp only [H3]
    have : (7 / 4 : ℚ) * (d : ℚ) / (B : ℚ) = (7 / 8 : ℚ) * (2 * ((d : ℚ) / (B : ℚ))) := by ring
    linarith
  have hH01 : H0 ≤ H1 := by
    dsimp only [H0]
    apply max_le hH1_nn
    dsimp only [H1]
    have h54 : (5 / 4 : ℚ) * (d : ℚ) / (B : ℚ) = (5 / 8 : ℚ) * (2 * ((d : ℚ) / (B : ℚ))) := by ring
    have h11 : (d : ℚ) / (B : ℚ) = (1 / 2 : ℚ) * (2 * ((d : ℚ) / (B : ℚ))) := by ring
    linarith
  have hH12 : H1 ≤ H2 := by
    dsimp only [H1, H2]
    have h54 : (5 / 4 : ℚ) * (d : ℚ) / (B : ℚ) = (5 / 8 : ℚ) * (2 * ((d : ℚ) / (B : ℚ))) := by ring
    have h64 : (6 / 4 : ℚ) * (d : ℚ) / (B : ℚ) = (3 / 4 : ℚ) * (2 * ((d : ℚ) / (B : ℚ))) := by ring
    linarith
  have hH23 : H2 ≤ H3 := by
    dsimp only [H2, H3]
    have h64 : (6 / 4 : ℚ) * (d : ℚ) / (B : ℚ) = (3 / 4 : ℚ) * (2 * ((d : ℚ) / (B : ℚ))) := by ring
    have h74 : (7 / 4 : ℚ) * (d : ℚ) / (B : ℚ) = (7 / 8 : ℚ) * (2 * ((d : ℚ) / (B : ℚ))) := by ring
    linarith
  have hs0 : ((∑ q ∈ Finset.Ioc Q0 Q1, f q : ℕ) : ℚ) ≤ ((Q1 : ℚ) - (Q0 : ℚ)) * H0 := by
    apply hstrip Q0 Q1 hQ01 H0
    intro q hq
    have h := hpt 4 5 (by omega) q hq
    convert h using 2; norm_num
  have hs1 : ((∑ q ∈ Finset.Ioc Q1 Q2, f q : ℕ) : ℚ) ≤ ((Q2 : ℚ) - (Q1 : ℚ)) * H1 := by
    apply hstrip Q1 Q2 hQ12 H1
    intro q hq
    have h := hpt 5 6 (by omega) q hq
    have hmax : max 0 ((2 - 8 / ((6 : ℕ) : ℚ)) * (B : ℚ) + 2 - ((5 : ℕ) : ℚ) / 4 * (d : ℚ) / (B : ℚ)) = H1 := by
      have hEq : (2 - 8 / ((6 : ℕ) : ℚ)) * (B : ℚ) + 2 - ((5 : ℕ) : ℚ) / 4 * (d : ℚ) / (B : ℚ) = H1 := by
        dsimp only [H1]; norm_num
      rw [hEq, max_eq_right hH1_nn]
    rwa [hmax] at h
  have hs2 : ((∑ q ∈ Finset.Ioc Q2 Q3, f q : ℕ) : ℚ) ≤ ((Q3 : ℚ) - (Q2 : ℚ)) * H2 := by
    apply hstrip Q2 Q3 hQ23 H2
    intro q hq
    have h := hpt 6 7 (by omega) q hq
    have hmax : max 0 ((2 - 8 / ((7 : ℕ) : ℚ)) * (B : ℚ) + 2 - ((6 : ℕ) : ℚ) / 4 * (d : ℚ) / (B : ℚ)) = H2 := by
      have hEq : (2 - 8 / ((7 : ℕ) : ℚ)) * (B : ℚ) + 2 - ((6 : ℕ) : ℚ) / 4 * (d : ℚ) / (B : ℚ) = H2 := by
        dsimp only [H2]; norm_num
      rw [hEq, max_eq_right hH2_nn]
    rwa [hmax] at h
  have hs3 : ((∑ q ∈ Finset.Ioc Q3 Q4, f q : ℕ) : ℚ) ≤ ((Q4 : ℚ) - (Q3 : ℚ)) * H3 := by
    apply hstrip Q3 Q4 hQ34 H3
    intro q hq
    have h := hpt 7 8 (by omega) q hq
    have hmax : max 0 ((2 - 8 / ((8 : ℕ) : ℚ)) * (B : ℚ) + 2 - ((7 : ℕ) : ℚ) / 4 * (d : ℚ) / (B : ℚ)) = H3 := by
      have hEq : (2 - 8 / ((8 : ℕ) : ℚ)) * (B : ℚ) + 2 - ((7 : ℕ) : ℚ) / 4 * (d : ℚ) / (B : ℚ) = H3 := by
        dsimp only [H3]; norm_num
      rw [hEq, max_eq_right hH3_nn]
    rwa [hmax] at h
  -- Abel summation by parts!
  have hQ_lb : ∀ c : ℕ, (c : ℚ) * (d : ℚ) / (8 * (B : ℚ)) - 1 ≤ ((c * d / (8 * B) : ℕ) : ℚ) := by
    intro c
    have h1 : c * d < (c * d / (8 * B) + 1) * (8 * B) := by
      have := Nat.lt_div_mul_add (a := c * d) (b := 8 * B) (by omega); nlinarith only [this]
    have h2 : (c : ℚ) * (d : ℚ) < (((c * d / (8 * B) : ℕ) : ℚ) + 1) * (8 * (B : ℚ)) := by exact_mod_cast h1
    have h3 : (c : ℚ) * (d : ℚ) / (8 * (B : ℚ)) < ((c * d / (8 * B) : ℕ) : ℚ) + 1 :=
      (div_lt_iff₀ (by positivity : (0 : ℚ) < 8 * (B : ℚ))).mpr h2
    linarith
  have hQ4_ub : (Q4 : ℚ) ≤ 8 * (d : ℚ) / (8 * (B : ℚ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < 8 * (B : ℚ))]
    have : Q4 * (8 * B) ≤ 8 * d := Nat.div_mul_le_self (8 * d) (8 * B)
    exact_mod_cast this
  have hQ0_lb := hQ_lb 4
  have hQ1_lb := hQ_lb 5
  have hQ2_lb := hQ_lb 6
  have hQ3_lb := hQ_lb 7
  have hAbel : ((Q1 : ℚ) - (Q0 : ℚ)) * H0 + ((Q2 : ℚ) - (Q1 : ℚ)) * H1 +
      ((Q3 : ℚ) - (Q2 : ℚ)) * H2 + ((Q4 : ℚ) - (Q3 : ℚ)) * H3 ≤
      ((d : ℚ) / (8 * (B : ℚ))) * (H0 + H1 + H2 + H3) + H3 := by
    have hId : ((Q1 : ℚ) - (Q0 : ℚ)) * H0 + ((Q2 : ℚ) - (Q1 : ℚ)) * H1 +
        ((Q3 : ℚ) - (Q2 : ℚ)) * H2 + ((Q4 : ℚ) - (Q3 : ℚ)) * H3 =
        (Q4 : ℚ) * H3 - (Q3 : ℚ) * (H3 - H2) - (Q2 : ℚ) * (H2 - H1) -
        (Q1 : ℚ) * (H1 - H0) - (Q0 : ℚ) * H0 := by ring
    rw [hId]
    have t4 := mul_le_mul_of_nonneg_right hQ4_ub hH3_nn
    have t3 := mul_le_mul_of_nonneg_right hQ3_lb (by linarith : 0 ≤ H3 - H2)
    have t2 := mul_le_mul_of_nonneg_right hQ2_lb (by linarith : 0 ≤ H2 - H1)
    have t1 := mul_le_mul_of_nonneg_right hQ1_lb (by linarith : 0 ≤ H1 - H0)
    have t0 := mul_le_mul_of_nonneg_right hQ0_lb hH0_nn
    have hId2 : (8 * (d : ℚ) / (8 * (B : ℚ))) * H3 -
        ((7 : ℚ) * (d : ℚ) / (8 * (B : ℚ)) - 1) * (H3 - H2) -
        ((6 : ℚ) * (d : ℚ) / (8 * (B : ℚ)) - 1) * (H2 - H1) -
        ((5 : ℚ) * (d : ℚ) / (8 * (B : ℚ)) - 1) * (H1 - H0) -
        ((4 : ℚ) * (d : ℚ) / (8 * (B : ℚ)) - 1) * H0 =
        ((d : ℚ) / (8 * (B : ℚ))) * (H0 + H1 + H2 + H3) + H3 := by ring
    linarith
  have hdup_q : (((WinE k r d).filter fun w => isSeamDup k r w.1).card : ℚ) ≤ (B : ℚ) / 4 + 1 := by
    have h1 : 4 * ((WinE k r d).filter fun w => isSeamDup k r w.1).card ≤ B + 4 := by omega
    have h2 : (4 : ℚ) * (((WinE k r d).filter fun w => isSeamDup k r w.1).card : ℚ) ≤ (B : ℚ) + 4 := by
      exact_mod_cast h1
    linarith
  have hnd_q : (((WinE k r d).filter fun w => ¬ isSeamDup k r w.1).card : ℚ) ≤
      ((∑ q ∈ Finset.Ioc Q0 Q4, f q : ℕ) : ℚ) := by
    rw [hQ0_eq, hQ4_eq]
    exact_mod_cast hnd
  rw [hQ04_split] at hnd_q
  push_cast at hnd_q hs0 hs1 hs2 hs3
  have hsplit_q : ((WinE k r d).card : ℚ) =
      (((WinE k r d).filter fun w => isSeamDup k r w.1).card : ℚ) +
      (((WinE k r d).filter fun w => ¬ isSeamDup k r w.1).card : ℚ) := by exact_mod_cast hsplit
  linarith

/-- SmallTail simplification of `card_WinE_abel` (when `y ≤ k / 2`, `H0` is nonnegative!). -/
lemma card_WinE_abel_R4s (k r d : ℕ) (hk : 42 ≤ k) (hr : r < k) (hd1 : 7 * k ≤ d)
    (hd2 : 2 * d ≤ k * (k + 1)) (hy_le : tailY k d ≤ k / 2) :
    ((WinE k r d).card : ℚ) ≤
      (307 / 840 : ℚ) * (d : ℚ) - (11 / 16 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) ^ 2 -
      (3 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) + (5 / 4 : ℚ) * ((k + 1 : ℕ) : ℚ) + 4 := by
  have h := card_WinE_abel k r d hk hr hd1 hd2
  have hH0_pos : (0 : ℚ) ≤ (2 / 5 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (d : ℚ) / ((k + 1 : ℕ) : ℚ) := by
    have hfail : ¬ (2 * k * (k / 2 + 1 + 2) ≤ 2 * d + (k / 2 + 1) * (k / 2 + 1) + 1) := by
      intro hok
      have hle := le_tailY (show 2 ≤ k / 2 + 1 by omega) (show k / 2 + 1 < k by omega) hok
      omega
    have h3 : k / 2 + 1 + 2 = k / 2 + 3 := by omega
    rw [h3] at hfail
    have h2d : 2 * d + (k / 2 + 1) * (k / 2 + 1) + 1 < 2 * k * (k / 2 + 3) := by omega
    have h5d : 5 * d ≤ 2 * (k + 1) * (k + 1) + 10 * (k + 1) := by
      have hk2 : 2 * (k / 2) ≤ k ∧ k ≤ 2 * (k / 2) + 1 := by omega
      nlinarith only [h2d, hk2, hk]
    have h5dq : 5 * (d : ℚ) ≤ 2 * ((k + 1 : ℕ) : ℚ) ^ 2 + 10 * ((k + 1 : ℕ) : ℚ) := by
      have h1 : (5 : ℚ) * (d : ℚ) ≤ 2 * ((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) + 10 * ((k + 1 : ℕ) : ℚ) := by
        exact_mod_cast h5d
      nlinarith only [h1]
    have hBpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    have hdiv : (d : ℚ) / ((k + 1 : ℕ) : ℚ) ≤ (2 / 5 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 := by
      rw [div_le_iff₀ hBpos]; linarith
    linarith
  rw [max_eq_right hH0_pos] at h
  have hBpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  have hId : ((d : ℚ) / (8 * ((k + 1 : ℕ) : ℚ))) *
        (((2 / 5 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
         ((2 / 3 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (5 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
         ((6 / 7 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (6 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
         (((k + 1 : ℕ) : ℚ) + 2 - (7 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ))) +
      (((k + 1 : ℕ) : ℚ) + 2 - (7 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
      (((k + 1 : ℕ) : ℚ) / 4 + 1) =
      (307 / 840 : ℚ) * (d : ℚ) - (11 / 16 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) ^ 2 -
      (3 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) + (5 / 4 : ℚ) * ((k + 1 : ℕ) : ℚ) + 3 := by
    field_simp [ne_of_gt hBpos]; ring
  linarith

/-- Before-cutoff bound `E_bef` for `LargeTail` (`b ≤ k - 1 - y`)! -/
lemma card_WinE_bef_le (k r d y : ℕ) (hk : 42 ≤ k) (hd1 : k + 2 ≤ d)
    (hd2 : 2 * d ≤ k * (k + 1)) (hy1 : 1 ≤ y) (hy : y < k) :
    (((WinE k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card : ℚ) ≤
      ((k - y : ℕ) : ℚ) * (max 0 (((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (k : ℚ)) + 4) := by
  set T := (WinE k r d).filter fun w => w.2.2.1 ≤ k - 1 - y
  have hfib : T.card = ∑ b ∈ Finset.range (k - y), ((WinE k r d).filter fun w => w.1 = b).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w
      simp only [T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro ⟨hwE, hle⟩
        have hsame := (Finset.mem_filter.mp hwE).2.1
        exact ⟨w.1, by omega, hwE, rfl⟩
      · rintro ⟨b, hb, hwE, rfl⟩
        have hsame := (Finset.mem_filter.mp hwE).2.1
        exact ⟨hwE, by omega⟩
    · intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hfib]
  push_cast
  calc ∑ b ∈ Finset.range (k - y), (((WinE k r d).filter fun w => w.1 = b).card : ℚ)
      ≤ ∑ _b ∈ Finset.range (k - y), (max 0 (((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (k : ℚ)) + 4) := by
        apply Finset.sum_le_sum
        intro b hb
        rw [Finset.mem_range] at hb
        have hb' : b < k - 1 := by omega
        have h1 := card_WinE_single_block k r d b (by omega) hd1 hd2 hb'
        by_cases hem : (WinE k r d).filter (fun w => w.1 = b) = ∅
        · rw [hem, Finset.card_empty, Nat.cast_zero]
          have : (0 : ℚ) ≤ max 0 (((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (k : ℚ)) := le_max_left _ _
          linarith
        · simp only [hem, ↓reduceIte] at h1
          have hLP := Lblk_eq_two_M_sub_P k r b hb'
          have hM := Mblk_bounds k r b
          have hPb := Pblk_bounds k r b hb'
          have hKpos : (0 : ℚ) < (k : ℚ) := by positivity
          have hPpos : (0 : ℚ) < (Pblk k r b : ℚ) := by
            have : 0 < Pblk k r b := by omega
            exact_mod_cast this
          have h2 : (((WinE k r d).filter fun w => w.1 = b).card : ℚ) ≤
              ((Lblk k r b + 2 - 2 * (d / Pblk k r b) : ℕ) : ℚ) / 2 := by
            have h' : 2 * ((WinE k r d).filter fun w => w.1 = b).card ≤ Lblk k r b + 2 - 2 * (d / Pblk k r b) := by
              omega
            have h'' : (2 : ℚ) * (((WinE k r d).filter fun w => w.1 = b).card : ℚ) ≤
                ((Lblk k r b + 2 - 2 * (d / Pblk k r b) : ℕ) : ℚ) := by exact_mod_cast h'
            linarith
          by_cases hpos : 2 * (d / Pblk k r b) ≤ Lblk k r b + 2
          · rw [Nat.cast_sub hpos] at h2
            have hL_ub : (Lblk k r b : ℚ) ≤ 2 * (k : ℚ) + 3 - (Pblk k r b : ℚ) := by
              have : Lblk k r b + Pblk k r b ≤ 2 * k + 3 := by omega
              have : (Lblk k r b : ℚ) + (Pblk k r b : ℚ) ≤ 2 * (k : ℚ) + 3 := by exact_mod_cast this
              linarith
            have hdP : (d : ℚ) / (Pblk k r b : ℚ) - 1 ≤ ((d / Pblk k r b : ℕ) : ℚ) := by
              have hlt : d < (d / Pblk k r b + 1) * Pblk k r b := by
                have := Nat.lt_div_mul_add (a := d) (b := Pblk k r b) (by omega); nlinarith only [this]
              have hltq : (d : ℚ) < (((d / Pblk k r b : ℕ) : ℚ) + 1) * (Pblk k r b : ℚ) := by exact_mod_cast hlt
              have := (div_lt_iff₀ hPpos).mpr hltq
              linarith
            have h2kP : 2 * (k : ℚ) - (Pblk k r b : ℚ) - 2 * ((d : ℚ) / (Pblk k r b : ℚ)) ≤
                max 0 (((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (k : ℚ)) := by
              have hsq : 2 * (k : ℚ) * (Pblk k r b : ℚ) - (Pblk k r b : ℚ) ^ 2 ≤ (k : ℚ) ^ 2 := by
                nlinarith [sq_nonneg ((Pblk k r b : ℚ) - (k : ℚ))]
              have hdiv : 2 * (k : ℚ) - (Pblk k r b : ℚ) - 2 * ((d : ℚ) / (Pblk k r b : ℚ)) =
                  (2 * (k : ℚ) * (Pblk k r b : ℚ) - (Pblk k r b : ℚ) ^ 2 - 2 * (d : ℚ)) / (Pblk k r b : ℚ) := by
                field_simp [ne_of_gt hPpos]
              rw [hdiv]
              by_cases hnum : (k : ℚ) ^ 2 - 2 * (d : ℚ) ≤ 0
              · apply le_trans _ (le_max_left _ _)
                exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hPpos)
              · push Not at hnum
                apply le_trans _ (le_max_right _ _)
                have hPgeK : (k : ℚ) ≤ (Pblk k r b : ℚ) := by
                  have : k ≤ Pblk k r b := by omega
                  exact_mod_cast this
                calc (2 * (k : ℚ) * (Pblk k r b : ℚ) - (Pblk k r b : ℚ) ^ 2 - 2 * (d : ℚ)) / (Pblk k r b : ℚ)
                    ≤ ((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (Pblk k r b : ℚ) :=
                      div_le_div_of_nonneg_right (by linarith) (le_of_lt hPpos)
                  _ ≤ ((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (k : ℚ) :=
                      div_le_div_of_nonneg_left (le_of_lt hnum) hKpos hPgeK
            have hmax0 : (0 : ℚ) ≤ max 0 (((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (k : ℚ)) := le_max_left _ _
            push_cast at h2
            linarith
          · have : Lblk k r b + 2 - 2 * (d / Pblk k r b) = 0 := by omega
            rw [this, Nat.cast_zero, zero_div] at h2
            have : (0 : ℚ) ≤ max 0 (((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (k : ℚ)) := le_max_left _ _
            linarith
    _ = ((k - y : ℕ) : ℚ) * (max 0 (((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (k : ℚ)) + 4) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Range-specific `WinE` bounds for `R1a`, `R1b`, `R2`, `R3`, `R4a`! -/
lemma card_WinE_R1a (k r d : ℕ) (hk : 42 ≤ k) (hd1 : k + 2 ≤ d) (hd2 : d < (3 * k + 2) / 2) :
    (WinE k r d).card ≤ 2 * k + 2 - d := by
  have hsplit : (WinE k r d).card =
      ((WinE k r d).filter fun w => isSeamDup k r w.1).card +
      ((WinE k r d).filter fun w => ¬ isSeamDup k r w.1).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hdup := card_WinE_dup_zero_of_lt k r d hk hd1 (Or.inl (by omega))
  have hnd := card_WinE_nondup_sum_Ioc k r d hk hd1
  have hlo : d / (2 * (k + 1)) = 0 := Nat.div_eq_of_lt (by omega)
  have hhi : d / (k + 1) = 1 := by
    have : 1 * (k + 1) ≤ d ∧ d < 2 * (k + 1) := by omega
    exact le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  rw [hlo, hhi] at hnd
  have hIoc : Finset.Ioc 0 1 = {1} := by decide
  rw [hIoc, Finset.sum_singleton] at hnd
  split_ifs at hnd <;> omega

lemma card_WinE_R1b (k r d : ℕ) (hk : 42 ≤ k) (hr : r < k)
    (hd1 : (3 * k + 2) / 2 ≤ d) (hd2 : d ≤ 2 * k + 1) :
    (WinE k r d).card ≤ (2 * k + 2 - d) + ((k + 1) / 4 + 1) := by
  have hsplit : (WinE k r d).card =
      ((WinE k r d).filter fun w => isSeamDup k r w.1).card +
      ((WinE k r d).filter fun w => ¬ isSeamDup k r w.1).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hdup := card_WinE_dup_le k r d hk hr (by omega) (by nlinarith only [hk, hd2])
  have hnd := card_WinE_nondup_sum_Ioc k r d hk (by omega)
  have hlo : d / (2 * (k + 1)) = 0 := Nat.div_eq_of_lt (by omega)
  have hhi : d / (k + 1) = 1 := by
    exact le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  rw [hlo, hhi] at hnd
  have hIoc : Finset.Ioc 0 1 = {1} := by decide
  rw [hIoc, Finset.sum_singleton] at hnd
  split_ifs at hnd <;> omega

lemma card_WinE_R2 (k r d : ℕ) (hk : 42 ≤ k) (hr : r < k)
    (hd1 : 2 * k + 2 ≤ d) (hd2 : d ≤ 3 * k + 2) :
    (WinE k r d).card ≤ (2 * k - d / 2) + (if d < 3 * k + 2 then 0 else (k + 1) / 4 + 1) := by
  have hsplit : (WinE k r d).card =
      ((WinE k r d).filter fun w => isSeamDup k r w.1).card +
      ((WinE k r d).filter fun w => ¬ isSeamDup k r w.1).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hdup : ((WinE k r d).filter fun w => isSeamDup k r w.1).card ≤
      if d < 3 * k + 2 then 0 else (k + 1) / 4 + 1 := by
    split_ifs with hlt
    · rw [card_WinE_dup_zero_of_lt k r d hk (by omega) (Or.inr ⟨hd1, hlt⟩)]
    · exact card_WinE_dup_le k r d hk hr (by omega) (by nlinarith only [hk, hd2])
  have hnd := card_WinE_nondup_sum_Ioc k r d hk (by omega)
  have hlo : d / (2 * (k + 1)) = 1 := by
    exact le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  have hhi : d / (k + 1) = 2 := by
    exact le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  rw [hlo, hhi] at hnd
  have hIoc : Finset.Ioc 1 2 = {2} := by decide
  rw [hIoc, Finset.sum_singleton] at hnd
  split_ifs at hnd <;> omega

lemma card_WinE_R3 (k r d : ℕ) (hk : 42 ≤ k) (hr : r < k)
    (hd1 : 3 * k + 3 ≤ d) (hd2 : d ≤ 4 * k + 3) :
    (WinE k r d).card ≤ (2 * k - d / 2) + (2 * k - 2 - d / 3) + ((k + 1) / 4 + 1) := by
  have hsplit : (WinE k r d).card =
      ((WinE k r d).filter fun w => isSeamDup k r w.1).card +
      ((WinE k r d).filter fun w => ¬ isSeamDup k r w.1).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hdup := card_WinE_dup_le k r d hk hr (by omega) (by nlinarith only [hk, hd2])
  have hnd := card_WinE_nondup_sum_Ioc k r d hk (by omega)
  have hlo : d / (2 * (k + 1)) = 1 := by
    exact le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  have hhi : d / (k + 1) = 3 := by
    exact le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  rw [hlo, hhi] at hnd
  have hIoc : Finset.Ioc 1 3 = {2, 3} := by decide
  rw [hIoc, Finset.sum_pair (by decide)] at hnd
  split_ifs at hnd <;> omega

lemma card_WinE_R4a (k r d : ℕ) (hk : 42 ≤ k) (hr : r < k)
    (hd1 : 4 * k + 4 ≤ d) (hd2 : d < 7 * k) :
    (WinE k r d).card ≤ ((k + 1) / 4 + 1) +
        (if 3 * (k + 1) ≤ d then 2 * k + 4 - d / 3 - 6 else 0) +
        (if 4 * (k + 1) ≤ d then 2 * k + 4 - d / 4 - 8 else 0) +
        (if 5 * (k + 1) ≤ d then 2 * k + 4 - d / 5 - 10 else 0) +
        (if 6 * (k + 1) ≤ d then 2 * k + 4 - d / 6 - 12 else 0) := by
  have hsplit : (WinE k r d).card =
      ((WinE k r d).filter fun w => isSeamDup k r w.1).card +
      ((WinE k r d).filter fun w => ¬ isSeamDup k r w.1).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hdup := card_WinE_dup_le k r d hk hr (by omega) (by nlinarith only [hk, hd2])
  have hnd := card_WinE_nondup_sum_Ioc k r d hk (by omega)
  have hlo : 2 ≤ d / (2 * (k + 1)) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hhi : d / (k + 1) ≤ 6 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have hsub : Finset.Ioc (d / (2 * (k + 1))) (d / (k + 1)) ⊆ {3, 4, 5, 6} := by
    intro q hq; rw [Finset.mem_Ioc] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hsum_le : ∑ q ∈ Finset.Ioc (d / (2 * (k + 1))) (d / (k + 1)),
        (if q ∣ d then 2 * k + 4 - d / q - 2 * q else 0) ≤
      ∑ q ∈ ({3, 4, 5, 6} : Finset ℕ),
        (if q * (k + 1) ≤ d then 2 * k + 4 - d / q - 2 * q else 0) := by
    calc ∑ q ∈ Finset.Ioc (d / (2 * (k + 1))) (d / (k + 1)),
            (if q ∣ d then 2 * k + 4 - d / q - 2 * q else 0)
        ≤ ∑ q ∈ Finset.Ioc (d / (2 * (k + 1))) (d / (k + 1)),
            (if q * (k + 1) ≤ d then 2 * k + 4 - d / q - 2 * q else 0) := by
          apply Finset.sum_le_sum
          intro q hq; rw [Finset.mem_Ioc] at hq
          have hqk : q * (k + 1) ≤ d := (Nat.le_div_iff_mul_le (by omega)).mp hq.2
          simp only [hqk, ↓reduceIte]; split_ifs <;> omega
      _ ≤ ∑ q ∈ ({3, 4, 5, 6} : Finset ℕ),
            (if q * (k + 1) ≤ d then 2 * k + 4 - d / q - 2 * q else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hexp : ∑ q ∈ ({3, 4, 5, 6} : Finset ℕ),
        (if q * (k + 1) ≤ d then 2 * k + 4 - d / q - 2 * q else 0) =
      (if 3 * (k + 1) ≤ d then 2 * k + 4 - d / 3 - 6 else 0) +
      (if 4 * (k + 1) ≤ d then 2 * k + 4 - d / 4 - 8 else 0) +
      (if 5 * (k + 1) ≤ d then 2 * k + 4 - d / 5 - 10 else 0) +
      (if 6 * (k + 1) ≤ d then 2 * k + 4 - d / 6 - 12 else 0) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
    omega
  omega


/-! ### Part 3c: Pure-Algebraic Closure of All 7 Ranges for `k ≥ 42` -/

/-- Range 1a: `k + 2 ≤ d < (3 * k + 2) / 2`. -/
lemma alg_R1a (k d E O : ℕ) (hk : 42 ≤ k) (hd1 : k + 2 ≤ d) (hd2 : d < (3 * k + 2) / 2)
    (hE : E ≤ 2 * k + 2 - d) (hO : O ≤ (d - k - 1) / 2) :
    E + O ≤ d - 1 := by
  omega

/-- Range 1b: `(3 * k + 2) / 2 ≤ d ≤ 2 * k + 1`. -/
lemma alg_R1b (k d E O C1u C1e C1s : ℕ) (hk : 42 ≤ k)
    (hd1 : (3 * k + 2) / 2 ≤ d) (hd2 : d ≤ 2 * k + 1)
    (hE : E ≤ (2 * k + 2 - d) + ((k + 1) / 4 + 1))
    (hO : O ≤ (d - k - 1) / 2)
    (hC1u : C1u ≤ 8) (hC1e : C1e ≤ 2) (hC1s : C1s ≤ 1) :
    E + O + C1u + C1e + C1s ≤ d - 1 := by
  omega

/-- Range 2: `2 * k + 2 ≤ d ≤ 3 * k + 2`. -/
lemma alg_R2 (k d E O C1u C1e C1s : ℕ) (hk : 42 ≤ k)
    (hd1 : 2 * k + 2 ≤ d) (hd2 : d ≤ 3 * k + 2)
    (hE : E ≤ (2 * k - d / 2) + (if d < 3 * k + 2 then 0 else (k + 1) / 4 + 1))
    (hO : O ≤ (min k ((d - k + 1) / 2) + 1 - max 2 (d - 2 * (k + 1))) +
              ((d - 2 * k + 2) / 3 - 1))
    (hC1u : C1u ≤ 14) (hC1e : C1e ≤ 4) (hC1s : C1s ≤ 4) :
    E + O + C1u + C1e + C1s ≤ d - 1 := by
  split_ifs at hE <;> omega

/-- Range 3: `3 * k + 3 ≤ d ≤ 4 * k + 3`. -/
lemma alg_R3 (k d E O C1u C1e C1s C2 : ℕ) (hk : 42 ≤ k)
    (hd1 : 3 * k + 3 ≤ d) (hd2 : d ≤ 4 * k + 3)
    (hE : E ≤ (2 * k - d / 2) + (2 * k - 2 - d / 3) + ((k + 1) / 4 + 1))
    (hO : O ≤ ((d - 2 * k + 2) / 3 - 1) + ((d - 3 * k + 3) / 4 - 1) + 2)
    (hC1u : C1u ≤ 20) (hC1e : C1e ≤ 10) (hC1s : C1s ≤ 6) (hC2 : C2 ≤ 3) :
    E + O + C1u + C1e + C1s + C2 ≤ d - 1 := by
  omega

/-- Range 4a: `4 * k + 4 ≤ d < 7 * k`. -/
lemma alg_R4a (k d y E O C1u C1e C1s C2 : ℕ) (hk : 42 ≤ k)
    (hd1 : 4 * k + 4 ≤ d) (hd2 : d < 7 * k)
    (hy : y = 0 ∨ (2 ≤ y ∧ y < k ∧ 2 * k * (y + 2) ≤ 2 * d + y * y + 1))
    (hE : E ≤ ((k + 1) / 4 + 1) +
        (if 3 * (k + 1) ≤ d then 2 * k + 4 - d / 3 - 6 else 0) +
        (if 4 * (k + 1) ≤ d then 2 * k + 4 - d / 4 - 8 else 0) +
        (if 5 * (k + 1) ≤ d then 2 * k + 4 - d / 5 - 10 else 0) +
        (if 6 * (k + 1) ≤ d then 2 * k + 4 - d / 6 - 12 else 0))
    (hO : O ≤ k - 1)
    (hC1u : C1u ≤ 3 * (d / k) + 12)
    (hC1e : C1e ≤ (d / k) * (d / k) + 2)
    (hC1s : C1s ≤ 2 * (d / k))
    (hC2 : C2 ≤ y * (y + 1) / 2) :
    E + O + C1u + C1e + C1s + C2 ≤ d - 1 := by
  have h3k : 3 * (k + 1) ≤ d := by omega
  have h4k : 4 * (k + 1) ≤ d := by omega
  simp only [h3k, h4k, ↓reduceIte] at hE
  by_cases h5 : d < 5 * k
  · have hn5 : ¬ 5 * (k + 1) ≤ d := by omega
    have hn6 : ¬ 6 * (k + 1) ≤ d := by omega
    simp only [hn5, hn6, ↓reduceIte, Nat.add_zero] at hE
    have hdiv : d / k ≤ 4 := by
      have : (d / k) * k ≤ d := Nat.div_mul_le_self d k; nlinarith only [this, h5, hk]
    have hmul : (d / k) * (d / k) ≤ 16 := Nat.mul_le_mul hdiv hdiv
    have hC1e5 : C1e ≤ 18 := by omega
    have hy3 : y ≤ 3 := by
      rcases hy with rfl | ⟨_, hyk, hyineq⟩
      · omega
      · by_contra hgt; push Not at hgt; nlinarith only [hgt, hyk, hyineq, h5, hk]
    have hC2_3 : C2 ≤ 6 := by
      have : y * (y + 1) / 2 ≤ 6 := by interval_cases y <;> norm_num
      omega
    omega
  · by_cases h6 : d < 6 * k
    · have hn6 : ¬ 6 * (k + 1) ≤ d := by omega
      simp only [hn6, ↓reduceIte, Nat.add_zero] at hE
      have hdiv : d / k ≤ 5 := by
        have : (d / k) * k ≤ d := Nat.div_mul_le_self d k; nlinarith only [this, h6, hk]
      have hmul : (d / k) * (d / k) ≤ 25 := Nat.mul_le_mul hdiv hdiv
      have hC1e6 : C1e ≤ 27 := by omega
      have hy4 : y ≤ 4 := by
        rcases hy with rfl | ⟨_, hyk, hyineq⟩
        · omega
        · by_contra hgt; push Not at hgt; nlinarith only [hgt, hyk, hyineq, h6, hk]
      have hC2_4 : C2 ≤ 10 := by
        have : y * (y + 1) / 2 ≤ 10 := by interval_cases y <;> norm_num
        omega
      split_ifs at hE <;> omega
    · have hdiv : d / k ≤ 6 := by
        have : (d / k) * k ≤ d := Nat.div_mul_le_self d k; nlinarith only [this, hd2, hk]
      have hmul : (d / k) * (d / k) ≤ 36 := Nat.mul_le_mul hdiv hdiv
      have hC1e7 : C1e ≤ 38 := by omega
      have hy5 : y ≤ 5 := by
        rcases hy with rfl | ⟨_, hyk, hyineq⟩
        · omega
        · by_contra hgt; push Not at hgt; nlinarith only [hgt, hyk, hyineq, hd2, hk]
      have hC2_5 : C2 ≤ 15 := by
        have : y * (y + 1) / 2 ≤ 15 := by interval_cases y <;> norm_num
        omega
      split_ifs at hE <;> omega

/-! #### Opaque-rational helper lemmas (zero `let`/`whnf` blowup!) -/

private lemma alg_R4s_rat_le14 (K t E O C1u C1e C1s C2 : ℚ)
    (hK : 42 ≤ K) (ht1 : (68 / 10 : ℚ) ≤ t) (ht14 : t ≤ 14)
    (hE : E ≤ (307 / 840 : ℚ) * t * (K + 1) - (11 / 16 : ℚ) * t ^ 2 - (3 / 4 : ℚ) * t + (5 / 4 : ℚ) * (K + 1) + 4)
    (hO : O ≤ K - 1)
    (hC1u : C1u ≤ 3 * (43 / 42 : ℚ) * t + 12)
    (hC1e : C1e ≤ (3 / 4 : ℚ) * (t - 42 / 43) ^ 2 + 3 * (t - 42 / 43) + 5)
    (hC1s : C1s ≤ 2 * (43 / 42 : ℚ) * t)
    (hC2 : C2 ≤ ((4 / 3 : ℚ) * (43 / 42 : ℚ) * t - 5 / 2) *
                ((4 / 3 : ℚ) * (43 / 42 : ℚ) * t - 3 / 2) / 2) :
    E + O + C1u + C1e + C1s + C2 ≤ t * (K + 1) - 1 := by
  have hsec : t ^ 2 ≤ (208 / 10 : ℚ) * t - 952 / 10 := by
    nlinarith only [ht1, ht14]
  have hprod : (0 : ℚ) ≤ (t - 68 / 10) * (K - 42) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma alg_R4s_rat_mid (K t E O C1u C1e C1s C2 : ℚ)
    (hK : 42 ≤ K) (ht14 : 14 ≤ t) (ht16 : t ≤ 16)
    (hE : E ≤ (307 / 840 : ℚ) * t * (K + 1) - (11 / 16 : ℚ) * t ^ 2 - (3 / 4 : ℚ) * t + (5 / 4 : ℚ) * (K + 1) + 4)
    (hO : O ≤ K - 1)
    (hC1u : C1u ≤ 3 * (43 / 42 : ℚ) * t + 12)
    (hC1e : C1e ≤ (3 / 4 : ℚ) * (t - 42 / 43) ^ 2 + 3 * (t - 42 / 43) + 5)
    (hC1s : C1s ≤ K / 2 + 1)
    (hC2 : C2 ≤ ((4 / 3 : ℚ) * (43 / 42 : ℚ) * t - 5 / 2) *
                ((4 / 3 : ℚ) * (43 / 42 : ℚ) * t - 3 / 2) / 2) :
    E + O + C1u + C1e + C1s + C2 ≤ t * (K + 1) - 1 := by
  have hsec : t ^ 2 ≤ 30 * t - 224 := by nlinarith only [ht14, ht16]
  have hprod : (0 : ℚ) ≤ (t - 14) * (K - 42) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma alg_R4s_rat_gt16 (K t E O C1u C1e C1s C2 : ℚ)
    (hK : 42 ≤ K) (ht16 : 16 ≤ t) (ht2 : 2 * t ≤ K)
    (hE : E ≤ (307 / 840 : ℚ) * t * (K + 1) - (11 / 16 : ℚ) * t ^ 2 - (3 / 4 : ℚ) * t + (5 / 4 : ℚ) * (K + 1) + 4)
    (hO : O ≤ K - 1)
    (hC1u : C1u ≤ 3 * (43 / 42 : ℚ) * t + 12)
    (hC1e : C1e ≤ (3 / 4 : ℚ) * (t - 42 / 43) ^ 2 + 3 * (t - 42 / 43) + 5)
    (hC1s : C1s ≤ K / 2 + 1)
    (hC2 : C2 ≤ (1 / 3 : ℚ) * t * (K + 1) - (2 / 3 : ℚ) * K + 1 / 6 + (2 / 3 : ℚ) * (43 / 42 : ℚ) * t) :
    E + O + C1u + C1e + C1s + C2 ≤ t * (K + 1) - 1 := by
  have hsq : t ^ 2 ≤ (1 / 2 : ℚ) * K * t := by nlinarith only [ht16, ht2]
  have hprod : (0 : ℚ) ≤ (t - 16) * (K - 42) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Range 4s (Small Tail): `7 * k ≤ d ≤ k * (k + 1) / 2` and `y ≤ k / 2`. -/
lemma alg_R4s (k d y E O C1u C1e C1s C2 : ℕ) (hk : 42 ≤ k)
    (hd1 : 7 * k ≤ d) (hd2 : 2 * d ≤ k * (k + 1))
    (hy_le : y ≤ k / 2)
    (hy_ineq : y = 0 ∨ (2 ≤ y ∧ 2 * k * (y + 2) ≤ 2 * d + y * y + 1))
    (hE : (E : ℚ) ≤
        (307 / 840 : ℚ) * (d : ℚ) - (11 / 16 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) ^ 2 -
        (3 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) + (5 / 4 : ℚ) * ((k + 1 : ℕ) : ℚ) + 4)
    (hO : O ≤ k - 1)
    (hC1u : C1u ≤ 3 * (d / k) + 12)
    (hC1e : (C1e : ℚ) ≤ (3 / 4 : ℚ) * (((d - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)) ^ 2 +
        3 * (((d - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)) + 5)
    (hC1s : C1s ≤ 2 * (d / k) ∧ C1s ≤ k / 2 + 1)
    (hC2 : C2 ≤ y * (y + 1) / 2) :
    E + O + C1u + C1e + C1s + C2 ≤ d - 1 := by
  suffices ((E + O + C1u + C1e + C1s + C2 : ℕ) : ℚ) ≤ (d : ℚ) - 1 by
    have hd_pos : 1 ≤ d := by omega
    have hcast : ((E + O + C1u + C1e + C1s + C2 : ℕ) : ℚ) ≤ ((d - 1 : ℕ) : ℚ) := by
      rwa [Nat.cast_sub hd_pos, Nat.cast_one]
    exact_mod_cast hcast
  push_cast
  have hK : (42 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hKpos : (0 : ℚ) < (k : ℚ) := by linarith
  have hB_eq : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
  have hBpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  have hD1 : (7 : ℚ) * (k : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd1
  have hD2 : (2 : ℚ) * (d : ℚ) ≤ (k : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast hd2
  have hY0 : (0 : ℚ) ≤ (y : ℚ) := by positivity
  have hYle : (2 : ℚ) * (y : ℚ) ≤ (k : ℚ) := by
    have : 2 * y ≤ k := by omega
    exact_mod_cast this
  have hDt : (d : ℚ) = ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : ℚ) :=
    (div_mul_cancel₀ (d : ℚ) (ne_of_gt hBpos)).symm
  have hDK_t : (d : ℚ) / (k : ℚ) ≤ (43 / 42 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
    rw [div_le_iff₀ hKpos]
    have h1 : (43 / 42 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) * (k : ℚ) =
        ((43 / 42 : ℚ) * (d : ℚ) * (k : ℚ)) / ((k + 1 : ℕ) : ℚ) := by ring
    rw [h1, le_div_iff₀ hBpos]
    nlinarith only [hK, hB_eq, hD1]
  have hKB : (42 / 43 : ℚ) ≤ (k : ℚ) / ((k + 1 : ℕ) : ℚ) := by
    rw [le_div_iff₀ hBpos]; linarith
  have hdiv : ((d / k : ℕ) : ℚ) ≤ (d : ℚ) / (k : ℚ) := by
    rw [le_div_iff₀ hKpos]
    have : (d / k) * k ≤ d := Nat.div_mul_le_self d k
    exact_mod_cast this
  have hO' : (O : ℚ) ≤ (k : ℚ) - 1 := by
    have h1 : 1 ≤ k := by omega
    have := (Nat.cast_le (α := ℚ)).mpr hO
    rwa [Nat.cast_sub h1, Nat.cast_one] at this
  have hC1u' : (C1u : ℚ) ≤ 3 * (43 / 42 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) + 12 := by
    have := (Nat.cast_le (α := ℚ)).mpr hC1u
    push_cast at this; linarith
  have hC1s1' : (C1s : ℚ) ≤ 2 * (43 / 42 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
    have := (Nat.cast_le (α := ℚ)).mpr hC1s.1
    push_cast at this; linarith
  have hC1s2' : (C1s : ℚ) ≤ (k : ℚ) / 2 + 1 := by
    have h1 : 2 * C1s ≤ k + 2 := by omega
    have h2 : (2 : ℚ) * (C1s : ℚ) ≤ (k : ℚ) + 2 := by exact_mod_cast h1
    linarith
  have hC1e' : (C1e : ℚ) ≤ (3 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ) - 42 / 43) ^ 2 +
      3 * ((d : ℚ) / ((k + 1 : ℕ) : ℚ) - 42 / 43) + 5 := by
    have hdk : ((d - k : ℕ) : ℚ) = (d : ℚ) - (k : ℚ) := by
      have : k ≤ d := by omega
      rw [Nat.cast_sub this]
    rw [hdk, sub_div] at hC1e
    have h0 : 0 ≤ (d : ℚ) / ((k + 1 : ℕ) : ℚ) - (k : ℚ) / ((k + 1 : ℕ) : ℚ) := by
      have : (k : ℚ) / ((k + 1 : ℕ) : ℚ) ≤ (d : ℚ) / ((k + 1 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hBpos)
      linarith
    have hle : (d : ℚ) / ((k + 1 : ℕ) : ℚ) - (k : ℚ) / ((k + 1 : ℕ) : ℚ) ≤
        (d : ℚ) / ((k + 1 : ℕ) : ℚ) - 42 / 43 := by linarith
    have hsq : ((d : ℚ) / ((k + 1 : ℕ) : ℚ) - (k : ℚ) / ((k + 1 : ℕ) : ℚ)) ^ 2 ≤
        ((d : ℚ) / ((k + 1 : ℕ) : ℚ) - 42 / 43) ^ 2 := by nlinarith only [h0, hle]
    linarith
  have hY_quad : 2 * (k : ℚ) * (y : ℚ) - (y : ℚ) ^ 2 ≤ 2 * (d : ℚ) - 4 * (k : ℚ) + 1 := by
    rcases hy_ineq with rfl | ⟨_, hy2⟩
    · simp only [Nat.cast_zero]; linarith
    · have h1 : (2 : ℚ) * (k : ℚ) * ((y : ℚ) + 2) ≤ 2 * (d : ℚ) + (y : ℚ) * (y : ℚ) + 1 := by
        exact_mod_cast hy2
      nlinarith only [h1]
  have hY_sq : 3 * (y : ℚ) ^ 2 ≤ 2 * (d : ℚ) - 4 * (k : ℚ) + 1 := by
    nlinarith only [hY_quad, hY0, hYle]
  have hY_lin : 3 * (k : ℚ) * (y : ℚ) ≤ 4 * (d : ℚ) - 8 * (k : ℚ) + 2 := by
    nlinarith only [hY_quad, hY0, hYle]
  have hY_ub_sharp : (y : ℚ) ≤ (4 / 3 : ℚ) * (43 / 42 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) - 5 / 2 := by
    have h3 : (y : ℚ) ≤ (4 / 3 : ℚ) * ((d : ℚ) / (k : ℚ)) - 5 / 2 := by
      have h3' : 3 * (k : ℚ) * (y : ℚ) ≤ 4 * (d : ℚ) - (15 / 2 : ℚ) * (k : ℚ) := by linarith
      have hdiv' : (y : ℚ) + 5 / 2 ≤ (4 / 3 : ℚ) * ((d : ℚ) / (k : ℚ)) := by
        rw [mul_div_assoc', le_div_iff₀ hKpos]; linarith
      linarith
    linarith
  have hY_ub : (y : ℚ) ≤ (4 / 3 : ℚ) * (43 / 42 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
    linarith
  have hC2_base : (2 : ℚ) * (C2 : ℚ) ≤ (y : ℚ) * ((y : ℚ) + 1) := by
    have h1 : 2 * C2 ≤ y * (y + 1) := by have := Nat.mul_div_le (y * (y + 1)) 2; omega
    exact_mod_cast h1
  have hE' : (E : ℚ) ≤ (307 / 840 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) * ((k : ℚ) + 1) -
      (11 / 16 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) ^ 2 -
      (3 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) + (5 / 4 : ℚ) * ((k : ℚ) + 1) + 4 := by
    rw [← hB_eq]
    linarith [hE, hDt]
  have ht1 : (68 / 10 : ℚ) ≤ (d : ℚ) / ((k + 1 : ℕ) : ℚ) := by
    rw [le_div_iff₀ hBpos]; nlinarith only [hK, hB_eq, hD1]
  have ht2 : 2 * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) ≤ (k : ℚ) := by
    rw [mul_div_assoc', div_le_iff₀ hBpos]; nlinarith only [hD2, hB_eq]
  have hDt' : (d : ℚ) = ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) * ((k : ℚ) + 1) := by
    rw [← hB_eq]; exact hDt
  have hC2_sharp : (C2 : ℚ) ≤
      ((4 / 3 : ℚ) * (43 / 42 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) - 5 / 2) *
      ((4 / 3 : ℚ) * (43 / 42 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) - 3 / 2) / 2 := by
    have hprod : (y : ℚ) * ((y : ℚ) + 1) ≤
        ((4 / 3 : ℚ) * (43 / 42 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) - 5 / 2) *
        ((4 / 3 : ℚ) * (43 / 42 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) - 3 / 2) := by
      nlinarith only [hY0, hY_ub_sharp]
    linarith
  by_cases ht14 : (d : ℚ) / ((k + 1 : ℕ) : ℚ) ≤ 14
  · have hres := alg_R4s_rat_le14 (k : ℚ) ((d : ℚ) / ((k + 1 : ℕ) : ℚ))
      (E : ℚ) (O : ℚ) (C1u : ℚ) (C1e : ℚ) (C1s : ℚ) (C2 : ℚ)
      hK ht1 ht14 hE' hO' hC1u' hC1e' hC1s1' hC2_sharp
    linarith
  · push Not at ht14
    by_cases ht16 : (d : ℚ) / ((k + 1 : ℕ) : ℚ) ≤ 16
    · have hres := alg_R4s_rat_mid (k : ℚ) ((d : ℚ) / ((k + 1 : ℕ) : ℚ))
        (E : ℚ) (O : ℚ) (C1u : ℚ) (C1e : ℚ) (C1s : ℚ) (C2 : ℚ)
        hK (le_of_lt ht14) ht16 hE' hO' hC1u' hC1e' hC1s2' hC2_sharp
      linarith
    · push Not at ht16
      have hC2_gt : (C2 : ℚ) ≤ (1 / 3 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) * ((k : ℚ) + 1) -
          (2 / 3 : ℚ) * (k : ℚ) + 1 / 6 + (2 / 3 : ℚ) * (43 / 42 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
        nlinarith only [hC2_base, hY_sq, hY_ub, hDt']
      have hres := alg_R4s_rat_gt16 (k : ℚ) ((d : ℚ) / ((k + 1 : ℕ) : ℚ))
        (E : ℚ) (O : ℚ) (C1u : ℚ) (C1e : ℚ) (C1s : ℚ) (C2 : ℚ)
        hK (le_of_lt ht16) ht2 hE' hO' hC1u' hC1e' hC1s2' hC2_gt
      linarith

private lemma alg_R4L_L1a_poly (K H : ℚ) (hH : 12 ≤ H) (h3H : 3 * H ≤ K) :
    0 ≤ (K ^ 2 + 4 * K - H ^ 2 - 1) * (K + 2) + 2 * K * (H + 1) - 2 * (K + H + 3) -
        2 * ((4 * H + 1) + H + 6 * H + (K - H) * (K - H + 1) / 2 + (K + 2) + 4) * (K + H + 3) := by
  have ha : 0 ≤ H - 12 := by linarith
  have hU : 0 ≤ K - 3 * H := by linarith
  have hId : (K ^ 2 + 4 * K - H ^ 2 - 1) * (K + 2) + 2 * K * (H + 1) - 2 * (K + H + 3) -
      2 * ((4 * H + 1) + H + 6 * H + (K - H) * (K - H + 1) / 2 + (K + 2) + 4) * (K + H + 3) =
      1594 + 656 * (K - 3 * H) + 12 * (K - 3 * H) ^ 2 + 1553 * (H - 12) +
      128 * (H - 12) * (K - 3 * H) + (H - 12) * (K - 3 * H) ^ 2 +
      214 * (H - 12) ^ 2 + 6 * (H - 12) ^ 2 * (K - 3 * H) + 8 * (H - 12) ^ 3 := by ring
  rw [hId]; positivity

private lemma alg_R4L_L1b_poly (K H : ℚ) (hH : 13 ≤ H) (h3H : 3 * H ≤ K) :
    0 ≤ (K ^ 2 + 4 * K - H ^ 2 - 1) * (K + 2) + 2 * K * (H + 1) - 2 * (K + H + 3) -
        2 * ((H ^ 2 / 3 + 1) + H + 6 * H + (K - H) * (K - H + 1) / 2 + (K + 2) + 4) * (K + H + 3) := by
  have ha : 0 ≤ H - 13 := by linarith
  have hU : 0 ≤ K - 3 * H := by linarith
  have hId : 3 * ((K ^ 2 + 4 * K - H ^ 2 - 1) * (K + 2) + 2 * K * (H + 1) - 2 * (K + H + 3) -
      2 * ((H ^ 2 / 3 + 1) + H + 6 * H + (K - H) * (K - H + 1) / 2 + (K + 2) + 4) * (K + H + 3)) =
      8677 + 2344 * (K - 3 * H) + 39 * (K - 3 * H) ^ 2 + 4371 * (H - 13) +
      392 * (H - 13) * (K - 3 * H) + 3 * (H - 13) * (K - 3 * H) ^ 2 +
      492 * (H - 13) ^ 2 + 16 * (H - 13) ^ 2 * (K - 3 * H) + 16 * (H - 13) ^ 3 := by ring
  have h3 : (0 : ℚ) ≤ 8677 + 2344 * (K - 3 * H) + 39 * (K - 3 * H) ^ 2 + 4371 * (H - 13) +
      392 * (H - 13) * (K - 3 * H) + 3 * (H - 13) * (K - 3 * H) ^ 2 +
      492 * (H - 13) ^ 2 + 16 * (H - 13) ^ 2 * (K - 3 * H) + 16 * (H - 13) ^ 3 := by positivity
  linarith

private lemma alg_R4L_E_lin (K B t E : ℚ) (hK : 42 ≤ K) (hB : B = K + 1)
    (ht1 : (3 / 8 : ℚ) * K ≤ t) (ht2 : 2 * t ≤ K)
    (hE : E ≤ (t / 8) *
        (max 0 ((2 / 5 : ℚ) * B + 2 - t) +
         ((2 / 3 : ℚ) * B + 2 - (5 / 4 : ℚ) * t) +
         ((6 / 7 : ℚ) * B + 2 - (6 / 4 : ℚ) * t) +
         (B + 2 - (7 / 4 : ℚ) * t)) +
        (B + 2 - (7 / 4 : ℚ) * t) + (B / 4 + 1)) :
    E ≤ (51 / 500 : ℚ) * B ^ 2 - (4 / 25 : ℚ) * (t * B) - (9 / 32 : ℚ) * K + (5 / 4 : ℚ) * B + 3 := by
  by_cases hcond : (2 / 5 : ℚ) * B + 2 ≤ t
  · rw [max_eq_left (by linarith)] at hE
    nlinarith only [hK, hB, ht1, ht2, hE, hcond, sq_nonneg (t - (42 / 100 : ℚ) * B)]
  · rw [max_eq_right (by linarith)] at hE
    nlinarith only [hK, hB, ht1, ht2, hE, hcond, sq_nonneg (t - (38 / 100 : ℚ) * B)]

private lemma alg_R4L_L2_poly (K H B : ℚ) (hK : 42 ≤ K) (hB : B = K + 1)
    (h1 : K ≤ 3 * H) (h2 : 2 * H ≤ K) :
    0 ≤ (K ^ 2 + 4 * K - H ^ 2 - 1) * ((29 / 25 : ℚ) * (K + H + 3) - (H + 1)) +
        2 * K * (H + 1) - 2 * (K + H + 3) -
        2 * (((51 / 500 : ℚ) * B ^ 2 - (9 / 32 : ℚ) * K + (5 / 4 : ℚ) * B + 3) + H +
             ((3 / 2 : ℚ) * B + 12) + (K - H) * (K - H + 1) / 2 + (K + 2) + 4) * (K + H + 3) := by
  subst hB
  set u : ℚ := 3 * H - K
  set v : ℚ := K - 2 * H
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hKuv : 42 ≤ 2 * u + 3 * v := by linarith
  have hExp : 4000 * ((K ^ 2 + 4 * K - H ^ 2 - 1) * ((29 / 25 : ℚ) * (K + H + 3) - (H + 1)) +
      2 * K * (H + 1) - 2 * (K + H + 3) -
      2 * (((51 / 500 : ℚ) * (K + 1) ^ 2 - (9 / 32 : ℚ) * K + (5 / 4 : ℚ) * (K + 1) + 3) + H +
           ((3 / 2 : ℚ) * (K + 1) + 12) + (K - H) * (K - H + 1) / 2 + (K + 2) + 4) * (K + H + 3)) =
      7968 * u ^ 3 + 36448 * u ^ 2 * v + 51760 * u * v ^ 2 + 23104 * v ^ 3 -
      108964 * u ^ 2 - 298150 * u * v - 208536 * v ^ 2 -
      723300 * u - 979222 * v - 606368 := by
    have hK_eq : K = 2 * u + 3 * v := by linarith
    have hH_eq : H = u + v := by linarith
    rw [hK_eq, hH_eq]; ring
  have hstep1 : 42 * (3984 * u ^ 2 + 12248 * u * v + 7500 * v ^ 2) ≤
      7968 * u ^ 3 + 36448 * u ^ 2 * v + 51760 * u * v ^ 2 + 23104 * v ^ 3 := by
    have ha : (2 * u + 3 * v) * (3984 * u ^ 2 + 12248 * u * v + 7500 * v ^ 2) +
        16 * u * v ^ 2 + 604 * v ^ 3 =
        7968 * u ^ 3 + 36448 * u ^ 2 * v + 51760 * u * v ^ 2 + 23104 * v ^ 3 := by ring
    have hb : 42 * (3984 * u ^ 2 + 12248 * u * v + 7500 * v ^ 2) ≤
        (2 * u + 3 * v) * (3984 * u ^ 2 + 12248 * u * v + 7500 * v ^ 2) :=
      mul_le_mul_of_nonneg_right hKuv (by positivity)
    have hc : (0 : ℚ) ≤ 16 * u * v ^ 2 + 604 * v ^ 3 := by positivity
    linarith
  have hstep2 : 42 * (29000 * u + 35000 * v) ≤
      58364 * u ^ 2 + 216266 * u * v + 106464 * v ^ 2 := by
    have ha : (2 * u + 3 * v) * (29000 * u + 35000 * v) +
        364 * u ^ 2 + 59266 * u * v + 1464 * v ^ 2 =
        58364 * u ^ 2 + 216266 * u * v + 106464 * v ^ 2 := by ring
    have hb : 42 * (29000 * u + 35000 * v) ≤ (2 * u + 3 * v) * (29000 * u + 35000 * v) :=
      mul_le_mul_of_nonneg_right hKuv (by positivity)
    have hc : (0 : ℚ) ≤ 364 * u ^ 2 + 59266 * u * v + 1464 * v ^ 2 := by positivity
    linarith
  linarith

/-- Range 4L (Large Tail): `7 * k ≤ d ≤ k * (k + 1) / 2` and `k / 2 < y < k`. -/
lemma alg_R4L (k d y E_abel E_bef O_bef C1u_bef C1e_bef aft : ℕ) (hk : 42 ≤ k)
    (hd1 : 7 * k ≤ d) (hd2 : 2 * d ≤ k * (k + 1))
    (hy1 : k / 2 < y) (hy2 : y < k)
    (hy_ineq : 2 * k * (y + 2) ≤ 2 * d + y * y + 1)
    (hE_abel : (E_abel : ℚ) ≤
        ((d : ℚ) / (8 * ((k + 1 : ℕ) : ℚ))) *
          (max 0 ((2 / 5 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
           ((2 / 3 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (5 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
           ((6 / 7 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (6 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
           (((k + 1 : ℕ) : ℚ) + 2 - (7 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ))) +
        (((k + 1 : ℕ) : ℚ) + 2 - (7 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
        (((k + 1 : ℕ) : ℚ) / 4 + 1))
    (hE_bef : (E_bef : ℚ) ≤ ((k - y : ℕ) : ℚ) * (max 0 (((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (k : ℚ)) + 4))
    (hO : O_bef ≤ k - y)
    (hC1u : C1u_bef ≤ 6 * (k - y) ∧ C1u_bef ≤ 3 * (d / k) + 12)
    (hC1e : (C1e_bef : ℚ) ≤
        ((d - k : ℕ) : ℚ) * ((k - y + 1 : ℕ) : ℚ) / ((k + (k - y) + 3 : ℕ) : ℚ) +
        ((k + 2 : ℕ) : ℚ) + 4)
    (haft : aft ≤ y * (y + 1) / 2) :
    min E_abel E_bef + O_bef + C1u_bef + C1e_bef + aft ≤ d - 1 := by
  suffices ((min E_abel E_bef + O_bef + C1u_bef + C1e_bef + aft : ℕ) : ℚ) ≤ (d : ℚ) - 1 by
    have hd_pos : 1 ≤ d := by omega
    have hcast : ((min E_abel E_bef + O_bef + C1u_bef + C1e_bef + aft : ℕ) : ℚ) ≤ ((d - 1 : ℕ) : ℚ) := by
      rwa [Nat.cast_sub hd_pos, Nat.cast_one]
    exact_mod_cast hcast
  push_cast
  have hK : (42 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hKpos : (0 : ℚ) < (k : ℚ) := by linarith
  have hB_eq : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
  have hBpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  have hH_eq : ((k - y : ℕ) : ℚ) = (k : ℚ) - (y : ℚ) := by
    have : y ≤ k := by omega
    rw [Nat.cast_sub this]
  have hH1 : (1 : ℚ) ≤ ((k - y : ℕ) : ℚ) := by
    have : 1 ≤ k - y := by omega
    exact_mod_cast this
  have hH2 : (2 : ℚ) * ((k - y : ℕ) : ℚ) < (k : ℚ) := by
    have : 2 * (k - y) < k := by omega
    exact_mod_cast this
  have hD2 : (2 : ℚ) * (d : ℚ) ≤ (k : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast hd2
  have h2D_lb : (k : ℚ) ^ 2 + 4 * (k : ℚ) - ((k - y : ℕ) : ℚ) ^ 2 - 1 ≤ 2 * (d : ℚ) := by
    have h1 : (2 : ℚ) * (k : ℚ) * ((y : ℚ) + 2) ≤ 2 * (d : ℚ) + (y : ℚ) * (y : ℚ) + 1 := by
      exact_mod_cast hy_ineq
    nlinarith only [h1, hH_eq]
  have hH12 : (12 : ℚ) ≤ ((k - y : ℕ) : ℚ) := by
    have hsq : (125 : ℚ) ≤ ((k - y : ℕ) : ℚ) ^ 2 := by nlinarith only [hK, hD2, h2D_lb]
    have hnat : 12 ≤ k - y := by
      by_contra hlt; push Not at hlt
      have h1 : (k - y) * (k - y) ≤ 121 := by nlinarith only [hlt]
      have h2 : ((k - y : ℕ) : ℚ) * ((k - y : ℕ) : ℚ) ≤ 121 := by exact_mod_cast h1
      nlinarith only [hsq, h2]
    exact_mod_cast hnat
  have haft' : (aft : ℚ) ≤ ((k : ℚ) - ((k - y : ℕ) : ℚ)) * ((k : ℚ) - ((k - y : ℕ) : ℚ) + 1) / 2 := by
    have h1 : 2 * aft ≤ y * (y + 1) := by have := Nat.mul_div_le (y * (y + 1)) 2; omega
    have h2 : (2 : ℚ) * (aft : ℚ) ≤ (y : ℚ) * ((y : ℚ) + 1) := by exact_mod_cast h1
    nlinarith only [h2, hH_eq]
  have hO' : (O_bef : ℚ) ≤ ((k - y : ℕ) : ℚ) := by exact_mod_cast hO
  have hC1u1 : (C1u_bef : ℚ) ≤ 6 * ((k - y : ℕ) : ℚ) := by
    have := (Nat.cast_le (α := ℚ)).mpr hC1u.1
    push_cast at this; linarith
  have hC1u2 : (C1u_bef : ℚ) ≤ 3 * ((d : ℚ) / (k : ℚ)) + 12 := by
    have hdiv : ((d / k : ℕ) : ℚ) ≤ (d : ℚ) / (k : ℚ) := by
      rw [le_div_iff₀ hKpos]
      have : (d / k) * k ≤ d := Nat.div_mul_le_self d k
      exact_mod_cast this
    have := (Nat.cast_le (α := ℚ)).mpr hC1u.2
    push_cast at this; linarith
  have hKHpos : (0 : ℚ) < (k : ℚ) + ((k - y : ℕ) : ℚ) + 3 := by linarith
  have hC1e_mul : (C1e_bef : ℚ) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) ≤
      ((d : ℚ) - (k : ℚ)) * (((k - y : ℕ) : ℚ) + 1) +
      (((k : ℚ) + 2) + 4) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) := by
    have hdk : ((d - k : ℕ) : ℚ) = (d : ℚ) - (k : ℚ) := by
      have : k ≤ d := by omega
      rw [Nat.cast_sub this]
    have h1 : ((k - y + 1 : ℕ) : ℚ) = ((k - y : ℕ) : ℚ) + 1 := by push_cast; ring
    have h2 : ((k + (k - y) + 3 : ℕ) : ℚ) = (k : ℚ) + ((k - y : ℕ) : ℚ) + 3 := by push_cast; ring
    have h3 : ((k + 2 : ℕ) : ℚ) = (k : ℚ) + 2 := by push_cast; ring
    rw [hdk, h1, h2, h3] at hC1e
    have hmul := mul_le_mul_of_nonneg_right hC1e (le_of_lt hKHpos)
    have hrhs : (((d : ℚ) - (k : ℚ)) * (((k - y : ℕ) : ℚ) + 1) / ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) +
        ((k : ℚ) + 2) + 4) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) =
        ((d : ℚ) - (k : ℚ)) * (((k - y : ℕ) : ℚ) + 1) +
        (((k : ℚ) + 2) + 4) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) := by
      field_simp [ne_of_gt hKHpos]; ring
    linarith
  by_cases hL1 : 3 * ((k - y : ℕ) : ℚ) ≤ (k : ℚ)
  · have hmin : min (E_abel : ℚ) (E_bef : ℚ) ≤ (E_bef : ℚ) := min_le_right _ _
    have hD_term : ((k : ℚ) ^ 2 + 4 * (k : ℚ) - ((k - y : ℕ) : ℚ) ^ 2 - 1) * ((k : ℚ) + 2) ≤
        2 * (d : ℚ) * ((k : ℚ) + 2) :=
      mul_le_mul_of_nonneg_right h2D_lb (by linarith)
    by_cases hHsq : ((k - y : ℕ) : ℚ) ^ 2 ≤ 4 * (k : ℚ)
    · have hE_a : (E_bef : ℚ) ≤ 4 * ((k - y : ℕ) : ℚ) + 1 := by
        have hmax : max 0 (((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (k : ℚ)) ≤ 1 / (k : ℚ) := by
          apply max_le (by positivity)
          apply div_le_div_of_nonneg_right (by linarith) (le_of_lt hKpos)
        have hHK : ((k - y : ℕ) : ℚ) * (1 / (k : ℚ)) ≤ 1 := by
          rw [mul_one_div, div_le_one hKpos]; linarith
        have := mul_le_mul_of_nonneg_left hmax (by linarith : (0 : ℚ) ≤ ((k - y : ℕ) : ℚ))
        linarith
      have hpoly := alg_R4L_L1a_poly (k : ℚ) ((k - y : ℕ) : ℚ) hH12 hL1
      have hS : ((E_bef : ℚ) + O_bef + C1u_bef + C1e_bef + aft) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) ≤
          ((d : ℚ) - 1) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) := by
        have h1 : ((E_bef : ℚ) + O_bef + C1u_bef + aft) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) ≤
            ((4 * ((k - y : ℕ) : ℚ) + 1) + ((k - y : ℕ) : ℚ) + 6 * ((k - y : ℕ) : ℚ) +
              ((k : ℚ) - ((k - y : ℕ) : ℚ)) * ((k : ℚ) - ((k - y : ℕ) : ℚ) + 1) / 2) *
              ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hKHpos)
        linarith
      have hS2 : ((E_bef : ℚ) + O_bef + C1u_bef + C1e_bef + aft) ≤ (d : ℚ) - 1 :=
        le_of_mul_le_mul_right hS hKHpos
      linarith
    · push Not at hHsq
      have hH13 : (13 : ℚ) ≤ ((k - y : ℕ) : ℚ) := by
        have hnat : 13 ≤ k - y := by
          by_contra hlt; push Not at hlt
          have h1 : (k - y) * (k - y) ≤ 144 := by nlinarith only [hlt]
          have h2 : ((k - y : ℕ) : ℚ) * ((k - y : ℕ) : ℚ) ≤ 144 := by exact_mod_cast h1
          nlinarith only [hHsq, hK, h2]
        exact_mod_cast hnat
      have hE_b : (E_bef : ℚ) ≤ ((k - y : ℕ) : ℚ) ^ 2 / 3 + 1 := by
        have hmax : max 0 (((k : ℚ) ^ 2 - 2 * (d : ℚ)) / (k : ℚ)) ≤
            (((k - y : ℕ) : ℚ) ^ 2 - 4 * (k : ℚ) + 1) / (k : ℚ) := by
          apply max_le
          · apply div_nonneg (by linarith) (le_of_lt hKpos)
          · apply div_le_div_of_nonneg_right (by linarith) (le_of_lt hKpos)
        have hmul := mul_le_mul_of_nonneg_left hmax (by linarith : (0 : ℚ) ≤ ((k - y : ℕ) : ℚ))
        have hsimp : ((k - y : ℕ) : ℚ) * ((((k - y : ℕ) : ℚ) ^ 2 - 4 * (k : ℚ) + 1) / (k : ℚ) + 4) =
            (((k - y : ℕ) : ℚ) ^ 3 + ((k - y : ℕ) : ℚ)) / (k : ℚ) := by
          field_simp [ne_of_gt hKpos]; ring
        have hbound : (((k - y : ℕ) : ℚ) ^ 3 + ((k - y : ℕ) : ℚ)) / (k : ℚ) ≤
            ((k - y : ℕ) : ℚ) ^ 2 / 3 + 1 := by
          rw [div_le_iff₀ hKpos]
          nlinarith only [hL1, hH1]
        linarith
      have hpoly := alg_R4L_L1b_poly (k : ℚ) ((k - y : ℕ) : ℚ) hH13 hL1
      have hS : ((E_bef : ℚ) + O_bef + C1u_bef + C1e_bef + aft) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) ≤
          ((d : ℚ) - 1) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) := by
        have h1 : ((E_bef : ℚ) + O_bef + C1u_bef + aft) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) ≤
            ((((k - y : ℕ) : ℚ) ^ 2 / 3 + 1) + ((k - y : ℕ) : ℚ) + 6 * ((k - y : ℕ) : ℚ) +
              ((k : ℚ) - ((k - y : ℕ) : ℚ)) * ((k : ℚ) - ((k - y : ℕ) : ℚ) + 1) / 2) *
              ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hKHpos)
        linarith
      have hS2 : ((E_bef : ℚ) + O_bef + C1u_bef + C1e_bef + aft) ≤ (d : ℚ) - 1 :=
        le_of_mul_le_mul_right hS hKHpos
      linarith
  · push Not at hL1
    have hmin : min (E_abel : ℚ) (E_bef : ℚ) ≤ (E_abel : ℚ) := min_le_left _ _
    have hDt : (d : ℚ) = ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : ℚ) :=
      (div_mul_cancel₀ (d : ℚ) (ne_of_gt hBpos)).symm
    have ht_ub : 2 * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) ≤ (k : ℚ) := by
      rw [mul_div_assoc', div_le_iff₀ hBpos]; nlinarith only [hD2, hB_eq]
    have ht_lb : (3 / 8 : ℚ) * (k : ℚ) ≤ (d : ℚ) / ((k + 1 : ℕ) : ℚ) := by
      rw [le_div_iff₀ hBpos]; nlinarith only [h2D_lb, hH2, hH1, hB_eq, hK]
    have hE_abel' : (E_abel : ℚ) ≤
        (((d : ℚ) / ((k + 1 : ℕ) : ℚ)) / 8) *
          (max 0 ((2 / 5 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (d : ℚ) / ((k + 1 : ℕ) : ℚ)) +
           ((2 / 3 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (5 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ))) +
           ((6 / 7 : ℚ) * ((k + 1 : ℕ) : ℚ) + 2 - (6 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ))) +
           (((k + 1 : ℕ) : ℚ) + 2 - (7 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)))) +
        (((k + 1 : ℕ) : ℚ) + 2 - (7 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ))) +
        (((k + 1 : ℕ) : ℚ) / 4 + 1) := by
      have h8 : (d : ℚ) / (8 * ((k + 1 : ℕ) : ℚ)) = ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) / 8 := by ring
      have h54 : (5 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ) = (5 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) := by ring
      have h64 : (6 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ) = (6 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) := by ring
      have h74 : (7 / 4 : ℚ) * (d : ℚ) / ((k + 1 : ℕ) : ℚ) = (7 / 4 : ℚ) * ((d : ℚ) / ((k + 1 : ℕ) : ℚ)) := by ring
      rw [h8, h54, h64, h74] at hE_abel
      exact hE_abel
    have hE_lin := alg_R4L_E_lin (k : ℚ) ((k + 1 : ℕ) : ℚ) ((d : ℚ) / ((k + 1 : ℕ) : ℚ))
      (E_abel : ℚ) hK hB_eq ht_lb ht_ub hE_abel'
    rw [← hDt] at hE_lin
    have hC1u_ub : (C1u_bef : ℚ) ≤ (3 / 2 : ℚ) * ((k + 1 : ℕ) : ℚ) + 12 := by
      have : 2 * ((d : ℚ) / (k : ℚ)) ≤ ((k + 1 : ℕ) : ℚ) := by
        rw [mul_div_assoc', div_le_iff₀ hKpos, hB_eq]; nlinarith only [hD2]
      linarith
    have hD_coeff_pos : (0 : ℚ) ≤ (29 / 25 : ℚ) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) - (((k - y : ℕ) : ℚ) + 1) := by
      linarith
    have hD_term := mul_le_mul_of_nonneg_right h2D_lb hD_coeff_pos
    have hpoly := alg_R4L_L2_poly (k : ℚ) ((k - y : ℕ) : ℚ) ((k + 1 : ℕ) : ℚ) hK hB_eq (le_of_lt hL1) (le_of_lt hH2)
    have hS : ((E_abel : ℚ) + O_bef + C1u_bef + C1e_bef + aft) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) ≤
        ((d : ℚ) - 1) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) := by
      have h1 : ((E_abel : ℚ) + O_bef + C1u_bef + aft) * ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) ≤
          (((51 / 500 : ℚ) * ((k + 1 : ℕ) : ℚ) ^ 2 - (4 / 25 : ℚ) * (d : ℚ) -
            (9 / 32 : ℚ) * (k : ℚ) + (5 / 4 : ℚ) * ((k + 1 : ℕ) : ℚ) + 3) +
           ((k - y : ℕ) : ℚ) + ((3 / 2 : ℚ) * ((k + 1 : ℕ) : ℚ) + 12) +
           ((k : ℚ) - ((k - y : ℕ) : ℚ)) * ((k : ℚ) - ((k - y : ℕ) : ℚ) + 1) / 2) *
          ((k : ℚ) + ((k - y : ℕ) : ℚ) + 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hKHpos)
      linarith
    have hS2 : ((E_abel : ℚ) + O_bef + C1u_bef + C1e_bef + aft) ≤ (d : ℚ) - 1 :=
      le_of_mul_le_mul_right hS hKHpos
    linarith

/-! ### Part 3b.2: Counting Bounds for `WinC1u` and `WinC1e` -/

lemma WinC1_ord_sum {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ}
    (hw : w ∈ Win k r d) (hnext : w.2.2.1 = w.1 + 1) (hns : ¬ isSeam k r w.1) :
    w.1 + 1 < k - 1 ∧
    Mblk k r (w.1 + 1) = Mblk k r w.1 ∧
    Pblk k r (w.1 + 1) = Pblk k r w.1 + 1 ∧
    Lblk k r (w.1 + 1) = Lblk k r w.1 - 1 ∧
    k + 2 ≤ Pblk k r w.1 ∧ Pblk k r w.1 ≤ 2 * k ∧
    1 ≤ Lblk k r w.1 - w.2.1 ∧ Lblk k r w.1 - w.2.1 ≤ Lblk k r w.1 ∧
    1 ≤ w.2.2.2 ∧ w.2.2.2 ≤ Lblk k r w.1 - 1 ∧
    d = blockSuff k r w.1 (Lblk k r w.1 - w.2.1) + blockPref k r (w.1 + 1) w.2.2.2 := by
  obtain ⟨_, hb2, _, hi1, hi21, hi22, _, hEq⟩ := mem_Win_iff.mp hw
  rw [hnext] at hb2 hi22 hEq
  have ⟨hM, hP⟩ := not_isSeam_Pblk k r w.1 hns
  have hMb := Mblk_bounds k r w.1
  have hL : Lblk k r (w.1 + 1) = Lblk k r w.1 - 1 := by
    unfold Lblk; omega
  have hPb1 : k + 2 ≤ Pblk k r w.1 := by unfold Pblk; omega
  have hPb2 : Pblk k r w.1 ≤ 2 * k := by unfold Pblk; omega
  have hbs : blockStart k r (w.1 + 1) = blockStart k r w.1 + blockSum k r w.1 := by
    unfold blockStart; rw [Finset.sum_range_succ]
  have hle : blockPref k r w.1 w.2.1 ≤ blockSum k r w.1 :=
    blockPref_mono k r w.1 (le_of_lt hi1) (le_refl _)
  have hsuff : blockSuff k r w.1 (Lblk k r w.1 - w.2.1) =
      blockSum k r w.1 - blockPref k r w.1 w.2.1 := by
    unfold blockSuff
    have : Lblk k r w.1 - (Lblk k r w.1 - w.2.1) = w.2.1 := by omega
    rw [this]
  refine ⟨hb2, hM, hP, hL, hPb1, hPb2, by omega, by omega, hi21, by omega, by omega⟩

/-! #### 6 Unequal-Step Subcases (`WinU1` .. `WinU6`) -/

def WinU1 (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (WinC1u k r d).filter fun w =>
    Lblk k r w.1 % 2 = 0 ∧ (Lblk k r w.1 - w.2.1) % 2 = 0 ∧ w.2.2.2 % 2 = 0

def WinU2 (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (WinC1u k r d).filter fun w =>
    Lblk k r w.1 % 2 = 0 ∧ (Lblk k r w.1 - w.2.1) % 2 = 1 ∧ w.2.2.2 % 2 = 0

def WinU3 (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (WinC1u k r d).filter fun w =>
    Lblk k r w.1 % 2 = 0 ∧ (Lblk k r w.1 - w.2.1) % 2 = 1 ∧ w.2.2.2 % 2 = 1

def WinU4 (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (WinC1u k r d).filter fun w =>
    Lblk k r w.1 % 2 = 1 ∧ (Lblk k r w.1 - w.2.1) % 2 = 0 ∧ w.2.2.2 % 2 = 0

def WinU5 (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (WinC1u k r d).filter fun w =>
    Lblk k r w.1 % 2 = 1 ∧ (Lblk k r w.1 - w.2.1) % 2 = 0 ∧ w.2.2.2 % 2 = 1

def WinU6 (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (WinC1u k r d).filter fun w =>
    Lblk k r w.1 % 2 = 1 ∧ (Lblk k r w.1 - w.2.1) % 2 = 1 ∧ w.2.2.2 % 2 = 0

def WinE2 (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (WinC1e k r d).filter fun w =>
    Lblk k r w.1 % 2 = 0 ∧ (Lblk k r w.1 - w.2.1) % 2 = 0 ∧ w.2.2.2 % 2 = 1

def WinE8 (k r d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (WinC1e k r d).filter fun w =>
    Lblk k r w.1 % 2 = 1 ∧ (Lblk k r w.1 - w.2.1) % 2 = 1 ∧ w.2.2.2 % 2 = 1

lemma card_WinC1u_le_sum (k r d : ℕ) :
    (WinC1u k r d).card ≤
      (WinU1 k r d).card + (WinU2 k r d).card + (WinU3 k r d).card +
      (WinU4 k r d).card + (WinU5 k r d).card + (WinU6 k r d).card := by
  have hsub : WinC1u k r d ⊆
      WinU1 k r d ∪ WinU2 k r d ∪ WinU3 k r d ∪ WinU4 k r d ∪ WinU5 k r d ∪ WinU6 k r d := by
    intro w hw
    have hneq : ¬ isEqualStep k r w := (Finset.mem_filter.mp hw).2.2.2
    unfold isEqualStep at hneq
    simp only [Finset.mem_union, WinU1, WinU2, WinU3, WinU4, WinU5, WinU6, Finset.mem_filter]
    by_cases hL : Lblk k r w.1 % 2 = 0
    · by_cases he1 : (Lblk k r w.1 - w.2.1) % 2 = 0
      · by_cases he2 : w.2.2.2 % 2 = 0
        · left; left; left; left; left; exact ⟨hw, hL, he1, he2⟩
        · exfalso; apply hneq; left; exact ⟨hL, he1, by omega⟩
      · by_cases he2 : w.2.2.2 % 2 = 0
        · left; left; left; left; right; exact ⟨hw, hL, by omega, he2⟩
        · left; left; left; right; exact ⟨hw, hL, by omega, by omega⟩
    · have hL1 : Lblk k r w.1 % 2 = 1 := by omega
      by_cases he1 : (Lblk k r w.1 - w.2.1) % 2 = 0
      · by_cases he2 : w.2.2.2 % 2 = 0
        · left; left; right; exact ⟨hw, hL1, he1, he2⟩
        · left; right; exact ⟨hw, hL1, he1, by omega⟩
      · by_cases he2 : w.2.2.2 % 2 = 0
        · right; exact ⟨hw, hL1, by omega, he2⟩
        · exfalso; apply hneq; right; exact ⟨hL1, by omega, by omega⟩
  have h := Finset.card_le_card hsub
  have := Finset.card_union_le (WinU1 k r d ∪ WinU2 k r d ∪ WinU3 k r d ∪ WinU4 k r d ∪ WinU5 k r d) (WinU6 k r d)
  have := Finset.card_union_le (WinU1 k r d ∪ WinU2 k r d ∪ WinU3 k r d ∪ WinU4 k r d) (WinU5 k r d)
  have := Finset.card_union_le (WinU1 k r d ∪ WinU2 k r d ∪ WinU3 k r d) (WinU4 k r d)
  have := Finset.card_union_le (WinU1 k r d ∪ WinU2 k r d) (WinU3 k r d)
  have := Finset.card_union_le (WinU1 k r d) (WinU2 k r d)
  omega

lemma card_WinC1e_le_sum (k r d : ℕ) :
    (WinC1e k r d).card ≤ (WinE2 k r d).card + (WinE8 k r d).card := by
  have hsub : WinC1e k r d ⊆ WinE2 k r d ∪ WinE8 k r d := by
    intro w hw
    have heq : isEqualStep k r w := (Finset.mem_filter.mp hw).2.2.2
    simp only [Finset.mem_union, WinE2, WinE8, Finset.mem_filter]
    rcases heq with h | h
    · left; exact ⟨hw, h⟩
    · right; exact ⟨hw, h⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

lemma c1_window_eq_of_params {k r d : ℕ} {w₁ w₂ : ℕ × ℕ × ℕ × ℕ}
    (h1 : w₁ ∈ Win k r d) (h2 : w₂ ∈ Win k r d)
    (hn1 : w₁.2.2.1 = w₁.1 + 1) (hn2 : w₂.2.2.1 = w₂.1 + 1)
    (hb : w₁.1 = w₂.1)
    (hsuff : Lblk k r w₁.1 - w₁.2.1 = Lblk k r w₁.1 - w₂.2.1)
    (hpref : w₁.2.2.2 = w₂.2.2.2) : w₁ = w₂ := by
  have hi1 := (mem_Win_iff.mp h1).2.2.2.1
  have hi2 := (mem_Win_iff.mp h2).2.2.2.1
  rcases w₁ with ⟨a1, b1, c1, d1⟩
  rcases w₂ with ⟨a2, b2, c2, d2⟩
  dsimp at hn1 hn2 hb hsuff hpref hi1 hi2
  subst hb; subst hpref
  have : b1 = b2 := by omega
  have : c1 = c2 := by omega
  subst_vars; rfl

/-! #### Exact Algebraic Equations for `U1..U6` and `E2, E8` -/

private def c1S (k r : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2

lemma WinU1_eq {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (hw : w ∈ WinU1 k r d) :
    let b := w.1
    let u := (Lblk k r b - w.2.1) / 2
    let v := w.2.2.2 / 2
    let s := u + v
    w ∈ Win k r d ∧ w.2.2.1 = b + 1 ∧ ¬ isSeam k r b ∧
    Pblk k r b % 2 = 1 ∧ k + 2 ≤ Pblk k r b ∧ Pblk k r b ≤ 2 * k ∧
    1 ≤ u ∧ 1 ≤ v ∧ 2 * v < Lblk k r b ∧
    d = s * Pblk k r b + v := by
  rw [WinU1, Finset.mem_filter, WinC1u, Finset.mem_filter] at hw
  rcases hw with ⟨⟨hwW, hnext, hns, _⟩, hL, he1, he2⟩
  obtain ⟨hb2, hM, hP, hLnext, hPb1, hPb2, hsuff1, hsuff2, hpref1, hpref2, hd⟩ :=
    WinC1_ord_sum hwW hnext hns
  have hLP := Lblk_eq_two_M_sub_P k r w.1 (by omega)
  set mL := Lblk k r w.1 / 2
  set u := (Lblk k r w.1 - w.2.1) / 2
  set v := w.2.2.2 / 2
  have hsuff_eq : Lblk k r w.1 - w.2.1 = 2 * u := by omega
  have hpref_eq : w.2.2.2 = 2 * v := by omega
  have hL_eq : Lblk k r w.1 = 2 * mL := by omega
  rw [hsuff_eq, hpref_eq] at hd
  rw [blockSuff_evenL_even k r w.1 mL u hL_eq (by omega),
      blockPref_even k r (w.1 + 1) v (by omega), hP] at hd
  refine ⟨hwW, hnext, hns, by omega, hPb1, hPb2, by omega, by omega, by omega, ?_⟩
  change d = (u + v) * Pblk k r w.1 + v
  have hring : u * Pblk k r w.1 + v * (Pblk k r w.1 + 1) = (u + v) * Pblk k r w.1 + v := by ring
  linarith [hd, hring]

lemma WinU2_eq {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (hw : w ∈ WinU2 k r d) :
    let b := w.1
    let u := (Lblk k r b - w.2.1) / 2
    let v := w.2.2.2 / 2
    let s := u + v
    let m := (Pblk k r b - 1) / 2
    w ∈ Win k r d ∧ w.2.2.1 = b + 1 ∧ ¬ isSeam k r b ∧
    Pblk k r b = 2 * m + 1 ∧ k + 2 ≤ Pblk k r b ∧ Pblk k r b ≤ 2 * k ∧
    1 ≤ v ∧ 2 * v < Lblk k r b ∧
    d = m * (2 * s + 1) + 2 * v := by
  rw [WinU2, Finset.mem_filter, WinC1u, Finset.mem_filter] at hw
  rcases hw with ⟨⟨hwW, hnext, hns, _⟩, hL, he1, he2⟩
  obtain ⟨hb2, hM, hP, hLnext, hPb1, hPb2, hsuff1, hsuff2, hpref1, hpref2, hd⟩ :=
    WinC1_ord_sum hwW hnext hns
  have hLP := Lblk_eq_two_M_sub_P k r w.1 (by omega)
  set mL := Lblk k r w.1 / 2
  set u := (Lblk k r w.1 - w.2.1) / 2
  set v := w.2.2.2 / 2
  set m := (Pblk k r w.1 - 1) / 2
  have hsuff_eq : Lblk k r w.1 - w.2.1 = 2 * u + 1 := by omega
  have hpref_eq : w.2.2.2 = 2 * v := by omega
  have hL_eq : Lblk k r w.1 = 2 * mL := by omega
  have hPm : Pblk k r w.1 = 2 * m + 1 := by omega
  rw [hsuff_eq, hpref_eq] at hd
  have hS := blockSuff_evenL_odd k r w.1 mL u hL_eq (by omega)
  have hPr := blockPref_even k r (w.1 + 1) v (by omega)
  rw [hP] at hPr
  have h2d : 2 * d = (2 * u + 1) * (2 * m) + 2 * (v * (2 * m + 2)) := by
    have : Pblk k r w.1 - 1 = 2 * m := by omega
    rw [this] at hS
    have : Pblk k r w.1 + 1 = 2 * m + 2 := by omega
    rw [this] at hPr
    omega
  have hring : (2 * u + 1) * (2 * m) + 2 * (v * (2 * m + 2)) =
      2 * (m * (2 * (u + v) + 1) + 2 * v) := by ring
  have hd_fin : d = m * (2 * (u + v) + 1) + 2 * v := by linarith [h2d, hring]
  exact ⟨hwW, hnext, hns, hPm, hPb1, hPb2, by omega, by omega, hd_fin⟩

lemma WinU3_eq {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (hw : w ∈ WinU3 k r d) :
    let b := w.1
    let u := (Lblk k r b - w.2.1) / 2
    let v := w.2.2.2 / 2
    let s := u + v
    let m := (Pblk k r b - 1) / 2
    w ∈ Win k r d ∧ w.2.2.1 = b + 1 ∧ ¬ isSeam k r b ∧
    Pblk k r b = 2 * m + 1 ∧ k + 2 ≤ Pblk k r b ∧ Pblk k r b ≤ 2 * k ∧
    2 * v + 1 < Lblk k r b ∧
    d = m * (2 * s + 1) + v + Mblk k r b := by
  rw [WinU3, Finset.mem_filter, WinC1u, Finset.mem_filter] at hw
  rcases hw with ⟨⟨hwW, hnext, hns, _⟩, hL, he1, he2⟩
  obtain ⟨hb2, hM, hP, hLnext, hPb1, hPb2, hsuff1, hsuff2, hpref1, hpref2, hd⟩ :=
    WinC1_ord_sum hwW hnext hns
  have hLP := Lblk_eq_two_M_sub_P k r w.1 (by omega)
  set mL := Lblk k r w.1 / 2
  set u := (Lblk k r w.1 - w.2.1) / 2
  set v := w.2.2.2 / 2
  set m := (Pblk k r w.1 - 1) / 2
  have hsuff_eq : Lblk k r w.1 - w.2.1 = 2 * u + 1 := by omega
  have hpref_eq : w.2.2.2 = 2 * v + 1 := by omega
  have hL_eq : Lblk k r w.1 = 2 * mL := by omega
  have hPm : Pblk k r w.1 = 2 * m + 1 := by omega
  rw [hsuff_eq, hpref_eq] at hd
  have hS := blockSuff_evenL_odd k r w.1 mL u hL_eq (by omega)
  have hPr := blockPref_odd k r (w.1 + 1) v (by omega)
  rw [hP, hM] at hPr
  have h2d : 2 * d = (2 * u + 1) * (2 * m) + 2 * (v * (2 * m + 1) + Mblk k r w.1) := by
    have h1 : Pblk k r w.1 - 1 = 2 * m := by omega
    have h2 : Pblk k r w.1 + 1 - 1 = 2 * m + 1 := by omega
    rw [h1] at hS; rw [h2] at hPr; omega
  have hring : (2 * u + 1) * (2 * m) + 2 * (v * (2 * m + 1) + Mblk k r w.1) =
      2 * (m * (2 * (u + v) + 1) + v + Mblk k r w.1) := by ring
  have hd_fin : d = m * (2 * (u + v) + 1) + v + Mblk k r w.1 := by linarith [h2d, hring]
  exact ⟨hwW, hnext, hns, hPm, hPb1, hPb2, by omega, hd_fin⟩

lemma WinU4_eq {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (hw : w ∈ WinU4 k r d) :
    let b := w.1
    let u := (Lblk k r b - w.2.1) / 2
    let v := w.2.2.2 / 2
    let s := u + v
    let m := Pblk k r b / 2
    w ∈ Win k r d ∧ w.2.2.1 = b + 1 ∧ ¬ isSeam k r b ∧
    Pblk k r b = 2 * m ∧ k + 2 ≤ Pblk k r b ∧ Pblk k r b ≤ 2 * k ∧
    1 ≤ u ∧ 1 ≤ v ∧ 2 * v < Lblk k r b ∧
    d + s = 2 * (s * m + v) ∧ d = s * (Pblk k r b - 1) + 2 * v := by
  rw [WinU4, Finset.mem_filter, WinC1u, Finset.mem_filter] at hw
  rcases hw with ⟨⟨hwW, hnext, hns, _⟩, hL, he1, he2⟩
  obtain ⟨hb2, hM, hP, hLnext, hPb1, hPb2, hsuff1, hsuff2, hpref1, hpref2, hd⟩ :=
    WinC1_ord_sum hwW hnext hns
  have hLP := Lblk_eq_two_M_sub_P k r w.1 (by omega)
  set mL := Lblk k r w.1 / 2
  set u := (Lblk k r w.1 - w.2.1) / 2
  set v := w.2.2.2 / 2
  set m := Pblk k r w.1 / 2
  have hsuff_eq : Lblk k r w.1 - w.2.1 = 2 * u := by omega
  have hpref_eq : w.2.2.2 = 2 * v := by omega
  have hL_eq : Lblk k r w.1 = 2 * mL + 1 := by omega
  have hPm : Pblk k r w.1 = 2 * m := by omega
  rw [hsuff_eq, hpref_eq] at hd
  rw [blockSuff_oddL_even k r w.1 mL u hL_eq (by omega),
      blockPref_even k r (w.1 + 1) v (by omega), hP] at hd
  have hP1 : Pblk k r w.1 + 1 = (Pblk k r w.1 - 1) + 2 := by omega
  have hring1 : u * (Pblk k r w.1 - 1) + v * ((Pblk k r w.1 - 1) + 2) =
      (u + v) * (Pblk k r w.1 - 1) + 2 * v := by ring
  have hdeq : d = (u + v) * (Pblk k r w.1 - 1) + 2 * v := by
    rw [hP1] at hd; omega
  have hring2 : (u + v) * (2 * m - 1) + 2 * v + (u + v) = 2 * ((u + v) * m + v) := by
    have : 2 * m = (2 * m - 1) + 1 := by omega
    have h1 : (u + v) * (2 * m - 1) + (u + v) = (u + v) * (2 * m) := by
      conv_rhs => rw [this]
      ring
    linarith
  have hdeq2 : d + (u + v) = 2 * ((u + v) * m + v) := by rw [hPm] at hdeq; omega
  exact ⟨hwW, hnext, hns, hPm, hPb1, hPb2, by omega, by omega, by omega, hdeq2, hdeq⟩

lemma WinU5_eq {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (hw : w ∈ WinU5 k r d) :
    let b := w.1
    let u := (Lblk k r b - w.2.1) / 2
    let v := w.2.2.2 / 2
    let s := u + v
    w ∈ Win k r d ∧ w.2.2.1 = b + 1 ∧ ¬ isSeam k r b ∧
    Pblk k r b % 2 = 0 ∧ k + 2 ≤ Pblk k r b ∧ Pblk k r b ≤ 2 * k ∧
    1 ≤ u ∧ 2 * v + 1 < Lblk k r b ∧
    d = s * (Pblk k r b - 1) + v + Mblk k r b := by
  rw [WinU5, Finset.mem_filter, WinC1u, Finset.mem_filter] at hw
  rcases hw with ⟨⟨hwW, hnext, hns, _⟩, hL, he1, he2⟩
  obtain ⟨hb2, hM, hP, hLnext, hPb1, hPb2, hsuff1, hsuff2, hpref1, hpref2, hd⟩ :=
    WinC1_ord_sum hwW hnext hns
  have hLP := Lblk_eq_two_M_sub_P k r w.1 (by omega)
  set mL := Lblk k r w.1 / 2
  set u := (Lblk k r w.1 - w.2.1) / 2
  set v := w.2.2.2 / 2
  have hsuff_eq : Lblk k r w.1 - w.2.1 = 2 * u := by omega
  have hpref_eq : w.2.2.2 = 2 * v + 1 := by omega
  have hL_eq : Lblk k r w.1 = 2 * mL + 1 := by omega
  rw [hsuff_eq, hpref_eq] at hd
  rw [blockSuff_oddL_even k r w.1 mL u hL_eq (by omega),
      blockPref_odd k r (w.1 + 1) v (by omega), hP, hM] at hd
  have hP1 : Pblk k r w.1 + 1 - 1 = (Pblk k r w.1 - 1) + 1 := by omega
  rw [hP1] at hd
  have hring : u * (Pblk k r w.1 - 1) + (v * ((Pblk k r w.1 - 1) + 1) + Mblk k r w.1) =
      (u + v) * (Pblk k r w.1 - 1) + v + Mblk k r w.1 := by ring
  have hd_fin : d = (u + v) * (Pblk k r w.1 - 1) + v + Mblk k r w.1 := by linarith [hd, hring]
  exact ⟨hwW, hnext, hns, by omega, hPb1, hPb2, by omega, by omega, hd_fin⟩

lemma WinU6_eq {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (hw : w ∈ WinU6 k r d) :
    let b := w.1
    let u := (Lblk k r b - w.2.1) / 2
    let v := w.2.2.2 / 2
    let s := u + v
    let m := Pblk k r b / 2
    w ∈ Win k r d ∧ w.2.2.1 = b + 1 ∧ ¬ isSeam k r b ∧
    Pblk k r b = 2 * m ∧ k + 2 ≤ Pblk k r b ∧ Pblk k r b ≤ 2 * k ∧
    1 ≤ v ∧ 2 * v < Lblk k r b ∧
    d = m * (2 * s + 1) + v := by
  rw [WinU6, Finset.mem_filter, WinC1u, Finset.mem_filter] at hw
  rcases hw with ⟨⟨hwW, hnext, hns, _⟩, hL, he1, he2⟩
  obtain ⟨hb2, hM, hP, hLnext, hPb1, hPb2, hsuff1, hsuff2, hpref1, hpref2, hd⟩ :=
    WinC1_ord_sum hwW hnext hns
  have hLP := Lblk_eq_two_M_sub_P k r w.1 (by omega)
  set mL := Lblk k r w.1 / 2
  set u := (Lblk k r w.1 - w.2.1) / 2
  set v := w.2.2.2 / 2
  set m := Pblk k r w.1 / 2
  have hsuff_eq : Lblk k r w.1 - w.2.1 = 2 * u + 1 := by omega
  have hpref_eq : w.2.2.2 = 2 * v := by omega
  have hL_eq : Lblk k r w.1 = 2 * mL + 1 := by omega
  have hPm : Pblk k r w.1 = 2 * m := by omega
  rw [hsuff_eq, hpref_eq] at hd
  have hS := blockSuff_oddL_odd k r w.1 mL u hL_eq (by omega)
  have hPr := blockPref_even k r (w.1 + 1) v (by omega)
  rw [hP] at hPr
  have h2d : 2 * d = (2 * u + 1) * (2 * m) + 2 * (v * (2 * m + 1)) := by
    rw [hPm] at hS hPr; omega
  have hring : (2 * u + 1) * (2 * m) + 2 * (v * (2 * m + 1)) =
      2 * (m * (2 * (u + v) + 1) + v) := by ring
  have hd_fin : d = m * (2 * (u + v) + 1) + v := by linarith [h2d, hring]
  exact ⟨hwW, hnext, hns, hPm, hPb1, hPb2, by omega, by omega, hd_fin⟩

lemma WinE2_eq {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (hw : w ∈ WinE2 k r d) :
    let b := w.1
    let u := (Lblk k r b - w.2.1) / 2
    let v := w.2.2.2 / 2
    let s := u + v
    w ∈ Win k r d ∧ w.2.2.1 = b + 1 ∧ ¬ isSeam k r b ∧
    Pblk k r b % 2 = 1 ∧ k + 2 ≤ Pblk k r b ∧ Pblk k r b ≤ 2 * k ∧
    1 ≤ u ∧ 2 * u ≤ Lblk k r b ∧
    d = s * Pblk k r b + Mblk k r b := by
  rw [WinE2, Finset.mem_filter, WinC1e, Finset.mem_filter] at hw
  rcases hw with ⟨⟨hwW, hnext, hns, _⟩, hL, he1, he2⟩
  obtain ⟨hb2, hM, hP, hLnext, hPb1, hPb2, hsuff1, hsuff2, hpref1, hpref2, hd⟩ :=
    WinC1_ord_sum hwW hnext hns
  have hLP := Lblk_eq_two_M_sub_P k r w.1 (by omega)
  set mL := Lblk k r w.1 / 2
  set u := (Lblk k r w.1 - w.2.1) / 2
  set v := w.2.2.2 / 2
  have hsuff_eq : Lblk k r w.1 - w.2.1 = 2 * u := by omega
  have hpref_eq : w.2.2.2 = 2 * v + 1 := by omega
  have hL_eq : Lblk k r w.1 = 2 * mL := by omega
  rw [hsuff_eq, hpref_eq] at hd
  rw [blockSuff_evenL_even k r w.1 mL u hL_eq (by omega),
      blockPref_odd k r (w.1 + 1) v (by omega), hP, hM] at hd
  have hP1 : Pblk k r w.1 + 1 - 1 = Pblk k r w.1 := by omega
  rw [hP1] at hd
  have hring : u * Pblk k r w.1 + (v * Pblk k r w.1 + Mblk k r w.1) =
      (u + v) * Pblk k r w.1 + Mblk k r w.1 := by ring
  have hd_fin : d = (u + v) * Pblk k r w.1 + Mblk k r w.1 := by linarith [hd, hring]
  exact ⟨hwW, hnext, hns, by omega, hPb1, hPb2, by omega, by omega, hd_fin⟩

lemma WinE8_eq {k r d : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (hw : w ∈ WinE8 k r d) :
    let b := w.1
    let u := (Lblk k r b - w.2.1) / 2
    let v := w.2.2.2 / 2
    let s := u + v
    let m := Pblk k r b / 2
    w ∈ Win k r d ∧ w.2.2.1 = b + 1 ∧ ¬ isSeam k r b ∧
    Pblk k r b = 2 * m ∧ k + 2 ≤ Pblk k r b ∧ Pblk k r b ≤ 2 * k ∧
    2 * u + 1 ≤ Lblk k r b ∧
    d = (2 * s + 1) * m + Mblk k r b ∧
    2 * (d - Mblk k r b) = (2 * s + 1) * Pblk k r b := by
  rw [WinE8, Finset.mem_filter, WinC1e, Finset.mem_filter] at hw
  rcases hw with ⟨⟨hwW, hnext, hns, _⟩, hL, he1, he2⟩
  obtain ⟨hb2, hM, hP, hLnext, hPb1, hPb2, hsuff1, hsuff2, hpref1, hpref2, hd⟩ :=
    WinC1_ord_sum hwW hnext hns
  have hLP := Lblk_eq_two_M_sub_P k r w.1 (by omega)
  set mL := Lblk k r w.1 / 2
  set u := (Lblk k r w.1 - w.2.1) / 2
  set v := w.2.2.2 / 2
  set m := Pblk k r w.1 / 2
  have hsuff_eq : Lblk k r w.1 - w.2.1 = 2 * u + 1 := by omega
  have hpref_eq : w.2.2.2 = 2 * v + 1 := by omega
  have hL_eq : Lblk k r w.1 = 2 * mL + 1 := by omega
  have hPm : Pblk k r w.1 = 2 * m := by omega
  rw [hsuff_eq, hpref_eq] at hd
  have hS := blockSuff_oddL_odd k r w.1 mL u hL_eq (by omega)
  have hPr := blockPref_odd k r (w.1 + 1) v (by omega)
  rw [hP, hM] at hPr
  have h2d : 2 * d = (2 * u + 1) * (2 * m) + 2 * (v * (2 * m) + Mblk k r w.1) := by
    have hP1 : Pblk k r w.1 + 1 - 1 = 2 * m := by omega
    rw [hPm] at hS; rw [hP1] at hPr; omega
  have hring : (2 * u + 1) * (2 * m) + 2 * (v * (2 * m) + Mblk k r w.1) =
      2 * ((2 * (u + v) + 1) * m + Mblk k r w.1) := by ring
  have hd1 : d = (2 * (u + v) + 1) * m + Mblk k r w.1 := by omega
  have hd2 : 2 * (d - Mblk k r w.1) = (2 * (u + v) + 1) * Pblk k r w.1 := by
    have : 2 * ((2 * (u + v) + 1) * m) = (2 * (u + v) + 1) * (2 * m) := by ring
    rw [hPm]; omega
  exact ⟨hwW, hnext, hns, hPm, hPb1, hPb2, by omega, hd1, hd2⟩

/-! #### Group 4 (`WinC1u`): Injectivity by `s`, Injectivity by `b`, and Bounds -/

private lemma mod_div_unique {a b q₁ r₁ q₂ r₂ : ℕ} (_hb : 0 < b)
    (h1 : a = q₁ * b + r₁) (h2 : a = q₂ * b + r₂) (hr1 : r₁ < b) (hr2 : r₂ < b) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q₁ + 1) * b ≤ q₂ * b := Nat.mul_le_mul_right b hlt
      nlinarith
    · have : (q₂ + 1) * b ≤ q₁ * b := Nat.mul_le_mul_right b hgt
      nlinarith
  exact ⟨hq, by nlinarith⟩

lemma WinU1_s_inj {k r d : ℕ} {w₁ w₂ : ℕ × ℕ × ℕ × ℕ}
    (h1 : w₁ ∈ WinU1 k r d) (h2 : w₂ ∈ WinU1 k r d) (hs : c1S k r w₁ = c1S k r w₂) :
    w₁ = w₂ := by
  obtain ⟨hw1, hn1, hns1, _, _, _, hu1, hv1, _, hd1⟩ := WinU1_eq h1
  obtain ⟨hw2, hn2, hns2, _, _, _, hu2, hv2, _, hd2⟩ := WinU1_eq h2
  have he1_1 := (Finset.mem_filter.mp h1).2.2.1
  have he2_1 := (Finset.mem_filter.mp h1).2.2.2
  have he1_2 := (Finset.mem_filter.mp h2).2.2.1
  have he2_2 := (Finset.mem_filter.mp h2).2.2.2
  unfold c1S at hs
  set s := (Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2
  have hd1' : d = Pblk k r w₁.1 * s + w₁.2.2.2 / 2 := by nlinarith
  have hd2' : d = Pblk k r w₂.1 * s + w₂.2.2.2 / 2 := by rw [← hs] at hd2; nlinarith
  have ⟨hP, hv⟩ := mod_div_unique (by omega : 0 < s) hd1' hd2' (by omega) (by omega)
  have hb := Pblk_inj_nonseam k r w₁.1 w₂.1 hns1 hns2 hP
  rw [← hb] at hs he1_2
  exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)

lemma WinU2_s_inj {k r d : ℕ} {w₁ w₂ : ℕ × ℕ × ℕ × ℕ}
    (h1 : w₁ ∈ WinU2 k r d) (h2 : w₂ ∈ WinU2 k r d) (hs : c1S k r w₁ = c1S k r w₂) :
    w₁ = w₂ := by
  obtain ⟨hw1, hn1, hns1, hPm1, _, _, hv1, _, hd1⟩ := WinU2_eq h1
  obtain ⟨hw2, hn2, hns2, hPm2, _, _, hv2, _, hd2⟩ := WinU2_eq h2
  have he1_1 := (Finset.mem_filter.mp h1).2.2.1
  have he2_1 := (Finset.mem_filter.mp h1).2.2.2
  have he1_2 := (Finset.mem_filter.mp h2).2.2.1
  have he2_2 := (Finset.mem_filter.mp h2).2.2.2
  unfold c1S at hs
  set s := (Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2
  rw [← hs] at hd2
  have ⟨hm, hv2⟩ := mod_div_unique (by omega : 0 < 2 * s + 1) hd1 hd2 (by omega) (by omega)
  have hb := Pblk_inj_nonseam k r w₁.1 w₂.1 hns1 hns2 (by omega)
  rw [← hb] at hs he1_2
  exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)

lemma WinU3_s_inj {k r d : ℕ} {w₁ w₂ : ℕ × ℕ × ℕ × ℕ}
    (h1 : w₁ ∈ WinU3 k r d) (h2 : w₂ ∈ WinU3 k r d)
    (hs1 : 1 ≤ c1S k r w₁) (hs : c1S k r w₁ = c1S k r w₂) :
    w₁ = w₂ := by
  obtain ⟨hw1, hn1, hns1, hPm1, _, _, _, hd1⟩ := WinU3_eq h1
  obtain ⟨hw2, hn2, hns2, hPm2, _, _, _, hd2⟩ := WinU3_eq h2
  have he1_1 := (Finset.mem_filter.mp h1).2.2.1
  have he2_1 := (Finset.mem_filter.mp h1).2.2.2
  have he1_2 := (Finset.mem_filter.mp h2).2.2.1
  have he2_2 := (Finset.mem_filter.mp h2).2.2.2
  have hMb1 := Mblk_bounds k r w₁.1
  have hMb2 := Mblk_bounds k r w₂.1
  unfold c1S at hs hs1
  set s := (Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2
  rw [← hs] at hd2
  set m₁ := (Pblk k r w₁.1 - 1) / 2
  set m₂ := (Pblk k r w₂.1 - 1) / 2
  change d = m₁ * (2 * s + 1) + w₁.2.2.2 / 2 + Mblk k r w₁.1 at hd1
  change d = m₂ * (2 * s + 1) + w₂.2.2.2 / 2 + Mblk k r w₂.1 at hd2
  have hv1_le : w₁.2.2.2 / 2 ≤ s := by omega
  have hv2_le : w₂.2.2.2 / 2 ≤ s := by omega
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : (m₁ + 1) * (2 * s + 1) ≤ m₂ * (2 * s + 1) := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · have hmul : (m₂ + 1) * (2 * s + 1) ≤ m₁ * (2 * s + 1) := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  have hb := Pblk_inj_nonseam k r w₁.1 w₂.1 hns1 hns2 (by omega)
  have hMeq : Mblk k r w₁.1 = Mblk k r w₂.1 := by rw [hb]
  have hv_eq : w₁.2.2.2 / 2 = w₂.2.2.2 / 2 := by
    rw [hm_eq, hMeq] at hd1; linarith only [hd1, hd2]
  rw [← hb] at hs he1_2
  exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)

lemma WinU4_s_inj {k r d : ℕ} {w₁ w₂ : ℕ × ℕ × ℕ × ℕ}
    (h1 : w₁ ∈ WinU4 k r d) (h2 : w₂ ∈ WinU4 k r d) (hs : c1S k r w₁ = c1S k r w₂) :
    w₁ = w₂ := by
  obtain ⟨hw1, hn1, hns1, hPm1, _, _, hu1, hv1, _, hd1, _⟩ := WinU4_eq h1
  obtain ⟨hw2, hn2, hns2, hPm2, _, _, hu2, hv2, _, hd2, _⟩ := WinU4_eq h2
  have he1_1 := (Finset.mem_filter.mp h1).2.2.1
  have he2_1 := (Finset.mem_filter.mp h1).2.2.2
  have he1_2 := (Finset.mem_filter.mp h2).2.2.1
  have he2_2 := (Finset.mem_filter.mp h2).2.2.2
  unfold c1S at hs
  set s := (Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2
  rw [← hs] at hd2
  have h1' : (d + s) / 2 = (Pblk k r w₁.1 / 2) * s + w₁.2.2.2 / 2 := by
    have : s * (Pblk k r w₁.1 / 2) = (Pblk k r w₁.1 / 2) * s := Nat.mul_comm _ _
    omega
  have h2' : (d + s) / 2 = (Pblk k r w₂.1 / 2) * s + w₂.2.2.2 / 2 := by
    have : s * (Pblk k r w₂.1 / 2) = (Pblk k r w₂.1 / 2) * s := Nat.mul_comm _ _
    omega
  have ⟨hm, hv⟩ := mod_div_unique (by omega : 0 < s) h1' h2' (by omega) (by omega)
  have hb := Pblk_inj_nonseam k r w₁.1 w₂.1 hns1 hns2 (by omega)
  rw [← hb] at hs he1_2
  exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)

lemma WinU5_s_inj {k r d : ℕ} {w₁ w₂ : ℕ × ℕ × ℕ × ℕ}
    (h1 : w₁ ∈ WinU5 k r d) (h2 : w₂ ∈ WinU5 k r d) (hs : c1S k r w₁ = c1S k r w₂) :
    w₁ = w₂ := by
  obtain ⟨hw1, hn1, hns1, hPe1, hPb1_1, _, hu1, _, hd1⟩ := WinU5_eq h1
  obtain ⟨hw2, hn2, hns2, hPe2, hPb1_2, _, hu2, _, hd2⟩ := WinU5_eq h2
  have he1_1 := (Finset.mem_filter.mp h1).2.2.1
  have he2_1 := (Finset.mem_filter.mp h1).2.2.2
  have he1_2 := (Finset.mem_filter.mp h2).2.2.1
  have he2_2 := (Finset.mem_filter.mp h2).2.2.2
  have hMb1 := Mblk_bounds k r w₁.1
  have hMb2 := Mblk_bounds k r w₂.1
  unfold c1S at hs
  set s := (Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2
  rw [← hs] at hd2
  have hv1_lt : w₁.2.2.2 / 2 + 1 ≤ s := by omega
  have hv2_lt : w₂.2.2.2 / 2 + 1 ≤ s := by omega
  have hs_pos : 1 ≤ s := by omega
  have hP_eq : Pblk k r w₁.1 = Pblk k r w₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : (Pblk k r w₁.1 - 1) + 2 ≤ Pblk k r w₂.1 - 1 := by omega
      have hmul : ((Pblk k r w₁.1 - 1) + 2) * s ≤ (Pblk k r w₂.1 - 1) * s :=
        Nat.mul_le_mul_right s h2
      have hexp : ((Pblk k r w₁.1 - 1) + 2) * s = s * (Pblk k r w₁.1 - 1) + 2 * s := by ring
      have hcomm : (Pblk k r w₂.1 - 1) * s = s * (Pblk k r w₂.1 - 1) := Nat.mul_comm _ _
      omega
    · have h2 : (Pblk k r w₂.1 - 1) + 2 ≤ Pblk k r w₁.1 - 1 := by omega
      have hmul : ((Pblk k r w₂.1 - 1) + 2) * s ≤ (Pblk k r w₁.1 - 1) * s :=
        Nat.mul_le_mul_right s h2
      have hexp : ((Pblk k r w₂.1 - 1) + 2) * s = s * (Pblk k r w₂.1 - 1) + 2 * s := by ring
      have hcomm : (Pblk k r w₁.1 - 1) * s = s * (Pblk k r w₁.1 - 1) := Nat.mul_comm _ _
      omega
  have hb := Pblk_inj_nonseam k r w₁.1 w₂.1 hns1 hns2 hP_eq
  have hMeq : Mblk k r w₁.1 = Mblk k r w₂.1 := by rw [hb]
  have hv_eq : w₁.2.2.2 / 2 = w₂.2.2.2 / 2 := by
    rw [hP_eq, hMeq] at hd1; linarith only [hd1, hd2]
  rw [← hb] at hs he1_2
  exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)

lemma WinU6_s_inj {k r d : ℕ} {w₁ w₂ : ℕ × ℕ × ℕ × ℕ}
    (h1 : w₁ ∈ WinU6 k r d) (h2 : w₂ ∈ WinU6 k r d) (hs : c1S k r w₁ = c1S k r w₂) :
    w₁ = w₂ := by
  obtain ⟨hw1, hn1, hns1, hPm1, _, _, hv1, _, hd1⟩ := WinU6_eq h1
  obtain ⟨hw2, hn2, hns2, hPm2, _, _, hv2, _, hd2⟩ := WinU6_eq h2
  have he1_1 := (Finset.mem_filter.mp h1).2.2.1
  have he2_1 := (Finset.mem_filter.mp h1).2.2.2
  have he1_2 := (Finset.mem_filter.mp h2).2.2.1
  have he2_2 := (Finset.mem_filter.mp h2).2.2.2
  unfold c1S at hs
  set s := (Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2
  rw [← hs] at hd2
  have ⟨hm, hv⟩ := mod_div_unique (by omega : 0 < 2 * s + 1) hd1 hd2 (by omega) (by omega)
  have hb := Pblk_inj_nonseam k r w₁.1 w₂.1 hns1 hns2 (by omega)
  rw [← hb] at hs he1_2
  exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)

/-! #### Block-injectivity for `U1..U6` (used for `card_WinC1u_bef`) -/

lemma card_WinC1u_bef (k r d y : ℕ) (_hk : 2 ≤ k) (hy : y < k) :
    ((WinC1u k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤ 6 * (k - y) := by
  have hpart : ((WinC1u k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤
      ((WinU1 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card +
      ((WinU2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card +
      ((WinU3 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card +
      ((WinU4 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card +
      ((WinU5 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card +
      ((WinU6 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card := by
    have hsub : (WinC1u k r d).filter (fun w => w.2.2.1 ≤ k - 1 - y) ⊆
        ((WinU1 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪
        ((WinU2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪
        ((WinU3 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪
        ((WinU4 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪
        ((WinU5 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪
        ((WinU6 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rcases hw with ⟨hwU, hle⟩
      have hneq : ¬ isEqualStep k r w := (Finset.mem_filter.mp hwU).2.2.2
      unfold isEqualStep at hneq
      simp only [Finset.mem_union, Finset.mem_filter, WinU1, WinU2, WinU3, WinU4, WinU5, WinU6]
      by_cases hL : Lblk k r w.1 % 2 = 0
      · by_cases he1 : (Lblk k r w.1 - w.2.1) % 2 = 0
        · by_cases he2 : w.2.2.2 % 2 = 0
          · left; left; left; left; left; exact ⟨⟨hwU, hL, he1, he2⟩, hle⟩
          · exfalso; apply hneq; left; exact ⟨hL, he1, by omega⟩
        · by_cases he2 : w.2.2.2 % 2 = 0
          · left; left; left; left; right; exact ⟨⟨hwU, hL, by omega, he2⟩, hle⟩
          · left; left; left; right; exact ⟨⟨hwU, hL, by omega, by omega⟩, hle⟩
      · have hL1 : Lblk k r w.1 % 2 = 1 := by omega
        by_cases he1 : (Lblk k r w.1 - w.2.1) % 2 = 0
        · by_cases he2 : w.2.2.2 % 2 = 0
          · left; left; right; exact ⟨⟨hwU, hL1, he1, he2⟩, hle⟩
          · left; right; exact ⟨⟨hwU, hL1, he1, by omega⟩, hle⟩
        · by_cases he2 : w.2.2.2 % 2 = 0
          · right; exact ⟨⟨hwU, hL1, by omega, he2⟩, hle⟩
          · exfalso; apply hneq; right; exact ⟨hL1, by omega, by omega⟩
    have hc := Finset.card_le_card hsub
    have := Finset.card_union_le (((WinU1 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪ ((WinU2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪ ((WinU3 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪ ((WinU4 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪ ((WinU5 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y)) ((WinU6 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y)
    have := Finset.card_union_le (((WinU1 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪ ((WinU2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪ ((WinU3 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪ ((WinU4 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y)) ((WinU5 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y)
    have := Finset.card_union_le (((WinU1 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪ ((WinU2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪ ((WinU3 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y)) ((WinU4 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y)
    have := Finset.card_union_le (((WinU1 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪ ((WinU2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y)) ((WinU3 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y)
    have := Finset.card_union_le ((WinU1 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ((WinU2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y)
    omega
  have h1 : ((WinU1 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤ k - y := by
    calc _ ≤ (Finset.range (k - y)).card := by
          apply Finset.card_le_card_of_injOn (fun w => w.1)
          · intro w hw; rw [Finset.mem_coe] at hw ⊢; rw [Finset.mem_filter] at hw
            have hn := (WinU1_eq hw.1).2.1; dsimp only; rw [Finset.mem_range]; omega
          · intro w₁ h1 w₂ h2 hb; dsimp only at hb
            rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            obtain ⟨hw1, hn1, _, _, hPb1, _, _, _, hv1L, hd1⟩ := WinU1_eq h1.1
            obtain ⟨hw2, hn2, _, _, _, _, _, _, hv2L, hd2⟩ := WinU1_eq h2.1
            have he1_1 := (Finset.mem_filter.mp h1.1).2.2.1; have he2_1 := (Finset.mem_filter.mp h1.1).2.2.2
            have he1_2 := (Finset.mem_filter.mp h2.1).2.2.1; have he2_2 := (Finset.mem_filter.mp h2.1).2.2.2
            have hLk := Lblk_le_k k r w₁.1
            rw [← hb] at hd2 hv2L he1_2
            have ⟨hs, hv⟩ := mod_div_unique (by omega : 0 < Pblk k r w₁.1) hd1 hd2 (by omega) (by omega)
            exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)
      _ = k - y := Finset.card_range _
  have h2 : ((WinU2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤ k - y := by
    calc _ ≤ (Finset.range (k - y)).card := by
          apply Finset.card_le_card_of_injOn (fun w => w.1)
          · intro w hw; rw [Finset.mem_coe] at hw ⊢; rw [Finset.mem_filter] at hw
            have hn := (WinU2_eq hw.1).2.1; dsimp only; rw [Finset.mem_range]; omega
          · intro w₁ h1 w₂ h2 hb; dsimp only at hb
            rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            obtain ⟨hw1, hn1, _, hPm1, hPb1, _, _, hv1L, hd1⟩ := WinU2_eq h1.1
            obtain ⟨hw2, hn2, _, _, _, _, _, hv2L, hd2⟩ := WinU2_eq h2.1
            have he1_1 := (Finset.mem_filter.mp h1.1).2.2.1; have he2_1 := (Finset.mem_filter.mp h1.1).2.2.2
            have he1_2 := (Finset.mem_filter.mp h2.1).2.2.1; have he2_2 := (Finset.mem_filter.mp h2.1).2.2.2
            have hLk := Lblk_le_k k r w₁.1
            rw [← hb] at hd2 hv2L he1_2
            set m := (Pblk k r w₁.1 - 1) / 2
            have hm_pos : 0 < 2 * m := by omega
            have hd1' : d - m = ((Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2) * (2 * m) + 2 * (w₁.2.2.2 / 2) := by
              have : m * (2 * ((Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2) + 1) =
                  ((Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2) * (2 * m) + m := by ring
              omega
            have hd2' : d - m = ((Lblk k r w₁.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2) * (2 * m) + 2 * (w₂.2.2.2 / 2) := by
              have : m * (2 * ((Lblk k r w₁.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2) + 1) =
                  ((Lblk k r w₁.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2) * (2 * m) + m := by ring
              omega
            have ⟨hs, hv⟩ := mod_div_unique hm_pos hd1' hd2' (by omega) (by omega)
            exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)
      _ = k - y := Finset.card_range _
  have h3 : ((WinU3 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤ k - y := by
    calc _ ≤ (Finset.range (k - y)).card := by
          apply Finset.card_le_card_of_injOn (fun w => w.1)
          · intro w hw; rw [Finset.mem_coe] at hw ⊢; rw [Finset.mem_filter] at hw
            have hn := (WinU3_eq hw.1).2.1; dsimp only; rw [Finset.mem_range]; omega
          · intro w₁ h1 w₂ h2 hb; dsimp only at hb
            rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            obtain ⟨hw1, hn1, _, hPm1, hPb1, _, hv1L, hd1⟩ := WinU3_eq h1.1
            obtain ⟨hw2, hn2, _, _, _, _, hv2L, hd2⟩ := WinU3_eq h2.1
            have he1_1 := (Finset.mem_filter.mp h1.1).2.2.1; have he2_1 := (Finset.mem_filter.mp h1.1).2.2.2
            have he1_2 := (Finset.mem_filter.mp h2.1).2.2.1; have he2_2 := (Finset.mem_filter.mp h2.1).2.2.2
            have hLk := Lblk_le_k k r w₁.1
            rw [← hb] at hd2 hv2L he1_2
            set m := (Pblk k r w₁.1 - 1) / 2
            have hm_pos : 0 < 2 * m := by omega
            have hd1' : d - Mblk k r w₁.1 - m =
                ((Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2) * (2 * m) + w₁.2.2.2 / 2 := by
              have : m * (2 * ((Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2) + 1) =
                  ((Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2) * (2 * m) + m := by ring
              omega
            have hd2' : d - Mblk k r w₁.1 - m =
                ((Lblk k r w₁.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2) * (2 * m) + w₂.2.2.2 / 2 := by
              have : m * (2 * ((Lblk k r w₁.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2) + 1) =
                  ((Lblk k r w₁.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2) * (2 * m) + m := by ring
              omega
            have ⟨hs, hv⟩ := mod_div_unique hm_pos hd1' hd2' (by omega) (by omega)
            exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)
      _ = k - y := Finset.card_range _
  have h4 : ((WinU4 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤ k - y := by
    calc _ ≤ (Finset.range (k - y)).card := by
          apply Finset.card_le_card_of_injOn (fun w => w.1)
          · intro w hw; rw [Finset.mem_coe] at hw ⊢; rw [Finset.mem_filter] at hw
            have hn := (WinU4_eq hw.1).2.1; dsimp only; rw [Finset.mem_range]; omega
          · intro w₁ h1 w₂ h2 hb; dsimp only at hb
            rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            obtain ⟨hw1, hn1, _, _, hPb1, _, _, _, hv1L, _, hd1⟩ := WinU4_eq h1.1
            obtain ⟨hw2, hn2, _, _, _, _, _, _, hv2L, _, hd2⟩ := WinU4_eq h2.1
            have he1_1 := (Finset.mem_filter.mp h1.1).2.2.1; have he2_1 := (Finset.mem_filter.mp h1.1).2.2.2
            have he1_2 := (Finset.mem_filter.mp h2.1).2.2.1; have he2_2 := (Finset.mem_filter.mp h2.1).2.2.2
            have hLk := Lblk_le_k k r w₁.1
            rw [← hb] at hd2 hv2L he1_2
            have ⟨hs, hv2⟩ := mod_div_unique (by omega : 0 < Pblk k r w₁.1 - 1) hd1 hd2 (by omega) (by omega)
            exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)
      _ = k - y := Finset.card_range _
  have h5 : ((WinU5 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤ k - y := by
    calc _ ≤ (Finset.range (k - y)).card := by
          apply Finset.card_le_card_of_injOn (fun w => w.1)
          · intro w hw; rw [Finset.mem_coe] at hw ⊢; rw [Finset.mem_filter] at hw
            have hn := (WinU5_eq hw.1).2.1; dsimp only; rw [Finset.mem_range]; omega
          · intro w₁ h1 w₂ h2 hb; dsimp only at hb
            rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            obtain ⟨hw1, hn1, _, _, hPb1, _, _, hv1L, hd1⟩ := WinU5_eq h1.1
            obtain ⟨hw2, hn2, _, _, _, _, _, hv2L, hd2⟩ := WinU5_eq h2.1
            have he1_1 := (Finset.mem_filter.mp h1.1).2.2.1; have he2_1 := (Finset.mem_filter.mp h1.1).2.2.2
            have he1_2 := (Finset.mem_filter.mp h2.1).2.2.1; have he2_2 := (Finset.mem_filter.mp h2.1).2.2.2
            have hLk := Lblk_le_k k r w₁.1
            rw [← hb] at hd2 hv2L he1_2
            have hd1' : d - Mblk k r w₁.1 =
                ((Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2) * (Pblk k r w₁.1 - 1) + w₁.2.2.2 / 2 := by omega
            have hd2' : d - Mblk k r w₁.1 =
                ((Lblk k r w₁.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2) * (Pblk k r w₁.1 - 1) + w₂.2.2.2 / 2 := by omega
            have ⟨hs, hv⟩ := mod_div_unique (by omega : 0 < Pblk k r w₁.1 - 1) hd1' hd2' (by omega) (by omega)
            exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)
      _ = k - y := Finset.card_range _
  have h6 : ((WinU6 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤ k - y := by
    calc _ ≤ (Finset.range (k - y)).card := by
          apply Finset.card_le_card_of_injOn (fun w => w.1)
          · intro w hw; rw [Finset.mem_coe] at hw ⊢; rw [Finset.mem_filter] at hw
            have hn := (WinU6_eq hw.1).2.1; dsimp only; rw [Finset.mem_range]; omega
          · intro w₁ h1 w₂ h2 hb; dsimp only at hb
            rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            obtain ⟨hw1, hn1, _, hPm1, hPb1, _, _, hv1L, hd1⟩ := WinU6_eq h1.1
            obtain ⟨hw2, hn2, _, _, _, _, _, hv2L, hd2⟩ := WinU6_eq h2.1
            have he1_1 := (Finset.mem_filter.mp h1.1).2.2.1; have he2_1 := (Finset.mem_filter.mp h1.1).2.2.2
            have he1_2 := (Finset.mem_filter.mp h2.1).2.2.1; have he2_2 := (Finset.mem_filter.mp h2.1).2.2.2
            have hLk := Lblk_le_k k r w₁.1
            rw [← hb] at hd2 hv2L he1_2
            set m := Pblk k r w₁.1 / 2
            have hm_pos : 0 < 2 * m := by omega
            have hd1' : d - m = ((Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2) * (2 * m) + w₁.2.2.2 / 2 := by
              have : m * (2 * ((Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2) + 1) =
                  ((Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2) * (2 * m) + m := by ring
              omega
            have hd2' : d - m = ((Lblk k r w₁.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2) * (2 * m) + w₂.2.2.2 / 2 := by
              have : m * (2 * ((Lblk k r w₁.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2) + 1) =
                  ((Lblk k r w₁.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2) * (2 * m) + m := by ring
              omega
            have ⟨hs, hv⟩ := mod_div_unique hm_pos hd1' hd2' (by omega) (by omega)
            exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)
      _ = k - y := Finset.card_range _
  omega

/-! #### `WinU1..WinU6` Interval Bounds (`R1b`, `R2`, `R3`, and General) -/

lemma card_WinU1_Ioc (k r d : ℕ) :
    (WinU1 k r d).card ≤ (Finset.Ioc (max 1 (d / (2 * k + 1))) (d / (k + 2))).card := by
  apply Finset.card_le_card_of_injOn (c1S k r)
  · intro w hw; rw [Finset.mem_coe] at hw ⊢
    obtain ⟨_, _, _, _, hPb1, hPb2, hu, hv, _, hd⟩ := WinU1_eq hw
    unfold c1S; rw [Finset.mem_Ioc]
    constructor
    · rw [max_lt_iff]
      refine ⟨by omega, ?_⟩
      by_contra hle; push Not at hle
      have : ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (2 * k + 1) ≤ d :=
        (Nat.le_div_iff_mul_le (by omega)).mp hle
      nlinarith
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  · intro w₁ h1 w₂ h2 hs; rw [Finset.mem_coe] at h1 h2
    exact WinU1_s_inj h1 h2 hs

lemma card_WinU2_Ioc (k r d : ℕ) (hk : 2 ≤ k) :
    (WinU2 k r d).card ≤
      (Finset.Ioc ((d - k) / (2 * k)) ((2 * d - k - 1) / (2 * k + 2))).card := by
  apply Finset.card_le_card_of_injOn (c1S k r)
  · intro w hw; rw [Finset.mem_coe] at hw ⊢
    obtain ⟨_, _, _, hPm, hPb1, hPb2, hv, _, hd⟩ := WinU2_eq hw
    set s := (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2
    set m := (Pblk k r w.1 - 1) / 2
    change d = m * (2 * s + 1) + 2 * (w.2.2.2 / 2) at hd
    have hm1 : k + 1 ≤ 2 * m := by omega
    have hm2 : m + 1 ≤ k := by omega
    have hv_le : w.2.2.2 / 2 ≤ s := by omega
    unfold c1S; rw [Finset.mem_Ioc]
    constructor
    · by_contra hle; push Not at hle
      have hdiv : s * (2 * k) ≤ d - k := (Nat.le_div_iff_mul_le (by omega)).mp hle
      have hs2k : 2 * k ≤ s * (2 * k) := Nat.le_mul_of_pos_left _ (by omega)
      have h1 : m * (2 * s + 1) + (2 * s + 1) ≤ k * (2 * s + 1) := by
        have : m * (2 * s + 1) + (2 * s + 1) = (m + 1) * (2 * s + 1) := by ring
        rw [this]; exact Nat.mul_le_mul_right _ hm2
      have h2 : k * (2 * s + 1) = s * (2 * k) + k := by ring
      omega
    · apply (Nat.le_div_iff_mul_le (by omega)).mpr
      change s * (2 * k + 2) ≤ 2 * d - k - 1
      have h2d : s * (2 * k + 2) + (k + 1) ≤ 2 * d := by nlinarith only [hd, hm1, hv]
      omega
  · intro w₁ h1 w₂ h2 hs; rw [Finset.mem_coe] at h1 h2
    exact WinU2_s_inj h1 h2 hs

lemma card_WinU3_s0 (k r d : ℕ) :
    ((WinU3 k r d).filter fun w => c1S k r w = 0).card ≤
      if d ≤ 2 * k then 2 else 0 := by
  split_ifs with hle
  · calc ((WinU3 k r d).filter fun w => c1S k r w = 0).card
        ≤ (Finset.range 2).card := by
          apply Finset.card_le_card_of_injOn (fun w => Mblk k r w.1 - k)
          · intro w hw; rw [Finset.mem_coe] at hw ⊢
            have hM := Mblk_bounds k r w.1; dsimp only; rw [Finset.mem_range]; omega
          · intro w₁ h1 w₂ h2 hMeq; dsimp only at hMeq
            rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            obtain ⟨hw1, hn1, hns1, hPm1, _, _, _, hd1⟩ := WinU3_eq h1.1
            obtain ⟨hw2, hn2, hns2, hPm2, _, _, _, hd2⟩ := WinU3_eq h2.1
            have he1_1 := (Finset.mem_filter.mp h1.1).2.2.1; have he2_1 := (Finset.mem_filter.mp h1.1).2.2.2
            have he1_2 := (Finset.mem_filter.mp h2.1).2.2.1; have he2_2 := (Finset.mem_filter.mp h2.1).2.2.2
            have hM1 := Mblk_bounds k r w₁.1; have hM2 := Mblk_bounds k r w₂.1
            have hs1 : (Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2 = 0 := h1.2
            have hs2 : (Lblk k r w₂.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2 = 0 := h2.2
            rw [hs1] at hd1; rw [hs2] at hd2
            have hM : Mblk k r w₁.1 = Mblk k r w₂.1 := by omega
            have hP : Pblk k r w₁.1 = Pblk k r w₂.1 := by omega
            have hb := Pblk_inj_nonseam k r w₁.1 w₂.1 hns1 hns2 hP
            rw [← hb] at hs2 he1_2
            exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)
      _ = 2 := Finset.card_range 2
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hs0
    obtain ⟨_, _, _, hPm, _, hPb2, _, hd⟩ := WinU3_eq hw
    have hM := Mblk_bounds k r w.1
    have hs : (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2 = 0 := hs0
    rw [hs] at hd
    omega

lemma card_WinU3_pos (k r d : ℕ) (hk : 2 ≤ k) :
    ((WinU3 k r d).filter fun w => 1 ≤ c1S k r w).card ≤
      (Finset.Ioc ((d - 2 * k - 1) / (2 * k)) ((2 * d - 3 * k - 1) / (2 * k + 2))).card := by
  apply Finset.card_le_card_of_injOn (c1S k r)
  · intro w hw; rw [Finset.mem_coe, Finset.mem_filter] at hw
    rw [Finset.mem_coe]
    obtain ⟨_, _, _, hPm, hPb1, hPb2, _, hd⟩ := WinU3_eq hw.1
    have hM := Mblk_bounds k r w.1
    set s := (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2
    set m := (Pblk k r w.1 - 1) / 2
    change d = m * (2 * s + 1) + w.2.2.2 / 2 + Mblk k r w.1 at hd
    have hm1 : k + 1 ≤ 2 * m := by omega
    have hm2 : m + 1 ≤ k := by omega
    have hv_le : w.2.2.2 / 2 ≤ s := by omega
    have hs1 : 1 ≤ s := hw.2
    unfold c1S; rw [Finset.mem_Ioc]
    constructor
    · by_contra hle; push Not at hle
      have hdiv : s * (2 * k) ≤ d - 2 * k - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hle
      have hs2k : 2 * k ≤ s * (2 * k) := Nat.le_mul_of_pos_left _ (by omega)
      have h1 : m * (2 * s + 1) + (2 * s + 1) ≤ k * (2 * s + 1) := by
        have : m * (2 * s + 1) + (2 * s + 1) = (m + 1) * (2 * s + 1) := by ring
        rw [this]; exact Nat.mul_le_mul_right _ hm2
      have h2 : k * (2 * s + 1) = s * (2 * k) + k := by ring
      omega
    · apply (Nat.le_div_iff_mul_le (by omega)).mpr
      change s * (2 * k + 2) ≤ 2 * d - 3 * k - 1
      have h1 : (2 * s + 1) * (k + 1) ≤ (2 * s + 1) * (2 * m) := Nat.mul_le_mul_left _ hm1
      have h2 : (2 * s + 1) * (2 * m) = 2 * (m * (2 * s + 1)) := by ring
      have h3 : (2 * s + 1) * (k + 1) = s * (2 * k + 2) + k + 1 := by ring
      omega
  · intro w₁ h1 w₂ h2 hs; rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
    exact WinU3_s_inj h1.1 h2.1 h1.2 hs

lemma card_WinU3_le (k r d : ℕ) (hk : 2 ≤ k) :
    (WinU3 k r d).card ≤
      (if d ≤ 2 * k then 2 else 0) +
      (Finset.Ioc ((d - 2 * k - 1) / (2 * k)) ((2 * d - 3 * k - 1) / (2 * k + 2))).card := by
  have hsp : (WinU3 k r d).card =
      ((WinU3 k r d).filter fun w => c1S k r w = 0).card +
      ((WinU3 k r d).filter fun w => ¬ c1S k r w = 0).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have heq : ((WinU3 k r d).filter fun w => ¬ c1S k r w = 0) =
      ((WinU3 k r d).filter fun w => 1 ≤ c1S k r w) := by
    ext w; simp only [Finset.mem_filter]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
  rw [heq] at hsp
  have := card_WinU3_s0 k r d
  have := card_WinU3_pos k r d hk
  omega

lemma card_WinU4_Ioc (k r d : ℕ) :
    (WinU4 k r d).card ≤ (Finset.Ioc (max 1 (d / (2 * k + 1))) ((d - 2) / (k + 1))).card := by
  apply Finset.card_le_card_of_injOn (c1S k r)
  · intro w hw; rw [Finset.mem_coe] at hw ⊢
    obtain ⟨_, _, _, _, hPb1, hPb2, hu, hv, _, _, hd⟩ := WinU4_eq hw
    set s := (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2
    change d = s * (Pblk k r w.1 - 1) + 2 * (w.2.2.2 / 2) at hd
    have hP1 : k + 1 ≤ Pblk k r w.1 - 1 := by omega
    have hP2 : Pblk k r w.1 - 1 + 1 ≤ 2 * k := by omega
    have hv_lt : w.2.2.2 / 2 + 1 ≤ s := by omega
    unfold c1S; rw [Finset.mem_Ioc]
    constructor
    · rw [max_lt_iff]
      refine ⟨by omega, ?_⟩
      by_contra hle; push Not at hle
      have hdiv : s * (2 * k + 1) ≤ d := (Nat.le_div_iff_mul_le (by omega)).mp hle
      nlinarith only [hd, hdiv, hP2, hv_lt]
    · apply (Nat.le_div_iff_mul_le (by omega)).mpr
      change s * (k + 1) ≤ d - 2
      have h1 : s * (k + 1) + 2 ≤ d := by nlinarith only [hd, hP1, hv]
      omega
  · intro w₁ h1 w₂ h2 hs; rw [Finset.mem_coe] at h1 h2
    exact WinU4_s_inj h1 h2 hs

lemma card_WinU5_Ioc (k r d : ℕ) (hk : 2 ≤ k) :
    (WinU5 k r d).card ≤ (Finset.Ioc ((d - k - 1) / (2 * k)) ((d - k) / (k + 1))).card := by
  apply Finset.card_le_card_of_injOn (c1S k r)
  · intro w hw; rw [Finset.mem_coe] at hw ⊢
    obtain ⟨_, _, _, _, hPb1, hPb2, hu, _, hd⟩ := WinU5_eq hw
    have hM := Mblk_bounds k r w.1
    set s := (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2
    change d = s * (Pblk k r w.1 - 1) + w.2.2.2 / 2 + Mblk k r w.1 at hd
    have hP1 : k + 1 ≤ Pblk k r w.1 - 1 := by omega
    have hP2 : Pblk k r w.1 - 1 + 1 ≤ 2 * k := by omega
    have hv_lt : w.2.2.2 / 2 + 1 ≤ s := by omega
    unfold c1S; rw [Finset.mem_Ioc]
    constructor
    · by_contra hle; push Not at hle
      have hdiv : s * (2 * k) ≤ d - k - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hle
      have h1 : s * (Pblk k r w.1 - 1) + s ≤ s * (2 * k) := by
        have : s * (Pblk k r w.1 - 1) + s = s * (Pblk k r w.1 - 1 + 1) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ hP2
      omega
    · apply (Nat.le_div_iff_mul_le (by omega)).mpr
      change s * (k + 1) ≤ d - k
      have h1 : s * (k + 1) ≤ s * (Pblk k r w.1 - 1) := Nat.mul_le_mul_left _ hP1
      omega
  · intro w₁ h1 w₂ h2 hs; rw [Finset.mem_coe] at h1 h2
    exact WinU5_s_inj h1 h2 hs

lemma card_WinU6_Ioc (k r d : ℕ) :
    (WinU6 k r d).card ≤
      (Finset.Ioc ((d - k - 1) / (2 * k + 1)) ((2 * d - k - 4) / (2 * k + 4))).card := by
  apply Finset.card_le_card_of_injOn (c1S k r)
  · intro w hw; rw [Finset.mem_coe] at hw ⊢
    obtain ⟨_, _, _, hPm, hPb1, hPb2, hv, _, hd⟩ := WinU6_eq hw
    set s := (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2
    set m := Pblk k r w.1 / 2
    change d = m * (2 * s + 1) + w.2.2.2 / 2 at hd
    have hm1 : k + 2 ≤ 2 * m := by omega
    have hm2 : m ≤ k := by omega
    have hv_le : w.2.2.2 / 2 ≤ s := by omega
    unfold c1S; rw [Finset.mem_Ioc]
    constructor
    · by_contra hle; push Not at hle
      have hdiv : s * (2 * k + 1) ≤ d - k - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hle
      have h1 : m * (2 * s + 1) ≤ k * (2 * s + 1) := Nat.mul_le_mul_right _ hm2
      have h2 : k * (2 * s + 1) = s * (2 * k) + k := by ring
      have h3 : s * (2 * k + 1) = s * (2 * k) + s := by ring
      omega
    · apply (Nat.le_div_iff_mul_le (by omega)).mpr
      change s * (2 * k + 4) ≤ 2 * d - k - 4
      have h2d : s * (2 * k + 4) + k + 4 ≤ 2 * d := by nlinarith only [hd, hm1, hv]
      omega
  · intro w₁ h1 w₂ h2 hs; rw [Finset.mem_coe] at h1 h2
    exact WinU6_s_inj h1 h2 hs

lemma card_WinC1u_R1b (k r d : ℕ) (hk : 42 ≤ k) (hd2 : d ≤ 2 * k + 1) :
    (WinC1u k r d).card ≤ 8 := by
  have hp := card_WinC1u_le_sum k r d
  have h1 := card_WinU1_Ioc k r d; rw [Nat.card_Ioc] at h1
  have h2 := card_WinU2_Ioc k r d (by omega); rw [Nat.card_Ioc] at h2
  have h2' := le_trans h2 (Nat.sub_le _ _)
  have h3 := card_WinU3_le k r d (by omega); rw [Nat.card_Ioc] at h3
  have h4 := card_WinU4_Ioc k r d; rw [Nat.card_Ioc] at h4
  have h5 := card_WinU5_Ioc k r d (by omega); rw [Nat.card_Ioc] at h5
  have h5' := le_trans h5 (Nat.sub_le _ _)
  have h6 := card_WinU6_Ioc k r d; rw [Nat.card_Ioc] at h6
  have h6' := le_trans h6 (Nat.sub_le _ _)
  have hmax : 1 ≤ max 1 (d / (2 * k + 1)) := le_max_left _ _
  have h1' : (WinU1 k r d).card ≤ d / (k + 2) - 1 := le_trans h1 (Nat.sub_le_sub_left hmax _)
  have h4' : (WinU4 k r d).card ≤ (d - 2) / (k + 1) - 1 := le_trans h4 (Nat.sub_le_sub_left hmax _)
  have ha1 : d / (k + 2) ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha2 : (2 * d - k - 1) / (2 * k + 2) ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha3 : (2 * d - 3 * k - 1) / (2 * k + 2) = 0 := Nat.div_eq_of_lt (by omega)
  have ha4 : (d - 2) / (k + 1) ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha5 : (d - k) / (k + 1) ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha6 : (2 * d - k - 4) / (2 * k + 4) ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have h3' : (WinU3 k r d).card ≤ 2 := by
    have hsub := Nat.sub_le ((2 * d - 3 * k - 1) / (2 * k + 2)) ((d - 2 * k - 1) / (2 * k))
    split_ifs at h3 <;> omega
  omega

lemma card_WinC1u_R2 (k r d : ℕ) (hk : 42 ≤ k) (hd1 : 2 * k + 2 ≤ d) (hd2 : d ≤ 3 * k + 2) :
    (WinC1u k r d).card ≤ 14 := by
  have hp := card_WinC1u_le_sum k r d
  have h1 := card_WinU1_Ioc k r d; rw [Nat.card_Ioc] at h1
  have h2 := card_WinU2_Ioc k r d (by omega); rw [Nat.card_Ioc] at h2
  have h2' := le_trans h2 (Nat.sub_le _ _)
  have h3 := card_WinU3_le k r d (by omega); rw [Nat.card_Ioc] at h3
  have h4 := card_WinU4_Ioc k r d; rw [Nat.card_Ioc] at h4
  have h5 := card_WinU5_Ioc k r d (by omega); rw [Nat.card_Ioc] at h5
  have h5' := le_trans h5 (Nat.sub_le _ _)
  have h6 := card_WinU6_Ioc k r d; rw [Nat.card_Ioc] at h6
  have h6' := le_trans h6 (Nat.sub_le _ _)
  have hn3 : ¬ d ≤ 2 * k := by omega
  simp only [hn3, ↓reduceIte, Nat.zero_add] at h3
  have h3' := le_trans h3 (Nat.sub_le _ _)
  have hmax : 1 ≤ max 1 (d / (2 * k + 1)) := le_max_left _ _
  have h1' : (WinU1 k r d).card ≤ d / (k + 2) - 1 := le_trans h1 (Nat.sub_le_sub_left hmax _)
  have h4' : (WinU4 k r d).card ≤ (d - 2) / (k + 1) - 1 := le_trans h4 (Nat.sub_le_sub_left hmax _)
  have ha1 : d / (k + 2) ≤ 2 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha2 : (2 * d - k - 1) / (2 * k + 2) ≤ 2 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha3 : (2 * d - 3 * k - 1) / (2 * k + 2) ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha4 : (d - 2) / (k + 1) ≤ 2 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha5 : (d - k) / (k + 1) ≤ 2 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha6 : (2 * d - k - 4) / (2 * k + 4) ≤ 2 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  omega

lemma card_WinC1u_R3 (k r d : ℕ) (hk : 42 ≤ k) (hd1 : 3 * k + 3 ≤ d) (hd2 : d ≤ 4 * k + 3) :
    (WinC1u k r d).card ≤ 20 := by
  have hp := card_WinC1u_le_sum k r d
  have h1 := card_WinU1_Ioc k r d; rw [Nat.card_Ioc] at h1
  have h2 := card_WinU2_Ioc k r d (by omega); rw [Nat.card_Ioc] at h2
  have h2' := le_trans h2 (Nat.sub_le _ _)
  have h3 := card_WinU3_le k r d (by omega); rw [Nat.card_Ioc] at h3
  have h4 := card_WinU4_Ioc k r d; rw [Nat.card_Ioc] at h4
  have h5 := card_WinU5_Ioc k r d (by omega); rw [Nat.card_Ioc] at h5
  have h5' := le_trans h5 (Nat.sub_le _ _)
  have h6 := card_WinU6_Ioc k r d; rw [Nat.card_Ioc] at h6
  have h6' := le_trans h6 (Nat.sub_le _ _)
  have hn3 : ¬ d ≤ 2 * k := by omega
  simp only [hn3, ↓reduceIte, Nat.zero_add] at h3
  have h3' := le_trans h3 (Nat.sub_le _ _)
  have hmax : 1 ≤ max 1 (d / (2 * k + 1)) := le_max_left _ _
  have h1' : (WinU1 k r d).card ≤ d / (k + 2) - 1 := le_trans h1 (Nat.sub_le_sub_left hmax _)
  have h4' : (WinU4 k r d).card ≤ (d - 2) / (k + 1) - 1 := le_trans h4 (Nat.sub_le_sub_left hmax _)
  have ha1 : d / (k + 2) ≤ 3 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha2 : (2 * d - k - 1) / (2 * k + 2) ≤ 3 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha3 : (2 * d - 3 * k - 1) / (2 * k + 2) ≤ 2 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha4 : (d - 2) / (k + 1) ≤ 3 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha5 : (d - k) / (k + 1) ≤ 3 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have ha6 : (2 * d - k - 4) / (2 * k + 4) ≤ 3 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  omega

private lemma div_sub_div_le_half (k d q₁ c e : ℕ) (hk : 42 ≤ k)
    (hq1 : q₁ * (k + 1) ≤ d) (he : 1 ≤ e) (he2 : e ≤ 2 * k + 1) (hc : c ≤ 2 * k + 1) :
    q₁ - (d - c) / e ≤ d / (2 * k) + 2 := by
  set q₂ := (d - c) / e
  set q := d / (2 * k)
  by_contra hgt; push Not at hgt
  have hq_ge : q₂ + q + 3 ≤ q₁ := by
    have : q₂ + (q + 2) < q₁ := Nat.add_lt_of_lt_sub' hgt
    omega
  have h1 : d + 1 ≤ (q + 1) * (2 * k) := by
    have hlt : d < q * (2 * k) + 2 * k := Nat.lt_div_mul_add (a := d) (b := 2 * k) (by omega)
    nlinarith only [hlt]
  have h2 : d + 1 ≤ (q₂ + 2) * (2 * k + 1) := by
    have hlt : d - c < q₂ * e + e := Nat.lt_div_mul_add (a := d - c) (b := e) he
    have hmul : (q₂ + 1) * e ≤ (q₂ + 1) * (2 * k + 1) := Nat.mul_le_mul_left _ he2
    have hsub : d ≤ (d - c) + c := by omega
    nlinarith only [hlt, hmul, hsub, hc]
  have hmul1 : (d + 1) * (k + 1) * (2 * k + 1) ≤ (q + 1) * (2 * k) * (k + 1) * (2 * k + 1) := by
    have : (d + 1) * ((k + 1) * (2 * k + 1)) ≤ (q + 1) * (2 * k) * ((k + 1) * (2 * k + 1)) :=
      Nat.mul_le_mul_right _ h1
    nlinarith only [this]
  have hmul2 : (d + 1) * (k + 1) * (2 * k) ≤ (q₂ + 2) * (2 * k + 1) * (k + 1) * (2 * k) := by
    have : (d + 1) * ((k + 1) * (2 * k)) ≤ (q₂ + 2) * (2 * k + 1) * ((k + 1) * (2 * k)) :=
      Nat.mul_le_mul_right _ h2
    nlinarith only [this]
  have hsum : (d + 1) * (k + 1) * (4 * k + 1) ≤
      (q₂ + q + 3) * (k + 1) * (2 * k) * (2 * k + 1) := by nlinarith only [hmul1, hmul2]
  have hub : (q₂ + q + 3) * (k + 1) * (2 * k) * (2 * k + 1) ≤
      d * (2 * k) * (2 * k + 1) := by
    have hle : (q₂ + q + 3) * (k + 1) ≤ d := le_trans (Nat.mul_le_mul_right _ hq_ge) hq1
    have hle2 := Nat.mul_le_mul_right ((2 * k) * (2 * k + 1)) hle
    nlinarith only [hle2]
  have hcmp : d * (2 * k) * (2 * k + 1) < (d + 1) * (k + 1) * (4 * k + 1) := by
    have : d * (4 * k * k + 2 * k) ≤ d * (4 * k * k + 5 * k + 1) :=
      Nat.mul_le_mul_left d (by nlinarith only [hk])
    nlinarith only [this, hk]
  omega

lemma card_WinC1u_general (k r d : ℕ) (hk : 42 ≤ k) (hd1 : 4 * k + 4 ≤ d) :
    (WinC1u k r d).card ≤ 3 * (d / k) + 12 := by
  have hp := card_WinC1u_le_sum k r d
  have h1 := card_WinU1_Ioc k r d; rw [Nat.card_Ioc] at h1
  have h2 := card_WinU2_Ioc k r d (by omega); rw [Nat.card_Ioc] at h2
  have h3 := card_WinU3_le k r d (by omega); rw [Nat.card_Ioc] at h3
  have h4 := card_WinU4_Ioc k r d; rw [Nat.card_Ioc] at h4
  have h5 := card_WinU5_Ioc k r d (by omega); rw [Nat.card_Ioc] at h5
  have h6 := card_WinU6_Ioc k r d; rw [Nat.card_Ioc] at h6
  have hn3 : ¬ d ≤ 2 * k := by omega
  simp only [hn3, ↓reduceIte, Nat.zero_add] at h3
  have hmax : d / (2 * k + 1) ≤ max 1 (d / (2 * k + 1)) := le_max_right _ _
  have hb1 : d / (k + 2) - d / (2 * k + 1) ≤ d / (2 * k) + 2 := by
    have hq : (d / (k + 2)) * (k + 1) ≤ d := by
      have := Nat.div_mul_le_self d (k + 2); nlinarith only [this]
    simpa [Nat.sub_zero] using div_sub_div_le_half k d (d / (k + 2)) 0 (2 * k + 1) hk hq (by omega) (by omega) (by omega)
  have hb2 : (2 * d - k - 1) / (2 * k + 2) - (d - k) / (2 * k) ≤ d / (2 * k) + 2 := by
    have hq : ((2 * d - k - 1) / (2 * k + 2)) * (k + 1) ≤ d := by
      have hdiv := Nat.div_mul_le_self (2 * d - k - 1) (2 * k + 2)
      have hle : 2 * d - k - 1 ≤ 2 * d := by omega
      nlinarith only [hdiv, hle]
    exact div_sub_div_le_half k d _ k (2 * k) hk hq (by omega) (by omega) (by omega)
  have hb3 : (2 * d - 3 * k - 1) / (2 * k + 2) - (d - 2 * k - 1) / (2 * k) ≤ d / (2 * k) + 2 := by
    have hq : ((2 * d - 3 * k - 1) / (2 * k + 2)) * (k + 1) ≤ d := by
      have hdiv := Nat.div_mul_le_self (2 * d - 3 * k - 1) (2 * k + 2)
      have hle : 2 * d - 3 * k - 1 ≤ 2 * d := by omega
      nlinarith only [hdiv, hle]
    have heq : d - 2 * k - 1 = d - (2 * k + 1) := by omega
    rw [heq]
    exact div_sub_div_le_half k d _ (2 * k + 1) (2 * k) hk hq (by omega) (by omega) (by omega)
  have hb4 : (d - 2) / (k + 1) - d / (2 * k + 1) ≤ d / (2 * k) + 2 := by
    have hq : ((d - 2) / (k + 1)) * (k + 1) ≤ d := by
      have := Nat.div_mul_le_self (d - 2) (k + 1); omega
    simpa [Nat.sub_zero] using div_sub_div_le_half k d _ 0 (2 * k + 1) hk hq (by omega) (by omega) (by omega)
  have hb5 : (d - k) / (k + 1) - (d - k - 1) / (2 * k) ≤ d / (2 * k) + 2 := by
    have hq : ((d - k) / (k + 1)) * (k + 1) ≤ d := by
      have := Nat.div_mul_le_self (d - k) (k + 1); omega
    have heq : d - k - 1 = d - (k + 1) := by omega
    rw [heq]
    exact div_sub_div_le_half k d _ (k + 1) (2 * k) hk hq (by omega) (by omega) (by omega)
  have hb6 : (2 * d - k - 4) / (2 * k + 4) - (d - k - 1) / (2 * k + 1) ≤ d / (2 * k) + 2 := by
    have hq : ((2 * d - k - 4) / (2 * k + 4)) * (k + 1) ≤ d := by
      have hdiv := Nat.div_mul_le_self (2 * d - k - 4) (2 * k + 4)
      have hle : 2 * d - k - 4 ≤ 2 * d := by omega
      nlinarith only [hdiv, hle]
    have heq : d - k - 1 = d - (k + 1) := by omega
    rw [heq]
    exact div_sub_div_le_half k d _ (k + 1) (2 * k + 1) hk hq (by omega) (by omega) (by omega)
  have h2half : 2 * (d / (2 * k)) ≤ d / k := by
    have h1 : (2 * (d / (2 * k))) * k ≤ d := by
      have := Nat.div_mul_le_self d (2 * k); nlinarith only [this]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  omega

/-! #### Group 5 (`WinC1e`): Equal-Step Fiber Counting & Bounds -/

lemma WinE2_b_unique {k r d s : ℕ} (hs : 1 ≤ s) {w₁ w₂ : ℕ × ℕ × ℕ × ℕ}
    (h1 : w₁ ∈ WinE2 k r d) (h2 : w₂ ∈ WinE2 k r d)
    (hs1 : c1S k r w₁ = s) (hs2 : c1S k r w₂ = s) : w₁.1 = w₂.1 := by
  obtain ⟨_, _, hns1, hPo1, _, _, _, _, hd1⟩ := WinE2_eq h1
  obtain ⟨_, _, hns2, hPo2, _, _, _, _, hd2⟩ := WinE2_eq h2
  have hM1 := Mblk_bounds k r w₁.1
  have hM2 := Mblk_bounds k r w₂.1
  unfold c1S at hs1 hs2
  rw [hs1] at hd1; rw [hs2] at hd2
  have hP : Pblk k r w₁.1 = Pblk k r w₂.1 := by
    by_cases hs_one : s = 1
    · subst hs_one; omega
    · have hs2' : 2 ≤ s := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : s * (Pblk k r w₁.1 + 1) ≤ s * Pblk k r w₂.1 := Nat.mul_le_mul_left s hlt
        nlinarith
      · have : s * (Pblk k r w₂.1 + 1) ≤ s * Pblk k r w₁.1 := Nat.mul_le_mul_left s hgt
        nlinarith
  exact Pblk_inj_nonseam k r w₁.1 w₂.1 hns1 hns2 hP

lemma card_WinE2_fiber (k r d s : ℕ) (hs : 1 ≤ s) :
    ((WinE2 k r d).filter fun w => c1S k r w = s).card ≤ min s (k / 2) := by
  calc ((WinE2 k r d).filter fun w => c1S k r w = s).card
      ≤ (Finset.Icc 1 (min s (k / 2))).card := by
        apply Finset.card_le_card_of_injOn (fun w => (Lblk k r w.1 - w.2.1) / 2)
        · intro w hw; rw [Finset.mem_coe, Finset.mem_filter] at hw
          rw [Finset.mem_coe, Finset.mem_Icc]
          obtain ⟨_, _, _, _, _, _, hu1, huL, _⟩ := WinE2_eq hw.1
          have hLk := Lblk_le_k k r w.1
          have hhs := hw.2; unfold c1S at hhs
          dsimp only; omega
        · intro w₁ h1 w₂ h2 hu; dsimp only at hu
          rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
          have hb := WinE2_b_unique hs h1.1 h2.1 h1.2 h2.2
          obtain ⟨hw1, hn1, _, _, _, _, _, _, _⟩ := WinE2_eq h1.1
          obtain ⟨hw2, hn2, _, _, _, _, _, _, _⟩ := WinE2_eq h2.1
          have he1_1 := (Finset.mem_filter.mp h1.1).2.2.1; have he2_1 := (Finset.mem_filter.mp h1.1).2.2.2
          have he1_2 := (Finset.mem_filter.mp h2.1).2.2.1; have he2_2 := (Finset.mem_filter.mp h2.1).2.2.2
          have hs1 := h1.2; have hs2 := h2.2; unfold c1S at hs1 hs2
          rw [← hb] at hs2 he1_2 hu
          exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)
    _ = min s (k / 2) := by rw [Nat.card_Icc]; omega

lemma WinE8_b_unique {k r d s : ℕ} (hs : 1 ≤ s) {w₁ w₂ : ℕ × ℕ × ℕ × ℕ}
    (h1 : w₁ ∈ WinE8 k r d) (h2 : w₂ ∈ WinE8 k r d)
    (hs1 : c1S k r w₁ = s) (hs2 : c1S k r w₂ = s) : w₁.1 = w₂.1 := by
  obtain ⟨_, _, hns1, hPm1, _, _, _, hd1, _⟩ := WinE8_eq h1
  obtain ⟨_, _, hns2, hPm2, _, _, _, hd2, _⟩ := WinE8_eq h2
  have hM1 := Mblk_bounds k r w₁.1
  have hM2 := Mblk_bounds k r w₂.1
  unfold c1S at hs1 hs2
  rw [hs1] at hd1; rw [hs2] at hd2
  have hm_eq : Pblk k r w₁.1 / 2 = Pblk k r w₂.1 / 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 * s + 1) * (Pblk k r w₁.1 / 2 + 1) ≤ (2 * s + 1) * (Pblk k r w₂.1 / 2) :=
        Nat.mul_le_mul_left _ hlt
      nlinarith
    · have : (2 * s + 1) * (Pblk k r w₂.1 / 2 + 1) ≤ (2 * s + 1) * (Pblk k r w₁.1 / 2) :=
        Nat.mul_le_mul_left _ hgt
      nlinarith
  exact Pblk_inj_nonseam k r w₁.1 w₂.1 hns1 hns2 (by omega)

lemma card_WinE8_fiber (k r d s : ℕ) (hs : 1 ≤ s) :
    ((WinE8 k r d).filter fun w => c1S k r w = s).card ≤ min (s + 1) ((k + 1) / 2) := by
  calc ((WinE8 k r d).filter fun w => c1S k r w = s).card
      ≤ (Finset.range (min (s + 1) ((k + 1) / 2))).card := by
        apply Finset.card_le_card_of_injOn (fun w => (Lblk k r w.1 - w.2.1) / 2)
        · intro w hw; rw [Finset.mem_coe, Finset.mem_filter] at hw
          rw [Finset.mem_coe, Finset.mem_range]
          obtain ⟨_, _, _, _, _, _, huL, _, _⟩ := WinE8_eq hw.1
          have hLk := Lblk_le_k k r w.1
          have hhs := hw.2; unfold c1S at hhs
          dsimp only; omega
        · intro w₁ h1 w₂ h2 hu; dsimp only at hu
          rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
          have hb := WinE8_b_unique hs h1.1 h2.1 h1.2 h2.2
          obtain ⟨hw1, hn1, _, _, _, _, _, _, _⟩ := WinE8_eq h1.1
          obtain ⟨hw2, hn2, _, _, _, _, _, _, _⟩ := WinE8_eq h2.1
          have he1_1 := (Finset.mem_filter.mp h1.1).2.2.1; have he2_1 := (Finset.mem_filter.mp h1.1).2.2.2
          have he1_2 := (Finset.mem_filter.mp h2.1).2.2.1; have he2_2 := (Finset.mem_filter.mp h2.1).2.2.2
          have hs1 := h1.2; have hs2 := h2.2; unfold c1S at hs1 hs2
          rw [← hb] at hs2 he1_2 hu
          exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)
    _ = min (s + 1) ((k + 1) / 2) := Finset.card_range _

lemma card_WinE8_s0 (k r d : ℕ) :
    ((WinE8 k r d).filter fun w => c1S k r w = 0).card ≤
      if d ≤ 2 * k + 1 then 2 else 0 := by
  split_ifs with hle
  · calc ((WinE8 k r d).filter fun w => c1S k r w = 0).card
        ≤ (Finset.range 2).card := by
          apply Finset.card_le_card_of_injOn (fun w => Mblk k r w.1 - k)
          · intro w hw; rw [Finset.mem_coe] at hw ⊢
            have hM := Mblk_bounds k r w.1; dsimp only; rw [Finset.mem_range]; omega
          · intro w₁ h1 w₂ h2 hMeq; dsimp only at hMeq
            rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            obtain ⟨hw1, hn1, hns1, hPm1, _, _, _, hd1, _⟩ := WinE8_eq h1.1
            obtain ⟨hw2, hn2, hns2, hPm2, _, _, _, hd2, _⟩ := WinE8_eq h2.1
            have he1_1 := (Finset.mem_filter.mp h1.1).2.2.1; have he2_1 := (Finset.mem_filter.mp h1.1).2.2.2
            have he1_2 := (Finset.mem_filter.mp h2.1).2.2.1; have he2_2 := (Finset.mem_filter.mp h2.1).2.2.2
            have hM1 := Mblk_bounds k r w₁.1; have hM2 := Mblk_bounds k r w₂.1
            have hs1 : (Lblk k r w₁.1 - w₁.2.1) / 2 + w₁.2.2.2 / 2 = 0 := h1.2
            have hs2 : (Lblk k r w₂.1 - w₂.2.1) / 2 + w₂.2.2.2 / 2 = 0 := h2.2
            rw [hs1] at hd1; rw [hs2] at hd2
            have hM : Mblk k r w₁.1 = Mblk k r w₂.1 := by omega
            have hP : Pblk k r w₁.1 = Pblk k r w₂.1 := by omega
            have hb := Pblk_inj_nonseam k r w₁.1 w₂.1 hns1 hns2 hP
            rw [← hb] at hs2 he1_2
            exact c1_window_eq_of_params hw1 hw2 hn1 hn2 hb (by omega) (by omega)
      _ = 2 := Finset.card_range 2
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hs0
    obtain ⟨_, _, _, hPm, _, hPb2, _, hd, _⟩ := WinE8_eq hw
    have hM := Mblk_bounds k r w.1
    have hs : (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2 = 0 := hs0
    rw [hs] at hd
    omega

lemma card_WinC1e_R1b (k r d : ℕ) (_hk : 42 ≤ k) (hd2 : d ≤ 2 * k + 1) :
    (WinC1e k r d).card ≤ 2 := by
  have hp := card_WinC1e_le_sum k r d
  have hE2 : (WinE2 k r d).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨_, _, _, _, hPb1, _, hu1, _, hd⟩ := WinE2_eq hw
    have hM := Mblk_bounds k r w.1
    have hs1 : 1 ≤ (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2 := by omega
    have hmul : 1 * (k + 2) ≤ ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * Pblk k r w.1 :=
      Nat.mul_le_mul hs1 hPb1
    omega
  have hE8 : (WinE8 k r d).card ≤ 2 := by
    have hsub : WinE8 k r d ⊆ (WinE8 k r d).filter fun w => c1S k r w = 0 := by
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨hw, ?_⟩
      obtain ⟨_, _, _, hPm, hPb1, _, _, hd, _⟩ := WinE8_eq hw
      have hM := Mblk_bounds k r w.1
      unfold c1S
      by_contra hne
      have hs1 : 1 ≤ (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2 := by omega
      have hmul : 3 * (Pblk k r w.1 / 2) ≤ (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * (Pblk k r w.1 / 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h0 := card_WinE8_s0 k r d
    simp only [hd2, ↓reduceIte] at h0
    exact le_trans (Finset.card_le_card hsub) h0
  omega

lemma card_WinE2_sum_Ioc (k r d S₀ S₁ : ℕ)
    (hmem : ∀ w ∈ WinE2 k r d, c1S k r w ∈ Finset.Ioc S₀ S₁) :
    (WinE2 k r d).card ≤ ∑ s ∈ Finset.Ioc S₀ S₁, min s (k / 2) := by
  have hsub : WinE2 k r d ⊆ (Finset.Ioc S₀ S₁).biUnion
      (fun s => (WinE2 k r d).filter fun w => c1S k r w = s) := by
    intro w hw; rw [Finset.mem_biUnion]
    exact ⟨c1S k r w, hmem w hw, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
  calc (WinE2 k r d).card
      ≤ ((Finset.Ioc S₀ S₁).biUnion fun s => (WinE2 k r d).filter fun w => c1S k r w = s).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Finset.Ioc S₀ S₁, ((WinE2 k r d).filter fun w => c1S k r w = s).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ s ∈ Finset.Ioc S₀ S₁, min s (k / 2) := by
        apply Finset.sum_le_sum
        intro s hs; rw [Finset.mem_Ioc] at hs
        exact card_WinE2_fiber k r d s (by omega)

lemma card_WinE8_sum_Icc (k r d S₀ S₁ : ℕ) (hS0 : 1 ≤ S₀)
    (hmem : ∀ w ∈ WinE8 k r d, c1S k r w ∈ Finset.Icc S₀ S₁) :
    (WinE8 k r d).card ≤ ∑ s ∈ Finset.Icc S₀ S₁, min (s + 1) ((k + 1) / 2) := by
  have hsub : WinE8 k r d ⊆ (Finset.Icc S₀ S₁).biUnion
      (fun s => (WinE8 k r d).filter fun w => c1S k r w = s) := by
    intro w hw; rw [Finset.mem_biUnion]
    exact ⟨c1S k r w, hmem w hw, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
  calc (WinE8 k r d).card
      ≤ ((Finset.Icc S₀ S₁).biUnion fun s => (WinE8 k r d).filter fun w => c1S k r w = s).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Finset.Icc S₀ S₁, ((WinE8 k r d).filter fun w => c1S k r w = s).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ s ∈ Finset.Icc S₀ S₁, min (s + 1) ((k + 1) / 2) := by
        apply Finset.sum_le_sum
        intro s hs; rw [Finset.mem_Icc] at hs
        exact card_WinE8_fiber k r d s (by omega)

lemma card_WinC1e_R2 (k r d : ℕ) (hk : 42 ≤ k) (hd1 : 2 * k + 2 ≤ d) (hd2 : d ≤ 3 * k + 2) :
    (WinC1e k r d).card ≤ 4 := by
  have hp := card_WinC1e_le_sum k r d
  have hE2 : (WinE2 k r d).card ≤ ∑ s ∈ Finset.Ioc 0 1, min s (k / 2) := by
    apply card_WinE2_sum_Ioc
    intro w hw; rw [Finset.mem_Ioc]
    obtain ⟨_, _, _, _, hPb1, _, hu1, _, hd⟩ := WinE2_eq hw
    have hM := Mblk_bounds k r w.1
    unfold c1S; refine ⟨by omega, ?_⟩; nlinarith
  have hE8 : (WinE8 k r d).card ≤ ∑ s ∈ Finset.Icc 1 1, min (s + 1) ((k + 1) / 2) := by
    apply card_WinE8_sum_Icc k r d 1 1 (by omega)
    intro w hw; rw [Finset.mem_Icc]
    obtain ⟨_, _, _, hPm, hPb1, hPb2, _, hd, _⟩ := WinE8_eq hw
    have hM := Mblk_bounds k r w.1
    unfold c1S; constructor <;> nlinarith
  have hIoc1 : Finset.Ioc 0 1 = {1} := by decide
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  rw [hIoc1, Finset.sum_singleton] at hE2
  rw [hIcc1, Finset.sum_singleton] at hE8
  omega

lemma card_WinC1e_R3 (k r d : ℕ) (hk : 42 ≤ k) (hd1 : 3 * k + 3 ≤ d) (hd2 : d ≤ 4 * k + 3) :
    (WinC1e k r d).card ≤ 10 := by
  have hp := card_WinC1e_le_sum k r d
  have hE2 : (WinE2 k r d).card ≤ ∑ s ∈ Finset.Ioc 0 2, min s (k / 2) := by
    apply card_WinE2_sum_Ioc
    intro w hw; rw [Finset.mem_Ioc]
    obtain ⟨_, _, _, _, hPb1, _, hu1, _, hd⟩ := WinE2_eq hw
    have hM := Mblk_bounds k r w.1
    unfold c1S; refine ⟨by omega, ?_⟩; nlinarith
  have hE8 : (WinE8 k r d).card ≤ ∑ s ∈ Finset.Icc 1 2, min (s + 1) ((k + 1) / 2) := by
    apply card_WinE8_sum_Icc k r d 1 2 (by omega)
    intro w hw; rw [Finset.mem_Icc]
    obtain ⟨_, _, _, hPm, hPb1, hPb2, _, hd, _⟩ := WinE8_eq hw
    have hM := Mblk_bounds k r w.1
    unfold c1S; constructor <;> nlinarith
  have hIoc2 : Finset.Ioc 0 2 = {1, 2} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIoc2, Finset.sum_pair (by decide)] at hE2
  rw [hIcc2, Finset.sum_pair (by decide)] at hE8
  omega

private lemma sum_Ioc_odd_eq_sq (a b : ℕ) (hab : a ≤ b) :
    ∑ s ∈ Finset.Ioc a b, (2 * s + 1) = (b + 1) ^ 2 - (a + 1) ^ 2 := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    by_cases hle : a ≤ b
    · have hsp : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Ioc a b := by simp
      rw [hsp, Finset.sum_insert hnot, ih hle]
      have hsq : (a + 1) ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hexp : (b + 1 + 1) ^ 2 = (b + 1) ^ 2 + (2 * (b + 1) + 1) := by ring
      omega
    · have ha : a = b + 1 := by omega
      subst ha; simp

lemma card_WinC1e_quad (k r d : ℕ) (hk : 42 ≤ k) (hd1 : 4 * k + 4 ≤ d) :
    (WinC1e k r d).card ≤ (d / k) * (d / k) + 2 := by
  set S₁ := (d - k) / (k + 2)
  have hS1_le : S₁ + 1 ≤ d / k := by
    have h1 : (S₁ + 1) * k ≤ d := by
      have hdiv : S₁ * (k + 2) ≤ d - k := Nat.div_mul_le_self (d - k) (k + 2)
      have hdk : (d - k) + k = d := by omega
      nlinarith only [hdiv, hdk]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have hp := card_WinC1e_le_sum k r d
  have hE2 : (WinE2 k r d).card ≤ ∑ s ∈ Finset.Ioc 0 S₁, s := by
    calc (WinE2 k r d).card ≤ ∑ s ∈ Finset.Ioc 0 S₁, min s (k / 2) := by
          apply card_WinE2_sum_Ioc
          intro w hw; rw [Finset.mem_Ioc]
          obtain ⟨_, _, _, _, hPb1, _, hu1, _, hd⟩ := WinE2_eq hw
          have hM := Mblk_bounds k r w.1
          unfold c1S
          refine ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
          have hmul : ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (k + 2) ≤
              ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * Pblk k r w.1 :=
            Nat.mul_le_mul_left _ hPb1
          omega
      _ ≤ ∑ s ∈ Finset.Ioc 0 S₁, s := Finset.sum_le_sum fun _ _ => min_le_left _ _
  have hE8 : (WinE8 k r d).card ≤ ∑ s ∈ Finset.Ioc 0 S₁, (s + 1) := by
    have hIcc : Finset.Icc 1 S₁ = Finset.Ioc 0 S₁ := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    calc (WinE8 k r d).card ≤ ∑ s ∈ Finset.Icc 1 S₁, min (s + 1) ((k + 1) / 2) := by
          apply card_WinE8_sum_Icc k r d 1 S₁ (by omega)
          intro w hw; rw [Finset.mem_Icc]
          obtain ⟨_, _, _, hPm, hPb1, hPb2, _, hd, hd2⟩ := WinE8_eq hw
          have hM := Mblk_bounds k r w.1
          unfold c1S
          refine ⟨by
            by_contra h0
            have h0' : (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2 = 0 := by omega
            rw [h0'] at hd; omega,
            (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
          have hmul : (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2)) * (k + 2) ≤
              (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * Pblk k r w.1 :=
            Nat.mul_le_mul (by omega) hPb1
          have h2 : (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2)) * (k + 2) =
              2 * (((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (k + 2)) := by ring
          omega
      _ = ∑ s ∈ Finset.Ioc 0 S₁, min (s + 1) ((k + 1) / 2) := by rw [hIcc]
      _ ≤ ∑ s ∈ Finset.Ioc 0 S₁, (s + 1) := Finset.sum_le_sum fun _ _ => min_le_left _ _
  have hsum : ∑ s ∈ Finset.Ioc 0 S₁, s + ∑ s ∈ Finset.Ioc 0 S₁, (s + 1) =
      ∑ s ∈ Finset.Ioc 0 S₁, (2 * s + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; omega
  have hsq := sum_Ioc_odd_eq_sq 0 S₁ (Nat.zero_le _)
  have hmul : (S₁ + 1) * (S₁ + 1) ≤ (d / k) * (d / k) := Nat.mul_le_mul hS1_le hS1_le
  have hpow : (S₁ + 1) ^ 2 = (S₁ + 1) * (S₁ + 1) := by ring
  omega

lemma card_WinC1e_tri (k r d : ℕ) (hk : 42 ≤ k) (hd1 : 7 * k ≤ d) :
    ((WinC1e k r d).card : ℚ) ≤
      (3 / 4 : ℚ) * (((d - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)) ^ 2 +
      3 * (((d - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)) + 5 := by
  set S₀ := (d - k - 1) / (2 * k + 2)
  set S₁ := (d - k) / (k + 2)
  have hS0_pos : 1 ≤ S₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hS01 : S₀ ≤ S₁ := by
    calc S₀ = (d - k - 1) / (2 * k + 2) := rfl
      _ ≤ (d - k) / (2 * k + 2) := Nat.div_le_div_right (by omega)
      _ ≤ (d - k) / (k + 2) := Nat.div_le_div_left (by omega) (by omega)
  have hp := card_WinC1e_le_sum k r d
  have hE2 : (WinE2 k r d).card ≤ ∑ s ∈ Finset.Ioc S₀ S₁, s := by
    calc (WinE2 k r d).card ≤ ∑ s ∈ Finset.Ioc S₀ S₁, min s (k / 2) := by
          apply card_WinE2_sum_Ioc
          intro w hw; rw [Finset.mem_Ioc]
          obtain ⟨_, _, _, _, hPb1, hPb2, hu1, _, hd⟩ := WinE2_eq hw
          have hM := Mblk_bounds k r w.1
          unfold c1S
          constructor
          · by_contra hle; push Not at hle
            have hdiv : ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (2 * k + 2) ≤ d - k - 1 :=
              (Nat.le_div_iff_mul_le (by omega)).mp hle
            have hmul : ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * Pblk k r w.1 ≤
                ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (2 * k) :=
              Nat.mul_le_mul_left _ hPb2
            have hexp : ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (2 * k + 2) =
                ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (2 * k) +
                2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) := by ring
            have hs1 : 1 ≤ (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2 := by omega
            omega
          · apply (Nat.le_div_iff_mul_le (by omega)).mpr
            have hmul : ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (k + 2) ≤
                ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * Pblk k r w.1 :=
              Nat.mul_le_mul_left _ hPb1
            omega
      _ ≤ ∑ s ∈ Finset.Ioc S₀ S₁, s := Finset.sum_le_sum fun _ _ => min_le_left _ _
  have hE8 : (WinE8 k r d).card ≤ (S₀ + 1) + ∑ s ∈ Finset.Ioc S₀ S₁, (s + 1) := by
    have hIcc : Finset.Icc S₀ S₁ = insert S₀ (Finset.Ioc S₀ S₁) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hnot : S₀ ∉ Finset.Ioc S₀ S₁ := by simp
    calc (WinE8 k r d).card ≤ ∑ s ∈ Finset.Icc S₀ S₁, min (s + 1) ((k + 1) / 2) := by
          apply card_WinE8_sum_Icc k r d S₀ S₁ hS0_pos
          intro w hw; rw [Finset.mem_Icc]
          obtain ⟨_, _, _, hPm, hPb1, hPb2, _, hd, hd2⟩ := WinE8_eq hw
          have hM := Mblk_bounds k r w.1
          unfold c1S
          constructor
          · by_contra hlt; push Not at hlt
            have hdiv : ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2 + 1) * (2 * k + 2) ≤ d - k - 1 :=
              (Nat.le_div_iff_mul_le (by omega)).mp hlt
            have hmul : (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * Pblk k r w.1 ≤
                (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * (2 * k) :=
              Nat.mul_le_mul_left _ hPb2
            have hexp : 2 * (((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2 + 1) * (2 * k + 2)) =
                (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * (2 * k) +
                2 * k + 4 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 4 := by ring
            omega
          · apply (Nat.le_div_iff_mul_le (by omega)).mpr
            have hmul : (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2)) * (k + 2) ≤
                (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * Pblk k r w.1 :=
              Nat.mul_le_mul (by omega) hPb1
            have h2 : (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2)) * (k + 2) =
                2 * (((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (k + 2)) := by ring
            omega
      _ ≤ ∑ s ∈ Finset.Icc S₀ S₁, (s + 1) := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = (S₀ + 1) + ∑ s ∈ Finset.Ioc S₀ S₁, (s + 1) := by rw [hIcc, Finset.sum_insert hnot]
  have hsum : ∑ s ∈ Finset.Ioc S₀ S₁, s + ∑ s ∈ Finset.Ioc S₀ S₁, (s + 1) =
      ∑ s ∈ Finset.Ioc S₀ S₁, (2 * s + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; omega
  have hsq := sum_Ioc_odd_eq_sq S₀ S₁ hS01
  have hnat : (WinC1e k r d).card + S₀ * (S₀ + 1) ≤ (S₁ + 1) ^ 2 := by
    have : (S₀ + 1) ^ 2 ≤ (S₁ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : (S₀ + 1) ^ 2 = S₀ * (S₀ + 1) + (S₀ + 1) := by ring
    omega
  have hq : ((WinC1e k r d).card : ℚ) + (S₀ : ℚ) * ((S₀ : ℚ) + 1) ≤ ((S₁ : ℚ) + 1) ^ 2 := by
    exact_mod_cast hnat
  have hBpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  have hS1_q : (S₁ : ℚ) ≤ ((d - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) := by
    rw [le_div_iff₀ hBpos]
    have h1 : S₁ * (k + 1) ≤ d - k := by
      have hdiv : S₁ * (k + 2) ≤ d - k := Nat.div_mul_le_self (d - k) (k + 2)
      nlinarith only [hdiv]
    exact_mod_cast h1
  have hS0_q : (((d - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)) / 2 ≤ (S₀ : ℚ) + 1 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
    rw [div_le_iff₀ hBpos]
    have h1 : d - k ≤ (S₀ + 1) * (2 * (k + 1)) := by
      have hlt : d - k - 1 < S₀ * (2 * k + 2) + (2 * k + 2) :=
        Nat.lt_div_mul_add (a := d - k - 1) (b := 2 * k + 2) (by omega)
      have hsub : d - k ≤ (d - k - 1) + 1 := by omega
      nlinarith only [hlt, hsub]
    have h1q : ((d - k : ℕ) : ℚ) ≤ ((S₀ : ℚ) + 1) * (2 * ((k + 1 : ℕ) : ℚ)) := by exact_mod_cast h1
    linarith
  have hx_nonneg : (0 : ℚ) ≤ ((d - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) := by positivity
  have hS1_nn : (0 : ℚ) ≤ (S₁ : ℚ) := by positivity
  have hS0_nn : (0 : ℚ) ≤ (S₀ : ℚ) := by positivity
  nlinarith only [hq, hS1_q, hS0_q, hx_nonneg, hS1_nn, hS0_nn]

lemma card_WinC1e_bef (k r d y : ℕ) (hk : 42 ≤ k) (hd1 : 7 * k ≤ d)
    (hy1 : k / 2 < y) (hy2 : y < k) :
    (((WinC1e k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card : ℚ) ≤
      ((d - k : ℕ) : ℚ) * ((k - y + 1 : ℕ) : ℚ) / ((k + (k - y) + 3 : ℕ) : ℚ) +
      ((k + 2 : ℕ) : ℚ) + 4 := by
  set h := k - y
  have hpart : ((WinC1e k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤
      ((WinE2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card +
      ((WinE8 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card := by
    have hsub : (WinC1e k r d).filter (fun w => w.2.2.1 ≤ k - 1 - y) ⊆
        ((WinE2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) ∪
        ((WinE8 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have heq : isEqualStep k r w := (Finset.mem_filter.mp hw.1).2.2.2
      simp only [Finset.mem_union, Finset.mem_filter, WinE2, WinE8]
      rcases heq with h' | h'
      · left; exact ⟨⟨hw.1, h'⟩, hw.2⟩
      · right; exact ⟨⟨hw.1, h'⟩, hw.2⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  set S_lo := (d - k - 1) / (k + h + 3)
  set S₁ := (d - k) / (k + 2)
  have hE2_bef : ((WinE2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤
      (S₁ - S_lo) * (k / 2) := by
    set T := (WinE2 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y
    have hsub : T ⊆ (Finset.Ioc S_lo S₁).biUnion
        (fun s => (WinE2 k r d).filter fun w => c1S k r w = s) := by
      intro w hw; rw [Finset.mem_filter] at hw
      rw [Finset.mem_biUnion]
      refine ⟨c1S k r w, ?_, Finset.mem_filter.mpr ⟨hw.1, rfl⟩⟩
      rw [Finset.mem_Ioc]
      obtain ⟨_, hn, _, _, hPb1, _, hu1, _, hd⟩ := WinE2_eq hw.1
      have hM := Mblk_bounds k r w.1
      have hP_ub : Pblk k r w.1 ≤ k + h + 1 := by unfold Pblk; omega
      unfold c1S
      constructor
      · by_contra hle; push Not at hle
        have hdiv : ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (k + h + 3) ≤ d - k - 1 :=
          (Nat.le_div_iff_mul_le (by omega)).mp hle
        have hmul : ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * Pblk k r w.1 ≤
            ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (k + h + 1) :=
          Nat.mul_le_mul_left _ hP_ub
        have hexp : ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (k + h + 3) =
            ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (k + h + 1) +
            2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) := by ring
        have hs1 : 1 ≤ (Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2 := by omega
        omega
      · apply (Nat.le_div_iff_mul_le (by omega)).mpr
        have hmul : ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * (k + 2) ≤
            ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) * Pblk k r w.1 :=
          Nat.mul_le_mul_left _ hPb1
        omega
    calc T.card
        ≤ ((Finset.Ioc S_lo S₁).biUnion fun s => (WinE2 k r d).filter fun w => c1S k r w = s).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ s ∈ Finset.Ioc S_lo S₁, ((WinE2 k r d).filter fun w => c1S k r w = s).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.Ioc S_lo S₁, (k / 2) := by
          apply Finset.sum_le_sum; intro s hs; rw [Finset.mem_Ioc] at hs
          exact le_trans (card_WinE2_fiber k r d s (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hs.1))) (min_le_right _ _)
      _ = (S₁ - S_lo) * (k / 2) := by rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
  set A := 2 * (d - k - 1) / (k + h + 3)
  set B := 2 * (d - k) / (k + 2)
  set T_lo := (A + 1) / 2
  set T_hi := (B + 1) / 2
  have hE8_bef : ((WinE8 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤
      (T_hi - T_lo) * ((k + 1) / 2) := by
    set T := (WinE8 k r d).filter fun w => w.2.2.1 ≤ k - 1 - y
    have hsub : T ⊆ (Finset.Ico T_lo T_hi).biUnion
        (fun s => (WinE8 k r d).filter fun w => c1S k r w = s) := by
      intro w hw; rw [Finset.mem_filter] at hw
      rw [Finset.mem_biUnion]
      refine ⟨c1S k r w, ?_, Finset.mem_filter.mpr ⟨hw.1, rfl⟩⟩
      rw [Finset.mem_Ico]
      obtain ⟨_, hn, _, hPm, hPb1, _, _, _, hd2⟩ := WinE8_eq hw.1
      have hM := Mblk_bounds k r w.1
      have hP_ub : Pblk k r w.1 ≤ k + h + 1 := by unfold Pblk; omega
      unfold c1S
      have hgtA : A < 2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1 := by
        by_contra hle; push Not at hle
        have hdiv : (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * (k + h + 3) ≤ 2 * (d - k - 1) :=
          (Nat.le_div_iff_mul_le (by omega)).mp hle
        have hmul : (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * Pblk k r w.1 ≤
            (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * (k + h + 1) :=
          Nat.mul_le_mul_left _ hP_ub
        have hexp : (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * (k + h + 3) =
            (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * (k + h + 1) +
            2 * (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) := by ring
        have hdm : d - k - 1 ≤ d - Mblk k r w.1 := by omega
        omega
      have hleB : 2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1 ≤ B := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr
        have hmul : (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * (k + 2) ≤
            (2 * ((Lblk k r w.1 - w.2.1) / 2 + w.2.2.2 / 2) + 1) * Pblk k r w.1 :=
          Nat.mul_le_mul_left _ hPb1
        have hdm : d - Mblk k r w.1 ≤ d - k := by omega
        omega
      omega
    have hTlo_pos : 1 ≤ T_lo := by
      have : 2 ≤ A := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    calc T.card
        ≤ ((Finset.Ico T_lo T_hi).biUnion fun s => (WinE8 k r d).filter fun w => c1S k r w = s).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ s ∈ Finset.Ico T_lo T_hi, ((WinE8 k r d).filter fun w => c1S k r w = s).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.Ico T_lo T_hi, ((k + 1) / 2) := by
          apply Finset.sum_le_sum; intro s hs; rw [Finset.mem_Ico] at hs
          exact le_trans (card_WinE8_fiber k r d s (le_trans hTlo_pos hs.1)) (min_le_right _ _)
      _ = (T_hi - T_lo) * ((k + 1) / 2) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hSlo_le : S_lo ≤ S₁ := by
    calc S_lo = (d - k - 1) / (k + h + 3) := rfl
      _ ≤ (d - k) / (k + h + 3) := Nat.div_le_div_right (by omega)
      _ ≤ (d - k) / (k + 2) := Nat.div_le_div_left (by omega) (by omega)
  have hAB : A ≤ B := by
    calc A = 2 * (d - k - 1) / (k + h + 3) := rfl
      _ ≤ 2 * (d - k) / (k + h + 3) := Nat.div_le_div_right (by omega)
      _ ≤ 2 * (d - k) / (k + 2) := Nat.div_le_div_left (by omega) (by omega)
  have hTlo_le : T_lo ≤ T_hi := by omega
  have htot : ((WinC1e k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤
      (S₁ - S_lo) * (k / 2) + (T_hi - T_lo) * ((k + 1) / 2) := by omega
  have htot_q : (((WinC1e k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card : ℚ) ≤
      ((S₁ : ℚ) - (S_lo : ℚ)) * ((k / 2 : ℕ) : ℚ) +
      ((T_hi : ℚ) - (T_lo : ℚ)) * (((k + 1) / 2 : ℕ) : ℚ) := by
    have := (Nat.cast_le (α := ℚ)).mpr htot
    push_cast [Nat.cast_sub hSlo_le, Nat.cast_sub hTlo_le] at this
    exact this
  have hD1 : (0 : ℚ) < ((k + 2 : ℕ) : ℚ) := by positivity
  have hD2 : (0 : ℚ) < ((k + h + 3 : ℕ) : ℚ) := by positivity
  have hS1_ub : (S₁ : ℚ) ≤ ((d - k : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ) := by
    rw [le_div_iff₀ hD1]; exact_mod_cast Nat.div_mul_le_self (d - k) (k + 2)
  have hSlo_lb : ((d - k : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ) - 1 ≤ (S_lo : ℚ) := by
    have : ((d - k : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ) ≤ (S_lo : ℚ) + 1 := by
      rw [div_le_iff₀ hD2]
      have h1 : d - k ≤ (S_lo + 1) * (k + h + 3) := by
        have hlt : d - k - 1 < S_lo * (k + h + 3) + (k + h + 3) :=
          Nat.lt_div_mul_add (a := d - k - 1) (b := k + h + 3) (by omega)
        have hsub : d - k ≤ (d - k - 1) + 1 := by omega
        nlinarith only [hlt, hsub]
      exact_mod_cast h1
    linarith
  have hTdiff_nat : 2 * (T_hi - T_lo) ≤ B - A + 1 := by omega
  have hTdiff_q : ((T_hi : ℚ) - (T_lo : ℚ)) ≤
      ((d - k : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ) - ((d - k : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ) + 1 +
      1 / ((k + h + 3 : ℕ) : ℚ) := by
    have h2q : (2 : ℚ) * ((T_hi : ℚ) - (T_lo : ℚ)) ≤ (B : ℚ) - (A : ℚ) + 1 := by
      have := (Nat.cast_le (α := ℚ)).mpr hTdiff_nat
      push_cast [Nat.cast_sub hTlo_le, Nat.cast_sub hAB] at this
      exact this
    have hB_ub : (B : ℚ) ≤ 2 * (((d - k : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ)) := by
      have h1 : (B : ℚ) ≤ (2 * ((d - k : ℕ) : ℚ)) / ((k + 2 : ℕ) : ℚ) := by
        rw [le_div_iff₀ hD1]
        exact_mod_cast Nat.div_mul_le_self (2 * (d - k)) (k + 2)
      have h2 : (2 * ((d - k : ℕ) : ℚ)) / ((k + 2 : ℕ) : ℚ) =
          2 * (((d - k : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ)) := by ring
      linarith
    have hA_lb : 2 * (((d - k : ℕ) : ℚ) - 1) / ((k + h + 3 : ℕ) : ℚ) - 1 ≤ (A : ℚ) := by
      have : 2 * (((d - k : ℕ) : ℚ) - 1) / ((k + h + 3 : ℕ) : ℚ) ≤ (A : ℚ) + 1 := by
        rw [div_le_iff₀ hD2]
        have h1 : 2 * (d - k - 1) ≤ (A + 1) * (k + h + 3) := by
          have hlt : 2 * (d - k - 1) < A * (k + h + 3) + (k + h + 3) :=
            Nat.lt_div_mul_add (a := 2 * (d - k - 1)) (b := k + h + 3) (by omega)
          nlinarith only [hlt]
        have h1q : (2 : ℚ) * ((d - k - 1 : ℕ) : ℚ) ≤ ((A : ℚ) + 1) * ((k + h + 3 : ℕ) : ℚ) := by
          exact_mod_cast h1
        have hdk1 : ((d - k - 1 : ℕ) : ℚ) = ((d - k : ℕ) : ℚ) - 1 := by
          have : 1 ≤ d - k := by omega
          rw [Nat.cast_sub this, Nat.cast_one]
        linarith
      linarith
    have hsub : 2 * (((d - k : ℕ) : ℚ) - 1) / ((k + h + 3 : ℕ) : ℚ) =
        2 * (((d - k : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ)) - 2 * (1 / ((k + h + 3 : ℕ) : ℚ)) := by ring
    linarith
  have hk_sum : ((k / 2 : ℕ) : ℚ) + (((k + 1) / 2 : ℕ) : ℚ) = (k : ℚ) := by
    have : k / 2 + (k + 1) / 2 = k := by omega
    exact_mod_cast this
  have hk1_nn : (0 : ℚ) ≤ ((k / 2 : ℕ) : ℚ) := by positivity
  have hk2_nn : (0 : ℚ) ≤ (((k + 1) / 2 : ℕ) : ℚ) := by positivity
  have hdiff_id : ((d - k : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ) - ((d - k : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ) =
      ((d - k : ℕ) : ℚ) * ((h + 1 : ℕ) : ℚ) / (((k + 2 : ℕ) : ℚ) * ((k + h + 3 : ℕ) : ℚ)) := by
    have hne1 : ((k + 2 : ℕ) : ℚ) ≠ 0 := ne_of_gt hD1
    have hne2 : ((k + h + 3 : ℕ) : ℚ) ≠ 0 := ne_of_gt hD2
    field_simp
    push_cast; ring
  have hmain_le :
      (((d - k : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ) - ((d - k : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ)) * (k : ℚ) ≤
      ((d - k : ℕ) : ℚ) * ((h + 1 : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ) := by
    rw [hdiff_id]
    have hkk : (k : ℚ) / ((k + 2 : ℕ) : ℚ) ≤ 1 := by
      rw [div_le_one hD1]; push_cast; linarith
    have hrew : ((d - k : ℕ) : ℚ) * ((h + 1 : ℕ) : ℚ) / (((k + 2 : ℕ) : ℚ) * ((k + h + 3 : ℕ) : ℚ)) * (k : ℚ) =
        (((d - k : ℕ) : ℚ) * ((h + 1 : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ)) * ((k : ℚ) / ((k + 2 : ℕ) : ℚ)) := by ring
    rw [hrew]
    exact mul_le_of_le_one_right (by positivity) hkk
  have hbound1 : ((S₁ : ℚ) - (S_lo : ℚ)) * ((k / 2 : ℕ) : ℚ) ≤
      (((d - k : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ) - ((d - k : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ) + 1) * ((k / 2 : ℕ) : ℚ) :=
    mul_le_mul_of_nonneg_right (by linarith) hk1_nn
  have hbound2' : ((T_hi : ℚ) - (T_lo : ℚ)) * (((k + 1) / 2 : ℕ) : ℚ) ≤
      (((d - k : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ) - ((d - k : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ) + 1 +
       1 / ((k + h + 3 : ℕ) : ℚ)) * (((k + 1) / 2 : ℕ) : ℚ) :=
    mul_le_mul_of_nonneg_right hTdiff_q hk2_nn
  have htiny : (1 / ((k + h + 3 : ℕ) : ℚ)) * (((k + 1) / 2 : ℕ) : ℚ) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hD2]
    have : (k + 1) / 2 ≤ k + h + 3 := by omega
    exact_mod_cast this
  have hcast_k2 : ((k + 2 : ℕ) : ℚ) = (k : ℚ) + 2 := by push_cast; ring
  have hcomb :
      (((d - k : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ) - ((d - k : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ) + 1) * ((k / 2 : ℕ) : ℚ) +
      (((d - k : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ) - ((d - k : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ) + 1 +
       1 / ((k + h + 3 : ℕ) : ℚ)) * (((k + 1) / 2 : ℕ) : ℚ) =
      (((d - k : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ) - ((d - k : ℕ) : ℚ) / ((k + h + 3 : ℕ) : ℚ)) *
        (((k / 2 : ℕ) : ℚ) + (((k + 1) / 2 : ℕ) : ℚ)) +
      (((k / 2 : ℕ) : ℚ) + (((k + 1) / 2 : ℕ) : ℚ)) +
      (1 / ((k + h + 3 : ℕ) : ℚ)) * (((k + 1) / 2 : ℕ) : ℚ) := by ring
  rw [hk_sum] at hcomb
  linarith

private lemma card_WinC1s_le_of_mul (k r d B : ℕ)
    (hB : (B + 1) * (k / 2) + k > d) :
    (WinC1s k r d).card ≤ B := by
  have hinj : ∀ w₁ ∈ WinC1s k r d, ∀ w₂ ∈ WinC1s k r d,
      Lblk k r w₁.1 - w₁.2.1 = Lblk k r w₂.1 - w₂.2.1 → w₁ = w₂ := by
    intro w₁ h1 w₂ h2 hEqS
    rw [WinC1s, Finset.mem_filter] at h1 h2
    have hs1 := h1.2.2; have hs2 := h2.2.2
    rw [isSeam_iff] at hs1 hs2
    have hb_eq : w₁.1 = w₂.1 := by split_ifs at hs1 hs2 <;> omega
    have hi1_eq : w₁.2.1 = w₂.2.1 := by
      have hi1_1 := (mem_Win_iff.mp h1.1).2.2.2.1
      have hi1_2 := (mem_Win_iff.mp h2.1).2.2.2.1
      rw [hb_eq] at hEqS hi1_1; omega
    have hb2_eq : w₁.2.2.1 = w₂.2.2.1 := by have := h1.2.1; have := h2.2.1; omega
    have hi2_eq : w₁.2.2.2 = w₂.2.2.2 := by
      have hW1 := mem_Win_iff.mp h1.1; have hW2 := mem_Win_iff.mp h2.1
      have he1 := hW1.2.2.2.2.2.2.2; have he2 := hW2.2.2.2.2.2.2.2
      rw [hb_eq, hi1_eq, hb2_eq] at he1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := blockPref_strictMono k r w₂.2.2.1 hlt hW2.2.2.2.2.2.1; omega
      · have := blockPref_strictMono k r w₂.2.2.1 hgt (hb2_eq ▸ hW1.2.2.2.2.2.1); omega
    rcases w₁ with ⟨a1, b1, c1, d1⟩; rcases w₂ with ⟨a2, b2, c2, d2⟩
    dsimp at hb_eq hi1_eq hb2_eq hi2_eq; subst_vars; rfl
  have hsuff_ge : ∀ w ∈ WinC1s k r d, (Lblk k r w.1 - w.2.1) * (k / 2) + k ≤ d := by
    intro w hw
    rw [WinC1s, Finset.mem_filter] at hw
    obtain ⟨_, _, _, hi1, hi21, hi22, _, hEq⟩ := mem_Win_iff.mp hw.1
    have hsp := isSeam_props k r w.1 hw.2.2
    have hb2 := hw.2.1
    rw [hb2, blockStart_succ] at hEq
    have hsuff_lb : (Lblk k r w.1 - w.2.1) * (k / 2) ≤ blockSum k r w.1 - blockPref k r w.1 w.2.1 := by
      have hsplit : blockSum k r w.1 = blockPref k r w.1 w.2.1 +
          ∑ t ∈ Finset.range (Lblk k r w.1 - w.2.1), gapVal k r w.1 (w.2.1 + t) := by
        unfold blockSum blockPref
        have hadd : w.2.1 + (Lblk k r w.1 - w.2.1) = Lblk k r w.1 := by omega
        conv_lhs => rw [← hadd, Finset.sum_range_add]
      have hsum_lb : (Lblk k r w.1 - w.2.1) * (k / 2) ≤
          ∑ t ∈ Finset.range (Lblk k r w.1 - w.2.1), gapVal k r w.1 (w.2.1 + t) := by
        calc (Lblk k r w.1 - w.2.1) * (k / 2)
            = ∑ _t ∈ Finset.range (Lblk k r w.1 - w.2.1), (k / 2) := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ ≤ ∑ t ∈ Finset.range (Lblk k r w.1 - w.2.1), gapVal k r w.1 (w.2.1 + t) := by
              apply Finset.sum_le_sum; intro t ht; rw [Finset.mem_range] at ht
              have hg := (gapVal_bounds k r w.1 (w.2.1 + t) (by omega)).1; omega
      omega
    have hpref_lb : k ≤ blockPref k r (w.1 + 1) w.2.2.2 := by
      have h1 : blockPref k r (w.1 + 1) 1 ≤ blockPref k r (w.1 + 1) w.2.2.2 :=
        blockPref_mono k r (w.1 + 1) hi21 (hb2 ▸ hi22)
      have h2 : blockPref k r (w.1 + 1) 1 = Mblk k r (w.1 + 1) := by simp [blockPref, gapVal]
      have hM := Mblk_bounds k r (w.1 + 1); omega
    have hmono : blockPref k r w.1 w.2.1 ≤ blockSum k r w.1 :=
      blockPref_mono k r w.1 (le_of_lt hi1) le_rfl
    omega
  calc (WinC1s k r d).card ≤ (Finset.Icc 1 B).card := by
        apply Finset.card_le_card_of_injOn (fun w => Lblk k r w.1 - w.2.1)
        · intro w hw; rw [Finset.mem_coe] at hw ⊢
          have hlb := hsuff_ge w hw
          have hi1 := (mem_Win_iff.mp (Finset.mem_filter.mp hw).1).2.2.2.1
          dsimp only; rw [Finset.mem_Icc]
          refine ⟨by omega, ?_⟩
          by_contra hgt; push Not at hgt
          have : (B + 1) * (k / 2) ≤ (Lblk k r w.1 - w.2.1) * (k / 2) :=
            Nat.mul_le_mul_right _ hgt
          omega
        · intro w₁ h1 w₂ h2 hEq; rw [Finset.mem_coe] at h1 h2
          exact hinj w₁ h1 w₂ h2 hEq
    _ = B := by rw [Nat.card_Icc]; omega

/-! ### Part 3d: Master Analytic Theorem `lm_ruler_of_ge_42` -/

theorem lm_ruler_of_ge_42 (k r : ℕ) (hk : 42 ≤ k) (hr : r < k) :
    IsLMRuler (marksG (gapsG k r)) := by
  intro d hd
  rw [Finset.mem_Icc] at hd
  have hd1 : 1 ≤ d := hd.1
  by_cases hle_k : d ≤ k
  · exact lm_bound_le_k k r d (by omega) hd1 hle_k
  · by_cases heq_k1 : d = k + 1
    · subst heq_k1
      have := lm_bound_k_add_one k r (by omega) hr
      omega
    · have hd_ge : k + 2 ≤ d := by omega
      -- If `d > m = k * (k - 1) / 2 + r`, trivial from `differenceCount ≤ A.card - 1 = m ≤ d - 1`!
      set m := k * (k - 1) / 2 + r
      by_cases hbig : m < d
      · have hcard := (marksG_basic_props k r (by omega) hr).2.1
        have := differenceCount_le_card_sub_one (marksG (gapsG k r)) d hd1
        omega
      · push Not at hbig
        have hd_m : 2 * d < k * (k + 1) := by
          have : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
            have := Nat.even_mul_pred_self k
            rcases this with ⟨t, ht⟩
            omega
          have : k * (k - 1) + 2 * k = k * (k + 1) := by
            have : k - 1 + 2 = k + 1 := by omega
            calc k * (k - 1) + 2 * k = k * (k - 1 + 2) := by ring
              _ = k * (k + 1) := by rw [this]
          omega
        have hwin := differenceCount_le_win_card k r d (by omega) hd1
        have hpart := win_card_partition k r d
        -- Dispatch the 7 ranges!
        by_cases hR1a : d < (3 * k + 2) / 2
        · have ⟨hCu, hCe, hCs, hC2⟩ := card_cross_R1a_zero k r d hR1a
          have hE := card_WinE_R1a k r d hk hd_ge hR1a
          have hO := card_WinO_R1 k r d hk hd_ge (by omega)
          have := alg_R1a k d (WinE k r d).card (WinO k r d).card hk hd_ge hR1a hE hO
          omega
        · by_cases hR1b : d ≤ 2 * k + 1
          · have hE := card_WinE_R1b k r d hk hr (by omega) hR1b
            have hO := card_WinO_R1 k r d hk hd_ge hR1b
            have hCu := card_WinC1u_R1b k r d hk hR1b
            have hCe := card_WinC1e_R1b k r d hk hR1b
            have hCs := card_WinC1s_R1b k r d hk hR1b
            have hC2 := card_WinC2_R2_zero k r d hk (by omega)
            have := alg_R1b k d (WinE k r d).card (WinO k r d).card (WinC1u k r d).card
              (WinC1e k r d).card (WinC1s k r d).card hk (by omega) hR1b hE hO hCu hCe hCs
            omega
          · by_cases hR2 : d ≤ 3 * k + 2
            · have hE := card_WinE_R2 k r d hk hr (by omega) hR2
              have hO := card_WinO_R2 k r d hk (by omega) hR2
              have hCu := card_WinC1u_R2 k r d hk (by omega) hR2
              have hCe := card_WinC1e_R2 k r d hk (by omega) hR2
              have hCs4 : (WinC1s k r d).card ≤ 4 :=
                card_WinC1s_le_of_mul k r d 4 (by omega)
              have hC2 := card_WinC2_R2_zero k r d hk hR2
              have := alg_R2 k d (WinE k r d).card (WinO k r d).card (WinC1u k r d).card
                (WinC1e k r d).card (WinC1s k r d).card hk (by omega) hR2 hE hO hCu hCe hCs4
              omega
            · by_cases hR3 : d ≤ 4 * k + 3
              · have hE := card_WinE_R3 k r d hk hr (by omega) hR3
                have hO := card_WinO_R3 k r d hk (by omega) hR3
                have hCu := card_WinC1u_R3 k r d hk (by omega) hR3
                have hCe := card_WinC1e_R3 k r d hk (by omega) hR3
                have hCs6 : (WinC1s k r d).card ≤ 6 :=
                  card_WinC1s_le_of_mul k r d 6 (by omega)
                have hC2 := card_WinC2_R3_le k r d hk hR3
                have := alg_R3 k d (WinE k r d).card (WinO k r d).card (WinC1u k r d).card
                  (WinC1e k r d).card (WinC1s k r d).card (WinC2 k r d).card
                  hk (by omega) hR3 hE hO hCu hCe hCs6 hC2
                omega
              · by_cases hR4a : d < 7 * k
                · have hE := card_WinE_R4a k r d hk hr (by omega) hR4a
                  have hO := card_WinO_le k r d hd_ge
                  have hCu := card_WinC1u_general k r d hk (by omega)
                  have hCe := card_WinC1e_quad k r d hk (by omega)
                  have hCs := (card_WinC1s_general k r d hk hd_m).1
                  have hC2 := card_WinC2_le_tail k r d (by omega)
                  have hy := tailY_spec k d
                  have := alg_R4a k d (tailY k d) (WinE k r d).card (WinO k r d).card
                    (WinC1u k r d).card (WinC1e k r d).card (WinC1s k r d).card (WinC2 k r d).card
                    hk (by omega) hR4a hy hE hO hCu hCe hCs hC2
                  omega
                · push Not at hR4a
                  have hys := tailY_spec k d
                  have hC2_bef := card_WinC2_bef_zero k r d
                  have hC2_tail := card_WinC2_le_tail k r d (by omega)
                  by_cases hyle : tailY k d ≤ k / 2
                  · have hE := card_WinE_abel_R4s k r d hk hr hR4a (by omega) hyle
                    have hO := card_WinO_le k r d hd_ge
                    have hCu := card_WinC1u_general k r d hk (by omega)
                    have hCe := card_WinC1e_tri k r d hk hR4a
                    have hCs := card_WinC1s_general k r d hk hd_m
                    have hy : tailY k d = 0 ∨ (2 ≤ tailY k d ∧ 2 * k * (tailY k d + 2) ≤ 2 * d + tailY k d * tailY k d + 1) := by
                      rcases hys with h0 | ⟨a, _, b⟩
                      · left; exact h0
                      · right; exact ⟨a, b⟩
                    have := alg_R4s k d (tailY k d) (WinE k r d).card (WinO k r d).card
                      (WinC1u k r d).card (WinC1e k r d).card (WinC1s k r d).card (WinC2 k r d).card
                      hk hR4a (by omega) hyle hy hE hO hCu hCe hCs hC2_tail
                    omega
                  · push Not at hyle
                    generalize hy_eq : tailY k d = y at hys hC2_bef hyle
                    have hy_lt : y < k := by rcases hys with h0 | ⟨_, hlt, _⟩ <;> omega
                    have hy_ineq : 2 * k * (y + 2) ≤ 2 * d + y * y + 1 := by
                      rcases hys with h0 | ⟨_, _, hin⟩
                      · omega
                      · exact hin
                    have hcut := win_card_partition_cut k r d (k - 1 - y)
                    have hCs0 := card_WinC1s_bef_zero k r d y hyle
                    have hE_abel := card_WinE_abel k r d hk hr hR4a (by omega)
                    have hE_bef := card_WinE_bef_le k r d y hk hd_ge (by omega) (by omega) hy_lt
                    have hE_min : ((WinE k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤
                        min (WinE k r d).card ((WinE k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card :=
                      le_min (Finset.card_filter_le _ _) (le_refl _)
                    have hO_bef : ((WinO k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤ k - y := by
                      have := card_WinO_bef_le k r d (k - 1 - y) hd_ge; omega
                    have hCu_bef : ((WinC1u k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤ 6 * (k - y) ∧
                        ((WinC1u k r d).filter fun w => w.2.2.1 ≤ k - 1 - y).card ≤ 3 * (d / k) + 12 :=
                      ⟨card_WinC1u_bef k r d y (by omega) hy_lt,
                       le_trans (Finset.card_filter_le _ _) (card_WinC1u_general k r d hk (by omega))⟩
                    have hCe_bef := card_WinC1e_bef k r d y hk hR4a hyle hy_lt
                    have haft := card_Win_after_cut_le k r d y hy_lt
                    have hres := alg_R4L k d y _ _ _ _ _ _
                      hk hR4a (by omega) hyle hy_lt hy_ineq hE_abel hE_bef hO_bef hCu_bef hCe_bef haft
                    omega


/-! ### Main Theorem (Verbatim Upstream Statement: `Arxiv2605_14229.lm_diameter_attains_gap_bound`) -/

public section

/--
Is the integer adjacent-gap lower bound for an LM ruler attained for every positive number
of marks? The rulers are translated so that their least mark is zero.
-/
theorem lm_diameter_attains_gap_bound :
    ∀ n : ℕ, 1 ≤ n → ∃ A : Finset ℕ,
      0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n := by
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨{0}, by decide, by decide, by decide, by decide⟩
  · obtain ⟨k, r, hk, hr, hn_eq⟩ := exists_kr_decomp n (by omega)
    refine ⟨marksG (gapsG k r), ?_⟩
    have hbasic := marksG_basic_props k r hk hr
    dsimp only at hbasic
    rw [← hn_eq] at hbasic
    refine ⟨hbasic.1, hbasic.2.1, ?_, hbasic.2.2⟩
    by_cases hk42 : 42 ≤ k
    · exact lm_ruler_of_ge_42 k r hk42 hr
    · exact lm_ruler_of_lt_42 k r hk (by omega) hr

end

end LinearMultiplicityRulers
