# Optimal Diameters of Linear-Multiplicity Rulers: Unconditional Resolution of Gupta–O'Bryant Problem 7

**Author:** Luke Ivers (with AI-assisted construction discovery, Lean 4 formalization, and independent cross-model replay audits)  
**Date:** December 13, 2026  
**Target:** Problem 7 of A. Gupta and K. O'Bryant, *Optimal Diameters of High Multiplicity $g$-Golomb Rulers* (`arXiv:2605.14229v2`, May 2026; OEIS `A392517`)

---

## Abstract

A finite set of nonnegative integers $A \subset \mathbb{N}$ is a *linear-multiplicity (LM) ruler* if every positive integer $d \ge 1$ has at most $d - 1$ representations as a difference $a' - a = d$ with $a, a' \in A$. Sorting $A$ as $0 = a_0 < a_1 < \dots < a_{n-1}$, the $n - 1$ adjacent gaps $g_i = a_{i+1} - a_i$ can contain at most $d - 1$ copies of each integer $d$, yielding the elementary adjacent-gap lower bound
$$\max A \ge L(n) := \frac{k(k-1)(k+1)}{3} + r(k+1),$$
where $n - 1 = \binom{k}{2} + r$ with $k \ge 1$, $0 \le r < k$ (OEIS `A392517`; $L(1) = 0$). Gupta and O'Bryant (2026, Problem 7) asked whether this lower bound is attained for every $n \ge 1$.

We answer Problem 7 affirmatively for all $n \ge 1$ via an explicit two-case alternating high/low block permutation of the multiset of minimal gaps. The complete two-sided theorem — both attainment $\max A = L(n)$ and the matching lower bound $\max A \ge L(n)$ — is formalized in Lean 4.36.0 with zero `sorry`, zero `native_decide`, and standard axioms only. The 860 finite cases $2 \le k \le 41$ ($2 \le n \le 861$) are verified inside the Lean kernel via a formally proved-sound packed base-$2048$ SWAR polynomial autocorrelation checker (`decide +kernel`), while all $k \ge 42$ are proved analytically by partitioning difference-$d$ windows into internal even/odd, one-boundary crossing, and multi-boundary crossing families across seven regimes using a 4-strip Abel-summation bound on internal even windows.

---

## 1. Definitions and Statement of Main Results

For a finite set $A \subset \mathbb{N}$ and $d \in \mathbb{N}$, define the difference representation function
$$r_A(d) := |\{x \in A \mid x + d \in A\}|.$$
We call $A$ a *linear-multiplicity (LM) ruler* if
$$r_A(d) \le d - 1 \qquad \text{for all } 1 \le d \le \max A.$$
In particular, $r_A(1) = 0$, so $A$ contains no consecutive integers; $r_A(2) \le 1$; $r_A(3) \le 2$; and in general every gap $d$ appears at most $d - 1$ times even among *all* pairs of marks, hence a fortiori among *adjacent* pairs.

Let $L(n)$ denote the sum of the first $n - 1$ entries of the sorted sequence $2, 3, 3, 4, 4, 4, 5, 5, 5, 5, \dots$ in which each integer $d \ge 2$ occurs $d - 1$ times. For $n = 1$, $L(1) = 0$. For $n \ge 2$, write uniquely $n - 1 = k(k - 1)/2 + r$ with $k \ge 2$ and $0 \le r < k$; then
$$L(n) = \sum_{d=2}^{k} d(d - 1) + r(k + 1) = \frac{k(k-1)(k+1)}{3} + r(k+1).$$

**Theorem 1 (Matching Lower Bound — `Arxiv2605_14229.lm_diameter_ge_gap_bound`).** *For every LM ruler $A \subset \mathbb{N}$ with $0 \in A$ and $|A| = n \ge 1$, we have $\max A \ge L(n)$.*

**Theorem 2 (Attainment / Resolution of Problem 7 — `Arxiv2605_14229.lm_diameter_attains_gap_bound`).** *For every integer $n \ge 1$, there exists an LM ruler $A \subset \mathbb{N}$ with $0 \in A$, $|A| = n$, and $\max A = L(n)$.*

---

## 2. Proof of the Matching Lower Bound (Theorem 1)

For $n = 1$, $L(1) = 0 \le \max A$ is immediate. Suppose $n \ge 2$, write $n - 1 = k(k-1)/2 + r$ with $k \ge 2$ and $0 \le r < k$, and set $m := n - 1$. Order the marks of $A$ as $0 = a_0 < a_1 < \dots < a_m \le \max A$, and define the $m$ adjacent gaps $g_i := a_{i+1} - a_i \ge 1$ ($0 \le i < m$).

1. **Telescoping:** $\sum_{i=0}^{m-1} g_i = a_m - a_0 = a_m \le \max A$.
2. **Multiplicity cap:** For each $d \ge 1$, the map $i \mapsto a_i$ injects $\{i : g_i = d\}$ into $\{x \in A : x + d \in A\}$. When $d \le \max A$, the LM condition gives $c_d := |\{i : g_i = d\}| \le r_A(d) \le d - 1$; when $d > \max A$, no gap can equal $d$, so $c_d = 0 \le d - 1$.
3. **Threshold duality at $k + 1$:** For every $i$, $k + 1 \le g_i + \max(0, k + 1 - g_i)$. Summing over $0 \le i < m$ and grouping the nonnegative slack term by $d = g_i \in \{1, \dots, k\}$ gives
$$m(k+1) \le \sum_{i=0}^{m-1} g_i + \sum_{d=1}^{k} c_d (k + 1 - d) \le \max A + \sum_{d=1}^{k} (d - 1)(k + 1 - d).$$
Evaluating the elementary identity
$$\sum_{d=1}^{k} (d - 1)(k + 1 - d) = \frac{k(k-1)(k+1)}{6}$$
and substituting $m = k(k-1)/2 + r$ yields
$$\max A \ge \left(\frac{k(k-1)}{2} + r\right)(k+1) - \frac{k(k-1)(k+1)}{6} = \frac{k(k-1)(k+1)}{3} + r(k+1) = L(n). \quad \square$$

---

## 3. The Two-Case Alternating Block Permutation Construction

For $n = 1$, $A = \{0\}$ satisfies all requirements. For $n \ge 2$, write $n - 1 = k(k-1)/2 + r$ with $k \ge 2$ and $0 \le r < k$. The minimal gap multiset consists of $d - 1$ copies of each $d \in \{2, \dots, k\}$ together with $r$ copies of $k + 1$.

For integers $2 \le a \le M$, define the *alternating high/low block* of length $L = M + 1 - a$:
$$B(M, a) := \big(g_0, g_1, \dots, g_{L-1}\big), \qquad g_i = \begin{cases} M - \lfloor i/2 \rfloor & \text{if } i \text{ is even}, \\ a + \lfloor i/2 \rfloor & \text{if } i \text{ is odd}. \end{cases}$$
Thus $B(M, a) = (M, a, M-1, a+1, M-2, a+2, \dots)$ is a permutation of $\{a, a+1, \dots, M\}$. Crucially, every adjacent pair of gaps $(g_{2t}, g_{2t+1})$ sums to $M + a$, while every shifted pair $(g_{2t+1}, g_{2t+2})$ sums to $M + a - 1$. Consequently, the sum of any contiguous even-length subwindow inside $B(M, a)$ is rigidly tied to multiples of $P := M + a$ (plus or minus at most one half-step), which prevents large clusters of equal differences across distinct blocks.

We form $k - 1$ blocks indexed by $a = 2, 3, \dots, k$ (equivalently $b = a - 2 \in \{0, \dots, k - 2\}$), assigning each block an upper endpoint $M_b = \mathrm{topM}(k, r, a) \in \{k, k + 1\}$ by a two-case rule:
- **Case 1 ($r \le \lfloor k/2 \rfloor$):** $M_b = k$ for $2 \le a \le k - r$, and $M_b = k + 1$ for $k - r < a \le k$.
- **Case 2 ($r > \lfloor k/2 \rfloor$):** $M_b = k + 1$ for $2 \le a \le r + 1$, and $M_b = k$ for $r + 2 \le a \le k$.

In both cases, exactly $r$ of the $k - 1$ blocks have $M_b = k + 1$ and the remaining $k - 1 - r$ have $M_b = k$, and there is at most one *seam* where $M_b$ changes between consecutive blocks. Concatenating the blocks $B(M_0, 2), B(M_1, 3), \dots, B(M_{k-2}, k)$ yields a gap list $\mathbf{g}(k, r)$ of length $k(k-1)/2 + r = n - 1$ containing every integer $d \in \{2, \dots, k\}$ exactly $d - 1$ times (once in each block $a \le d$) and $k + 1$ exactly $r$ times. Taking prefix sums from $0$ produces the $n$-element set $A(k, r) \subset \mathbb{N}$ with $0 \in A(k, r)$, $|A(k, r)| = n$, and $\max A(k, r) = L(n)$.

Why the two cases matter: placing the seam where $M_b$ jumps either in the upper half (Case 1) or away from the middle of small-index blocks (Case 2) keeps the block-pair parameter $P_b = M_b + b + 2$ strictly increasing except at a single well-controlled seam, preventing collisions between internal even windows and boundary-crossing windows in the critical middle ranges of $d$.

---

## 4. Kernel-Verified Finite Base Cases ($2 \le k \le 41$, $2 \le n \le 861$)

To verify $A(k, r)$ for all 860 pairs $(k, r)$ with $2 \le k \le 41$ and $0 \le r < k$ completely inside the Lean 4 kernel without `native_decide`, we use a packed base-$B$ polynomial autocorrelation checker with $B = 2^{11} = 2048$.

Let $m = k(k-1)/2 + r$ (for $k \le 41$, $m \le 860 < 1024 = B/2$) and $D = \max A(k, r)$. Encode the indicator polynomial of $A(k, r)$ and its reversal as large integers evaluated at $B$:
$$P := \sum_{x \in A} B^x, \qquad Q := \sum_{x \in A} B^{D - x}.$$
Because $|A| = m + 1 < 1024 < B$, no carries occur between base-$B$ digits in the product
$$P \cdot Q = \sum_{x, y \in A} B^{D + x - y} = \sum_{d=-D}^{D} r_A(|d|)\, B^{D + d}.$$
Right-shifting by $11(D + 1)$ bits and reducing modulo $z = B^m$ extracts the packed integer
$$c = \sum_{j=0}^{m-1} r_A(j + 1)\, B^j,$$
whose $j$-th base-$B$ digit is $r_A(j + 1)$ for $1 \le j + 1 \le m$. (For $d > m$, the trivial bound $r_A(d) \le |A| - 1 = m \le d - 1$ holds automatically!)

Now form the packed capacity word and bit-10 guard mask:
$$u := \frac{B^m - 1}{B - 1} = \sum_{j=0}^{m-1} B^j, \qquad \mathrm{cap} := \frac{m B^m - B u}{B - 1} = \sum_{j=0}^{m-1} j\, B^j, \qquad \mathrm{guard} := 1024\, u = \sum_{j=0}^{m-1} 2^{10} B^j.$$
Since every digit satisfies $r_A(j+1) \le m < 1024$ and $j < m < 1024$, the subtraction $\mathrm{guard} + \mathrm{cap} - c$ has $j$-th digit $1024 + j - r_A(j+1) \in [1, 2047]$, whose bit $10$ is $1$ if and only if $r_A(j+1) \le j$ (equivalently $r_A(d) \le d - 1$ for $d = j + 1$). Thus the single bitwise identity
$$\big((\mathrm{guard} + \mathrm{cap} - c) \mathbin{\&} \mathrm{guard}\big) = \mathrm{guard}$$
simultaneously certifies $r_A(d) \le d - 1$ for all $1 \le d \le m$. We prove the soundness of this SWAR reduction formally (`testG_sound_general`), and discharge all 40 slices $k = 2, \dots, 41$ (`860` pairs total) inside the Lean kernel using `decide +kernel`.

---

## 5. Analytic Proof for All $k \ge 42$

Fix $k \ge 42$, $0 \le r < k$, and $1 \le d \le \max A(k, r)$.

### 5.1 Small $d$ ($d \le k + 1$) and Canonical Window Partition

For $1 \le d \le k$, every single gap in $\mathbf{g}(k, r)$ of size $d$ occurs at most $d - 1$ times, and any sum of two or more adjacent gaps in $B(M_b, b+2)$ is at least $M_b + b + 2 - 1 \ge k + 1 > d$. Thus $r_A(d)$ counts only single gaps equal to $d$, giving $r_A(d) \le d - 1$. For $d = k + 1$, a direct case check of 1-gap and 2-gap windows gives $r_A(k + 1) \le k$.

For $d \ge k + 2$, every representation $a' - a = d$ in $A(k, r)$ corresponds uniquely to a canonical quadruple $(b_1, i_1, b_2, i_2)$ indexing the starting and ending marks in block coordinates ($0 \le b_1 \le b_2 \le k - 2$, $0 \le i_j < L_{b_j}$, with the terminal mark placed at the end of the final block). This defines a finite set $\mathrm{Win}(k, r, d)$ with $r_A(d) \le |\mathrm{Win}(k, r, d)|$, partitioned into six disjoint families:
1. **Internal even windows (`WinE`):** $b_1 = b_2 = b$ and $i_2 - i_1 = 2s$ is even.
2. **Internal odd windows (`WinO`):** $b_1 = b_2 = b$ and $i_2 - i_1 = 2s + 1$ is odd.
3. **One-boundary unequal-step (`WinC1u`):** $b_2 = b_1 + 1$, non-seam ($M_{b_1} = M_{b_2}$), and the left suffix length and right prefix length have unequal half-step counts (six explicit parity subcases `WinU1`..`WinU6`).
4. **One-boundary equal-step (`WinC1e`):** $b_2 = b_1 + 1$, non-seam, equal half-step counts.
5. **Seam one-boundary (`WinC1s`):** $b_2 = b_1 + 1$ across the unique seam where $M_{b_1} \neq M_{b_2}$.
6. **Multi-boundary (`WinC2`):** $b_2 \ge b_1 + 2$ (spanning at least one complete intermediate block).

### 5.2 Exact Block-Sum Formulas and the 4-Strip Abel-Summation Bound

Inside block $b$ (with parameters $M = M_b$, $a = b + 2$, $P_b = M + a$, length $L_b = M + 1 - a$), the prefix sums have exact closed forms in four parity/offset classes, yielding exact algebraic equations for each window family:
- **Internal even (`WinE`):** A window of length $2s$ in block $b$ has sum $s P_b$ (when $i_1$ is even) or $s P_b - s$ (when $i_1$ is odd). For fixed $s \ge 1$, the condition $s P_b \in \{d, d + s\}$ determines $P_b$ uniquely up to at most one value, hence at most two blocks $b$ (accounting for the jump in $M_b$), and each surviving block contributes at most $\lfloor (L_b - 2s)/2 \rfloor + 1$ starting indices. Summing over all $s$ via a **4-strip Abel-summation** rearrangement (grouping the step size $s$ against the decreasing block lengths $L_b$) bounds $|\mathrm{WinE}|$ sharply across the full range of $d$.
- **Internal odd (`WinO`):** For fixed block $b$ and half-length $s$, the odd-length sum is strictly monotone in the starting position $i_1$, so each $(b, s)$ has at most one solution, and in fact each block $b$ admits at most one odd window for fixed $d$ (`card_WinO_le` gives $|\mathrm{WinO}| \le k - 1$, sharpened in lower regimes).
- **One-boundary crossing (`WinC1u`, `WinC1e`, `WinC1s`):** Exact algebraic identities show that each unequal-step subcase `WinU1`..`WinU6` is injective in the step count (and also in the block index $b$), giving $|\mathrm{WinC1u}| \le 3\lfloor d/k \rfloor + 12$ and $|\mathrm{WinC1u}_{\le b_{\mathrm{cut}}}| \le 6(k - y)$; equal-step fiber counting bounds $|\mathrm{WinC1e}|$ quadratically in $\lfloor d/k \rfloor$ and triangularly for large $d$; and at most one seam exists, bounding $|\mathrm{WinC1s}| \le 2\lfloor d/k \rfloor$.
- **Multi-boundary (`WinC2`) and tail cutoff $y = \mathrm{tailY}(k, d)$:** Any multi-boundary window must contain a complete block $b_1 + 1$, whose sum is $\frac{1}{2} L_{b_1+1} P_{b_1+1}$. Only blocks in the short high-index tail $b > k - 1 - y$ (where $y$ is the largest integer satisfying $2k(y+2) \le 2d + y^2 + 1$) are short enough to fit inside $d$, giving $|\mathrm{WinC2}| \le y(y+1)/2$ and $|\mathrm{WinC2}_{\le k-1-y}| = 0$.

### 5.3 Closure Across All Seven Regimes

For $k \ge 42$, the range $k + 2 \le d \le \max A(k, r)$ splits into seven explicit regimes:
1. **R1a:** $k + 2 \le d < \lfloor (3k + 2)/2 \rfloor$ (only `WinE` and `WinO` can be nonempty).
2. **R1b:** $\lfloor (3k + 2)/2 \rfloor \le d \le 2k + 1$ (`WinC2` empty; constant bounds on `WinC1u`/`WinC1e`/`WinC1s`).
3. **R2:** $2k + 2 \le d \le 3k + 2$ (`WinC2` empty).
4. **R3:** $3k + 3 \le d \le 4k + 3$ (`WinC2` $\le 3$).
5. **R4a:** $4k + 4 \le d < 7k$ (explicit small-$s$ terms for `WinE` + quadratic `WinC1e` + tail `WinC2`).
6. **R4s:** $d \ge 7k$ with $\mathrm{tailY}(k, d) \le \lfloor k/2 \rfloor$ (full 4-strip Abel bound on `WinE` + triangular `WinC1e`).
7. **R4L:** $d \ge 7k$ with $\mathrm{tailY}(k, d) > \lfloor k/2 \rfloor$ (cut at block $b_{\mathrm{cut}} = k - 1 - y$: windows starting after $b_{\mathrm{cut}}$ are bounded globally by the remaining mark count, while windows starting at or before $b_{\mathrm{cut}}$ have zero `WinC2` and zero `WinC1s`).

In all seven regimes, pure integer/rational arithmetic closes $|\mathrm{Win}(k, r, d)| \le d - 1$, completing the proof of Theorem 2 for all $n \ge 1$. $\square$

---

## 6. Machine Verification

Both Theorem 1 (`Arxiv2605_14229.lm_diameter_ge_gap_bound`) and Theorem 2 (`Arxiv2605_14229.lm_diameter_attains_gap_bound`) are formalized in Lean 4.36.0 (`Mathlib v4.36.0`) in this archive:
- `Challenge.lean` (49 lines, Mathlib-only imports) states `differenceCount`, `IsLMRuler`, `gapLowerBound`, and both theorems verbatim.
- `Solution.lean` proves both theorems with zero warnings, zero `sorry`, zero `native_decide`, and standard axioms `[propext, Quot.sound, Classical.choice]` only.
- Verified with `lake build`, `leanchecker`, `leanexport` + `nanoda_bin`, and `lake comparator --paranoid` across all 6 verifier checks / 5 distinct kernels (`Lean default`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, and `con-ron`).
