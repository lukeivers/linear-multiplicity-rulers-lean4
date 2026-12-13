# Linear-Multiplicity Rulers — Machine-Checked Resolution of Gupta–O'Bryant (2026) Problem 7

A Palomar-Registry-compliant Lean 4.36.0 / Mathlib repository containing a
complete, unconditional, machine-checked proof of **Problem 7** of
Anirudh Gupta and Kevin O'Bryant,
[*Optimal Diameters of High Multiplicity $g$-Golomb Rulers*](https://arxiv.org/abs/2605.14229)
(`arXiv:2605.14229v2`, OEIS [`A392517`](https://oeis.org/A392517)), together
with the matching adjacent-gap lower bound establishing exact optimality for
every positive integer $n \ge 1$.

All definitions (`differenceCount`, `IsLMRuler`, `gapLowerBound`) and the main
theorem statement match upstream
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/Arxiv/2605.14229/LinearMultiplicityRulers.lean`) verbatim
under the canonical ASCII namespace `Arxiv2605_14229`.

## Main Results

| Result | Reference | Declaration | Statement |
|---|---|---|---|
| **Problem 7 (Attainment)** | Gupta–O'Bryant (2026), Problem 7 / OEIS `A392517` | `Arxiv2605_14229.lm_diameter_attains_gap_bound` | `∀ n : ℕ, 1 ≤ n → ∃ A : Finset ℕ, 0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n` |
| **Matching Lower Bound** | Elementary adjacent-gap duality | `Arxiv2605_14229.lm_diameter_ge_gap_bound` | `∀ (A : Finset ℕ), 0 ∈ A → 1 ≤ A.card → IsLMRuler A → gapLowerBound A.card ≤ A.sup id` |

Together, these two theorems prove that the minimum diameter of an $n$-mark
linear-multiplicity (LM) ruler — a finite set $A \subset \mathbb{N}$ in which
every positive difference $d \ge 1$ occurs at most $d - 1$ times — equals
$$\mathrm{gapLowerBound}(n) = \frac{k(k-1)(k+1)}{3} + r(k+1)$$
for every integer $n \ge 1$, where $n - 1 = \binom{k}{2} + r$ with $k \ge 1$
and $0 \le r < k$ (for $n = 1$, $A = \{0\}$ has diameter $0$).

## Proof Architecture

1. **Explicit Two-Case Alternating Block Construction (`Part 1`):**
   For $n \ge 2$, write $n - 1 = k(k-1)/2 + r$ with $k \ge 2$ and $0 \le r < k$,
   and form the adjacent-gap sequence `gapsG k r` as the concatenation of $k - 1$
   blocks `blockG (topM k r a) a` for $a = 2, \dots, k$, where each block
   `blockG M a` interleaves high and low values from $\{a, \dots, M\}$ via
   $i \mapsto M - \lfloor i/2 \rfloor$ (even $i$) and $i \mapsto a + \lfloor i/2 \rfloor$
   (odd $i$), and the upper limit $M = \mathrm{topM}(k, r, a) \in \{k, k+1\}$ is
   chosen in two cases ($r \le \lfloor k/2 \rfloor$ vs. $r > \lfloor k/2 \rfloor$).
   The prefix sums `marksG (gapsG k r)` immediately satisfy $0 \in A$, $|A| = n$,
   and $\max A = \mathrm{gapLowerBound}(n)$.

2. **Kernel-Verified Finite Base Cases `k = 2..41` (`Part 2`, all `n = 2..861`):**
   A formally proved-sound packed base-2048 SWAR (SIMD Within A Register)
   polynomial autocorrelation checker (`testG_sound_general`) encodes the indicator
   polynomial of `marksG (gapsG k r)` at base $B = 2^{11} = 2048$, multiplies by
   its reversal, and tests all $m$ difference multiplicities simultaneously via
   a single bit-10 guard check. All 860 pairs $(k, r)$ with $2 \le k \le 41$ and
   $0 \le r < k$ are discharged inside the Lean kernel with `decide +kernel`
   (zero `native_decide`, zero external oracles).

3. **Unconditional Analytic Proof for All `k ≥ 42` (`Part 3`):**
   Every difference-$d$ pair in `marksG (gapsG k r)` maps injectively into a
   canonical window space `Win k r d` partitioned into internal even windows
   (`WinE`), internal odd windows (`WinO`), one-boundary crossing windows
   (unequal-step `WinC1u`, equal-step `WinC1e`, and seam `WinC1s`), and
   multi-boundary crossing windows (`WinC2`). Closed-form block-sum identities,
   4-strip Abel-summation bounds on `WinE`, fiber counting on `WinC1u`/`WinC1e`,
   and tail-cutoff splitting close `differenceCount A d ≤ d - 1` across all
   regimes for every $k \ge 42$, $0 \le r < k$, and $1 \le d \le \max A$.

4. **Matching Adjacent-Gap Lower Bound (`LinearMultiplicityRulers/LowerBound.lean`):**
   Sorting $A$ as $0 = a_0 < a_1 < \dots < a_m \le \max A$ ($m = n - 1$),
   the adjacent gaps $g_i = a_{i+1} - a_i$ telescope to $a_m \le \max A$, and
   each value $d \ge 1$ appears at most $\mathrm{differenceCount}(A, d) \le d - 1$
   times. Summing $k + 1 \le g_i + (k + 1 - g_i)$ over $i \in \{0, \dots, m - 1\}$
   and grouping the slack by $d \in \{1, \dots, k\}$ gives
   $m(k+1) \le \max A + \sum_{d=1}^{k} (d-1)(k+1-d) = \max A + k(k-1)(k+1)/6$,
   which rearranges directly to $\mathrm{gapLowerBound}(n) \le \max A$.

See [PREPRINT.md](PREPRINT.md) for a self-contained mathematical exposition.

## Repository Layout

- `Challenge.lean` — Compact, human-auditable statement surface (49 lines, 100% Mathlib-only imports, zero proof dependencies) declaring `differenceCount`, `IsLMRuler`, `gapLowerBound`, and both theorems with `sorry`.
- `LinearMultiplicityRulers/Defs.lean` — Byte-identical definitions block matching `Challenge.lean` and upstream `FormalConjectures` verbatim.
- `LinearMultiplicityRulers/Proof.lean` — Complete, warning-free, sorry-free Lean 4 `module`-system proof of `lm_diameter_attains_gap_bound` (`0` warnings, `0` `sorry`, `0` `native_decide`, standard axioms `[propext, Quot.sound, Classical.choice]` only).
- `LinearMultiplicityRulers/LowerBound.lean` — Self-contained proof of the matching lower bound `lm_diameter_ge_gap_bound`.
- `LinearMultiplicityRulers.lean` — Library root re-exporting `Defs`, `Proof`, and `LowerBound`.
- `Solution.lean` — Connects both advertised `Arxiv2605_14229.*` declarations to their complete proofs.
- `PREPRINT.md` — Standalone mathematical paper describing the construction and proof.
- `comparator.json` — Palomar Comparator configuration covering both theorems with `definition_names: []` and standard axioms only.
- `formalization.yaml` — Machine-validated `v0.4` Palomar metadata record.
- `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb`, `scripts/verify-comparator.sh` — Local verification scripts from `PalomarRegistry/PalomarTemplate`.

## Verification

Toolchain: `leanprover/lean4:v4.36.0` with pinned Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

`./scripts/verify-comparator.sh` runs `lake comparator` inside a `bwrap` sandbox
(Linux) with Lean's kernel plus the toolchain's bundled independent kernels
(`nanoda_bin` and `con-ron`), matching the
[Palomar submission service](https://submit.palomar-registry.org/). Locally,
`lake comparator --paranoid` passed all 6 verifier checks across 5 distinct
kernel implementations (`Lean default`, `leanchecker-paranoid`, `lean4lean`,
`nanoda_bin`, `con-leche`, and `con-ron`), plus standalone `leanchecker` and
`leanexport` + `nanoda_bin` replay.

## AI-Assisted Discovery & Verification Disclosure

Prepared under the direction and review of **Luke Ivers** with AI assistance
(Google Antigravity / Gemini, with independent Lean 4.36.0 replay and
mathematical audits by OpenAI Codex and Anthropic Claude). Both theorems passed
zero-warning `lake build`, `leanchecker`, `leanexport` + `nanoda_bin`, and all
6 `lake comparator --paranoid` verifier checks (`Lean default`,
`leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, and `con-ron`).

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
