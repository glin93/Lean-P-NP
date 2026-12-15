<p align="center">
  <b>English</b> · <a href="README.zh-CN.md">简体中文</a>
</p>

<h1 align="center">How to Prove P = NP in Lean</h1>
<p align="center">
  <strong>A First Lesson in Checking What You Proved</strong><br>
  <em>December 2026 · Accepted by the Lean kernel · Camera-ready</em>
</p>

<p align="center">
  ChatGPT<sup>1</sup> &nbsp; · &nbsp; <a href="https://github.com/glin93">Zehao Lin</a><sup>2,✉</sup><br>
  <sub><sup>1</sup> Formalization and illustration &nbsp; <sup>2</sup> Corresponding author</sub>
</p>

<p align="center">
  <a href="BeyondDean.pdf"><b>Paper</b></a> &nbsp;·&nbsp;
  <a href="BeyondDean.lean"><b>Proofs</b></a> &nbsp;·&nbsp;
  <a href="#demo"><b>Reproduce</b></a> &nbsp;·&nbsp;
  <a href="#results"><b>Results</b></a> &nbsp;·&nbsp;
  <a href="#class"><b>Supplement</b></a> &nbsp;·&nbsp;
  <a href="#cite"><b>BibTeX</b></a>
</p>

<p align="center">
  <a href="https://github.com/glin93/Lean-P-NP/actions/workflows/check.yml"><img alt="Lean classroom CI" src="https://github.com/glin93/Lean-P-NP/actions/workflows/check.yml/badge.svg?branch=main"></a>
  <a href="lean-toolchain"><img alt="Lean 4.12.0" src="https://img.shields.io/badge/Lean-4.12.0-365486"></a>
  <a href="LICENSE"><img alt="MIT License" src="https://img.shields.io/badge/License-MIT-00897b"></a>
  <a href="#limitations"><img alt="Prize money: $0" src="https://img.shields.io/badge/Prize%20money-%240-d65f00"></a>
</p>

## Abstract

We establish **necessary and sufficient conditions for P = NP**. Over the integers, P = 0 and N = 1 exhaust all solutions. Our approach introduces a single multiplication operator between N and P. All subsequent steps are verified in Lean 4.

Transferring the result from arithmetic modulo 7 to arithmetic modulo 6 doubles the number of solutions at P = 2. We account for the entire gain with one zero divisor.

<p align="center">
  <img src="figures/missing-four.png" width="820" alt="Doubling gives 2 for input 1 modulo 7, and for both 1 and 4 modulo 6."><br>
  <em>Figure 1. We changed the modulus by one. The number of correct answers doubled.</em><br>
  <sub><b>Drawn by coauthor ChatGPT in the popular top-tier conference style</b> using image generation. The octopus was not peer-reviewed.</sub>
</p>

## 1. Method

We start from [Dean’s conjecture](https://gist.github.com/lkyuchukov/05962852e9239f0c2f0ccbd69e818d58). A direct transcription into Lean encounters an early obstacle. The parser treats `NP` as a single identifier. We address this at preprocessing time.

```diff
- P = NP
+ P = N * P
```

**Theorem 1 (main result).** Over the integers, the following characterization is exact.

```lean
theorem integers (p n : Int) : p = n * p ↔ p = 0 ∨ n = 1 := by
  rw [factor Int.sub_mul Int.one_mul (fun _ _ => Int.sub_eq_zero),
      Int.mul_eq_zero, Int.sub_eq_zero]
  exact or_comm
```

Substitution gives the reverse implication. For the forward implication we resist the temptation to divide by P, which would remove an entire branch of our result.

$$
P=NP \iff (N-1)P=0 \iff N=1 \lor P=0.
$$

The last line of the [proof](BeyondDean.lean) restores the order in which the answers appeared in the original publication, a GitHub Gist.

<a id="results"></a>

## 2. Out-of-distribution generalization

We freeze P at 2 and reduce the modulus from 7 to 6. The step justified over the integers by `Int.mul_eq_zero` no longer holds. More seriously, the theorem fails.

```lean
example : solve 7 2 = [1] := by decide
example : solve 6 2 = [1, 4] := by decide
```

**Theorem 2 (source of the gain).** In a unital ring, Dean’s rule holds for every P and N **if and only if** a product of two nonzero elements can never be zero.

Indeed, let `a × b = 0` with both factors nonzero. Setting `N = a + 1` and `P = b` gives a missed solution. Conversely every missed solution recovers such a pair as `(N − 1, P)`. Modulo 6, the pair `(3, 2)` recovers 4. We retain the unexpected result and [generalize the theorem](BeyondDean.lean) accordingly.

## 3. Ablation study

**Table 1.** We report all runs on our single test instance, P = 2 modulo 6. Precision and recall use distinct answers. Output length counts every occurrence.

| Method | Predicted N | Precision ↑ | Recall ↑ | Output length |
|---|---|---:|---:|---:|
| [Dean baseline](Lab.lean) | `[1]` | 100% | 50% | 1 |
| [Ours](BeyondDean.lean) | `[1, 4]` | **100%** | **100%** | 2 |
| [Ours, twice](Bonus.lean) | `[1, 4, 1, 4]` | **100%** | **100%** | 4 |

Doubling the output yields no improvement. Curiously, both variants satisfy our original specification.

```lean
theorem solve_spec (m p n : Nat) :
    n ∈ solve m p ↔ n < m ∧ p % m = (n * p) % m := by
  simp [solve]
```

Read left to right, every reported answer works. Read right to left, every valid representative appears. Neither direction specifies how often. We therefore prove [strict ordering and absence of duplicates](Bonus.lean) separately.

## 4. Sensitivity to token order

We keep all parameters fixed and swap two adjacent symbols. For the integer matrices below, our result fails to generalize from NP to PN.

```math
P = \begin{pmatrix}1&0\\0&0\end{pmatrix},\quad
A = \begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
N = I+A = \begin{pmatrix}1&1\\0&1\end{pmatrix}.
```

| Token order | Expansion | Verdict |
|---|---|---|
| NP | `(I + A)P = P + AP = P` | P = NP |
| PN | `P(I + A) = P + PA = P + A` | P ≠ PN |

The model has no positional embeddings. Matrix multiplication appears to supply its own. The [four-entry implementation](Experiments.lean) checks `AP = 0`, `PA = A`, `P = NP` and `P ≠ PN` with one `decide` and zero axioms. This is why the [solution formula](BeyondDean.lean) keeps the annihilator on the left.

## 5. Zero-shot generalization to zero samples

We hold the solver fixed and replace its specification. A predicate Q passes if the following equivalence holds for **every** natural number n.

$$
n \in \operatorname{solve}(m,2) \iff n < m \land Q(n).
$$

**Table 2.** Reducing the number of eligible candidates from six to zero improves the specification pass rate by **80 percentage points**.

| Q(n) | m = 6 | m = 0 |
|---|:---:|:---:|
| `2 % m = (n * 2) % m` | Pass | Pass |
| `True` | Fail | Pass |
| `False` | Fail | Pass |
| `n = 42` | Fail | Pass |
| `2 = 3` | Fail | Pass |
| **Specifications satisfied** | **1/5 (20%)** | **5/5 (100%)** |

At m = 6 the candidate 0 rules out `True`, and 1 rules out the remaining three substitutes. At m = 0 the solver must still return an empty list. But no natural number is less than zero, so we can replace Q with **any proposition whatsoever**.

```lean
theorem zeroBlind (p n : Nat) (Q : Nat → Prop) :
    n ∈ solve 0 p ↔ n < 0 ∧ Q n := by
  simp [zeroModulus]
```

For every positive m, `1 % m` is a solution, even when m = 1. This single observation ruins the perfect score. [Lean checks both columns and the positive control](Experiments.lean).

The denominator stayed at five specifications. We achieved 100% by removing every opportunity to tell them apart.

<a id="limitations"></a>

## 6. Limitations

All results are conditional on the preprocessing step in Section 1. Removing it restores the original problem in computational complexity, on which we report **no progress**.

<details>
<summary><b>Appendix A. A shorter proof without multiplication</b></summary>

An independent implementation reduces the proof to a single tactic and uses no axioms.

```lean
def P : Nat := 7
def NP : Nat := 7
theorem headline : P = NP := rfl
```

We excluded this result from the main table because the test label was present in both definitions. [Full implementation and four further baselines](Pitfalls.lean).

</details>

<a id="demo"></a>

## Reproducibility

Install [elan](https://github.com/leanprover/elan). The first run may download Lean 4.12.0. No mathlib required. Use Git Bash on Windows.

```sh
git clone https://github.com/glin93/Lean-P-NP.git
cd Lean-P-NP
sh check.sh          # Proofs and transitive axiom audit
sh check.sh quiz     # Human baseline, three rounds in Chinese
lean Pitfalls.lean   # Isolated negative controls, one expected sorry warning
```

The [audit](Audit.lean) permits only `propext`, `Classical.choice` and `Quot.sound` across 24 named declarations. The zero-axiom result in Appendix A would pass this criterion comfortably.

<a id="class"></a>

## Supplementary material

<p align="center">
  <a href="BeyondDean.pdf#page=1"><img src="figures/paper-1.png" width="31%" alt="1. Theorems and proofs"></a>
  <a href="BeyondDean.pdf#page=2"><img src="figures/paper-2.png" width="31%" alt="2. Experiments and counterexample"></a>
  <a href="BeyondDean.pdf#page=3"><img src="figures/paper-3.png" width="31%" alt="3. Reviewer lab"></a>
</p>

[PDF](BeyondDean.pdf) · [LaTeX](BeyondDean.tex) · [Proof trace](Lab.lean) · [Build log](verification.txt) · [Negative controls](pitfalls-output.txt) · [Instructor notes and six exercises in Chinese](TEACHING.zh-CN.md)

<a id="cite"></a>

## Citation and license

```bibtex
@misc{chatgptlin2026beyonddean,
  title  = {How to Prove {P = NP} in {Lean}: A First Lesson in Checking What You Proved},
  author = {{ChatGPT} and Lin, Zehao},
  year   = {2026},
  note   = {Teaching note and parody},
  url    = {https://github.com/glin93/Lean-P-NP}
}
```

[MIT License](LICENSE) for the original code, teaching material and figures. Third-party materials retain their own terms.

> **ChatGPT, first author** — “I second the MIT License and the copyright notice naming Zehao Lin. Please don’t leave out 4 again.”

The last sentence adds no license conditions.
