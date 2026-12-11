# Complete Characterization of Extremal Primitive Nonnegative Tensors (`FORM-21168`, Question 4.1)

[![unsolved-science PR #4898](https://img.shields.io/badge/unsolved--science-PR%20%234898-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4898)
[![Verify Lean 4](https://github.com/sntntHb/extremal-primitive-tensors-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/extremal-primitive-tensors-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25075930.svg)](https://doi.org/10.5281/zenodo.25075930)

This repository contains a complete, machine-verified resolution of **Question 4.1** from:

> Pingzhi Yuan, Zilong He, and Lihua You, *"New result and some open problems on the primitive degree of nonnegative tensors"*, `arXiv:1408.3457` (2014).

**Scope & Disjointness:** Strictly disjoint from PR `#2284` (which covers Conjecture 4.5, Question 4.2, and Questions 4.11/4.12 for $n \in \{2, 3\}$ and explicitly leaves Question 4.1 open) and PR `#1846` (`spec_audit` pinning Question 4.1).

---

## Verbatim Problem Statement

> **Question 4.1.** Characterize all nonnegative primitive tensors $\mathbb{A}$ of order $m$ and dimension $n$ with maximal primitive degree $\gamma(\mathbb{A}) = (n-1)^2 + 1$.

## Main Theorem (All Orders $m \ge 2$ and Dimensions $n \ge 2$)

Using $0$-indexed $\mathrm{Fin}\, n$ (matching $\{1, \dots, n\}$ via $n \leftrightarrow 0$ and $i \leftrightarrow i$ for $1 \le i \le n-1$), a nonnegative tensor $\mathbb{A}$ of order $m = k + 1 \ge 2$ ($k \ge 1$) and dimension $n \ge 2$ is primitive with $\gamma(\mathbb{A}) = (n-1)^2 + 1$ **if and only if**, up to simultaneous permutation of all $m$ indices (`ExtremalPrimitiveTensors.question_4_1_characterization`):

1. **Unique Majorization Matrix:** The zero-nonzero pattern of $M(\mathbb{A})$ equals the Wielandt matrix $M\sb 1$ ($0 \to 1 \to \dots \to n-1 \to \{0, 1\}$ in $\overleftarrow{D(M\sb 1)}$).
2. **Exact Off-Diagonal Support:** For every $u \in \mathrm{Fin}\, n$ and every non-constant tuple $\alpha = (i\sb 2, \dots, i\sb m) \in (\mathrm{Fin}\, n)^{m-1}$ with $a\sb {u i\sb 2 \cdots i\sb m} > 0$,

$$u \in N^+\sb {\overleftarrow{D(M\sb 1)}}(\{i\sb 2, \dots, i\sb m\}) \quad \text{or} \quad \big(n \ge 3 \;\land\; u = 2 \;\land\; 0 \in \{i\sb 2, \dots, i\sb m\}\big).$$

**Corollary (`boolean_interval_characterization`):** Up to permutation similarity, the zero-nonzero patterns of extremal primitive tensors form the exact Boolean interval $[Z(\mathbb{A}\sb 0), Z(\mathbb{A}\sb {\max})]$, recovering Wielandt's classical uniqueness theorem for $m = 2$, showing off-diagonal entries are unconstrained for $n = 2$, and explaining the paper's non-isomorphic example $\mathbb{A}\sb {n^2 - 3n + 2}$.

---

## Files

| File | Description |
| --- | --- |
| [`Solution.lean`](Solution.lean) | Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 2,082 lines) proving `primDegree_le_wielandt`, `question_4_1_characterization`, and `boolean_interval_characterization`. |
| [`verify_all.py`](verify_all.py) | Portable Python stdlib-only verifier performing exhaustive checks for $n = 2, 3$, Boolean interval & forbidden-pair strict-drop checks for $n = 2..7$, and exact Shao majorization power checks for $m = 3, n = 3, 4$. |
| [`REPORT.md`](REPORT.md) | Full technical report: verbatim problem statement, strict disjointness from PR `#2284`, December 2026 literature audit, complete proof architecture, and verification results. |

---

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean Solution.lean
python verify_all.py
```

Both commands exit with code `0`, zero warnings, and `#print axioms` confirms exclusively standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]` / `[Quot.sound]`).
