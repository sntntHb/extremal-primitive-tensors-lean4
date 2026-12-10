# Complete Characterization of Extremal Nonnegative Primitive Tensors (Question 4.1 of Yuan, He, and You, arXiv:1408.3457)

**Status:** `SOLVED_PART` (Complete resolution of **Question 4.1** of Yuan, He, and You, *New result and some open problems on the primitive degree of nonnegative tensors*, `arXiv:1408.3457`, strictly disjoint from existing PR `#2284`).

---

## 1. Problem Statement & Disjointness

From Section 4 of Pingzhi Yuan, Zilong He, and Lihua You (`arXiv:1408.3457`, *Linear Algebra and its Applications*, 2015):

> **Question 4.1:** Let $\mathbb{A}$ be a nonnegative primitive tensor with order $m$ and dimension $n$. If $\gamma(\mathbb{A}) = (n-1)^2 + 1$, can we give a characterization of such $\mathbb{A}$?

**Strict Disjointness from PR `#2284`:**
Existing PR `#2284` settled Conjecture 4.5, Question 4.2, and Questions 4.11/4.12 for $n \in \{2, 3\}$, and explicitly listed Question 4.1 as unaddressed / out of scope. This solution resolves **Question 4.1 completely for all orders $m \ge 2$ and all dimensions $n \ge 2$**, and does not touch any problem covered by PR `#2284`.

---

## 2. Main Result

For a nonnegative tensor $\mathbb{A} = (a\sb {i\sb 1 i\sb 2 \cdots i\sb m})$ of order $m = k + 1 \ge 2$ ($k \ge 1$) and dimension $n \ge 2$, its primitive degree $\gamma(\mathbb{A})$ depends solely on its zero-nonzero pattern $Z(\mathbb{A})$ via the monotone set operator $F\sb {\mathbb{A}} : 2^{[n]} \to 2^{[n]}$ of equation (2.2) of `arXiv:1408.3457`:

$$S\sb 0(\mathbb{A}, j) = \{j\}, \qquad S\sb {t+1}(\mathbb{A}, j) = \big\{ u \in [n] \;\big|\; \exists i\sb 2, \dots, i\sb m \in S\sb t(\mathbb{A}, j), \; a\sb {u i\sb 2 \cdots i\sb m} > 0 \big\}.$$

Using $0$-indexed vertices $\mathrm{Fin}\,n = \{0, 1, \dots, n - 1\}$ (matching the paper's $1$-indexed $\{1, \dots, n\}$ via $n \leftrightarrow 0$ and $i \leftrightarrow i$ for $1 \le i \le n - 1$), define the reversed Wielandt digraph arc relation $\mathrm{wielandtArc}\sb n(v, u)$ corresponding to the Wielandt matrix $M\sb 1$:

$$0 \to 1 \to 2 \to \dots \to n - 1 \to \{0, 1\},$$

i.e. $(v + 1 < n \land u = v + 1) \lor (v + 1 = n \land (u = 0 \lor u = 1))$.

### Theorem (Complete Characterization — Resolution of Question 4.1)
Let $m = k + 1 \ge 2$ ($k \ge 1$) and $n \ge 2$. A nonnegative tensor $\mathbb{A}$ of order $m$ and dimension $n$ is primitive with maximal primitive degree $\gamma(\mathbb{A}) = (n - 1)^2 + 1$ **if and only if**, up to simultaneous permutation of all $m$ indices (permutation similarity), the following two conditions hold:

1. **Unique Majorization Matrix Pattern:** The zero-nonzero pattern of the majorization matrix $M(\mathbb{A})$ equals the Wielandt matrix $M\sb 1$:

   $$\forall v, u \in \mathrm{Fin}\,n, \qquad a\sb {u v \cdots v} > 0 \iff \mathrm{wielandtArc}\sb n(v, u).$$

2. **Exact Off-Diagonal Support Condition:** For every $u \in \mathrm{Fin}\,n$ and every non-constant tuple $\alpha = (i\sb 2, \dots, i\sb m) \in (\mathrm{Fin}\,n)^{m-1}$ with $a\sb {u i\sb 2 \cdots i\sb m} > 0$,

   $$u \in N^+\sb {\overleftarrow{D(M\sb 1)}}(\{i\sb 2, \dots, i\sb m\}) \quad \text{or} \quad \big(n \ge 3 \;\land\; u = 2 \;\land\; 0 \in \{i\sb 2, \dots, i\sb m\}\big).$$

   (In the paper's $1$-indexed notation, $0$ is vertex $n$, so the second clause reads $n \ge 3 \land u = 2 \land n \in \{i\sb 2, \dots, i\sb m\}$.)

### Corollary (Boolean Interval Structure)
Up to permutation similarity, the set of zero-nonzero patterns of extremal nonnegative primitive tensors of order $m \ge 2$ and dimension $n \ge 2$ is the exact Boolean interval

$$Z(\mathbb{A}\sb 0) \le Z(\mathbb{A}) \le Z(\mathbb{A}\sb {\max}),$$

where:
- $\mathbb{A}\sb 0$ (`minimalWielandt`) has $M(\mathbb{A}\sb 0) = M\sb 1$ and all off-diagonal entries $0$;
- $\mathbb{A}\sb {\max}$ (`maximalWielandt`) has $M(\mathbb{A}\sb {\max}) = M\sb 1$ and every off-diagonal entry $(u, \alpha)$ satisfying Condition (2) set to $1$ (and all other entries $0$).

Special cases recovered immediately:
- **$m = 2$ (matrices):** There are no non-constant tuples $\alpha$, recovering **Wielandt's classical uniqueness theorem** ($Z(\mathbb{A}) \cong M\sb 1$).
- **$n = 2$ (all $m \ge 2$):** Every non-constant tuple $\alpha$ has support $\{0, 1\}$ with $N^+(\{0, 1\}) = \{0, 1\}$, so Condition (2) is automatic and off-diagonal entries are unconstrained.
- **Paper's example $\mathbb{A}\sb {n^2 - 3n + 2}$:** For $k = n^2 - 3n + 2$, its off-diagonal entries have $u = 1 \in N^+(\{1, n-1\})$, lying strictly inside the interval $[Z(\mathbb{A}\sb 0), Z(\mathbb{A}\sb {\max})]$.

---

## 3. Proof Architecture

1. **Fundamental Monotone Chain Lemma (`monotone_chain_full`):** If $S\sb t(\mathbb{A}, j) \subseteq S\sb {t+p}(\mathbb{A}, j)$ for some $p \ge 1$ and $|S\sb t(\mathbb{A}, j)| \ge c$, then primitivity forces $|S\sb {t + r p}(\mathbb{A}, j)|$ to strictly increase in $r$ until reaching $n$, so $S\sb {t + (n - c) p}(\mathbb{A}, j) = [n]$.
2. **Wielandt Bound & Uniqueness of $M(\mathbb{A})$ (`primDegree_le_wielandt`, `extremal_majArc_iso_wielandt`):**
   - For any vertex $j\sb 0$ achieving $\gamma\sb {j\sb 0}(\mathbb{A}) = (n-1)^2 + 1$, let $C$ be a sink strongly connected component of $D = \overleftarrow{D(M(\mathbb{A}))}$ reachable from $j\sb 0$.
   - Since $\mathbb{A}$ is primitive, $C$ contains a branching vertex $w$ ($d^+\sb D(w) \ge 2$), which lies on a closed walk in $C$ of length $1 \le p \le |C| - 1$.
   - The Monotone Chain Lemma yields $\gamma\sb {j\sb 0}(\mathbb{A}) \le d\sb D(j\sb 0, w) + 1 + (n - 2)p \le (n - 1) + 1 + (n - 2)(|C| - 1)$.
   - For $n \ge 3$, equality forces $|C| = n$ ($D$ strongly connected), $d\sb D(j\sb 0, w) = n - 1$ (a unique Hamiltonian path $v\sb 0 \to v\sb 1 \to \dots \to v\sb {n-1} = w$), $d^+\sb D(v\sb i) = 1$ for $0 \le i \le n - 2$, and no closed walk through $w$ of length $\le n - 2$, uniquely forcing $N^+\sb D(v\sb {n-1}) = \{v\sb 0, v\sb 1\}$, i.e. $M(\mathbb{A}) \cong M\sb 1$. (The $n = 2$ case is handled directly.)
3. **Exact Trajectory Rigidity (`S_seq_eq_wielandtSet_of_canonical`, `extremal_implies_perm_canonical`):**
   - Given $M(\mathbb{A}) = M\sb 1$, the $(n - 1)$-cycle $n - 1 \to 1 \to \dots \to n - 1$ gives $S\sb t(\mathbb{A}, n - 1) \subseteq S\sb {t + n - 1}(\mathbb{A}, n - 1)$ for all $t \ge 1$.
   - Any strict inclusion $S\sb t(\mathbb{A}, n - 1) \supsetneq S\sb t(\mathbb{A}\sb 0, n - 1)$ for some $1 \le t \le n^2 - 3n + 2$ boosts the cardinality by at least $1$, and stepping by $n - 1$ reaches $[n]$ by step $\le n^2 - 3n + 2$, forcing $\gamma(\mathbb{A}) \le (n - 1)^2 < (n - 1)^2 + 1$.
   - Hence $\gamma(\mathbb{A}) = (n - 1)^2 + 1 \iff S\sb t(\mathbb{A}, n - 1) = S\sb t(\mathbb{A}\sb 0, n - 1)$ for all $1 \le t \le n^2 - 3n + 2$.
4. **Closed-Form Off-Diagonal Support (`zero_mem_implies_one_mem_wielandtSet`, `offdiag_necessity`):**
   - **Sufficiency:** Every $S\sb t(\mathbb{A}\sb 0, n - 1)$ ($1 \le t \le n^2 - 3n + 1$) containing $0$ also contains $1$, so $2 \in N^+(1) \subseteq S\sb {t+1}(\mathbb{A}\sb 0, n - 1)$.
   - **Necessity:** For every forbidden $(u, \alpha)$ failing Condition (2), an explicit $t \in [1, n^2 - 3n + 1]$ witnesses $\operatorname{supp}(\alpha) \subseteq S\sb t(\mathbb{A}\sb 0, n - 1)$ and $u \notin S\sb {t+1}(\mathbb{A}\sb 0, n - 1)$:
     - $u = 0$: $t = (n - 1)(n - 3) + (n - 2)$;
     - $3 \le u < n$: $t = (n - 1)(n - 3) + (u - 2)$;
     - $u = 2$ ($n \ge 4$): $t = (n - 1)(n - 4) + (n - 1)$;
     - $u = 1$ ($n \ge 4$): $t = (n - 1)(n - 4) + (n - 2)$.

---

## 4. Formal Verification & Independent Computational Checks

- **Standalone Lean 4 (`Solution.lean`, 2,069 lines):**
  - Compiled cleanly with Lean `v4.36.0` (`Init`-only, zero external imports, zero errors, zero warnings).
  - Verified axioms via `#print axioms`:
    - `ExtremalPrimitiveTensors.primDegree_le_wielandt`: `[propext, Classical.choice, Quot.sound]`
    - `ExtremalPrimitiveTensors.question_4_1_characterization`: `[propext, Classical.choice, Quot.sound]`
    - `ExtremalPrimitiveTensors.boolean_interval_characterization`: `[Quot.sound]`
- **Independent Python Verification (`verify_all.py`, stdlib-only):**
  - Test 1: Exhaustive enumeration over all monotone operators for $n = 2$ (2 extremal operators) and $n = 3$ (12 extremal operators = $3! \times 2$).
  - Test 2: Exact verification of $\gamma(\mathbb{A}\sb 0) = \gamma(\mathbb{A}\sb {\max}) = (n-1)^2 + 1$ and strict drop for all forbidden $(u, I)$ pairs across $n = 2, 3, 4, 5, 6, 7$ (0, 1, 10, 41, 126, 337 forbidden pairs respectively).
  - Test 3: Direct exact integer Shao majorization power $M(\mathbb{A}^k)$ verification for $m = 3, n \in \{3, 4\}$.
  - Test 4: Hygiene check on `Solution.lean`.
  - Result: **ALL VERIFICATION TESTS PASSED.**
