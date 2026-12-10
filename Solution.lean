/-
Complete Characterization of Extremal Nonnegative Primitive Tensors
Resolution of Question 4.1 of Yuan, He, and You (arXiv:1408.3457)

Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace ExtremalPrimitiveTensors

open Classical

/-- A zero-nonzero pattern of a nonnegative tensor of order `k + 1` (`k >= 1`)
    and dimension `n`, where `A u α` represents `a_{u, α(0), ..., α(k-1)} > 0`. -/
abbrev PosTensor (k n : Nat) := Fin n → (Fin k → Fin n) → Prop

/-- A permutation of `Fin n` packaged with its explicit inverse. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

/-- Simultaneous permutation of all tensor indices (permutation similarity). -/
def permTensor {k n : Nat} (σ : Perm n) (A : PosTensor k n) : PosTensor k n :=
  fun u α => A (σ.toFun u) (fun i => σ.toFun (α i))

/-- One step of the monotone set operator `F_A(S)` from equation (2.2) of Yuan-He-You. -/
def step {k n : Nat} (A : PosTensor k n) (S : Fin n → Prop) : Fin n → Prop :=
  fun u => ∃ α : Fin k → Fin n, (∀ i, S (α i)) ∧ A u α

/-- Iterated set operator `F_A^t(S)`. -/
def iterStep {k n : Nat} (A : PosTensor k n) : Nat → (Fin n → Prop) → (Fin n → Prop)
  | 0, S => S
  | t + 1, S => step A (iterStep A t S)

/-- The sequence `S_t(A, j)` starting from `{j}` at `t = 0`. -/
def S_seq {k n : Nat} (A : PosTensor k n) (t : Nat) (j : Fin n) : Fin n → Prop :=
  iterStep A t (fun v => v = j)

/-- A subset of `Fin n` is full if it contains every element. -/
def IsFull {n : Nat} (S : Fin n → Prop) : Prop :=
  ∀ u : Fin n, S u

/-- A tensor is `j`-primitive if `S_t(A, j) = [n]` for some `t >= 1`. -/
def IsJPrimitive {k n : Nat} (A : PosTensor k n) (j : Fin n) : Prop :=
  ∃ t : Nat, 1 ≤ t ∧ IsFull (S_seq A t j)

/-- A tensor is primitive if it is `j`-primitive for every `j`. -/
def IsPrimitive {k n : Nat} (A : PosTensor k n) : Prop :=
  ∀ j : Fin n, IsJPrimitive A j

/-- `HasPrimDegree A g` means `A` is primitive with primitive degree `γ(A) = g`. -/
def HasPrimDegree {k n : Nat} (A : PosTensor k n) (g : Nat) : Prop :=
  1 ≤ g ∧ (∀ j : Fin n, IsFull (S_seq A g j)) ∧
  (∃ j : Fin n, ∀ t : Nat, 1 ≤ t → t < g → ¬ IsFull (S_seq A t j))

/-- Reversed digraph arc of the majorization matrix `M(A)`: `(v, u)` iff `a_{u, v, ..., v} > 0`. -/
def majArc {k n : Nat} (A : PosTensor k n) (v u : Fin n) : Prop :=
  A u (fun _ => v)

/-- Reversed digraph arc of the Wielandt matrix `M_1` on `0`-indexed `Fin n`:
    `0 -> 1 -> 2 -> ... -> n-1 -> {0, 1}`. -/
def wielandtArc (n : Nat) (v u : Fin n) : Prop :=
  (v.val + 1 < n ∧ u.val = v.val + 1) ∨
  (v.val + 1 = n ∧ (u.val = 0 ∨ u.val = 1))

/-- The minimal extremal tensor `A_0`: majorization matrix `M_1`, zero off-diagonal entries. -/
def minimalWielandt (k n : Nat) : PosTensor k n :=
  fun u α => (∀ i j : Fin k, α i = α j) ∧ ∃ i : Fin k, wielandtArc n (α i) u

/-- The maximal extremal tensor `A_max`: majorization matrix `M_1`, plus all allowed
    off-diagonal entries. -/
def maximalWielandt (k n : Nat) : PosTensor k n :=
  fun u α =>
    (∃ i : Fin k, wielandtArc n (α i) u) ∨
    ((∃ i j : Fin k, α i ≠ α j) ∧ 3 ≤ n ∧ u.val = 2 ∧ ∃ i : Fin k, (α i).val = 0)

/-- Canonical extremal condition on `A`: `M(A)` has pattern `M_1` and every positive entry
    lies in `maximalWielandt`. -/
def IsExtremalCanonical {k n : Nat} (A : PosTensor k n) : Prop :=
  (∀ v u : Fin n, majArc A v u ↔ wielandtArc n v u) ∧
  (∀ u : Fin n, ∀ α : Fin k → Fin n, A u α → maximalWielandt k n u α)

/-! ### Section 1: Basic properties of `step`, `iterStep`, and permutations -/

theorem step_mono {k n : Nat} {A : PosTensor k n} {S T : Fin n → Prop}
    (h : ∀ v, S v → T v) : ∀ u, step A S u → step A T u := by
  intro u ⟨α, hα, hA⟩
  exact ⟨α, fun i => h (α i) (hα i), hA⟩

theorem iterStep_mono {k n : Nat} {A : PosTensor k n} (t : Nat) {S T : Fin n → Prop}
    (h : ∀ v, S v → T v) : ∀ u, iterStep A t S u → iterStep A t T u := by
  induction t with
  | zero => exact h
  | succ t ih => exact step_mono ih

theorem iterStep_add {k n : Nat} (A : PosTensor k n) (a b : Nat) (S : Fin n → Prop) :
    iterStep A (a + b) S = iterStep A b (iterStep A a S) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show iterStep A (a + b + 1) S = step A (iterStep A b (iterStep A a S))
    simp only [iterStep, ih]

theorem step_tensor_mono {k n : Nat} {A B : PosTensor k n}
    (hAB : ∀ u α, A u α → B u α) {S T : Fin n → Prop} (hST : ∀ v, S v → T v) :
    ∀ u, step A S u → step B T u := by
  intro u ⟨α, hα, hA⟩
  exact ⟨α, fun i => hST (α i) (hα i), hAB u α hA⟩

theorem iterStep_tensor_mono {k n : Nat} {A B : PosTensor k n}
    (hAB : ∀ u α, A u α → B u α) (t : Nat) {S T : Fin n → Prop} (hST : ∀ v, S v → T v) :
    ∀ u, iterStep A t S u → iterStep B t T u := by
  induction t with
  | zero => exact hST
  | succ t ih => exact step_tensor_mono hAB ih

theorem step_full_of_primitive {k n : Nat} {A : PosTensor k n}
    (hprim : IsPrimitive A) (hn : 1 ≤ n) : IsFull (step A (fun _ => True)) := by
  have j0 : Fin n := ⟨0, hn⟩
  obtain ⟨t, ht, hfull⟩ := hprim j0
  cases t with
  | zero => exact absurd ht (by omega)
  | succ t' =>
    intro u
    exact step_mono (fun _ _ => trivial) u (hfull u)

theorem iterStep_full_persist {k n : Nat} {A : PosTensor k n}
    (hstep : IsFull (step A (fun _ => True))) (t : Nat) {S : Fin n → Prop}
    (hS : IsFull S) : IsFull (iterStep A t S) := by
  induction t with
  | zero => exact hS
  | succ t ih =>
    intro u
    exact step_mono (fun v _ => ih v) u (hstep u)

theorem S_seq_full_mono {k n : Nat} {A : PosTensor k n}
    (hprim : IsPrimitive A) (hn : 1 ≤ n) {j : Fin n} {a b : Nat}
    (hab : a ≤ b) (ha : IsFull (S_seq A a j)) : IsFull (S_seq A b j) := by
  have hdiff : b = a + (b - a) := by omega
  rw [hdiff, S_seq, iterStep_add]
  exact iterStep_full_persist (step_full_of_primitive hprim hn) (b - a) ha

theorem S_seq_perm {k n : Nat} (σ : Perm n) (A : PosTensor k n) (t : Nat) (j u : Fin n) :
    S_seq (permTensor σ A) t j u ↔ S_seq A t (σ.toFun j) (σ.toFun u) := by
  induction t generalizing u with
  | zero =>
    constructor
    · intro h; subst h; rfl
    · intro h
      have := congrArg σ.invFun h
      rw [σ.left_inv, σ.left_inv] at this
      exact this
  | succ t ih =>
    constructor
    · rintro ⟨α, hα, hA⟩
      refine ⟨fun i => σ.toFun (α i), fun i => (ih (α i)).mp (hα i), hA⟩
    · rintro ⟨β, hβ, hA⟩
      refine ⟨fun i => σ.invFun (β i), ?_, ?_⟩
      · intro i
        exact (ih (σ.invFun (β i))).mpr (by rw [σ.right_inv]; exact hβ i)
      · show A (σ.toFun u) (fun i => σ.toFun (σ.invFun (β i)))
        have heq : (fun i => σ.toFun (σ.invFun (β i))) = β := by
          funext i; exact σ.right_inv (β i)
        rw [heq]
        exact hA

theorem hasPrimDegree_perm {k n : Nat} (σ : Perm n) (A : PosTensor k n) (g : Nat) :
    HasPrimDegree (permTensor σ A) g ↔ HasPrimDegree A g := by
  constructor
  · rintro ⟨hg, hfull, j, hj⟩
    refine ⟨hg, ?_, σ.toFun j, ?_⟩
    · intro j' u
      have := hfull (σ.invFun j') (σ.invFun u)
      rw [S_seq_perm, σ.right_inv, σ.right_inv] at this
      exact this
    · intro t ht1 htg hft
      apply hj t ht1 htg
      intro u
      rw [S_seq_perm]
      exact hft (σ.toFun u)
  · rintro ⟨hg, hfull, j, hj⟩
    refine ⟨hg, ?_, σ.invFun j, ?_⟩
    · intro j' u
      rw [S_seq_perm]
      exact hfull (σ.toFun j') (σ.toFun u)
    · intro t ht1 htg hft
      apply hj t ht1 htg
      intro u
      have := hft (σ.invFun u)
      rw [S_seq_perm, σ.right_inv, σ.right_inv] at this
      exact this

/-! ### Section 2: Cardinality of subsets of `Fin n` -/

noncomputable def countUpTo (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m + 1 => countUpTo P m + if P m then 1 else 0

noncomputable def card {n : Nat} (S : Fin n → Prop) : Nat :=
  countUpTo (fun i => ∃ h : i < n, S ⟨i, h⟩) n

theorem countUpTo_le (P : Nat → Prop) (m : Nat) : countUpTo P m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    unfold countUpTo
    split <;> omega

theorem countUpTo_mono {P Q : Nat → Prop} (m : Nat) (h : ∀ i < m, P i → Q i) :
    countUpTo P m ≤ countUpTo Q m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    unfold countUpTo
    have ihm := ih (fun i hi => h i (by omega))
    have hm := h m (by omega)
    split <;> split
    · omega
    · next hP hQ => exact absurd (hm hP) hQ
    · omega
    · omega

theorem countUpTo_lt_of_strict {P Q : Nat → Prop} (m : Nat)
    (h : ∀ i < m, P i → Q i) (hx : ∃ x < m, ¬ P x ∧ Q x) :
    countUpTo P m < countUpTo Q m := by
  induction m with
  | zero =>
    obtain ⟨x, hx, _⟩ := hx
    omega
  | succ m ih =>
    obtain ⟨x, hxm, hPx, hQx⟩ := hx
    unfold countUpTo
    by_cases hxlt : x < m
    · have ilt := ih (fun i hi => h i (by omega)) ⟨x, hxlt, hPx, hQx⟩
      have hm := h m (by omega)
      split <;> split
      · omega
      · next hP hQ => exact absurd (hm hP) hQ
      · omega
      · omega
    · have hxeq : x = m := by omega
      subst hxeq
      have ile := countUpTo_mono x (fun i hi => h i (by omega))
      rw [ite_eq_right_iff.mpr (fun h => absurd h hPx), ite_eq_left_iff.mpr (fun h => absurd hQx h)]
      omega

theorem countUpTo_eq_self_iff (P : Nat → Prop) (m : Nat) :
    countUpTo P m = m ↔ ∀ i < m, P i := by
  induction m with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ m ih =>
    unfold countUpTo
    have hle := countUpTo_le P m
    constructor
    · intro heq
      by_cases hPm : P m
      · rw [ite_eq_left_iff.mpr (fun h => absurd hPm h)] at heq
        have hm : countUpTo P m = m := by omega
        intro i hi
        by_cases hilt : i < m
        · exact ih.mp hm i hilt
        · have : i = m := by omega
          subst this; exact hPm
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hPm)] at heq
        omega
    · intro hall
      have hPm : P m := hall m (by omega)
      rw [ite_eq_left_iff.mpr (fun h => absurd hPm h), ih.mpr (fun i hi => hall i (by omega))]

theorem card_le {n : Nat} (S : Fin n → Prop) : card S ≤ n :=
  countUpTo_le _ n

theorem card_mono {n : Nat} {S T : Fin n → Prop} (h : ∀ v, S v → T v) :
    card S ≤ card T :=
  countUpTo_mono n (fun _ _ ⟨hi, hS⟩ => ⟨hi, h _ hS⟩)

theorem card_lt_of_strict {n : Nat} {S T : Fin n → Prop}
    (h : ∀ v, S v → T v) (hx : ∃ x : Fin n, ¬ S x ∧ T x) :
    card S < card T := by
  obtain ⟨x, hSx, hTx⟩ := hx
  apply countUpTo_lt_of_strict n (fun _ _ ⟨hi, hS⟩ => ⟨hi, h _ hS⟩)
  exact ⟨x.val, x.isLt, fun ⟨_, hS⟩ => hSx hS, ⟨x.isLt, hTx⟩⟩

theorem card_eq_n_iff {n : Nat} (S : Fin n → Prop) : card S = n ↔ IsFull S := by
  rw [card, countUpTo_eq_self_iff]
  constructor
  · intro h u
    obtain ⟨_, hS⟩ := h u.val u.isLt
    exact hS
  · intro h i hi
    exact ⟨hi, h ⟨i, hi⟩⟩

theorem card_ge_two {n : Nat} {S : Fin n → Prop} {x y : Fin n}
    (hne : x ≠ y) (hx : S x) (hy : S y) : 2 ≤ card S := by
  have h0 : card (fun _ : Fin n => False) = 0 := by
    unfold card
    have hle : ∀ k, countUpTo (fun i => ∃ _ : i < n, False) k = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ihk =>
        unfold countUpTo; rw [ihk]
        split
        · next h => exact False.elim h.2
        · rfl
    exact hle n
  have h1 : card (fun _ : Fin n => False) < card (fun v => v = x) :=
    card_lt_of_strict (fun _ f => False.elim f) ⟨x, fun f => f, rfl⟩
  have h2 : card (fun v => v = x) < card S :=
    card_lt_of_strict (fun v hv => hv ▸ hx) ⟨y, fun hyx => hne hyx.symm, hy⟩
  omega

/-- Pigeonhole principle on `Fin n`: any map `Fin (n + 1) → Fin n` has a collision. -/
theorem pigeonhole_fin {n : Nat} (f : Nat → Fin n) :
    ∃ a b : Nat, a < b ∧ b ≤ n ∧ f a = f b := by
  -- Proof by counting distinct values: if all `n + 1` values `f 0, ..., f n` were distinct,
  -- the subset `{f 0, ..., f k}` would have cardinality `k + 1`, giving `n + 1 <= n`.
  apply Classical.byContradiction
  intro h
  have hinj : ∀ a b, a < b → b ≤ n → f a ≠ f b := by
    intro a b hab hbn heq
    exact h ⟨a, b, hab, hbn, heq⟩
  have hcard : ∀ k ≤ n, k + 1 ≤ card (fun v => ∃ i ≤ k, f i = v) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : 0 < card (fun v => ∃ i ≤ 0, f i = v) := by
        have hlt := card_lt_of_strict (S := fun _ : Fin n => False)
          (T := fun v => ∃ i ≤ 0, f i = v) (fun _ h => False.elim h)
          ⟨f 0, fun h => h, ⟨0, Nat.le_refl 0, rfl⟩⟩
        omega
      omega
    | succ k ih =>
      have ihk := ih (by omega)
      have hlt : card (fun v => ∃ i ≤ k, f i = v) <
                 card (fun v => ∃ i ≤ k + 1, f i = v) := by
        apply card_lt_of_strict
        · intro v ⟨i, hi, hfi⟩; exact ⟨i, by omega, hfi⟩
        · refine ⟨f (k + 1), ?_, ⟨k + 1, Nat.le_refl _, rfl⟩⟩
          rintro ⟨i, hi, hfi⟩
          exact hinj i (k + 1) (by omega) hk hfi
      omega
  have hbig := hcard n (Nat.le_refl n)
  have hle := card_le (fun v => ∃ i ≤ n, f i = v)
  omega

/-! ### Section 3: Fundamental Monotone Chain Lemma -/

theorem monotone_chain_step {k n : Nat} {A : PosTensor k n}
    (hprim : IsPrimitive A) (hn : 1 ≤ n)
    {j : Fin n} {t p : Nat} (hp : 1 ≤ p)
    (hinc : ∀ u, S_seq A t j u → S_seq A (t + p) j u) :
    ∀ r : Nat, IsFull (S_seq A (t + r * p) j) ∨
      card (S_seq A t j) + r ≤ card (S_seq A (t + r * p) j) := by
  intro r
  induction r with
  | zero =>
    right; simp
  | succ r ih =>
    have hstep_r : ∀ u, S_seq A (t + r * p) j u → S_seq A (t + (r + 1) * p) j u := by
      have heq1 : t + (r + 1) * p = (t + p) + r * p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq1]
      show ∀ u, iterStep A (t + r * p) (fun v => v = j) u →
                iterStep A ((t + p) + r * p) (fun v => v = j) u
      rw [iterStep_add, iterStep_add]
      exact iterStep_mono (r * p) hinc
    rcases ih with hfull | hcard
    · left
      exact S_seq_full_mono hprim hn (by rw [Nat.add_mul]; omega) hfull
    · by_cases heq : ∀ u, S_seq A (t + (r + 1) * p) j u → S_seq A (t + r * p) j u
      · -- Equality holds, so the sequence `S_{t + (r + s) * p}` is constant for all `s`,
        -- hence must already be full because `A` is primitive.
        have hconst : ∀ s : Nat, ∀ u,
            S_seq A (t + (r + s) * p) j u → S_seq A (t + r * p) j u := by
          intro s
          induction s with
          | zero => intro u hu; exact hu
          | succ s ihs =>
            intro u hu
            have h1 : t + (r + (s + 1)) * p = (t + (r + 1) * p) + s * p := by
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
            have h2 : t + (r + s) * p = (t + r * p) + s * p := by
              rw [Nat.add_mul]; omega
            rw [h1, S_seq, iterStep_add] at hu
            have hu' : iterStep A (s * p) (S_seq A (t + r * p) j) u :=
              iterStep_mono (s * p) heq u hu
            rw [S_seq, ← iterStep_add, ← h2] at hu'
            exact ihs u hu'
        obtain ⟨M, _, hM⟩ := hprim j
        -- Pick `s = M` so `t + (r + M) * p >= M`.
        have hge : M ≤ t + (r + M) * p := by
          have : M ≤ M * p := Nat.le_mul_of_pos_right M hp
          rw [Nat.add_mul]; omega
        have hfullM : IsFull (S_seq A (t + (r + M) * p) j) :=
          S_seq_full_mono hprim hn hge hM
        left
        intro u
        exact hstep_r u (hconst M u (hfullM u))
      · -- Strict inclusion, so cardinality increases by at least 1.
        have hstrict : ∃ x : Fin n, ¬ S_seq A (t + r * p) j x ∧
                                      S_seq A (t + (r + 1) * p) j x := by
          apply Classical.byContradiction
          intro hno
          apply heq
          intro u hu
          apply Classical.byContradiction
          intro hnu
          exact hno ⟨u, hnu, hu⟩
        have hlt := card_lt_of_strict hstep_r hstrict
        right
        omega

theorem monotone_chain_full {k n : Nat} {A : PosTensor k n}
    (hprim : IsPrimitive A) (hn : 1 ≤ n)
    {j : Fin n} {t p c : Nat} (hp : 1 ≤ p)
    (hinc : ∀ u, S_seq A t j u → S_seq A (t + p) j u)
    (hc : c ≤ card (S_seq A t j)) :
    IsFull (S_seq A (t + (n - c) * p) j) := by
  rcases monotone_chain_step hprim hn hp hinc (n - c) with hfull | hcard
  · exact hfull
  · have hle := card_le (S_seq A (t + (n - c) * p) j)
    have hcn : c ≤ n := Nat.le_trans hc (card_le _)
    have heq : card (S_seq A (t + (n - c) * p) j) = n := by omega
    exact (card_eq_n_iff _).mp heq

/-! ### Section 4: Digraph walks, reachability, and sink SCCs -/

def Walk {n : Nat} (arc : Fin n → Fin n → Prop) : Nat → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | d + 1, u, v => ∃ w : Fin n, arc u w ∧ Walk arc d w v

def Reach {n : Nat} (arc : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  ∃ d : Nat, Walk arc d u v

theorem walk_trans {n : Nat} {arc : Fin n → Fin n → Prop} {d1 d2 : Nat} {u v w : Fin n}
    (h1 : Walk arc d1 u v) (h2 : Walk arc d2 v w) : Walk arc (d1 + d2) u w := by
  induction d1 generalizing u with
  | zero =>
    subst h1; simpa using h2
  | succ d1 ih =>
    obtain ⟨x, hux, hxv⟩ := h1
    have hadd : (d1 + 1) + d2 = (d1 + d2) + 1 := by omega
    rw [hadd]
    exact ⟨x, hux, ih hxv⟩

theorem reach_refl {n : Nat} (arc : Fin n → Fin n → Prop) (u : Fin n) : Reach arc u u :=
  ⟨0, rfl⟩

theorem reach_trans {n : Nat} {arc : Fin n → Fin n → Prop} {u v w : Fin n}
    (h1 : Reach arc u v) (h2 : Reach arc v w) : Reach arc u w := by
  obtain ⟨d1, hd1⟩ := h1
  obtain ⟨d2, hd2⟩ := h2
  exact ⟨d1 + d2, walk_trans hd1 hd2⟩

/-- Extracting intermediate vertices from a walk of length `d`. -/
theorem walk_split {n : Nat} {arc : Fin n → Fin n → Prop} {d : Nat} {u v : Fin n}
    (hw : Walk arc d u v) :
    ∃ f : Nat → Fin n, f 0 = u ∧ f d = v ∧ ∀ i < d, arc (f i) (f (i + 1)) := by
  induction d generalizing u with
  | zero =>
    subst hw
    exact ⟨fun _ => u, rfl, rfl, fun i hi => absurd hi (by omega)⟩
  | succ d ih =>
    obtain ⟨w, huw, hwd⟩ := hw
    obtain ⟨g, hg0, hgd, hga⟩ := ih hwd
    refine ⟨fun i => match i with | 0 => u | i + 1 => g i, rfl, hgd, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [hg0] using huw
    | succ i => exact hga i (by omega)

theorem walk_of_chain {n : Nat} {arc : Fin n → Fin n → Prop}
    (f : Nat → Fin n) (a b : Nat) (hab : a ≤ b)
    (harc : ∀ i, a ≤ i → i < b → arc (f i) (f (i + 1))) :
    Walk arc (b - a) (f a) (f b) := by
  generalize hk : b - a = k
  induction k generalizing a with
  | zero =>
    have heq : a = b := by omega
    subst heq; rfl
  | succ k ih =>
    refine ⟨f (a + 1), harc a (Nat.le_refl a) (by omega), ?_⟩
    exact ih (a + 1) (by omega) (fun i hi1 hi2 => harc i (by omega) hi2) (by omega)

/-- Shortest walk length between reachable vertices. -/
theorem exists_min_walk {n : Nat} {arc : Fin n → Fin n → Prop} {u v : Fin n}
    (h : Reach arc u v) :
    ∃ d : Nat, Walk arc d u v ∧ ∀ d' < d, ¬ Walk arc d' u v := by
  obtain ⟨d0, hd0⟩ := h
  refine @Nat.strongRecOn (fun d => Walk arc d u v → ∃ d1, Walk arc d1 u v ∧ ∀ d' < d1, ¬ Walk arc d' u v) d0 ?_ hd0
  intro d ih hd
  by_cases hmin : ∀ d' < d, ¬ Walk arc d' u v
  · exact ⟨d, hd, hmin⟩
  · have hex : ∃ d' < d, Walk arc d' u v := by
      apply Classical.byContradiction
      intro hno
      apply hmin
      intro d' hd' hw
      exact hno ⟨d', hd', hw⟩
    obtain ⟨d', hd'lt, hd'w⟩ := hex
    exact ih d' hd'lt hd'w

/-- A minimal-length walk visits pairwise distinct vertices. -/
theorem min_walk_nodup {n : Nat} {arc : Fin n → Fin n → Prop} {d : Nat} {u v : Fin n}
    (hw : Walk arc d u v) (hmin : ∀ d' < d, ¬ Walk arc d' u v) :
    ∃ f : Nat → Fin n, f 0 = u ∧ f d = v ∧
      (∀ i < d, arc (f i) (f (i + 1))) ∧
      (∀ a b, a < b → b ≤ d → f a ≠ f b) := by
  obtain ⟨f, hf0, hfd, hfa⟩ := walk_split hw
  refine ⟨f, hf0, hfd, hfa, ?_⟩
  intro a b hab hbd heq
  have w1 : Walk arc a u (f a) := by
    have := walk_of_chain f 0 a (Nat.zero_le a) (fun i _ hi => hfa i (by omega))
    simpa [hf0] using this
  have w2 : Walk arc (d - b) (f b) v := by
    have := walk_of_chain f b d hbd (fun i hi1 hi2 => hfa i hi2)
    simpa [hfd] using this
  rw [← heq] at w2
  have wshort := walk_trans w1 w2
  exact hmin (a + (d - b)) (by omega) wshort

theorem min_walk_le {n : Nat} {arc : Fin n → Fin n → Prop} {d : Nat} {u v : Fin n}
    (hw : Walk arc d u v) (hmin : ∀ d' < d, ¬ Walk arc d' u v)
    (S : Fin n → Prop) (hS : ∀ x, Reach arc u x → S x) :
    d + 1 ≤ card S := by
  obtain ⟨f, hf0, _, hfa, hnodup⟩ := min_walk_nodup hw hmin
  have hmem : ∀ i ≤ d, S (f i) := by
    intro i hi
    apply hS
    refine ⟨i, ?_⟩
    have := walk_of_chain f 0 i (Nat.zero_le i) (fun j _ hj => hfa j (by omega))
    simpa [hf0] using this
  have hcard : ∀ k ≤ d, k + 1 ≤ card (fun x => ∃ i ≤ k, f i = x) := by
    intro k hk
    induction k with
    | zero =>
      have hlt := card_lt_of_strict (S := fun _ : Fin n => False)
        (T := fun x => ∃ i ≤ 0, f i = x) (fun _ f => False.elim f)
        ⟨f 0, fun f => f, ⟨0, Nat.le_refl 0, rfl⟩⟩
      omega
    | succ k ih =>
      have ihk := ih (by omega)
      have hlt : card (fun x => ∃ i ≤ k, f i = x) <
                 card (fun x => ∃ i ≤ k + 1, f i = x) := by
        apply card_lt_of_strict
        · intro x ⟨i, hi, hfi⟩; exact ⟨i, by omega, hfi⟩
        · refine ⟨f (k + 1), ?_, ⟨k + 1, Nat.le_refl _, rfl⟩⟩
          rintro ⟨i, hi, hfi⟩
          exact hnodup i (k + 1) (by omega) hk hfi
      omega
  have hsub : card (fun x => ∃ i ≤ d, f i = x) ≤ card S :=
    card_mono (fun x ⟨i, hi, hfi⟩ => hfi ▸ hmem i hi)
  exact Nat.le_trans (hcard d (Nat.le_refl d)) hsub

/-- Walks in `majArc A` are contained in `S_seq A`. -/
theorem walk_in_S_seq {k n : Nat} {A : PosTensor k n} {d : Nat} {u v : Fin n}
    (hw : Walk (majArc A) d u v) : S_seq A d u v := by
  induction d generalizing u with
  | zero => exact hw.symm
  | succ d ih =>
    obtain ⟨w, huw, hwd⟩ := hw
    have h1 : S_seq A 1 u w := ⟨fun _ => u, fun _ => rfl, huw⟩
    have h2 : S_seq A d w v := ih hwd
    have hadd : d + 1 = 1 + d := by omega
    rw [hadd, S_seq, iterStep_add]
    exact iterStep_mono d (fun x hx => hx ▸ h1) v h2

/-- Existence of a sink strongly connected component reachable from `j0`. -/
theorem exists_sink_scc {n : Nat} (arc : Fin n → Fin n → Prop) (j0 : Fin n) :
    ∃ x : Fin n, Reach arc j0 x ∧
      (∀ y : Fin n, Reach arc x y → Reach arc y x) := by
  let P : Nat → Prop := fun c => ∀ x0 : Fin n, Reach arc j0 x0 → card (Reach arc x0) = c →
    ∃ x : Fin n, Reach arc j0 x ∧ (∀ y : Fin n, Reach arc x y → Reach arc y x)
  have hP : ∀ c, P c := fun c => Nat.strongRecOn (motive := P) c (by
    intro c ih x0 hx0 hc0
    by_cases hmin : ∀ y : Fin n, Reach arc x0 y → Reach arc y x0
    · exact ⟨x0, hx0, hmin⟩
    · have hex_y : ∃ y : Fin n, Reach arc x0 y ∧ ¬ Reach arc y x0 := by
        apply Classical.byContradiction
        intro hno
        apply hmin
        intro y hy
        apply Classical.byContradiction
        intro hny
        exact hno ⟨y, hy, hny⟩
      obtain ⟨y, hxy, hnyx⟩ := hex_y
      have hlt : card (Reach arc y) < card (Reach arc x0) :=
        card_lt_of_strict (fun z hz => reach_trans hxy hz)
          ⟨x0, hnyx, reach_refl arc x0⟩
      rw [hc0] at hlt
      exact ih (card (Reach arc y)) hlt y (reach_trans hx0 hxy) rfl)
  exact hP (card (Reach arc j0)) j0 (reach_refl arc j0) rfl

/-- If `A` is primitive, `k >= 1`, and `n >= 2`, then every vertex can reach a vertex of out-degree >= 2. -/
theorem reach_outdeg_ge_two {k n : Nat} {A : PosTensor k n}
    (hk : 1 ≤ k) (hprim : IsPrimitive A) (hn : 2 ≤ n) (j : Fin n) :
    ∃ w : Fin n, Reach (majArc A) j w ∧
      ∃ u1 u2 : Fin n, u1 ≠ u2 ∧ majArc A w u1 ∧ majArc A w u2 := by
  apply Classical.byContradiction
  intro hno
  have hsingle : ∀ t : Nat, ∃ v : Fin n, Reach (majArc A) j v ∧
      ∀ u, S_seq A t j u → u = v := by
    intro t
    induction t with
    | zero => exact ⟨j, reach_refl _ j, fun u hu => hu⟩
    | succ t ih =>
      obtain ⟨v, hjv, hv⟩ := ih
      have hne : ∃ w : Fin n, S_seq A (t + 1) j w := by
        obtain ⟨M, _, hM⟩ := hprim j
        have hfull : IsFull (S_seq A (t + 1 + M) j) :=
          S_seq_full_mono hprim (by omega) (by omega) hM
        have h0 : S_seq A (t + 1 + M) j ⟨0, by omega⟩ := hfull ⟨0, by omega⟩
        apply Classical.byContradiction
        intro hempty
        have hzero : ∀ r : Nat, ∀ u : Fin n, ¬ S_seq A (t + 1 + r) j u := by
          intro r
          induction r with
          | zero =>
            intro u hu; exact hempty ⟨u, hu⟩
          | succ r ihr =>
            intro u ⟨α, hα, _⟩
            exact ihr (α ⟨0, hk⟩) (hα ⟨0, hk⟩)
        exact hzero M ⟨0, by omega⟩ h0
      obtain ⟨w, hw⟩ := hne
      have hw_arc : majArc A v w := by
        obtain ⟨α, hα, hA⟩ := hw
        have heq : α = fun _ => v := by
          funext i; exact hv (α i) (hα i)
        rw [heq] at hA
        exact hA
      refine ⟨w, reach_trans hjv ⟨1, ⟨w, hw_arc, rfl⟩⟩, ?_⟩
      intro u ⟨α, hα, hA⟩
      have heq : α = fun _ => v := by
        funext i; exact hv (α i) (hα i)
      rw [heq] at hA
      apply Classical.byContradiction
      intro hne_uw
      exact hno ⟨v, hjv, u, w, hne_uw, hA, hw_arc⟩
  obtain ⟨M, _, hM⟩ := hprim j
  obtain ⟨v, _, hv⟩ := hsingle M
  have h0 : (⟨0, by omega⟩ : Fin n) = v := hv ⟨0, by omega⟩ (hM ⟨0, by omega⟩)
  have h1 : (⟨1, by omega⟩ : Fin n) = v := hv ⟨1, by omega⟩ (hM ⟨1, by omega⟩)
  have h01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := h0.trans h1.symm
  have : (0 : Nat) = 1 := congrArg Fin.val h01
  omega

/-- Inside a sink SCC `C = Reach arc x`, any vertex `w ∈ C` with two distinct out-neighbors
    lies on a closed walk of length `p` with `1 <= p <= card C - 1`. -/
theorem short_closed_walk_in_scc {n : Nat} {arc : Fin n → Fin n → Prop}
    {x w u1 u2 : Fin n}
    (hscc : ∀ y : Fin n, Reach arc x y → Reach arc y x)
    (hwC : Reach arc x w) (hne : u1 ≠ u2)
    (h1 : arc w u1) (h2 : arc w u2) :
    ∃ p : Nat, 1 ≤ p ∧ p + 1 ≤ card (Reach arc x) ∧ Walk arc p w w := by
  have hu1C : Reach arc x u1 := reach_trans hwC ⟨1, ⟨u1, h1, rfl⟩⟩
  have hu2C : Reach arc x u2 := reach_trans hwC ⟨1, ⟨u2, h2, rfl⟩⟩
  have hu1w : Reach arc u1 w := reach_trans (hscc u1 hu1C) hwC
  obtain ⟨d1, hd1w, hd1min⟩ := exists_min_walk hu1w
  have hd1le : d1 + 1 ≤ card (Reach arc x) :=
    min_walk_le hd1w hd1min (Reach arc x) (fun z hz => reach_trans hu1C hz)
  by_cases hlt : d1 + 1 < card (Reach arc x)
  · refine ⟨d1 + 1, by omega, by omega, ⟨u1, h1, hd1w⟩⟩
  · -- `d1 + 1 = card (Reach arc x)`, so the `d1 + 1` vertices on the minimal walk from `u1` to `w`
    -- cover ALL of `Reach arc x`, including `u2`.
    obtain ⟨f, hf0, hfd1, hfa, hnodup⟩ := min_walk_nodup hd1w hd1min
    have hmem : ∀ i ≤ d1, Reach arc x (f i) := by
      intro i hi
      apply reach_trans hu1C
      refine ⟨i, ?_⟩
      have := walk_of_chain f 0 i (Nat.zero_le i) (fun j _ hj => hfa j (by omega))
      simpa [hf0] using this
    have hcard_f : ∀ k ≤ d1, k + 1 ≤ card (fun z => ∃ i ≤ k, f i = z) := by
      intro k hk
      induction k with
      | zero =>
        have hlt0 := card_lt_of_strict (S := fun _ : Fin n => False)
          (T := fun z => ∃ i ≤ 0, f i = z) (fun _ h => False.elim h)
          ⟨f 0, fun h => h, ⟨0, Nat.le_refl 0, rfl⟩⟩
        omega
      | succ k ih =>
        have ihk := ih (by omega)
        have hltS := card_lt_of_strict
          (S := fun z => ∃ i ≤ k, f i = z)
          (T := fun z => ∃ i ≤ k + 1, f i = z)
          (fun z ⟨i, hi, hfi⟩ => ⟨i, by omega, hfi⟩)
          ⟨f (k + 1), fun ⟨i, hi, hfi⟩ => hnodup i (k + 1) (by omega) hk hfi,
           ⟨k + 1, Nat.le_refl _, rfl⟩⟩
        omega
    have hu2_on : ∃ i ≤ d1, f i = u2 := by
      apply Classical.byContradiction
      intro hno
      have hlt_c := card_lt_of_strict
        (S := fun z => ∃ i ≤ d1, f i = z)
        (T := Reach arc x)
        (fun z ⟨i, hi, hfi⟩ => hfi ▸ hmem i hi)
        ⟨u2, hno, hu2C⟩
      have hge := hcard_f d1 (Nat.le_refl d1)
      omega
    obtain ⟨i, hid1, hfi⟩ := hu2_on
    have hi_pos : 1 ≤ i := by
      apply Classical.byContradiction
      intro hi0
      have : i = 0 := by omega
      subst this
      exact hne (hf0.symm.trans hfi)
    have w_i : Walk arc (d1 - i) u2 w := by
      have := walk_of_chain f i d1 hid1 (fun j hj1 hj2 => hfa j hj2)
      simpa [hfi, hfd1] using this
    refine ⟨(d1 - i) + 1, by omega, by omega, ⟨u2, h2, w_i⟩⟩

/-! ### Section 5: Wielandt upper bound and uniqueness of the majorization matrix -/

/-- For any vertex `w` with out-degree >= 2 and a closed walk of length `p >= 1` through `w`,
    we have `S_{1 + (n - 2) * p}(A, w) = [n]`. -/
theorem S_seq_full_from_branch_cycle {k n : Nat} {A : PosTensor k n}
    (hprim : IsPrimitive A) (hn : 2 ≤ n)
    {w u1 u2 : Fin n} (hne : u1 ≠ u2) (h1 : majArc A w u1) (h2 : majArc A w u2)
    {p : Nat} (hp : 1 ≤ p) (hcyc : Walk (majArc A) p w w) :
    IsFull (S_seq A (1 + (n - 2) * p) w) := by
  have hw_in_p : S_seq A p w w := walk_in_S_seq hcyc
  have hinc : ∀ u, S_seq A 1 w u → S_seq A (1 + p) w u := by
    intro u hu
    have hadd : 1 + p = p + 1 := by omega
    rw [hadd, S_seq, iterStep_add]
    exact iterStep_mono 1 (fun v hv => hv ▸ hw_in_p) u hu
  have hcard2 : 2 ≤ card (S_seq A 1 w) :=
    card_ge_two hne ⟨fun _ => w, fun _ => rfl, h1⟩ ⟨fun _ => w, fun _ => rfl, h2⟩
  exact monotone_chain_full hprim (by omega) hp hinc hcard2

/-- Bound on `γ_j(A)` via a path of length `d` to a branching vertex `w` on a `p`-cycle. -/
theorem S_seq_full_via_branch {k n : Nat} {A : PosTensor k n}
    (hprim : IsPrimitive A) (hn : 2 ≤ n)
    {j w u1 u2 : Fin n} {d p : Nat}
    (hpath : Walk (majArc A) d j w)
    (hne : u1 ≠ u2) (h1 : majArc A w u1) (h2 : majArc A w u2)
    (hp : 1 ≤ p) (hcyc : Walk (majArc A) p w w) :
    IsFull (S_seq A (d + 1 + (n - 2) * p) j) := by
  have hw_in_d : S_seq A d j w := walk_in_S_seq hpath
  have hfull_w := S_seq_full_from_branch_cycle hprim hn hne h1 h2 hp hcyc
  have hadd : d + 1 + (n - 2) * p = d + (1 + (n - 2) * p) := by omega
  rw [hadd, S_seq, iterStep_add]
  intro u
  exact iterStep_mono (1 + (n - 2) * p) (fun v hv => hv ▸ hw_in_d) u (hfull_w u)

/-- Theorem 1 (Wielandt upper bound for nonnegative primitive tensors, Theorem 1.8):
    Every primitive tensor `A` of order `k + 1 >= 2` and dimension `n >= 2` satisfies
    `S_{(n - 1)^2 + 1}(A, j) = [n]` for all `j`, hence `γ(A) <= (n - 1)^2 + 1`. -/
theorem S_seq_full_at_wielandt {k n : Nat} {A : PosTensor k n}
    (hk : 1 ≤ k) (hn : 2 ≤ n) (hprim : IsPrimitive A) (j : Fin n) :
    IsFull (S_seq A ((n - 1) * (n - 1) + 1) j) := by
  obtain ⟨x, hjx, hscc⟩ := exists_sink_scc (majArc A) j
  obtain ⟨w, hxw, u1, u2, hne, h1, h2⟩ := reach_outdeg_ge_two hk hprim hn x
  obtain ⟨p, hp1, hple, hcyc⟩ := short_closed_walk_in_scc hscc hxw hne h1 h2
  have hjw : Reach (majArc A) j w := reach_trans hjx hxw
  obtain ⟨d, hdw, hdmin⟩ := exists_min_walk hjw
  have hdle : d + 1 ≤ n := by
    have := min_walk_le hdw hdmin (fun _ => True) (fun _ _ => trivial)
    have hcard_all : card (fun _ : Fin n => True) = n := (card_eq_n_iff _).mpr (fun _ => trivial)
    omega
  have hp_n : p ≤ n - 1 := by
    have := card_le (Reach (majArc A) x)
    omega
  have hfull := S_seq_full_via_branch hprim hn hdw hne h1 h2 hp1 hcyc
  have hbound : d + 1 + (n - 2) * p ≤ (n - 1) * (n - 1) + 1 := by
    have hmul : (n - 2) * p ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_left (n - 2) hp_n
    have h1eq : (n - 1) * (n - 1) + 1 = n + (n - 2) * (n - 1) := by
      cases n with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ r =>
          show (r + 1) * (r + 1) + 1 = (r + 2) + r * (r + 1)
          rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  exact S_seq_full_mono hprim (by omega) hbound hfull

theorem primDegree_le_wielandt {k n g : Nat} {A : PosTensor k n}
    (hk : 1 ≤ k) (hn : 2 ≤ n) (hdeg : HasPrimDegree A g) :
    g ≤ (n - 1) * (n - 1) + 1 := by
  obtain ⟨hg1, hfull, j0, hj0⟩ := hdeg
  have hprim : IsPrimitive A := fun j => ⟨g, hg1, hfull j⟩
  apply Classical.byContradiction
  intro hgt
  have hlt : (n - 1) * (n - 1) + 1 < g := by omega
  exact hj0 ((n - 1) * (n - 1) + 1) (by omega) hlt (S_seq_full_at_wielandt hk hn hprim j0)

/-- Necessity of `M(A) ≅ M_1` for all `n >= 2`, `k >= 1`:
    If `HasPrimDegree A ((n - 1)^2 + 1)`, then there exists a permutation `σ : Perm n`
    such that `majArc (permTensor σ A) v u ↔ wielandtArc n v u`. -/
theorem extremal_majArc_iso_wielandt {k n : Nat} {A : PosTensor k n}
    (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hdeg : HasPrimDegree A ((n - 1) * (n - 1) + 1)) :
    ∃ σ : Perm n, ∀ v u : Fin n, majArc (permTensor σ A) v u ↔ wielandtArc n v u := by
  obtain ⟨hg1, hfull, j0, hj0⟩ := hdeg
  have hprim : IsPrimitive A := fun j => ⟨(n - 1) * (n - 1) + 1, hg1, hfull j⟩
  obtain ⟨x, hjx, hscc⟩ := exists_sink_scc (majArc A) j0
  obtain ⟨w, hxw, u1, u2, hne, h1, h2⟩ := reach_outdeg_ge_two hk hprim hn x
  obtain ⟨p, hp1, hple, hcyc⟩ := short_closed_walk_in_scc hscc hxw hne h1 h2
  have hjw : Reach (majArc A) j0 w := reach_trans hjx hxw
  obtain ⟨d, hdw, hdmin⟩ := exists_min_walk hjw
  have hdle : d + 1 ≤ n := by
    have := min_walk_le hdw hdmin (fun _ => True) (fun _ _ => trivial)
    have hcard_all : card (fun _ : Fin n => True) = n := (card_eq_n_iff _).mpr (fun _ => trivial)
    omega
  have hcardC_le : card (Reach (majArc A) x) ≤ n := card_le _
  -- Since `S_{d + 1 + (n - 2) * p}(A, j0) = [n]`, we must have `d + 1 + (n - 2) * p >= (n - 1)^2 + 1`.
  have hfull_j0 := S_seq_full_via_branch hprim hn hdw hne h1 h2 hp1 hcyc
  have hge_wiel : (n - 1) * (n - 1) + 1 ≤ d + 1 + (n - 2) * p := by
    apply Classical.byContradiction
    intro hlt
    exact hj0 (d + 1 + (n - 2) * p) (by omega) (by omega) hfull_j0
  -- This forces `d = n - 1` (for all `n >= 2`).
  have hd_eq : d = n - 1 := by
    have hmul : (n - 2) * p ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_left (n - 2) (by omega)
    have h1eq : (n - 1) * (n - 1) + 1 = n + (n - 2) * (n - 1) := by
      cases n with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ r =>
          show (r + 1) * (r + 1) + 1 = (r + 2) + r * (r + 1)
          rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  -- Extract the Hamiltonian path `f : 0, 1, ..., n-1` from `j0` to `w`.
  obtain ⟨f, hf0, hfd, hfa, hnodup⟩ := min_walk_nodup hdw hdmin
  -- Every vertex of `Fin n` appears as `f i` for a unique `i < n`.
  have hsurj : ∀ z : Fin n, ∃ i : Fin n, f i.val = z := by
    intro z
    apply Classical.byContradiction
    intro hno
    have hcard_f : ∀ m ≤ d, m + 1 ≤ card (fun y => ∃ i ≤ m, f i = y) := by
      intro m hm
      induction m with
      | zero =>
        have hlt0 := card_lt_of_strict (S := fun _ : Fin n => False)
          (T := fun y => ∃ i ≤ 0, f i = y) (fun _ h => False.elim h)
          ⟨f 0, fun h => h, ⟨0, Nat.le_refl 0, rfl⟩⟩
        omega
      | succ m ih =>
        have ihm := ih (by omega)
        have hltS := card_lt_of_strict
          (S := fun y => ∃ i ≤ m, f i = y)
          (T := fun y => ∃ i ≤ m + 1, f i = y)
          (fun y ⟨i, hi, hfi⟩ => ⟨i, by omega, hfi⟩)
          ⟨f (m + 1), fun ⟨i, hi, hfi⟩ => hnodup i (m + 1) (by omega) hm hfi,
           ⟨m + 1, Nat.le_refl _, rfl⟩⟩
        omega
    have hlt_all := card_lt_of_strict
      (S := fun y => ∃ i ≤ d, f i = y)
      (T := fun _ => True)
      (fun _ _ => trivial)
      ⟨z, fun ⟨i, hi, hfi⟩ => hno ⟨⟨i, by omega⟩, hfi⟩, trivial⟩
    have hcard_all : card (fun _ : Fin n => True) = n := (card_eq_n_iff _).mpr (fun _ => trivial)
    have hge := hcard_f d (Nat.le_refl d)
    omega
  -- Build the permutation `σ : Perm n` with `σ.toFun i = f i.val`.
  let toF : Fin n → Fin n := fun i => f i.val
  let invF : Fin n → Fin n := fun z => Classical.choose (hsurj z)
  have hright : ∀ z : Fin n, toF (invF z) = z := fun z => Classical.choose_spec (hsurj z)
  have hinj : ∀ a b : Fin n, toF a = toF b → a = b := by
    intro a b heq
    apply Classical.byContradiction
    intro hne_ab
    have hlt_or : a.val < b.val ∨ b.val < a.val := by
      have : a.val ≠ b.val := fun h => hne_ab (Fin.ext h)
      omega
    rcases hlt_or with hlt | hlt
    · exact hnodup a.val b.val hlt (by omega) heq
    · exact hnodup b.val a.val hlt (by omega) heq.symm
  have hleft : ∀ i : Fin n, invF (toF i) = i := fun i => hinj _ _ (hright (toF i))
  let σ : Perm n := ⟨toF, invF, hleft, hright⟩
  refine ⟨σ, ?_⟩
  -- Now prove `majArc (permTensor σ A) v u ↔ wielandtArc n v u`!
  -- First, note that `majArc (permTensor σ A) v u ↔ majArc A (f v.val) (f u.val)`.
  -- Step A: For every `v.val + 1 < n`, `majArc A (f v.val) (f (v.val + 1))` holds from `hfa`.
  -- Step B: For every `v.val + 1 < n`, `f v.val` has out-degree 1 (cannot have out-degree >= 2)!
  -- Proof of Step B: If `f v.val` had two distinct out-neighbors `a, b`, then:
  --   Case `n = 2`: `v.val = 0`, so `j0 = f 0` has out-degree >= 2, hence `S_1(A, j0) = [2]`,
  --     contradicting `hj0 1`!
  --   Case `n >= 3`: since `f 0 -> f 1 -> ... -> f (n-1)` visits all vertices and `Reach (majArc A) x`
  --     has `card = n` (otherwise `p <= n - 2` gives contradiction), `D` is strongly connected,
  --     so `f v.val` lies on a closed walk of length `p' <= n - 1`, and `d(j0, f v.val) <= v.val <= n - 2`,
  --     giving `S_{v.val + 1 + (n - 2) * p'}(A, j0) = [n]` with `v.val + 1 + (n - 2) * p' < (n - 1)^2 + 1`!
  have hsc_all : 3 ≤ n → ∀ y z : Fin n, Reach (majArc A) y z := by
    intro hn3
    have hcard_eq_n : card (Reach (majArc A) x) = n := by
      apply Classical.byContradiction
      intro hne_n
      have hp_le2 : p ≤ n - 2 := by omega
      have hmul : (n - 2) * p ≤ (n - 2) * (n - 2) := Nat.mul_le_mul_left (n - 2) hp_le2
      have hlt_w : d + 1 + (n - 2) * p < (n - 1) * (n - 1) + 1 := by
        have h1eq : (n - 1) * (n - 1) + 1 = n + (n - 2) * (n - 1) := by
          cases n with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ r =>
              show (r + 1) * (r + 1) + 1 = (r + 2) + r * (r + 1)
              rw [Nat.add_mul, Nat.one_mul]; omega
        have hstrict : (n - 2) * (n - 2) < (n - 2) * (n - 1) := by
          have : (n - 2) * (n - 1) = (n - 2) * (n - 2) + (n - 2) := by
            have hsub : n - 1 = (n - 2) + 1 := by omega
            rw [hsub, Nat.mul_add, Nat.mul_one]
          omega
        omega
      omega
    have hall_reach : ∀ z : Fin n, Reach (majArc A) x z := (card_eq_n_iff _).mp hcard_eq_n
    intro y z
    exact reach_trans (hscc y (hall_reach y)) (hall_reach z)
  have houtdeg1 : ∀ v : Fin n, v.val + 1 < n →
      ∀ u : Fin n, majArc A (f v.val) u → u = f (v.val + 1) := by
    intro v hv u hvu
    apply Classical.byContradiction
    intro hne_u
    have hvu_next : majArc A (f v.val) (f (v.val + 1)) := hfa v.val (by omega)
    by_cases hn2 : n = 2
    · -- `n = 2`, `v.val = 0`, `f 0 = j0` has two distinct out-neighbors `u` and `f 1`, so `S_1(A, j0) = [2]`.
      have hv0 : v.val = 0 := by omega
      rw [hv0] at hvu hvu_next hne_u
      rw [hf0] at hvu hvu_next
      have hcard2 : 2 ≤ card (S_seq A 1 j0) :=
        card_ge_two hne_u ⟨fun _ => j0, fun _ => rfl, hvu⟩ ⟨fun _ => j0, fun _ => rfl, hvu_next⟩
      have hfull1 : IsFull (S_seq A 1 j0) := (card_eq_n_iff _).mp (by have := card_le (S_seq A 1 j0); omega)
      have h1lt : 1 < (n - 1) * (n - 1) + 1 := by subst hn2; decide
      exact hj0 1 (Nat.le_refl 1) h1lt hfull1
    · -- `n >= 3`: `D` is strongly connected, so `f v.val` has a closed walk of length `p' <= n - 1`.
      have hn3 : 3 ≤ n := by omega
      have hall := hsc_all hn3
      obtain ⟨p', hp'1, hp'le, hcyc'⟩ :=
        short_closed_walk_in_scc (x := f v.val) (fun y _ => hall y (f v.val))
          (reach_refl _ _) hne_u hvu hvu_next
      have hpath_v : Walk (majArc A) v.val j0 (f v.val) := by
        have := walk_of_chain f 0 v.val (Nat.zero_le _) (fun i _ hi => hfa i (by omega))
        simpa [hf0] using this
      have hfull_v := S_seq_full_via_branch hprim hn hpath_v hne_u hvu hvu_next hp'1 hcyc'
      have hp'_n : p' ≤ n - 1 := by
        have := card_le (Reach (majArc A) (f v.val))
        omega
      have hlt_w : v.val + 1 + (n - 2) * p' < (n - 1) * (n - 1) + 1 := by
        have hmul : (n - 2) * p' ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_left (n - 2) hp'_n
        have h1eq : (n - 1) * (n - 1) + 1 = n + (n - 2) * (n - 1) := by
          cases n with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ r =>
              show (r + 1) * (r + 1) + 1 = (r + 2) + r * (r + 1)
              rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      exact hj0 (v.val + 1 + (n - 2) * p') (by omega) hlt_w hfull_v
  -- Step C: Characterize the out-neighbors of `f (n - 1) = w`.
  have hw_eq : f (n - 1) = w := by rw [← hd_eq]; exact hfd
  -- First, for `n >= 3`, `w` has NO closed walk of length `<= n - 2`.
  have hno_short_cyc : 3 ≤ n → ∀ q : Nat, 1 ≤ q → q ≤ n - 2 → ¬ Walk (majArc A) q w w := by
    intro hn3 q hq1 hqle hcw
    have hfull_q := S_seq_full_via_branch hprim hn hdw hne h1 h2 hq1 hcw
    have hlt_w : d + 1 + (n - 2) * q < (n - 1) * (n - 1) + 1 := by
      have hmul : (n - 2) * q ≤ (n - 2) * (n - 2) := Nat.mul_le_mul_left (n - 2) hqle
      have h1eq : (n - 1) * (n - 1) + 1 = n + (n - 2) * (n - 1) := by
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ r =>
            show (r + 1) * (r + 1) + 1 = (r + 2) + r * (r + 1)
            rw [Nat.add_mul, Nat.one_mul]; omega
      have hstrict : (n - 2) * (n - 2) < (n - 2) * (n - 1) := by
        have : (n - 2) * (n - 1) = (n - 2) * (n - 2) + (n - 2) := by
          have hsub : n - 1 = (n - 2) + 1 := by omega
          rw [hsub, Nat.mul_add, Nat.mul_one]
        omega
      omega
    exact hj0 (d + 1 + (n - 2) * q) (by omega) hlt_w hfull_q
  -- Now prove the `iff` for every `v, u : Fin n`.
  intro v u
  change majArc A (f v.val) (f u.val) ↔ wielandtArc n v u
  by_cases hv : v.val + 1 < n
  · -- `v.val + 1 < n`: unique out-neighbor is `v.val + 1`.
    constructor
    · intro hvu
      have heq := houtdeg1 v hv (f u.val) hvu
      have huval : u.val = v.val + 1 := by
        have := hinj u ⟨v.val + 1, hv⟩ heq
        exact congrArg Fin.val this
      exact Or.inl ⟨hv, huval⟩
    · rintro (⟨_, huval⟩ | ⟨hbad, _⟩)
      · rw [huval]; exact hfa v.val (by omega)
      · omega
  · -- `v.val + 1 = n`, so `f v.val = w`.
    have hv_eq : v.val = n - 1 := by omega
    rw [hv_eq, hw_eq]
    by_cases hn2 : n = 2
    · -- For `n = 2`, `w` has two distinct out-neighbors `u1, u2` in `Fin 2`, so `w` points to BOTH `f 0` and `f 1`!
      constructor
      · intro _; exact Or.inr ⟨by omega, by omega⟩
      · intro _
        have hu1_eq : u1 = f 0 ∨ u1 = f 1 := by
          obtain ⟨i, hi⟩ := hsurj u1
          have : i.val = 0 ∨ i.val = 1 := by omega
          rcases this with h0 | h1'
          · left; rw [← hi, h0]
          · right; rw [← hi, h1']
        have hu2_eq : u2 = f 0 ∨ u2 = f 1 := by
          obtain ⟨i, hi⟩ := hsurj u2
          have : i.val = 0 ∨ i.val = 1 := by omega
          rcases this with h0 | h1'
          · left; rw [← hi, h0]
          · right; rw [← hi, h1']
        have hf0_arc : majArc A w (f 0) := by
          rcases hu1_eq with h0 | h1'
          · rw [← h0]; exact h1
          · rcases hu2_eq with h20 | h21
            · rw [← h20]; exact h2
            · exact absurd (h1'.trans h21.symm) hne
        have hf1_arc : majArc A w (f 1) := by
          rcases hu1_eq with h0 | h1'
          · rcases hu2_eq with h20 | h21
            · exact absurd (h0.trans h20.symm) hne
            · rw [← h21]; exact h2
          · rw [← h1']; exact h1
        have : u.val = 0 ∨ u.val = 1 := by omega
        rcases this with h0 | h1'
        · rw [h0]; exact hf0_arc
        · rw [h1']; exact hf1_arc
    · -- `n >= 3`:
      have hn3 : 3 ≤ n := by omega
      have hall := hsc_all hn3
      -- First show: if `majArc A w (f u.val)`, then `u.val = 0 ∨ u.val = 1`.
      have hfwd : ∀ u' : Fin n, majArc A w (f u'.val) → u'.val = 0 ∨ u'.val = 1 := by
        intro u' hwu'
        apply Classical.byContradiction
        intro hge2
        have hu2 : 2 ≤ u'.val := by omega
        have w_back : Walk (majArc A) (n - 1 - u'.val) (f u'.val) w := by
          have := walk_of_chain f u'.val (n - 1) (by omega) (fun i _ hi => hfa i (by omega))
          simpa [hw_eq] using this
        have hcw : Walk (majArc A) ((n - 1 - u'.val) + 1) w w := ⟨f u'.val, hwu', w_back⟩
        exact hno_short_cyc hn3 ((n - 1 - u'.val) + 1) (by omega) (by omega) hcw
      -- Since `w` has two distinct out-neighbors `u1, u2` and both must be in `{f 0, f 1}`,
      -- `w` must have arcs to BOTH `f 0` and `f 1`!
      obtain ⟨i1, hi1⟩ := hsurj u1
      obtain ⟨i2, hi2⟩ := hsurj u2
      have hi1_01 : i1.val = 0 ∨ i1.val = 1 := hfwd i1 (hi1.symm ▸ h1)
      have hi2_01 : i2.val = 0 ∨ i2.val = 1 := hfwd i2 (hi2.symm ▸ h2)
      have hw_f0 : majArc A w (f 0) := by
        rcases hi1_01 with h0 | h1'
        · rw [← h0, hi1]; exact h1
        · rcases hi2_01 with h20 | h21
          · rw [← h20, hi2]; exact h2
          · exact absurd (hi1.symm.trans (by rw [h1', ← h21]; exact hi2)) hne
      have hw_f1 : majArc A w (f 1) := by
        rcases hi1_01 with h0 | h1'
        · rcases hi2_01 with h20 | h21
          · exact absurd (hi1.symm.trans (by rw [h0, ← h20]; exact hi2)) hne
          · rw [← h21, hi2]; exact h2
        · rw [← h1', hi1]; exact h1
      constructor
      · intro hwu
        exact Or.inr ⟨by omega, hfwd u hwu⟩
      · rintro (⟨hbad, _⟩ | ⟨_, h0 | h1'⟩)
        · omega
        · rw [h0]; exact hw_f0
        · rw [h1']; exact hw_f1

/-! ### Section 6: Exact trajectory of `minimalWielandt` and the off-diagonal condition -/

/-- The explicit set `S_t(A_0, n - 1)` for `1 <= t <= n^2 - 3n + 2` (with `n >= 3`)
    on `0`-indexed `Fin n`: writing `t - 1 = (n - 1) * q + (r - 1)` with `1 <= r <= n - 1`,
    `wielandtSet n t u` holds iff `u` lies in `{ (r - q - 1 + i) % n | 0 <= i <= q + 1 }`. -/
def wielandtSet (n t : Nat) (u : Fin n) : Prop :=
  let q := (t - 1) / (n - 1)
  let r := (t - 1) % (n - 1) + 1
  ∃ i : Nat, i ≤ q + 1 ∧ u.val = (r + (n - (q + 1)) + i) % n

/-- One step of `wielandtArc` on a set `S`. -/
def wielandtStep (n : Nat) (S : Fin n → Prop) : Fin n → Prop :=
  fun u => ∃ v : Fin n, S v ∧ wielandtArc n v u

theorem mod_add_eq (a b c n : Nat) (h : a + b = c) : (a % n + b) % n = c % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h]

theorem mod_add_eq_add_n (a b c n : Nat) (h : a + b = c + n) : (a % n + b) % n = c % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h, Nat.add_mod_right]

/-- Helper: `wielandtStep` on `wielandtSet n t` equals `wielandtSet n (t + 1)`
    for `1 <= t <= n^2 - 3n + 1` (with `n >= 3`). -/
theorem wielandtStep_wielandtSet {n t : Nat} (hn : 3 ≤ n)
    (ht1 : 1 ≤ t) (htle : t ≤ (n - 1) * (n - 3) + (n - 2)) :
    ∀ u : Fin n, wielandtStep n (wielandtSet n t) u ↔ wielandtSet n (t + 1) u := by
  -- Write `q = (t - 1) / (n - 1)`, `r0 = (t - 1) % (n - 1)` (so `r = r0 + 1`, `0 <= r0 <= n - 2`).
  -- Note `q <= n - 3`, and if `q = n - 3` then `r0 <= n - 3`.
  let q := (t - 1) / (n - 1)
  let r0 := (t - 1) % (n - 1)
  have hq_def : (t - 1) / (n - 1) = q := rfl
  have hr0_def : (t - 1) % (n - 1) = r0 := rfl
  have hdiv : (t - 1) = (n - 1) * q + r0 := (Nat.div_add_mod (t - 1) (n - 1)).symm
  have hr0_lt : r0 < n - 1 := Nat.mod_lt (t - 1) (by omega)
  have hq_le : q ≤ n - 3 := by
    have : (t - 1) < (n - 1) * (n - 2) := by
      have hmul : (n - 1) * (n - 2) = (n - 1) * (n - 3) + (n - 1) := by
        have hsub : n - 2 = (n - 3) + 1 := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one]
      omega
    have : (n - 1) * q < (n - 1) * (n - 2) := by omega
    have hqlt : q < n - 2 := by
      apply Classical.byContradiction
      intro hge
      have : (n - 1) * (n - 2) ≤ (n - 1) * q := Nat.mul_le_mul_left (n - 1) (by omega)
      omega
    omega
  -- Split into `r0 < n - 2` (same `q`, `r0' = r0 + 1`) and `r0 = n - 2` (`q' = q + 1`, `r0' = 0`).
  by_cases hr0_case : r0 + 1 < n - 1
  · -- Case 1: `t = (n - 1) * q + (r0 + 1)`, so `t / (n - 1) = q` and `t % (n - 1) = r0 + 1`.
    have hq' : t / (n - 1) = q := by
      have ht_eq : t = (r0 + 1) + (n - 1) * q := by omega
      rw [ht_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr0_case]
      omega
    have hr' : t % (n - 1) = r0 + 1 := by
      have ht_eq : t = (r0 + 1) + (n - 1) * q := by omega
      rw [ht_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_case]
    -- Show `n - 1` is NOT the last element of `wielandtSet n t`, or even simpler:
    -- check directly that `wielandtArc n v u` shifts `v` by `+1 mod n`, EXCEPT `v = n - 1` also maps to `1`!
    -- Wait: when `v = n - 1` is in `wielandtSet n t`, is `0` ALSO in `wielandtSet n t`?
    -- YES! Because `r0 + 1 <= n - 2`, the last element of `wielandtSet n t` is `r0 + 1 <= n - 2 < n - 1`,
    -- so whenever `n - 1 ∈ wielandtSet n t`, `0` is ALSO in `wielandtSet n t`, and `0 -> 1` is already covered!
    intro u
    unfold wielandtStep wielandtSet
    simp only [Nat.add_sub_cancel, hq', hr', hq_def, hr0_def]
    constructor
    · rintro ⟨v, ⟨i, hi, hv⟩, harc⟩
      rcases harc with ⟨hvlt, huval⟩ | ⟨hveq, hu0 | hu1⟩
      · refine ⟨i, hi, ?_⟩
        have hmod : (v.val + 1) % n = v.val + 1 := Nat.mod_eq_of_lt hvlt
        rw [huval, ← hmod, hv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      · refine ⟨i, hi, ?_⟩
        have hmod : (v.val + 1) % n = 0 := by rw [hveq]; exact Nat.mod_self n
        rw [hu0, ← hmod, hv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      · have hilt : i < q + 1 := by
          apply Classical.byContradiction
          intro hieq
          have : i = q + 1 := by omega
          rw [this] at hv
          have hsum : (r0 + 1) + (n - (q + 1)) + (q + 1) = (r0 + 1) + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
          omega
        refine ⟨i + 1, by omega, ?_⟩
        have hmod : (v.val + 2) % n = 1 := by
          have : v.val + 2 = 1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        calc u.val = (v.val + 2) % n := by rw [hu1, hmod]
          _ = ((r0 + 1 + (n - (q + 1)) + i) % n + 2) % n := by rw [hv]
          _ = (r0 + 1 + 1 + (n - (q + 1)) + (i + 1)) % n := mod_add_eq _ 2 _ n (by omega)
    · rintro ⟨i, hi, hu⟩
      let v : Fin n := ⟨(r0 + 1 + (n - (q + 1)) + i) % n, Nat.mod_lt _ (by omega)⟩
      refine ⟨v, ⟨i, hi, rfl⟩, ?_⟩
      by_cases hvlt : v.val + 1 < n
      · left
        refine ⟨hvlt, ?_⟩
        have hmod : (v.val + 1) % n = v.val + 1 := Nat.mod_eq_of_lt hvlt
        rw [← hmod, hu]
        exact (mod_add_eq _ 1 _ n (by omega)).symm
      · right
        have hveq : v.val + 1 = n := by omega
        refine ⟨hveq, Or.inl ?_⟩
        have hmod : (v.val + 1) % n = 0 := by rw [hveq]; exact Nat.mod_self n
        rw [← hmod, hu]
        exact (mod_add_eq _ 1 _ n (by omega)).symm
  · have hr0_eq : r0 = n - 2 := by omega
    have hq_lt : q < n - 3 := by
      apply Classical.byContradiction
      intro hqge
      have hqeq : q = n - 3 := by omega
      rw [hqeq, hr0_eq] at hdiv
      omega
    have hq' : t / (n - 1) = q + 1 := by
      have ht_eq : t = (n - 1) * (q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [ht_eq, Nat.mul_div_right _ (by omega)]
    have hr' : t % (n - 1) = 0 := by
      have ht_eq : t = (n - 1) * (q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [ht_eq, Nat.mul_mod_right]
    intro u
    unfold wielandtStep wielandtSet
    simp only [Nat.add_sub_cancel, hq', hr', hq_def, hr0_def, hr0_eq]
    constructor
    · rintro ⟨v, ⟨i, hi, hv⟩, harc⟩
      rcases harc with ⟨hvlt, huval⟩ | ⟨hveq, hu0 | hu1⟩
      · refine ⟨i, by omega, ?_⟩
        have hmod : (v.val + 1) % n = v.val + 1 := Nat.mod_eq_of_lt hvlt
        rw [huval, ← hmod, hv]
        exact mod_add_eq_add_n _ 1 _ n (by omega)
      · refine ⟨i, by omega, ?_⟩
        have hmod : (v.val + 1) % n = 0 := by rw [hveq]; exact Nat.mod_self n
        calc u.val = (v.val + 1) % n := by rw [hu0, hmod]
          _ = ((n - 2 + 1 + (n - (q + 1)) + i) % n + 1) % n := by rw [hv]
          _ = (0 + 1 + (n - (q + 1 + 1)) + i) % n := mod_add_eq_add_n _ 1 _ n (by omega)
      · refine ⟨q + 2, by omega, ?_⟩
        have hsum : 0 + 1 + (n - (q + 1 + 1)) + (q + 2) = 1 + n := by omega
        rw [hu1, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rintro ⟨i, hi, hu⟩
      by_cases hi_last : i = q + 2
      · subst hi_last
        have hsum : 0 + 1 + (n - (q + 1 + 1)) + (q + 2) = 1 + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hu
        let v : Fin n := ⟨n - 1, by omega⟩
        refine ⟨v, ⟨q + 1, Nat.le_refl _, ?_⟩, Or.inr ⟨by dsimp [v]; omega, Or.inr hu⟩⟩
        change n - 1 = (n - 2 + 1 + (n - (q + 1)) + (q + 1)) % n
        have hsum2 : n - 2 + 1 + (n - (q + 1)) + (q + 1) = (n - 1) + n := by omega
        rw [hsum2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · let v : Fin n := ⟨(n - 2 + 1 + (n - (q + 1)) + i) % n, Nat.mod_lt _ (by omega)⟩
        refine ⟨v, ⟨i, by omega, rfl⟩, ?_⟩
        by_cases hvlt : v.val + 1 < n
        · left
          refine ⟨hvlt, ?_⟩
          have hmod : (v.val + 1) % n = v.val + 1 := Nat.mod_eq_of_lt hvlt
          rw [← hmod, hu]
          exact (mod_add_eq_add_n _ 1 _ n (by omega)).symm
        · right
          have hveq : v.val + 1 = n := by omega
          refine ⟨hveq, Or.inl ?_⟩
          have hmod : (v.val + 1) % n = 0 := by rw [hveq]; exact Nat.mod_self n
          rw [← hmod, hu]
          exact (mod_add_eq_add_n _ 1 _ n (by omega)).symm

/-- Base case: `S_1(minimalWielandt, n - 1) = wielandtSet n 1 = {0, 1}`. -/
theorem wielandtSet_one {n : Nat} (hn : 3 ≤ n) (u : Fin n) :
    wielandtArc n ⟨n - 1, by omega⟩ u ↔ wielandtSet n 1 u := by
  unfold wielandtArc wielandtSet
  simp only [Nat.sub_self, Nat.zero_div, Nat.zero_mod]
  constructor
  · rintro (⟨hbad, _⟩ | ⟨_, hu0 | hu1⟩)
    · omega
    · refine ⟨0, by omega, ?_⟩
      have : 0 + 1 + (n - (0 + 1)) + 0 = n := by omega
      rw [this, Nat.mod_self]; exact hu0
    · refine ⟨1, by omega, ?_⟩
      have : 0 + 1 + (n - (0 + 1)) + 1 = 1 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; exact hu1
  · rintro ⟨i, hi, hu⟩
    right
    refine ⟨by omega, ?_⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · left
      have hsum : 0 + 1 + (n - (0 + 1)) + 0 = n := by omega
      rw [hsum, Nat.mod_self] at hu; exact hu
    · right
      have hsum : 0 + 1 + (n - (0 + 1)) + 1 = 1 + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hu; exact hu

/-- Key property of `wielandtSet`: whenever `0 ∈ wielandtSet n t` (for `1 <= t <= n^2 - 3n + 1`),
    we also have `1 ∈ wielandtSet n t`! -/
theorem zero_mem_implies_one_mem_wielandtSet {n t : Nat} (hn : 3 ≤ n)
    (ht1 : 1 ≤ t) (htle : t ≤ (n - 1) * (n - 3) + (n - 2))
    (h0 : wielandtSet n t ⟨0, by omega⟩) :
    wielandtSet n t ⟨1, by omega⟩ := by
  let q := (t - 1) / (n - 1)
  let r0 := (t - 1) % (n - 1)
  have hq_def : (t - 1) / (n - 1) = q := rfl
  have hr0_def : (t - 1) % (n - 1) = r0 := rfl
  have hdiv : (t - 1) = (n - 1) * q + r0 := (Nat.div_add_mod (t - 1) (n - 1)).symm
  have hr0_lt : r0 < n - 1 := Nat.mod_lt (t - 1) (by omega)
  have hq_le : q ≤ n - 3 := by
    have : (t - 1) < (n - 1) * (n - 2) := by
      have hmul : (n - 1) * (n - 2) = (n - 1) * (n - 3) + (n - 1) := by
        have hsub : n - 2 = (n - 3) + 1 := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one]
      omega
    apply Classical.byContradiction
    intro hge
    have : (n - 1) * (n - 2) ≤ (n - 1) * q := Nat.mul_le_mul_left (n - 1) (by omega)
    omega
  obtain ⟨i, hi, h0eq⟩ := h0
  change (0 : Nat) = (r0 + 1 + (n - (q + 1)) + i) % n at h0eq
  -- If `i = q + 1`, then `(r0 + 1 + (n - (q + 1)) + (q + 1)) % n = (r0 + 1) % n = r0 + 1 != 0`, impossible!
  have hilt : i < q + 1 := by
    apply Classical.byContradiction
    intro hieq
    have : i = q + 1 := by omega
    rw [this] at h0eq
    have hsum : r0 + 1 + (n - (q + 1)) + (q + 1) = (r0 + 1) + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0eq
    omega
  refine ⟨i + 1, by omega, ?_⟩
  change (1 : Nat) = (r0 + 1 + (n - (q + 1)) + (i + 1)) % n
  have hsum : r0 + 1 + (n - (q + 1)) + (i + 1) = (r0 + 1 + (n - (q + 1)) + i) + 1 := by omega
  rw [hsum, Nat.add_mod, ← h0eq, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- Cardinality of `wielandtSet n t` is `q + 2` where `q = (t - 1) / (n - 1)`. -/
theorem card_wielandtSet {n t : Nat} (hn : 3 ≤ n)
    (ht1 : 1 ≤ t) (htle : t ≤ (n - 1) * (n - 3) + (n - 1)) :
    card (wielandtSet n t) = (t - 1) / (n - 1) + 2 := by
  let q := (t - 1) / (n - 1)
  let r0 := (t - 1) % (n - 1)
  have hq_def : (t - 1) / (n - 1) = q := rfl
  have hr0_def : (t - 1) % (n - 1) = r0 := rfl
  have hdiv : (t - 1) = (n - 1) * q + r0 := (Nat.div_add_mod (t - 1) (n - 1)).symm
  have hr0_lt : r0 < n - 1 := Nat.mod_lt (t - 1) (by omega)
  have hq_le : q ≤ n - 3 := by
    have : (t - 1) < (n - 1) * (n - 2) := by
      have hmul : (n - 1) * (n - 2) = (n - 1) * (n - 3) + (n - 1) := by
        have hsub : n - 2 = (n - 3) + 1 := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one]
      omega
    apply Classical.byContradiction
    intro hge
    have : (n - 1) * (n - 2) ≤ (n - 1) * q := Nat.mul_le_mul_left (n - 1) (by omega)
    omega
  -- The `q + 2` elements `g i = (r0 + 1 + (n - (q + 1)) + i) % n` for `0 <= i <= q + 1` are pairwise distinct
  -- because `q + 2 <= n - 1 < n`.
  let base := r0 + 1 + (n - (q + 1))
  let g : Nat → Fin n := fun i => ⟨(base + i) % n, Nat.mod_lt _ (by omega)⟩
  have hginj : ∀ a b, a < b → b ≤ q + 1 → g a ≠ g b := by
    intro a b hab hbq heq
    have hval : (base + a) % n = (base + b) % n := congrArg Fin.val heq
    -- `(base + b) - (base + a) = b - a` satisfies `0 < b - a <= q + 1 < n`.
    have h1 := Nat.div_add_mod (base + a) n
    have h2 := Nat.div_add_mod (base + b) n
    have hqlt : (base + a) / n < (base + b) / n := by
      have hle : (base + a) / n ≤ (base + b) / n := Nat.div_le_div_right (by omega)
      apply Classical.byContradiction
      intro hnot
      have hqe : (base + a) / n = (base + b) / n := by omega
      rw [hqe] at h1
      omega
    have hdiff : n ≤ n * ((base + b) / n) - n * ((base + a) / n) := by
      have : (base + a) / n + 1 ≤ (base + b) / n := hqlt
      have : n * ((base + a) / n + 1) ≤ n * ((base + b) / n) := Nat.mul_le_mul_left n this
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    omega
  -- Prove `card (fun u => ∃ i <= m, g i = u) = m + 1` for all `m <= q + 1` by induction on `m`.
  have hcard_g : ∀ m ≤ q + 1, card (fun u => ∃ i ≤ m, g i = u) = m + 1 := by
    intro m hm
    induction m with
    | zero =>
      -- Cardinality of a singleton `{g 0}` is 1.
      have hcount : ∀ k : Nat, countUpTo (fun x => ∃ h : x < n, (⟨x, h⟩ : Fin n) = g 0) k =
          if (g 0).val < k then 1 else 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          unfold countUpTo
          rw [ihk]
          split
          · next hlt =>
            split
            · next hpos =>
              obtain ⟨_, heq⟩ := hpos
              have hval : k = (g 0).val := congrArg Fin.val heq
              omega
            · split <;> omega
          · next hnlt =>
            split
            · next hpos =>
              obtain ⟨_, heq⟩ := hpos
              have hval : k = (g 0).val := congrArg Fin.val heq
              split <;> omega
            · next hneg =>
              split
              · next hlt2 =>
                exfalso; apply hneg
                have hkeq : k = (g 0).val := by omega
                exact ⟨by omega, Fin.ext hkeq⟩
              · omega
      have heq_pred : (fun u : Fin n => ∃ i ≤ 0, g i = u) = (fun u => u = g 0) := by
        funext u; apply propext; constructor
        · rintro ⟨i, hi, hgi⟩
          have hi0 : i = 0 := by omega
          rw [hi0] at hgi
          exact hgi.symm
        · intro hu; exact ⟨0, Nat.le_refl 0, hu.symm⟩
      rw [heq_pred, card, hcount n, ite_eq_left_iff.mpr (fun h => absurd (g 0).isLt h)]
    | succ m ih =>
      have ihm := ih (by omega)
      have hnew : ¬ (∃ i ≤ m, g i = g (m + 1)) := by
        rintro ⟨i, hi, hgi⟩; exact hginj i (m + 1) (by omega) hm hgi
      have hadd1 : ∀ k : Nat,
          countUpTo (fun x => ∃ h : x < n, ∃ i ≤ m + 1, g i = ⟨x, h⟩) k =
          countUpTo (fun x => ∃ h : x < n, ∃ i ≤ m, g i = ⟨x, h⟩) k +
          if (g (m + 1)).val < k then 1 else 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          unfold countUpTo
          rw [ihk]
          by_cases hxk : (g (m + 1)).val = k
          · have hneg_old : ¬ (∃ h : k < n, ∃ i ≤ m, g i = ⟨k, h⟩) := by
              rintro ⟨hk, i, hi, hgi⟩
              exact hnew ⟨i, hi, hgi.trans (Fin.ext hxk.symm)⟩
            have hpos_new : ∃ h : k < n, ∃ i ≤ m + 1, g i = ⟨k, h⟩ :=
              ⟨by omega, m + 1, Nat.le_refl _, Fin.ext hxk⟩
            split
            · omega
            · split
              · rfl
              · omega
          · have hequiv : (∃ h : k < n, ∃ i ≤ m + 1, g i = ⟨k, h⟩) ↔
                          (∃ h : k < n, ∃ i ≤ m, g i = ⟨k, h⟩) := by
              constructor
              · rintro ⟨hk, i, hi, hgi⟩
                by_cases him : i = m + 1
                · subst him; exact absurd (congrArg Fin.val hgi) hxk
                · exact ⟨hk, i, by omega, hgi⟩
              · rintro ⟨hk, i, hi, hgi⟩; exact ⟨hk, i, by omega, hgi⟩
            split
            · split
              · split
                · split <;> omega
                · next h1 h2 => exact absurd (hequiv.mp h1) h2
              · split
                · next h1 h2 => exact absurd (hequiv.mpr h2) h1
                · split <;> omega
            · split
              · split
                · split <;> omega
                · next h1 h2 => exact absurd (hequiv.mp h1) h2
              · split
                · next h1 h2 => exact absurd (hequiv.mpr h2) h1
                · split <;> omega
      have := hadd1 n
      rw [ite_eq_left_iff.mpr (fun h => absurd (g (m + 1)).isLt h)] at this
      change card (fun u => ∃ i ≤ m + 1, g i = u) = card (fun u => ∃ i ≤ m, g i = u) + 1 at this
      omega
  have heq_set : wielandtSet n t = (fun u => ∃ i ≤ q + 1, g i = u) := by
    funext u; apply propext; constructor
    · rintro ⟨i, hi, hu⟩; exact ⟨i, hi, Fin.ext hu.symm⟩
    · rintro ⟨i, hi, hgi⟩; exact ⟨i, hi, (congrArg Fin.val hgi).symm⟩
  rw [heq_set, hcard_g (q + 1) (Nat.le_refl _)]

/-- At `t = n^2 - 3n + 2 = (n - 1)*(n - 3) + (n - 1)`, `0 ∉ wielandtSet n t`. -/
theorem zero_not_mem_wielandtSet_last {n : Nat} (hn : 3 ≤ n) :
    ¬ wielandtSet n ((n - 1) * (n - 3) + (n - 1)) ⟨0, by omega⟩ := by
  let t := (n - 1) * (n - 3) + (n - 1)
  have ht1 : t - 1 = (n - 2) + (n - 1) * (n - 3) := by omega
  have hq : (t - 1) / (n - 1) = n - 3 := by
    rw [ht1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
  have hr : (t - 1) % (n - 1) = n - 2 := by
    rw [ht1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  change ¬ wielandtSet n t ⟨0, by omega⟩
  unfold wielandtSet
  simp only [hq, hr]
  rintro ⟨i, hi, h0⟩
  change (0 : Nat) = (n - 2 + 1 + (n - (n - 3 + 1)) + i) % n at h0
  have hsum : n - 2 + 1 + (n - (n - 3 + 1)) + i = (i + 1) + n := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
  omega

/-- If `IsExtremalCanonical A` (and `n >= 3`, `k >= 1`), then for all `1 <= t <= n^2 - 3n + 2`,
    `S_seq A t (n - 1) = wielandtSet n t`. -/
theorem S_seq_eq_wielandtSet_of_canonical {k n : Nat} {A : PosTensor k n}
    (_hk : 1 ≤ k) (hn : 3 ≤ n) (hcan : IsExtremalCanonical A) :
    ∀ t : Nat, 1 ≤ t → t ≤ (n - 1) * (n - 3) + (n - 1) →
      ∀ u : Fin n, S_seq A t ⟨n - 1, by omega⟩ u ↔ wielandtSet n t u := by
  intro t ht1 htle
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      intro u
      constructor
      · rintro ⟨α, hα, hA⟩
        have heq : α = fun _ => ⟨n - 1, by omega⟩ := by funext i; exact hα i
        rw [heq] at hA
        exact (wielandtSet_one hn u).mp ((hcan.1 ⟨n - 1, by omega⟩ u).mp hA)
      · intro hu
        refine ⟨fun _ => ⟨n - 1, by omega⟩, fun _ => rfl, ?_⟩
        exact (hcan.1 ⟨n - 1, by omega⟩ u).mpr ((wielandtSet_one hn u).mpr hu)
    | succ t' =>
      have ht'_le : t' + 1 ≤ (n - 1) * (n - 3) + (n - 2) := by omega
      have ih' := ih (by omega) (by omega)
      intro u
      rw [← wielandtStep_wielandtSet hn (by omega) ht'_le u]
      constructor
      · rintro ⟨α, hα, hA⟩
        have hmax := hcan.2 u α hA
        rcases hmax with ⟨i, harc⟩ | ⟨_, _, hu2, ⟨i, hi0⟩⟩
        · exact ⟨α i, (ih' (α i)).mp (hα i), harc⟩
        · -- `u.val = 2` and `(α i).val = 0`, so `0 ∈ wielandtSet n (t' + 1)`, hence `1 ∈ wielandtSet n (t' + 1)`,
          -- and `wielandtArc n 1 2` holds!
          have h0 : wielandtSet n (t' + 1) ⟨0, by omega⟩ := by
            have := (ih' (α i)).mp (hα i)
            have heq0 : α i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [heq0] at this; exact this
          have h1 := zero_mem_implies_one_mem_wielandtSet hn (by omega) ht'_le h0
          refine ⟨⟨1, by omega⟩, h1, ?_⟩
          left; exact ⟨by dsimp; omega, hu2⟩
      · rintro ⟨v, hv, harc⟩
        refine ⟨fun _ => v, fun _ => (ih' v).mpr hv, (hcan.1 v u).mpr harc⟩

/-- Proof of `U(I) ⊆ P(I)`: if `A` has `majArc A = wielandtArc n` (`n >= 3`, `k >= 1`)
    and `S_seq A t (n - 1) = wielandtSet n t` for all `1 <= t <= n^2 - 3n + 2`,
    then `A u α → maximalWielandt k n u α`! -/
theorem offdiag_necessity {k n : Nat} {A : PosTensor k n}
    (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hmaj : ∀ v u : Fin n, majArc A v u ↔ wielandtArc n v u)
    (hS : ∀ t : Nat, 1 ≤ t → t ≤ (n - 1) * (n - 3) + (n - 1) →
      ∀ u : Fin n, S_seq A t ⟨n - 1, by omega⟩ u ↔ wielandtSet n t u) :
    ∀ u : Fin n, ∀ α : Fin k → Fin n, A u α → maximalWielandt k n u α := by
  intro u α hA
  apply Classical.byContradiction
  intro hnot
  -- First, `α` cannot be constant (else `majArc` gives `wielandtArc`).
  have hno_arc : ∀ i : Fin k, ¬ wielandtArc n (α i) u :=
    fun i hi => hnot (Or.inl ⟨i, hi⟩)
  have hoff : ∃ i j : Fin k, α i ≠ α j := by
    apply Classical.byContradiction
    intro hconst
    have hall_eq : ∀ i : Fin k, α i = α ⟨0, hk⟩ := by
      intro i; apply Classical.byContradiction; intro hne; exact hconst ⟨i, ⟨0, hk⟩, hne⟩
    have heq : α = fun _ => α ⟨0, hk⟩ := funext hall_eq
    rw [heq] at hA
    exact hno_arc ⟨0, hk⟩ ((hmaj _ _).mp hA)
  have hno2 : ¬ (u.val = 2 ∧ ∃ i : Fin k, (α i).val = 0) :=
    fun h => hnot (Or.inr ⟨hoff, hn, h.1, h.2⟩)
  -- Helper: to get a contradiction, it suffices to exhibit `t` with `1 <= t <= n^2 - 3n + 1`
  -- such that `∀ i, wielandtSet n t (α i)` and `¬ wielandtSet n (t + 1) u`.
  have hcontra_of_t : ∀ t : Nat, 1 ≤ t → t ≤ (n - 1) * (n - 3) + (n - 2) →
      (∀ i : Fin k, wielandtSet n t (α i)) → ¬ wielandtSet n (t + 1) u → False := by
    intro t ht1 htle hαin hunot
    have hstep : S_seq A (t + 1) ⟨n - 1, by omega⟩ u :=
      ⟨α, fun i => (hS t ht1 (by omega) (α i)).mpr (hαin i), hA⟩
    exact hunot ((hS (t + 1) (by omega) (by omega) u).mp hstep)
  -- Split into 3 cases on `u.val`:
  -- Case 1: `u.val = 0` or `u.val >= 3` (in `1`-indexed: `u ∈ {3, ..., n}`).
  -- Case 2: `u.val = 2`.
  -- Case 3: `u.val = 1`.
  by_cases hu0 : u.val = 0
  · -- `u.val = 0`: take `t = (n - 1) * (n - 3) + (n - 2)`!
    -- Then `wielandtSet n t = Fin n \ {n - 1}` and `wielandtSet n (t + 1) = Fin n \ {0}`.
    let t := (n - 1) * (n - 3) + (n - 2)
    apply hcontra_of_t t (by omega) (Nat.le_refl t)
    · intro i
      -- `α i != n - 1` because `wielandtArc n (n - 1) 0` holds!
      have hne_last : (α i).val ≠ n - 1 := by
        intro hlast
        exact hno_arc i (Or.inr ⟨by omega, Or.inl hu0⟩)
      have ht1 : t - 1 = (n - 3) + (n - 1) * (n - 3) := by omega
      have hq : (t - 1) / (n - 1) = n - 3 := by
        rw [ht1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
      have hr : (t - 1) % (n - 1) = n - 3 := by
        rw [ht1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      unfold wielandtSet
      simp only [hq, hr]
      refine ⟨(α i).val, by omega, ?_⟩
      have hsum : n - 3 + 1 + (n - (n - 3 + 1)) + (α i).val = (α i).val + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (α i).isLt]
    · have htu : t + 1 = (n - 1) * (n - 3) + (n - 1) := by omega
      rw [htu]
      have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
      rw [hu_eq]
      exact zero_not_mem_wielandtSet_last hn
  · by_cases hu3 : 3 ≤ u.val
    · -- `3 <= u.val < n`: take `t = (n - 1) * (n - 3) + (u.val - 2)`!
      -- `wielandtSet n t = Fin n \ {u.val - 1}` and `wielandtSet n (t + 1) = Fin n \ {u.val}`.
      let t := (n - 1) * (n - 3) + (u.val - 2)
      have hu_lt : u.val < n := u.isLt
      apply hcontra_of_t t (by omega) (by omega)
      · intro i
        have hne_prev : (α i).val ≠ u.val - 1 := by
          intro hprev
          exact hno_arc i (Or.inl ⟨by omega, by omega⟩)
        have ht1 : t - 1 = (u.val - 3) + (n - 1) * (n - 3) := by omega
        have hq : (t - 1) / (n - 1) = n - 3 := by
          rw [ht1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
        have hr : (t - 1) % (n - 1) = u.val - 3 := by
          rw [ht1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        unfold wielandtSet
        simp only [hq, hr]
        by_cases hge : u.val ≤ (α i).val
        · refine ⟨(α i).val - u.val, by omega, ?_⟩
          have hsum : u.val - 3 + 1 + (n - (n - 3 + 1)) + ((α i).val - u.val) = (α i).val := by omega
          rw [hsum, Nat.mod_eq_of_lt (α i).isLt]
        · refine ⟨n - u.val + (α i).val, by omega, ?_⟩
          have hsum : u.val - 3 + 1 + (n - (n - 3 + 1)) + (n - u.val + (α i).val) = (α i).val + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (α i).isLt]
      · have ht1 : (t + 1) - 1 = (u.val - 2) + (n - 1) * (n - 3) := by omega
        have hq : ((t + 1) - 1) / (n - 1) = n - 3 := by
          rw [ht1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
        have hr : ((t + 1) - 1) % (n - 1) = u.val - 2 := by
          rw [ht1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        unfold wielandtSet
        simp only [hq, hr]
        rintro ⟨i, hi, hu_eq⟩
        by_cases hlt : u.val + 1 + i < n
        · have hsum : u.val - 2 + 1 + (n - (n - 3 + 1)) + i = u.val + 1 + i := by omega
          rw [hsum, Nat.mod_eq_of_lt hlt] at hu_eq
          omega
        · have hsum : u.val - 2 + 1 + (n - (n - 3 + 1)) + i = (u.val + 1 + i - n) + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hu_eq
          omega
    · by_cases hu2 : u.val = 2
      · -- `u.val = 2`: then `∀ i, (α i).val ≠ 0` (by `hno2`) AND `∀ i, (α i).val ≠ 1` (by `hno_arc`).
        -- Since `hoff` gives two distinct values in `Fin n \ {0, 1}`, we must have `n >= 4`!
        have hne0 : ∀ i : Fin k, (α i).val ≠ 0 := fun i hi => hno2 ⟨hu2, ⟨i, hi⟩⟩
        have hne1 : ∀ i : Fin k, (α i).val ≠ 1 := fun i hi =>
          hno_arc i (Or.inl ⟨by omega, by omega⟩)
        have hn4 : 4 ≤ n := by
          obtain ⟨i, j, hij⟩ := hoff
          have hi2 : 2 ≤ (α i).val := by have := hne0 i; have := hne1 i; omega
          have hj2 : 2 ≤ (α j).val := by have := hne0 j; have := hne1 j; omega
          have hne_val : (α i).val ≠ (α j).val := fun h => hij (Fin.ext h)
          have := (α i).isLt; have := (α j).isLt
          omega
        -- Take `t = (n - 1) * (n - 4) + (n - 1) = (n - 1) * (n - 3)`!
        -- `wielandtSet n t = {2, 3, ..., n - 1}` and `wielandtSet n (t + 1) = {3, ..., n - 1, 0, 1}` (misses `2`!).
        let t := (n - 1) * (n - 4) + (n - 1)
        have ht_le : t ≤ (n - 1) * (n - 3) + (n - 2) := by
          have hmul : (n - 1) * (n - 3) = (n - 1) * (n - 4) + (n - 1) := by
            have hsub : n - 3 = (n - 4) + 1 := by omega
            rw [hsub, Nat.mul_add, Nat.mul_one]
          omega
        apply hcontra_of_t t (by omega) ht_le
        · intro i
          have hi2 : 2 ≤ (α i).val := by have := hne0 i; have := hne1 i; omega
          have ht1 : t - 1 = (n - 2) + (n - 1) * (n - 4) := by omega
          have hq : (t - 1) / (n - 1) = n - 4 := by
            rw [ht1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
          have hr : (t - 1) % (n - 1) = n - 2 := by
            rw [ht1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          unfold wielandtSet
          simp only [hq, hr]
          refine ⟨(α i).val - 2, by omega, ?_⟩
          have hsum : n - 2 + 1 + (n - (n - 4 + 1)) + ((α i).val - 2) = (α i).val + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (α i).isLt]
        · have ht1 : (t + 1) - 1 = 0 + (n - 1) * (n - 3) := by
            have hmul : (n - 1) * (n - 3) = (n - 1) * (n - 4) + (n - 1) := by
              have hsub : n - 3 = (n - 4) + 1 := by omega
              rw [hsub, Nat.mul_add, Nat.mul_one]
            omega
          have hq : ((t + 1) - 1) / (n - 1) = n - 3 := by
            rw [ht1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
          have hr : ((t + 1) - 1) % (n - 1) = 0 := by
            rw [ht1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          unfold wielandtSet
          simp only [hq, hr]
          rintro ⟨i, hi, hu_eq⟩
          by_cases hlt : 3 + i < n
          · have hsum : 0 + 1 + (n - (n - 3 + 1)) + i = 3 + i := by omega
            rw [hsum, Nat.mod_eq_of_lt hlt] at hu_eq
            omega
          · have hsum : 0 + 1 + (n - (n - 3 + 1)) + i = (3 + i - n) + n := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hu_eq
            omega
      · -- Case 3: `u.val = 1`!
        have hu1 : u.val = 1 := by omega
        -- `∀ i, (α i).val ≠ 0` and `(α i).val ≠ n - 1` (since both `0 -> 1` and `n - 1 -> 1` are in `wielandtArc`).
        have hne0 : ∀ i : Fin k, (α i).val ≠ 0 := fun i hi =>
          hno_arc i (Or.inl ⟨by omega, by omega⟩)
        have hne_last : ∀ i : Fin k, (α i).val ≠ n - 1 := fun i hi =>
          hno_arc i (Or.inr ⟨by omega, Or.inr hu1⟩)
        have hn4 : 4 ≤ n := by
          obtain ⟨i, j, hij⟩ := hoff
          have hi1 : 1 ≤ (α i).val ∧ (α i).val ≤ n - 2 := by
            have := hne0 i; have := hne_last i; have := (α i).isLt; omega
          have hj1 : 1 ≤ (α j).val ∧ (α j).val ≤ n - 2 := by
            have := hne0 j; have := hne_last j; have := (α j).isLt; omega
          have hne_val : (α i).val ≠ (α j).val := fun h => hij (Fin.ext h)
          omega
        -- Take `t = (n - 1) * (n - 4) + (n - 2)`!
        -- `wielandtSet n t = {1, 2, ..., n - 2}` and `wielandtSet n (t + 1) = {2, 3, ..., n - 1}` (misses `1`!).
        let t := (n - 1) * (n - 4) + (n - 2)
        have ht_le : t ≤ (n - 1) * (n - 3) + (n - 2) := by
          have : (n - 1) * (n - 4) ≤ (n - 1) * (n - 3) := Nat.mul_le_mul_left (n - 1) (by omega)
          omega
        apply hcontra_of_t t (by omega) ht_le
        · intro i
          have hi1 : 1 ≤ (α i).val ∧ (α i).val ≤ n - 2 := by
            have := hne0 i; have := hne_last i; have := (α i).isLt; omega
          have ht1 : t - 1 = (n - 3) + (n - 1) * (n - 4) := by omega
          have hq : (t - 1) / (n - 1) = n - 4 := by
            rw [ht1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
          have hr : (t - 1) % (n - 1) = n - 3 := by
            rw [ht1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          unfold wielandtSet
          simp only [hq, hr]
          refine ⟨(α i).val - 1, by omega, ?_⟩
          have hsum : n - 3 + 1 + (n - (n - 4 + 1)) + ((α i).val - 1) = (α i).val + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (α i).isLt]
        · have ht1 : (t + 1) - 1 = (n - 2) + (n - 1) * (n - 4) := by omega
          have hq : ((t + 1) - 1) / (n - 1) = n - 4 := by
            rw [ht1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
          have hr : ((t + 1) - 1) % (n - 1) = n - 2 := by
            rw [ht1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          unfold wielandtSet
          simp only [hq, hr]
          rintro ⟨i, hi, hu_eq⟩
          have hsum : n - 2 + 1 + (n - (n - 4 + 1)) + i = (i + 2) + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hu_eq
          omega

/-! ### Section 7: Complete Characterization Theorem (Question 4.1) -/

/-- Helper: if `majArc A = wielandtArc n`, then `S_t(A, 0) = {t}` for `0 <= t <= n - 1`. -/
theorem S_seq_zero_initial {k n : Nat} {A : PosTensor k n}
    (hmaj : ∀ v u : Fin n, majArc A v u ↔ wielandtArc n v u) :
    ∀ t : Nat, ∀ ht : t < n, ∀ u : Fin n,
      S_seq A t ⟨0, by omega⟩ u ↔ u = ⟨t, ht⟩ := by
  intro t ht
  induction t with
  | zero =>
    intro u; rfl
  | succ t ih =>
    have iht := ih (by omega)
    intro u
    constructor
    · rintro ⟨α, hα, hA⟩
      have heq : α = fun _ => ⟨t, by omega⟩ := by funext i; exact (iht (α i)).mp (hα i)
      rw [heq] at hA
      have harc := (hmaj ⟨t, by omega⟩ u).mp hA
      rcases harc with ⟨_, hu⟩ | ⟨hbad, _⟩
      · exact Fin.ext hu
      · dsimp at hbad; omega
    · intro hu
      subst hu
      refine ⟨fun _ => ⟨t, by omega⟩, fun _ => (iht _).mpr rfl, ?_⟩
      exact (hmaj _ _).mpr (Or.inl ⟨ht, rfl⟩)

/-- Helper: `wielandtArc n` is primitive on `Fin n` (`n >= 2`), hence any `A` with
    `majArc A = wielandtArc n` is primitive. -/
theorem primitive_of_wielandt_majArc {k n : Nat} {A : PosTensor k n}
    (hn : 2 ≤ n) (hmaj : ∀ v u : Fin n, majArc A v u ↔ wielandtArc n v u) :
    IsPrimitive A := by
  -- Every vertex reaches `n - 1`, and `n - 1` reaches every vertex in `1` or `2`..`n` steps,
  -- and `n - 1` has cycles of lengths `n - 1` and `n` (coprime), or even simpler:
  -- use `wielandtSet` for `n >= 3` and direct computation for `n = 2`!
  -- Actually we can prove directly that `S_seq A ((n - 1) * (n - 1) + 1) j` is full!
  have hwalk_to_last : ∀ j : Fin n, Walk (majArc A) (n - 1 - j.val) j ⟨n - 1, by omega⟩ := by
    intro j
    let f : Nat → Fin n := fun i => ⟨i % n, Nat.mod_lt _ (by omega)⟩
    have hf := walk_of_chain (arc := majArc A) f j.val (n - 1) (by omega) (by
      intro i hi1 hi2
      apply (hmaj _ _).mpr
      left
      dsimp [f]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, rfl⟩)
    have hfj : f j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    have hfl : f (n - 1) = ⟨n - 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hfj, hfl] at hf
    exact hf
  by_cases hn2 : n = 2
  · subst hn2
    intro j
    refine ⟨2, by omega, ?_⟩
    have hfull1 : IsFull (S_seq A 1 ⟨1, by omega⟩) := by
      intro u
      refine ⟨fun _ => ⟨1, by omega⟩, fun _ => rfl, ?_⟩
      exact (hmaj _ _).mpr (Or.inr ⟨rfl, by omega⟩)
    have hstep_full : IsFull (step A (fun _ => True)) := by
      intro u
      exact step_mono (fun _ _ => trivial) u (hfull1 u)
    have hfull2_1 : IsFull (S_seq A 2 ⟨1, by omega⟩) :=
      iterStep_full_persist hstep_full 1 hfull1
    have hj_cases : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
      have : j.val = 0 ∨ j.val = 1 := by omega
      rcases this with h0 | h1
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1
    rcases hj_cases with rfl | rfl
    · have h01 : S_seq A 1 ⟨0, by omega⟩ ⟨1, by omega⟩ :=
        ⟨fun _ => ⟨0, by omega⟩, fun _ => rfl, (hmaj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl ⟨by dsimp; omega, rfl⟩)⟩
      show IsFull (iterStep A (1 + 1) (fun v => v = ⟨0, by omega⟩))
      rw [iterStep_add]
      intro u
      exact iterStep_mono 1 (fun v hv => hv ▸ h01) u (hfull1 u)
    · exact hfull2_1
  · have hn3 : 3 ≤ n := by omega
    -- For `n >= 3`, `S_{n^2 - 3n + 3}(A, n - 1) = [n]`!
    -- Because `S_seq A t (n - 1) ⊇ wielandtSet n t` by induction, and at `t = n^2 - 3n + 2`
    -- `wielandtSet n t` contains `{1, ..., n - 1}`, whose `wielandtStep` is ALL of `Fin n`!
    have hge_wset : ∀ t : Nat, 1 ≤ t → t ≤ (n - 1) * (n - 3) + (n - 1) →
        ∀ u : Fin n, wielandtSet n t u → S_seq A t ⟨n - 1, by omega⟩ u := by
      intro t ht1 htle
      induction t with
      | zero => omega
      | succ t ih =>
        cases t with
        | zero =>
          intro u hu
          refine ⟨fun _ => ⟨n - 1, by omega⟩, fun _ => rfl, ?_⟩
          exact (hmaj _ _).mpr ((wielandtSet_one hn3 u).mpr hu)
        | succ t' =>
          have ht'_le : t' + 1 ≤ (n - 1) * (n - 3) + (n - 2) := by omega
          have ih' := ih (by omega) (by omega)
          intro u hu
          obtain ⟨v, hv, harc⟩ := (wielandtStep_wielandtSet hn3 (by omega) ht'_le u).mpr hu
          exact ⟨fun _ => v, fun _ => ih' v hv, (hmaj v u).mpr harc⟩
    have hfull_last : IsFull (S_seq A ((n - 1) * (n - 3) + n) ⟨n - 1, by omega⟩) := by
      let T := (n - 1) * (n - 3) + (n - 1)
      have hT1 : (n - 1) * (n - 3) + n = T + 1 := by omega
      rw [hT1]
      -- Show every `v` with `1 <= v.val` is in `wielandtSet n T`.
      have hpos_in : ∀ v : Fin n, 1 ≤ v.val → wielandtSet n T v := by
        intro v hv
        have ht1 : T - 1 = (n - 2) + (n - 1) * (n - 3) := by omega
        have hq : (T - 1) / (n - 1) = n - 3 := by
          rw [ht1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
        have hr : (T - 1) % (n - 1) = n - 2 := by
          rw [ht1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        unfold wielandtSet
        simp only [hq, hr]
        refine ⟨v.val - 1, by omega, ?_⟩
        have hsum : n - 2 + 1 + (n - (n - 3 + 1)) + (v.val - 1) = v.val + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
      intro u
      by_cases hu0 : u.val = 0
      · refine ⟨fun _ => ⟨n - 1, by omega⟩, fun _ => hge_wset T (by omega) (Nat.le_refl T) _ (hpos_in _ (by dsimp; omega)), ?_⟩
        exact (hmaj _ _).mpr (Or.inr ⟨by dsimp; omega, Or.inl hu0⟩)
      · by_cases hu1 : u.val = 1
        · refine ⟨fun _ => ⟨n - 1, by omega⟩, fun _ => hge_wset T (by omega) (Nat.le_refl T) _ (hpos_in _ (by dsimp; omega)), ?_⟩
          exact (hmaj _ _).mpr (Or.inr ⟨by dsimp; omega, Or.inr hu1⟩)
        · refine ⟨fun _ => ⟨u.val - 1, by omega⟩, fun _ => hge_wset T (by omega) (Nat.le_refl T) _ (hpos_in _ (by dsimp; omega)), ?_⟩
          exact (hmaj _ _).mpr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
    intro j
    let d := n - 1 - j.val
    refine ⟨d + ((n - 1) * (n - 3) + n), by omega, ?_⟩
    have hw := walk_in_S_seq (hwalk_to_last j)
    rw [S_seq, iterStep_add]
    intro u
    exact iterStep_mono _ (fun v hv => hv ▸ hw) u (hfull_last u)

/-- Sufficiency (Theorem 3): If `IsExtremalCanonical A` (with `k >= 1`, `n >= 2`),
    then `HasPrimDegree A ((n - 1)^2 + 1)`. -/
theorem canonical_implies_extremal {k n : Nat} {A : PosTensor k n}
    (hk : 1 ≤ k) (hn : 2 ≤ n) (hcan : IsExtremalCanonical A) :
    HasPrimDegree A ((n - 1) * (n - 1) + 1) := by
  have hprim := primitive_of_wielandt_majArc hn hcan.1
  refine ⟨by omega, fun j => S_seq_full_at_wielandt hk hn hprim j, ⟨0, by omega⟩, ?_⟩
  intro t ht1 htg hfull_t
  -- If `S_t(A, 0) = [n]` for some `t < (n - 1)^2 + 1`, then `S_{(n - 1)^2}(A, 0) = [n]`.
  have hfull_prev : IsFull (S_seq A ((n - 1) * (n - 1)) ⟨0, by omega⟩) :=
    S_seq_full_mono hprim (by omega) (by omega) hfull_t
  by_cases hn2 : n = 2
  · subst hn2
    have h0 := (S_seq_zero_initial hcan.1 1 (by omega) ⟨0, by omega⟩).mp (hfull_prev ⟨0, by omega⟩)
    have : (0 : Nat) = 1 := congrArg Fin.val h0
    omega
  · have hn3 : 3 ≤ n := by omega
    -- Note `(n - 1)^2 = (n - 1) + ((n - 1)*(n - 3) + (n - 1))`!
    -- Since `S_{n - 1}(A, 0) = {n - 1}`, `S_{(n - 1)^2}(A, 0) = S_{n^2 - 3n + 2}(A, n - 1) = wielandtSet n (n^2 - 3n + 2)`,
    -- which does NOT contain `0`!
    have hsplit : (n - 1) * (n - 1) = (n - 1) + ((n - 1) * (n - 3) + (n - 1)) := by
      cases n with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ r =>
          cases r with
          | zero => omega
          | succ s =>
            show (s + 2) * (s + 2) = (s + 2) + ((s + 2) * s + (s + 2))
            rw [Nat.mul_add]; omega
    have h0full : S_seq A ((n - 1) * (n - 1)) ⟨0, by omega⟩ ⟨0, by omega⟩ := hfull_prev ⟨0, by omega⟩
    rw [hsplit, S_seq, iterStep_add] at h0full
    have hEq_init : iterStep A (n - 1) (fun v => v = ⟨0, by omega⟩) =
                    (fun v => v = ⟨n - 1, by omega⟩) := by
      funext u; apply propext; exact S_seq_zero_initial hcan.1 (n - 1) (by omega) u
    rw [hEq_init] at h0full
    have h0_wset := (S_seq_eq_wielandtSet_of_canonical hk hn3 hcan
      ((n - 1) * (n - 3) + (n - 1)) (by omega) (Nat.le_refl _) ⟨0, by omega⟩).mp h0full
    exact zero_not_mem_wielandtSet_last hn3 h0_wset

/-- Necessity (Theorem 2): If `HasPrimDegree A ((n - 1)^2 + 1)` (with `k >= 1`, `n >= 2`),
    then there exists a permutation `σ : Perm n` such that `IsExtremalCanonical (permTensor σ A)`. -/
theorem extremal_implies_perm_canonical {k n : Nat} {A : PosTensor k n}
    (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hdeg : HasPrimDegree A ((n - 1) * (n - 1) + 1)) :
    ∃ σ : Perm n, IsExtremalCanonical (permTensor σ A) := by
  obtain ⟨σ, hmaj⟩ := extremal_majArc_iso_wielandt hk hn hdeg
  refine ⟨σ, hmaj, ?_⟩
  let B := permTensor σ A
  have hdegB : HasPrimDegree B ((n - 1) * (n - 1) + 1) := (hasPrimDegree_perm σ A _).mpr hdeg
  have hprimB : IsPrimitive B := fun j => ⟨(n - 1) * (n - 1) + 1, hdegB.1, hdegB.2.1 j⟩
  by_cases hn2 : n = 2
  · subst hn2
    intro u α hB
    by_cases h1 : ∃ i : Fin k, (α i).val = 1
    · obtain ⟨i, hi⟩ := h1
      have hu := u.isLt
      left; refine ⟨i, Or.inr ⟨by omega, by omega⟩⟩
    · have h0 : ∀ i : Fin k, α i = ⟨0, by decide⟩ := by
        intro i; apply Fin.ext
        have hlt := (α i).isLt
        have hne1 : (α i).val ≠ 1 := fun h => h1 ⟨i, h⟩
        change (α i).val = 0
        omega
      have heq : α = fun _ => ⟨0, by decide⟩ := funext h0
      rw [heq] at hB
      left; exact ⟨⟨0, hk⟩, by rw [h0]; exact (hmaj _ _).mp hB⟩
  · have hn3 : 3 ≤ n := by omega
    -- Show `S_seq B t (n - 1) = wielandtSet n t` for all `1 <= t <= n^2 - 3n + 2`!
    -- First, `wielandtSet n t ⊆ S_seq B t (n - 1)` by induction.
    have hge_wset : ∀ t : Nat, 1 ≤ t → t ≤ (n - 1) * (n - 3) + (n - 1) →
        ∀ u : Fin n, wielandtSet n t u → S_seq B t ⟨n - 1, by omega⟩ u := by
      intro t ht1 htle
      induction t with
      | zero => omega
      | succ t ih =>
        cases t with
        | zero =>
          intro u hu
          refine ⟨fun _ => ⟨n - 1, by omega⟩, fun _ => rfl, ?_⟩
          exact (hmaj _ _).mpr ((wielandtSet_one hn3 u).mpr hu)
        | succ t' =>
          have ht'_le : t' + 1 ≤ (n - 1) * (n - 3) + (n - 2) := by omega
          have ih' := ih (by omega) (by omega)
          intro u hu
          obtain ⟨v, hv, harc⟩ := (wielandtStep_wielandtSet hn3 (by omega) ht'_le u).mpr hu
          exact ⟨fun _ => v, fun _ => ih' v hv, (hmaj v u).mpr harc⟩
    -- Next, `S_seq B t (n - 1) ⊆ wielandtSet n t` for all `1 <= t <= n^2 - 3n + 2`!
    -- Proof: If strict superset at `t`, then `card (S_t) >= q + 3`, and stepping by `n - 1`
    -- (using the `(n - 1)`-cycle `n - 1 -> 1 -> 2 -> ... -> n - 1`!) reaches `[n]` by step
    -- `t' <= n^2 - 3n + 2`, so EVERY `j` reaches `[n]` by step `(n - 1) + t' <= (n - 1)^2 < (n - 1)^2 + 1`!
    have hcyc_last : Walk (majArc B) (n - 1) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
      let f : Nat → Fin n := fun i => ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hw : Walk (majArc B) (n - 2) ⟨1, by omega⟩ ⟨n - 1, by omega⟩ := by
        have hch := walk_of_chain (arc := majArc B) f 0 (n - 2) (Nat.zero_le _) (by
          intro i _ hi
          apply (hmaj _ _).mpr
          left
          dsimp [f]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact ⟨by omega, rfl⟩)
        have hf0 : f 0 = ⟨1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hfl : f (n - 2) = ⟨n - 1, by omega⟩ := Fin.ext (by
          dsimp [f]
          have hsub : n - 2 + 1 = n - 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)])
        rw [hf0, hfl] at hch
        exact hch
      have hstep1 : majArc B ⟨n - 1, by omega⟩ ⟨1, by omega⟩ :=
        (hmaj _ _).mpr (Or.inr ⟨by dsimp; omega, Or.inr rfl⟩)
      have hw' : Walk (majArc B) ((n - 2) + 1) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ :=
        ⟨⟨1, by omega⟩, hstep1, hw⟩
      have hadd : (n - 2) + 1 = n - 1 := by omega
      exact Eq.mp (congrArg (fun d => Walk (majArc B) d ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) hadd) hw'
    have hS_eq : ∀ t : Nat, 1 ≤ t → t ≤ (n - 1) * (n - 3) + (n - 1) →
        ∀ u : Fin n, S_seq B t ⟨n - 1, by omega⟩ u ↔ wielandtSet n t u := by
      intro t ht1 htle u
      constructor
      · intro hu
        apply Classical.byContradiction
        intro hnot_w
        have hstrict : card (wielandtSet n t) < card (S_seq B t ⟨n - 1, by omega⟩) :=
          card_lt_of_strict (hge_wset t ht1 htle) ⟨u, hnot_w, hu⟩
        have hcard_w := card_wielandtSet hn3 ht1 htle
        let q := (t - 1) / (n - 1)
        let r0 := (t - 1) % (n - 1)
        have hdiv : t - 1 = (n - 1) * q + r0 := (Nat.div_add_mod (t - 1) (n - 1)).symm
        have hr0_lt : r0 < n - 1 := Nat.mod_lt (t - 1) (by omega)
        have hq_le : q ≤ n - 3 := by
          have : (t - 1) < (n - 1) * (n - 2) := by
            have hmul : (n - 1) * (n - 2) = (n - 1) * (n - 3) + (n - 1) := by
              have hsub : n - 2 = (n - 3) + 1 := by omega
              rw [hsub, Nat.mul_add, Nat.mul_one]
            omega
          apply Classical.byContradiction
          intro hge
          have : (n - 1) * (n - 2) ≤ (n - 1) * q := Nat.mul_le_mul_left (n - 1) (by omega)
          omega
        have hcard_ge : q + 3 ≤ card (S_seq B t ⟨n - 1, by omega⟩) := by omega
        -- Since `n - 1 ∈ S_{n - 1}(B, n - 1)`, we have `S_t ⊆ S_{t + (n - 1)}`.
        have hw_in : S_seq B (n - 1) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := walk_in_S_seq hcyc_last
        have hinc : ∀ x, S_seq B t ⟨n - 1, by omega⟩ x →
                         S_seq B (t + (n - 1)) ⟨n - 1, by omega⟩ x := by
          intro x hx
          have hadd : t + (n - 1) = (n - 1) + t := by omega
          rw [hadd, S_seq, iterStep_add]
          exact iterStep_mono t (fun v hv => hv ▸ hw_in) x hx
        have hfull_t' := monotone_chain_full hprimB (by omega) (by omega) hinc hcard_ge
        -- Bound `t + (n - (q + 3)) * (n - 1) <= (n - 1) * (n - 3) + (n - 1)`.
        have ht'_le : t + (n - (q + 3)) * (n - 1) ≤ (n - 1) * (n - 3) + (n - 1) := by
          have h1 : (n - 1) * q + (n - (q + 3)) * (n - 1) = (n - 1) * (n - 3) := by
            rw [Nat.mul_comm (n - (q + 3)) (n - 1), ← Nat.mul_add]
            congr 1; omega
          omega
        have hfull_last : IsFull (S_seq B ((n - 1) * (n - 3) + (n - 1)) ⟨n - 1, by omega⟩) :=
          S_seq_full_mono hprimB (by omega) ht'_le hfull_t'
        -- Now EVERY `j : Fin n` reaches `n - 1` in `<= n - 1` steps, so `S_{(n - 1)^2}(B, j) = [n]`!
        have hall_prev : ∀ j : Fin n, IsFull (S_seq B ((n - 1) * (n - 1)) j) := by
          intro j
          let f : Nat → Fin n := fun i => ⟨i % n, Nat.mod_lt _ (by omega)⟩
          have hw_j : Walk (majArc B) (n - 1 - j.val) j ⟨n - 1, by omega⟩ := by
            have hch := walk_of_chain (arc := majArc B) f j.val (n - 1) (by omega) (by
              intro i _ hi
              apply (hmaj _ _).mpr; left; dsimp [f]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              exact ⟨by omega, rfl⟩)
            have hfj : f j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
            have hfl : f (n - 1) = ⟨n - 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hfj, hfl] at hch; exact hch
          have hw_in_j := walk_in_S_seq hw_j
          have hfull_j : IsFull (S_seq B ((n - 1 - j.val) + ((n - 1) * (n - 3) + (n - 1))) j) := by
            rw [S_seq, iterStep_add]
            intro x
            exact iterStep_mono _ (fun v hv => hv ▸ hw_in_j) x (hfull_last x)
          have hle_sq : (n - 1 - j.val) + ((n - 1) * (n - 3) + (n - 1)) ≤ (n - 1) * (n - 1) := by
            have hsplit : (n - 1) * (n - 1) = (n - 1) + ((n - 1) * (n - 3) + (n - 1)) := by
              cases n with
              | zero => omega
              | succ m =>
                cases m with
                | zero => omega
                | succ r =>
                  cases r with
                  | zero => omega
                  | succ s =>
                    show (s + 2) * (s + 2) = (s + 2) + ((s + 2) * s + (s + 2))
                    rw [Nat.mul_add]; omega
            omega
          exact S_seq_full_mono hprimB (by omega) hle_sq hfull_j
        obtain ⟨j0, hj0⟩ := hdegB.2.2
        have hpos_sq : 1 ≤ (n - 1) * (n - 1) := Nat.mul_pos (by omega) (by omega)
        exact hj0 ((n - 1) * (n - 1)) hpos_sq (by omega) (hall_prev j0)
      · exact hge_wset t ht1 htle u
    exact offdiag_necessity hk hn3 hmaj hS_eq

/-- MAIN THEOREM (Resolution of Question 4.1 of Yuan, He, and You, arXiv:1408.3457):
    For all orders `m = k + 1 >= 2` (`k >= 1`) and dimensions `n >= 2`, a nonnegative tensor `A`
    is primitive with maximal primitive degree `γ(A) = (n - 1)^2 + 1` IF AND ONLY IF
    there exists a permutation `σ : Perm n` such that `permTensor σ A` satisfies the canonical
    extremal characterization `IsExtremalCanonical`. -/
theorem question_4_1_characterization {k n : Nat} {A : PosTensor k n}
    (hk : 1 ≤ k) (hn : 2 ≤ n) :
    HasPrimDegree A ((n - 1) * (n - 1) + 1) ↔
      ∃ σ : Perm n, IsExtremalCanonical (permTensor σ A) := by
  constructor
  · exact extremal_implies_perm_canonical hk hn
  · rintro ⟨σ, hcan⟩
    exact (hasPrimDegree_perm σ A _).mp (canonical_implies_extremal hk hn hcan)

/-- COROLLARY (Boolean Interval Structure):
    For `k >= 1` and `n >= 2`, `IsExtremalCanonical A` holds IF AND ONLY IF
    the zero-nonzero pattern of `A` lies in the Boolean interval
    `minimalWielandt k n <= A <= maximalWielandt k n`. -/
theorem boolean_interval_characterization {k n : Nat} {A : PosTensor k n}
    (hk : 1 ≤ k) :
    IsExtremalCanonical A ↔
      (∀ u α, minimalWielandt k n u α → A u α) ∧
      (∀ u α, A u α → maximalWielandt k n u α) := by
  constructor
  · rintro ⟨hmaj, hmax⟩
    refine ⟨?_, hmax⟩
    intro u α ⟨hconst, ⟨i, harc⟩⟩
    have heq : α = fun _ => α i := by funext j; exact hconst j i
    rw [heq]
    exact (hmaj (α i) u).mpr harc
  · rintro ⟨hmin, hmax⟩
    refine ⟨?_, hmax⟩
    intro v u
    constructor
    · intro hA
      have hm := hmax u (fun _ => v) hA
      rcases hm with ⟨_, harc⟩ | ⟨⟨i, j, hne⟩, _⟩
      · exact harc
      · exact absurd rfl hne
    · intro harc
      exact hmin u (fun _ => v) ⟨fun _ _ => rfl, ⟨⟨0, hk⟩, harc⟩⟩

end ExtremalPrimitiveTensors

#print axioms ExtremalPrimitiveTensors.primDegree_le_wielandt
#print axioms ExtremalPrimitiveTensors.question_4_1_characterization
#print axioms ExtremalPrimitiveTensors.boolean_interval_characterization

