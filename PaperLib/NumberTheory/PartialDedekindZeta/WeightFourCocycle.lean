module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.NumberTheory.PartialDedekindZeta.WeightFourReciprocity

import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli

/-!
# The Weight-$4$ Eisenstein $\mathrm{GL}_2(\mathbb{Z})$ $1$-Cocycle and Telescoping Identity

This module constructs the explicit rational weight-$4$ Eisenstein $1$-cocycle
$\psi_{\mathrm{GL}_2}(M, Q) \in \mathbb{Q}$ on $\mathrm{GL}_2(\mathbb{Z}) \times \mathbb{Q}^3$,
acting on binary quadratic forms $Q = (A, B, C)$ via the row-basis action
$$M \cdot (A, B, C) = \bigl(A a^2 + B a b + C b^2,\; 2 A a c + B(a d + b c) + 2 C b d,\;
  A c^2 + B c d + C d^2\bigr).$$

## Main definitions

- `NumberField.IsGL2`: unimodularity predicate `M.det = 1 ∨ M.det = -1` on
  `Matrix (Fin 2) (Fin 2) ℤ`.
- `NumberField.invGL2`: explicit integer inverse of a matrix satisfying `IsGL2`.
- `NumberField.quadFormAct`: left action of `Matrix (Fin 2) (Fin 2) ℤ` on `ℚ × ℚ × ℚ`.
- `NumberField.weightFourCocycle`: closed-form weight-$4$ Eisenstein $1$-cocycle
  $\psi_{\mathrm{GL}_2}(M, Q) \in \mathbb{Q}$.
- `NumberField.shintaniNegOne`: Shintani cone special value at $s = -1$ for a binary quadratic
  form.

## Main results

- `NumberField.weightFourCocycle_mul`: full $\mathrm{GL}_2(\mathbb{Z})$ $1$-cocycle law
  $\psi_{\mathrm{GL}_2}(M_1 M_2, Q) = \psi_{\mathrm{GL}_2}(M_1, M_2 \cdot Q) +
    (\det M_1)\,\psi_{\mathrm{GL}_2}(M_2, Q)$.
- `NumberField.weightFourCocycle_conj_of_eigen`: basis-change conjugation invariance on eigenforms.
- `NumberField.weightFourCocycle_sq_of_det_neg_one`: squaring identity for norm-$-1$ units.
- `NumberField.weightFourCocycle_eigen_collapse`: algebraic collapse of $\psi_{\mathrm{GL}_2}(M, Q)$
  on eigenforms into H. Lang's Dedekind-sum bracket.
- `NumberField.weightFourCocycle_listProdMatE_closed`: telescoping evaluation of
  $\psi_{\mathrm{GL}_2}(\prod_i E_{n_i}, Q_0) = -120 \sum_i \mathrm{shintaniNegOne}(Q_i)$ along any
  closed unimodular cone chain.
-/

public section

namespace NumberField

/-! ### 1. $\mathrm{GL}_2(\mathbb{Z})$ Matrices and Left Action on Binary Quadratic Forms -/

section GL2AndAction

/-- Unimodularity predicate $\det M \in \{1, -1\}$ for $2 \times 2$ integer matrices. -/
@[expose] def IsGL2 (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M.det = 1 ∨ M.det = -1

/-- Explicit integer inverse of a unimodular $2 \times 2$ integer matrix. -/
@[expose] def invGL2 (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![M 1 1 * M.det, -M 0 1 * M.det], ![-M 1 0 * M.det, M 0 0 * M.det]]

/-- Generator $T^k = \begin{pmatrix} 1 & k \\ 0 & 1 \end{pmatrix}$. -/
@[expose] def matT (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![1, k], ![0, 1]]

/-- Generator $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
@[expose] def matS : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![0, -1], ![1, 0]]

/-- Reflection generator $J = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
@[expose] def matJ : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![1, 0], ![0, -1]]

/-- Cone-step matrix $E_n = \begin{pmatrix} n & -1 \\ 1 & 0 \end{pmatrix} = T^n S$. -/
@[expose] def matE (n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![n, -1], ![1, 0]]

private lemma matMul_fin2 (A B : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma det_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M

lemma isGL2_one : IsGL2 (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
  Or.inl Matrix.det_one

lemma isGL2_neg {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsGL2 M) : IsGL2 (-M) := by
  have hdet : (-M).det = M.det := by rw [det_fin_two_eq, det_fin_two_eq]; simp
  simpa [IsGL2, hdet] using hM

lemma isGL2_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ} (h₁ : IsGL2 M₁) (h₂ : IsGL2 M₂) :
    IsGL2 (M₁ * M₂) := by
  rw [IsGL2, Matrix.det_mul]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂]

lemma det_matT (k : ℤ) : (matT k).det = 1 := by
  rw [det_fin_two_eq]; simp [matT]

lemma det_matS : matS.det = 1 := by
  rw [det_fin_two_eq]; simp [matS]

lemma det_matJ : matJ.det = -1 := by
  rw [det_fin_two_eq]; simp [matJ]

lemma det_matE (n : ℤ) : (matE n).det = 1 := by
  rw [det_fin_two_eq]; simp [matE]

lemma isGL2_matT (k : ℤ) : IsGL2 (matT k) := Or.inl (det_matT k)
lemma isGL2_matS : IsGL2 matS := Or.inl det_matS
lemma isGL2_matJ : IsGL2 matJ := Or.inr det_matJ
lemma isGL2_matE (n : ℤ) : IsGL2 (matE n) := Or.inl (det_matE n)

lemma det_invGL2 {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsGL2 M) : (invGL2 M).det = M.det := by
  rw [det_fin_two_eq, invGL2]
  have hdet := det_fin_two_eq M
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hM with h | h <;> rw [h] at hdet ⊢ <;> nlinarith

lemma isGL2_invGL2 {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsGL2 M) : IsGL2 (invGL2 M) := by
  simpa [IsGL2, det_invGL2 hM] using hM

lemma mul_invGL2 {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsGL2 M) : M * invGL2 M = 1 := by
  ext i j
  rw [matMul_fin2]
  have hdet := det_fin_two_eq M
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, invGL2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq]
    rcases hM with h | h <;> rw [h] at hdet ⊢ <;> nlinarith
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, invGL2, Matrix.cons_val_zero,
      Matrix.cons_val_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, invGL2, Matrix.cons_val_zero,
      Matrix.cons_val_one, ne_eq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne]
    ring
  · simp only [Fin.mk_one, Fin.isValue, invGL2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq]
    rcases hM with h | h <;> rw [h] at hdet ⊢ <;> nlinarith

lemma invGL2_mul {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsGL2 M) : invGL2 M * M = 1 := by
  ext i j
  rw [matMul_fin2]
  have hdet := det_fin_two_eq M
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, invGL2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq]
    rcases hM with h | h <;> rw [h] at hdet ⊢ <;> nlinarith
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, invGL2, Matrix.cons_val_zero,
      Matrix.cons_val_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, invGL2, Matrix.cons_val_zero,
      Matrix.cons_val_one, ne_eq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne]
    ring
  · simp only [Fin.mk_one, Fin.isValue, invGL2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq]
    rcases hM with h | h <;> rw [h] at hdet ⊢ <;> nlinarith

lemma matE_eq_matT_mul_matS (n : ℤ) : matE n = matT n * matS := by
  ext i j; rw [matMul_fin2]
  fin_cases i <;> fin_cases j <;> simp [matE, matT, matS]

/-- Left action of $M \in \mathrm{Mat}_2(\mathbb{Z})$ on binary quadratic forms
$Q = (A, B, C) \in \mathbb{Q}^3$. -/
@[expose] def quadFormAct (M : Matrix (Fin 2) (Fin 2) ℤ) (Q : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let a : ℚ := (M 0 0 : ℚ)
  let b : ℚ := (M 0 1 : ℚ)
  let c : ℚ := (M 1 0 : ℚ)
  let d : ℚ := (M 1 1 : ℚ)
  let A := Q.1
  let B := Q.2.1
  let C := Q.2.2
  (A * a ^ 2 + B * a * b + C * b ^ 2,
   2 * A * a * c + B * (a * d + b * c) + 2 * C * b * d,
   A * c ^ 2 + B * c * d + C * d ^ 2)

lemma quadFormAct_one (Q : ℚ × ℚ × ℚ) : quadFormAct 1 Q = Q := by
  rcases Q with ⟨A, B, C⟩
  simp [quadFormAct]

lemma quadFormAct_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ) (Q : ℚ × ℚ × ℚ) :
    quadFormAct (M₁ * M₂) Q = quadFormAct M₁ (quadFormAct M₂ Q) := by
  rcases Q with ⟨A, B, C⟩
  simp only [quadFormAct, matMul_fin2, Int.cast_add, Int.cast_mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma quadFormAct_neg_mat (M : Matrix (Fin 2) (Fin 2) ℤ) (Q : ℚ × ℚ × ℚ) :
    quadFormAct (-M) Q = quadFormAct M Q := by
  rcases Q with ⟨A, B, C⟩
  simp only [quadFormAct, Matrix.neg_apply, Int.cast_neg, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma quadFormAct_smul (M : Matrix (Fin 2) (Fin 2) ℤ) (t : ℚ) (Q : ℚ × ℚ × ℚ) :
    quadFormAct M (t * Q.1, t * Q.2.1, t * Q.2.2) =
      (t * (quadFormAct M Q).1, t * (quadFormAct M Q).2.1, t * (quadFormAct M Q).2.2) := by
  rcases Q with ⟨A, B, C⟩
  simp only [quadFormAct, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

end GL2AndAction

/-! ### 2. The Weight-$4$ Eisenstein $1$-Cocycle Definition and Elementary Symmetries -/

section CocycleDef

/-- Closed-form weight-$4$ Eisenstein $1$-cocycle $\psi_{\mathrm{GL}_2}(M, Q) \in \mathbb{Q}$. -/
@[expose] noncomputable def weightFourCocycle (M : Matrix (Fin 2) (Fin 2) ℤ)
    (Q : ℚ × ℚ × ℚ) : ℚ :=
  if M 1 0 = 0 then
    (M.det : ℚ) *
      (((M 0 1 : ℚ) / (M 0 0 : ℚ)) * Q.1 +
        ((M 0 1 : ℚ) / (M 0 0 : ℚ)) ^ 2 / 2 * Q.2.1 +
        ((M 0 1 : ℚ) / (M 0 0 : ℚ)) ^ 3 / 3 * Q.2.2)
  else
    let a : ℤ := M 0 0
    let b : ℤ := M 0 1
    let c : ℤ := M 1 0
    let d : ℤ := M 1 1
    let det : ℚ := (M.det : ℚ)
    let sc : ℚ := (c.sign : ℚ)
    let u2 : ℚ := Q.1 * (c : ℚ) ^ 2 + Q.2.1 * (c : ℚ) * (d : ℚ) + Q.2.2 * (d : ℚ) ^ 2
    let uv : ℚ := Q.2.1 * (c : ℚ) + 2 * Q.2.2 * (d : ℚ)
    let v2 : ℚ := Q.2.2
    (a : ℚ) ^ 3 / (3 * (c : ℚ) ^ 3) * u2 +
      det * ((d : ℚ) ^ 3 / (3 * (c : ℚ) ^ 3)) * v2 +
      det / (2 * (c : ℚ) ^ 2) *
        (2 * Q.1 * (c : ℚ) * (d : ℚ) + Q.2.1 * (d : ℚ) ^ 2 - Q.2.1 * (a : ℚ) ^ 2 -
          2 * Q.2.2 * (a : ℚ) * (b : ℚ)) +
      40 * sc * u2 * GaussSum.apostolCarlitzDedekindSum 1 3 a c -
      30 * det * sc * uv * GaussSum.apostolCarlitzDedekindSum 2 2 a c +
      40 * det * sc * v2 * GaussSum.apostolCarlitzDedekindSum 1 3 d c

lemma weightFourCocycle_linear (M : Matrix (Fin 2) (Fin 2) ℤ) (A B C : ℚ) :
    weightFourCocycle M (A, B, C) =
      A * weightFourCocycle M (1, 0, 0) + B * weightFourCocycle M (0, 1, 0) +
        C * weightFourCocycle M (0, 0, 1) := by
  unfold weightFourCocycle
  split_ifs <;> dsimp only <;> ring

lemma weightFourCocycle_smul (M : Matrix (Fin 2) (Fin 2) ℤ) (t : ℚ) (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle M (t * Q.1, t * Q.2.1, t * Q.2.2) = t * weightFourCocycle M Q := by
  rcases Q with ⟨A, B, C⟩
  rw [weightFourCocycle_linear M (t * A) (t * B) (t * C), weightFourCocycle_linear M A B C]
  ring

lemma weightFourCocycle_neg_form (M : Matrix (Fin 2) (Fin 2) ℤ) (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle M (-Q.1, -Q.2.1, -Q.2.2) = -weightFourCocycle M Q := by
  have h := weightFourCocycle_smul M (-1) Q
  simpa using h

private lemma apostol_one_three_one_mod (a : ℤ) :
    GaussSum.apostolCarlitzDedekindSum 1 3 a 1 = 0 := by
  simp [GaussSum.apostolCarlitzDedekindSum_def]

private lemma apostol_two_two_one_mod (a : ℤ) :
    GaussSum.apostolCarlitzDedekindSum 2 2 a 1 = 1 / 36 := by
  simp [GaussSum.apostolCarlitzDedekindSum_def, Rat.periodicBernoulli_eval_zero, bernoulli_two]
  norm_num

lemma weightFourCocycle_one (Q : ℚ × ℚ × ℚ) : weightFourCocycle 1 Q = 0 := by
  simp [weightFourCocycle]

lemma weightFourCocycle_matT (k : ℤ) (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle (matT k) Q =
      (k : ℚ) * Q.1 + (k : ℚ) ^ 2 / 2 * Q.2.1 + (k : ℚ) ^ 3 / 3 * Q.2.2 := by
  unfold weightFourCocycle
  rw [det_matT]
  simp [matT]

lemma weightFourCocycle_matJ (Q : ℚ × ℚ × ℚ) : weightFourCocycle matJ Q = 0 := by
  unfold weightFourCocycle
  rw [det_matJ]
  simp [matJ]

lemma weightFourCocycle_matS (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle matS Q = -(5 / 6 : ℚ) * Q.2.1 := by
  unfold weightFourCocycle
  rw [det_matS]
  simp only [matS, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, ↓reduceIte,
    Int.cast_zero, Int.cast_neg, Int.cast_one, Int.sign_one, apostol_one_three_one_mod,
    apostol_two_two_one_mod]
  ring

lemma weightFourCocycle_neg_mat (M : Matrix (Fin 2) (Fin 2) ℤ) (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle (-M) Q = weightFourCocycle M Q := by
  have hdet : (-M).det = M.det := by rw [det_fin_two_eq, det_fin_two_eq]; simp
  unfold weightFourCocycle
  simp only [Matrix.neg_apply, hdet, neg_eq_zero]
  split_ifs with hc
  · simp only [Int.cast_neg, neg_div_neg_eq]
  · simp only [Int.cast_neg, Int.sign_neg, GaussSum.apostolCarlitzDedekindSum_neg_right,
      GaussSum.apostolCarlitzDedekindSum_neg_left]
    ring

lemma weightFourCocycle_matJ_mul (M : Matrix (Fin 2) (Fin 2) ℤ) (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle (matJ * M) Q = -weightFourCocycle M Q := by
  have hdet : (matJ * M).det = -M.det := by rw [Matrix.det_mul, det_matJ, neg_one_mul]
  have h00 : (matJ * M) 0 0 = M 0 0 := by rw [matMul_fin2]; simp [matJ]
  have h01 : (matJ * M) 0 1 = M 0 1 := by rw [matMul_fin2]; simp [matJ]
  have h10 : (matJ * M) 1 0 = -M 1 0 := by rw [matMul_fin2]; simp [matJ]
  have h11 : (matJ * M) 1 1 = -M 1 1 := by rw [matMul_fin2]; simp [matJ]
  unfold weightFourCocycle
  simp only [h00, h01, h10, h11, hdet, neg_eq_zero]
  split_ifs with hc
  · simp only [Int.cast_neg]; ring
  · simp only [Int.cast_neg, Int.sign_neg, GaussSum.apostolCarlitzDedekindSum_neg_right,
      GaussSum.apostolCarlitzDedekindSum_neg_left]
    ring

lemma weightFourCocycle_matT_mul (k : ℤ) {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsGL2 M)
    (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle (matT k * M) Q =
      weightFourCocycle (matT k) (quadFormAct M Q) + weightFourCocycle M Q := by
  have hdet : (matT k * M).det = M.det := by rw [Matrix.det_mul, det_matT, one_mul]
  have h00 : (matT k * M) 0 0 = M 0 0 + k * M 1 0 := by rw [matMul_fin2]; simp [matT]
  have h01 : (matT k * M) 0 1 = M 0 1 + k * M 1 1 := by rw [matMul_fin2]; simp [matT]
  have h10 : (matT k * M) 1 0 = M 1 0 := by rw [matMul_fin2]; simp [matT]
  have h11 : (matT k * M) 1 1 = M 1 1 := by rw [matMul_fin2]; simp [matT]
  have hdetM := det_fin_two_eq M
  rw [weightFourCocycle_matT]
  unfold weightFourCocycle quadFormAct
  simp only [h00, h01, h10, h11, hdet]
  split_ifs with hc
  · have hdet' : M 0 0 * M 1 1 = M.det := by rw [hc] at hdetM; linarith
    have ha_unit : M 0 0 = 1 ∨ M 0 0 = -1 := by
      rcases hM with h | h <;> rw [h] at hdet'
      · exact Int.eq_one_or_neg_one_of_mul_eq_one hdet'
      · exact Int.eq_one_or_neg_one_of_mul_eq_neg_one hdet'
    rcases hM with hdet1 | hdet1 <;> rcases ha_unit with ha1 | ha1
    · have hd1 : M 1 1 = 1 := by rw [hdet1, ha1] at hdet'; linarith
      simp only [hc, hdet1, ha1, hd1, Int.cast_zero, Int.cast_one, Int.cast_add, Int.cast_mul]; ring
    · have hd1 : M 1 1 = -1 := by rw [hdet1, ha1] at hdet'; linarith
      simp only [hc, hdet1, ha1, hd1, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add,
        Int.cast_mul]; ring
    · have hd1 : M 1 1 = -1 := by rw [hdet1, ha1] at hdet'; linarith
      simp only [hc, hdet1, ha1, hd1, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add,
        Int.cast_mul]; ring
    · have hd1 : M 1 1 = 1 := by rw [hdet1, ha1] at hdet'; linarith
      simp only [hc, hdet1, ha1, hd1, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add,
        Int.cast_mul]; ring
  · have hcQ : (M 1 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have hdetQ : (M.det : ℚ) = (M 0 0 : ℚ) * (M 1 1 : ℚ) - (M 0 1 : ℚ) * (M 1 0 : ℚ) := by
      exact_mod_cast hdetM
    rw [GaussSum.apostolCarlitzDedekindSum_add_mul, GaussSum.apostolCarlitzDedekindSum_add_mul]
    simp only [Int.cast_add, Int.cast_mul, hdetQ]
    field_simp [hcQ]
    ring

end CocycleDef

/-! ### 3. The $S$-Cocycle Law from Weight-$4$ Reciprocity and Full $\mathrm{GL}_2(\mathbb{Z})$ -/

section SCocycleAndFull

private lemma weightFourCocycle_matS_mul_of_pos_det_one {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : M.det = 1) (ha : 0 < M 0 0) (hc : 0 < M 1 0) (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle (matS * M) Q =
      weightFourCocycle matS (quadFormAct M Q) + weightFourCocycle M Q := by
  have hbase : ∀ q : ℚ × ℚ × ℚ, q = (1, 0, 0) ∨ q = (0, 1, 0) ∨ q = (0, 0, 1) →
      weightFourCocycle (matS * M) q =
        weightFourCocycle matS (quadFormAct M q) + weightFourCocycle M q := by
    set a := M 0 0
    set b := M 0 1
    set c := M 1 0
    set d := M 1 1
    have hdetZ : a * d - b * c = 1 := by simpa [a, b, c, d, det_fin_two_eq] using hdet
    have haN : 0 < a.natAbs := Int.natAbs_pos.mpr ha.ne'
    have hcN : 0 < c.natAbs := Int.natAbs_pos.mpr hc.ne'
    have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha.le
    have hc_eq : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc.le
    have hcop : Nat.Coprime a.natAbs c.natAbs := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hiscop : IsCoprime a c := ⟨d, -b, by linarith⟩
      simpa [Int.gcd] using Int.isCoprime_iff_gcd_eq_one.mp hiscop
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
    have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
    have hbQ : (b : ℚ) = ((a : ℚ) * (d : ℚ) - 1) / (c : ℚ) := by
      have hdetQ : (a : ℚ) * (d : ℚ) - (b : ℚ) * (c : ℚ) = 1 := by exact_mod_cast hdetZ
      field_simp [hcQ]; linarith
    have hSM_det : (matS * M).det = 1 := by rw [Matrix.det_mul, det_matS, hdet, one_mul]
    have h00 : (matS * M) 0 0 = -c := by rw [matMul_fin2]; simp [matS, c]
    have h01 : (matS * M) 0 1 = -d := by rw [matMul_fin2]; simp [matS, d]
    have h10 : (matS * M) 1 0 = a := by rw [matMul_fin2]; simp [matS, a]
    have h11 : (matS * M) 1 1 = b := by rw [matMul_fin2]; simp [matS, b]
    have hsc : c.sign = 1 := Int.sign_eq_one_of_pos hc
    have hsa : a.sign = 1 := Int.sign_eq_one_of_pos ha
    have hs13_neg : GaussSum.apostolCarlitzDedekindSum 1 3 (-c) a =
        -GaussSum.apostolCarlitzDedekindSum 1 3 c a := by
      rw [GaussSum.apostolCarlitzDedekindSum_neg_left]; norm_num
    have hs22_neg : GaussSum.apostolCarlitzDedekindSum 2 2 (-c) a =
        GaussSum.apostolCarlitzDedekindSum 2 2 c a := by
      rw [GaussSum.apostolCarlitzDedekindSum_neg_left]; norm_num
    have hs13_dc : GaussSum.apostolCarlitzDedekindSum 1 3 d c =
        GaussSum.apostolCarlitzDedekindSum 3 1 a c := by
      have had : a * d ≡ 1 [ZMOD (c.natAbs : ℤ)] := by
        rw [hc_eq, Int.modEq_iff_dvd]; exact ⟨-b, by linarith⟩
      rw [← hc_eq, (GaussSum.apostolCarlitzDedekindSum_swap_of_mul_modEq_one had).symm]
    have hs13_ba : GaussSum.apostolCarlitzDedekindSum 1 3 b a =
        -GaussSum.apostolCarlitzDedekindSum 3 1 c a := by
      have hcb : c * b ≡ -1 [ZMOD (a.natAbs : ℤ)] := by
        rw [ha_eq, Int.modEq_iff_dvd]; exact ⟨-d, by linarith⟩
      have hswap :=
        GaussSum.apostolCarlitzDedekindSum_swap_of_mul_modEq_neg_one (i := 3) (j := 1) hcb
      norm_num at hswap
      rw [abs_of_pos ha] at hswap
      linarith
    have haR : ((a.natAbs : ℕ) : ℚ) = (a : ℚ) := by rw [← Int.cast_natCast, ha_eq]
    have hcR : ((c.natAbs : ℕ) : ℚ) = (c : ℚ) := by rw [← Int.cast_natCast, hc_eq]
    have hs13_ac : GaussSum.apostolCarlitzDedekindSum 1 3 a c =
        (5 * (a : ℚ) ^ 2 * (c : ℚ) ^ 2 - (a : ℚ) ^ 4 - (c : ℚ) ^ 4 - 3) /
            (120 * (a : ℚ) * (c : ℚ) ^ 3) -
          ((a : ℚ) ^ 2 / (c : ℚ) ^ 2) * GaussSum.apostolCarlitzDedekindSum 1 3 c a := by
      have h := GaussSum.apostolCarlitzDedekindSum_one_three_reciprocity haN hcN hcop
      simp only [ha_eq, hc_eq, haR, hcR] at h
      field_simp [haQ, hcQ]; linarith
    have hs22_ac : GaussSum.apostolCarlitzDedekindSum 2 2 a c =
        ((a : ℚ) / (c : ℚ)) * GaussSum.apostolCarlitzDedekindSum 2 2 c a -
          (4 * (a : ℚ) / (3 * (c : ℚ) ^ 2)) * GaussSum.apostolCarlitzDedekindSum 1 3 c a +
          ((c : ℚ) ^ 2 / (6 * (a : ℚ) ^ 2) - (a : ℚ) ^ 2 / (2 * (c : ℚ) ^ 2) -
            1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) ^ 2) + 5 / 6) / (30 * (c : ℚ)) := by
      have h := GaussSum.apostolCarlitzDedekindSum_two_two_reciprocity haN hcN hcop
      simp only [ha_eq, hc_eq, haR, hcR] at h
      field_simp [haQ, hcQ] at h ⊢; linarith
    have hs31_ac : GaussSum.apostolCarlitzDedekindSum 3 1 a c =
        -GaussSum.apostolCarlitzDedekindSum 3 1 c a -
          (1 / (c : ℚ) ^ 2) * GaussSum.apostolCarlitzDedekindSum 1 3 c a +
          (3 / (2 * (c : ℚ))) * GaussSum.apostolCarlitzDedekindSum 2 2 c a -
          (1 / (3 * (a : ℚ) ^ 3 * (c : ℚ) ^ 3) + (a : ℚ) / (c : ℚ) ^ 3 +
            (c : ℚ) / (3 * (a : ℚ) ^ 3)) / 40 := by
      have h := GaussSum.apostolCarlitzDedekindSum_three_one_reciprocity haN hcN hcop
      simp only [ha_eq, hc_eq, haR, hcR] at h
      field_simp [haQ, hcQ] at h ⊢; linarith
    have hM00 : M 0 0 = a := rfl
    have hM01 : M 0 1 = b := rfl
    have hM10 : M 1 0 = c := rfl
    have hM11 : M 1 1 = d := rfl
    intro q hq
    rcases hq with rfl | rfl | rfl
    · rw [weightFourCocycle_matS]
      unfold weightFourCocycle quadFormAct
      simp only [h00, h01, h10, h11, hM00, hM01, hM10, hM11, hSM_det, hdet, ha.ne', hc.ne',
        ↓reduceIte, hsa, hsc, hs13_neg, Int.cast_one, Int.cast_neg]
      rw [hs13_ac, hbQ]
      field_simp [haQ, hcQ]; ring
    · rw [weightFourCocycle_matS]
      unfold weightFourCocycle quadFormAct
      simp only [h00, h01, h10, h11, hM00, hM01, hM10, hM11, hSM_det, hdet, ha.ne', hc.ne',
        ↓reduceIte, hsa, hsc, hs13_neg, hs22_neg, Int.cast_one, Int.cast_neg]
      rw [hs13_ac, hs22_ac, hbQ]
      field_simp [haQ, hcQ]; ring
    · rw [weightFourCocycle_matS]
      unfold weightFourCocycle quadFormAct
      simp only [h00, h01, h10, h11, hM00, hM01, hM10, hM11, hSM_det, hdet, ha.ne', hc.ne',
        ↓reduceIte, hsa, hsc, hs13_neg, hs22_neg, hs13_dc, hs13_ba, Int.cast_one, Int.cast_neg]
      rw [hs13_ac, hs22_ac, hs31_ac, hbQ]
      field_simp [haQ, hcQ]; ring
  rcases Q with ⟨A, B, C⟩
  rw [weightFourCocycle_linear (matS * M) A B C, weightFourCocycle_linear M A B C,
    hbase (1, 0, 0) (Or.inl rfl), hbase (0, 1, 0) (Or.inr (Or.inl rfl)),
    hbase (0, 0, 1) (Or.inr (Or.inr rfl)), weightFourCocycle_matS, weightFourCocycle_matS,
    weightFourCocycle_matS, weightFourCocycle_matS]
  simp only [quadFormAct]
  ring

private lemma weightFourCocycle_matS_mul_of_det_one {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : M.det = 1) (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle (matS * M) Q =
      weightFourCocycle matS (quadFormAct M Q) + weightFourCocycle M Q := by
  have hdetZ : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [det_fin_two_eq] using hdet
  by_cases hc0 : M 1 0 = 0
  · have ha_d : M 0 0 * M 1 1 = 1 := by rw [hc0] at hdetZ; linarith
    have ha_unit : M 0 0 = 1 ∨ M 0 0 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one ha_d
    have hSM_det : (matS * M).det = 1 := by rw [Matrix.det_mul, det_matS, hdet, one_mul]
    have h00 : (matS * M) 0 0 = 0 := by rw [matMul_fin2]; simp [matS, hc0]
    have h01 : (matS * M) 0 1 = -M 1 1 := by rw [matMul_fin2]; simp [matS]
    have h10 : (matS * M) 1 0 = M 0 0 := by rw [matMul_fin2]; simp [matS]
    have h11 : (matS * M) 1 1 = M 0 1 := by rw [matMul_fin2]; simp [matS]
    rw [weightFourCocycle_matS]
    unfold weightFourCocycle quadFormAct
    simp only [h00, h01, h10, h11, hSM_det, hdet, hc0, ↓reduceIte]
    rcases ha_unit with ha | ha
    · have hd : M 1 1 = 1 := by rw [ha] at ha_d; linarith
      simp only [ha, hd, one_ne_zero, ↓reduceIte, Int.cast_one, Int.cast_zero, Int.cast_neg,
        Int.sign_one, apostol_one_three_one_mod, apostol_two_two_one_mod]
      ring
    · have hd : M 1 1 = -1 := by rw [ha] at ha_d; linarith
      simp only [ha, hd, neg_eq_zero, one_ne_zero, ↓reduceIte, Int.cast_one, Int.cast_zero,
        Int.cast_neg, Int.sign_neg, Int.sign_one, GaussSum.apostolCarlitzDedekindSum_neg_right,
        apostol_one_three_one_mod, apostol_two_two_one_mod]
      ring
  · by_cases ha0 : M 0 0 = 0
    · have hbc : M 1 0 * M 0 1 = -1 := by rw [ha0] at hdetZ; linarith
      have hc_unit : M 1 0 = 1 ∨ M 1 0 = -1 := Int.eq_one_or_neg_one_of_mul_eq_neg_one hbc
      have hSM_det : (matS * M).det = 1 := by rw [Matrix.det_mul, det_matS, hdet, one_mul]
      have h00 : (matS * M) 0 0 = -M 1 0 := by rw [matMul_fin2]; simp [matS]
      have h01 : (matS * M) 0 1 = -M 1 1 := by rw [matMul_fin2]; simp [matS]
      have h10 : (matS * M) 1 0 = 0 := by rw [matMul_fin2]; simp [matS, ha0]
      rw [weightFourCocycle_matS]
      unfold weightFourCocycle quadFormAct
      simp only [h00, h01, h10, hSM_det, hdet, ha0, hc0, ↓reduceIte]
      rcases hc_unit with hc | hc
      · have hb : M 0 1 = -1 := by rw [hc] at hbc; linarith
        simp only [hc, hb, Int.cast_one, Int.cast_zero, Int.cast_neg, Int.sign_one,
          apostol_one_three_one_mod, apostol_two_two_one_mod]
        ring
      · have hb : M 0 1 = 1 := by rw [hc] at hbc; linarith
        simp only [hc, hb, Int.cast_one, Int.cast_zero, Int.cast_neg, Int.sign_neg, Int.sign_one,
          GaussSum.apostolCarlitzDedekindSum_neg_right, apostol_one_three_one_mod,
          apostol_two_two_one_mod]
        ring
    · rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
      · have hneg_det : (-M).det = 1 := by rw [det_fin_two_eq]; simp; linarith
        rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
        · have h := weightFourCocycle_matS_mul_of_pos_det_one hneg_det
            (by simp; omega : 0 < (-M) 0 0) (by simp; omega : 0 < (-M) 1 0) Q
          rw [mul_neg, weightFourCocycle_neg_mat, quadFormAct_neg_mat,
            weightFourCocycle_neg_mat] at h
          exact h
        · let M' := matS * M
          have hM'_det : M'.det = 1 := by rw [Matrix.det_mul, det_matS, hdet, one_mul]
          have hM'00 : 0 < M' 0 0 := by dsimp only [M']; rw [matMul_fin2]; simp [matS]; omega
          have hM'10 : 0 < M' 1 0 := by dsimp only [M']; rw [matMul_fin2]; simp [matS]; omega
          have h := weightFourCocycle_matS_mul_of_pos_det_one hM'_det hM'00 hM'10 Q
          have hSS : matS * M' = -M := by
            ext i j; dsimp only [M']; rw [matMul_fin2, matMul_fin2, matMul_fin2]
            fin_cases i <;> fin_cases j <;> simp [matS]
          have hS_act : weightFourCocycle matS (quadFormAct M' Q) =
              -weightFourCocycle matS (quadFormAct M Q) := by
            rw [weightFourCocycle_matS, weightFourCocycle_matS]
            dsimp only [M']
            rw [quadFormAct_mul]
            simp only [quadFormAct, matS, Matrix.cons_val_zero, Matrix.cons_val_one,
              Int.cast_zero, Int.cast_neg, Int.cast_one]
            ring
          rw [hSS, weightFourCocycle_neg_mat, hS_act] at h
          linarith
      · rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
        · let M' := -(matS * M)
          have hM'_det : M'.det = 1 := by
            have h1 : (matS * M).det = 1 := by rw [Matrix.det_mul, det_matS, hdet, one_mul]
            rw [det_fin_two_eq]; simp only [M', Matrix.neg_apply]
            linarith [det_fin_two_eq (matS * M)]
          have hM'00 : 0 < M' 0 0 := by
            simp only [M', Matrix.neg_apply]; rw [matMul_fin2]; simp [matS]; omega
          have hM'10 : 0 < M' 1 0 := by
            simp only [M', Matrix.neg_apply]; rw [matMul_fin2]; simp [matS]; omega
          have h := weightFourCocycle_matS_mul_of_pos_det_one hM'_det hM'00 hM'10 Q
          have hSS : matS * M' = M := by
            ext i j; dsimp only [M']; rw [matMul_fin2]; simp only [Matrix.neg_apply]
            rw [matMul_fin2, matMul_fin2]
            fin_cases i <;> fin_cases j <;> simp [matS]
          have hS_act : weightFourCocycle matS (quadFormAct M' Q) =
              -weightFourCocycle matS (quadFormAct M Q) := by
            rw [weightFourCocycle_matS, weightFourCocycle_matS]
            dsimp only [M']
            rw [quadFormAct_neg_mat, quadFormAct_mul]
            simp only [quadFormAct, matS, Matrix.cons_val_zero, Matrix.cons_val_one,
              Int.cast_zero, Int.cast_neg, Int.cast_one]
            ring
          rw [hSS, hS_act, weightFourCocycle_neg_mat] at h
          linarith
        · exact weightFourCocycle_matS_mul_of_pos_det_one hdet ha_pos hc_pos Q

lemma weightFourCocycle_matS_mul {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsGL2 M)
    (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle (matS * M) Q =
      weightFourCocycle matS (quadFormAct M Q) + weightFourCocycle M Q := by
  rcases hM with hdet | hdet
  · exact weightFourCocycle_matS_mul_of_det_one hdet Q
  · have hJM_det : (matJ * M).det = 1 := by rw [Matrix.det_mul, det_matJ, hdet]; norm_num
    have h := weightFourCocycle_matS_mul_of_det_one hJM_det Q
    have hcomm : matS * (matJ * M) = -(matJ * (matS * M)) := by
      ext i j; simp only [Matrix.neg_apply]
      rw [matMul_fin2, matMul_fin2, matMul_fin2, matMul_fin2, matMul_fin2, matMul_fin2]
      fin_cases i <;> fin_cases j <;> simp [matS, matJ]
    have hS_act : weightFourCocycle matS (quadFormAct (matJ * M) Q) =
        -weightFourCocycle matS (quadFormAct M Q) := by
      rw [weightFourCocycle_matS, weightFourCocycle_matS, quadFormAct_mul]
      simp only [quadFormAct, matJ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_zero, Int.cast_neg, Int.cast_one]
      ring
    rw [hcomm, weightFourCocycle_neg_mat, weightFourCocycle_matJ_mul, hS_act,
      weightFourCocycle_matJ_mul] at h
    linarith

private lemma weightFourCocycle_mul_of_c_zero {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : IsGL2 M₁) (h₂ : IsGL2 M₂) (hc : M₁ 1 0 = 0) (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle (M₁ * M₂) Q =
      weightFourCocycle M₁ (quadFormAct M₂ Q) + (M₁.det : ℚ) * weightFourCocycle M₂ Q := by
  have hdet1 : M₁ 0 0 * M₁ 1 1 = M₁.det := by
    have := det_fin_two_eq M₁; rw [hc] at this; linarith
  have ha_unit : M₁ 0 0 = 1 ∨ M₁ 0 0 = -1 := by
    rcases h₁ with h | h <;> rw [h] at hdet1
    · exact Int.eq_one_or_neg_one_of_mul_eq_one hdet1
    · exact Int.eq_one_or_neg_one_of_mul_eq_neg_one hdet1
  have hd_unit : M₁ 1 1 = 1 ∨ M₁ 1 1 = -1 := by
    have hdet1' : M₁ 1 1 * M₁ 0 0 = M₁.det := by linarith
    rcases h₁ with h | h <;> rw [h] at hdet1'
    · exact Int.eq_one_or_neg_one_of_mul_eq_one hdet1'
    · exact Int.eq_one_or_neg_one_of_mul_eq_neg_one hdet1'
  rcases ha_unit with ha | ha <;> rcases hd_unit with hd | hd
  · have hM1 : M₁ = matT (M₁ 0 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matT, ha, hd, hc]
    rw [hM1, det_matT, Int.cast_one, one_mul]
    exact weightFourCocycle_matT_mul (M₁ 0 1) h₂ Q
  · have hM1 : M₁ = matT (-M₁ 0 1) * matJ := by
      ext i j; rw [matMul_fin2]; fin_cases i <;> fin_cases j <;> simp [matT, matJ, ha, hd, hc]
    have hdet : M₁.det = -1 := by rw [hM1, Matrix.det_mul, det_matT, det_matJ]; norm_num
    rw [hdet, hM1, Matrix.mul_assoc, weightFourCocycle_matT_mul _ (isGL2_mul isGL2_matJ h₂),
      weightFourCocycle_matJ_mul, weightFourCocycle_matT_mul _ isGL2_matJ,
      weightFourCocycle_matJ, add_zero, quadFormAct_mul]
    norm_num
  · have hM1 : M₁ = -(matT (M₁ 0 1) * matJ) := by
      ext i j; simp only [Matrix.neg_apply]; rw [matMul_fin2]
      fin_cases i <;> fin_cases j <;> simp [matT, matJ, ha, hd, hc]
    have hdet : M₁.det = -1 := by rw [det_fin_two_eq, ha, hd, hc]; norm_num
    rw [hdet, hM1, neg_mul, weightFourCocycle_neg_mat, weightFourCocycle_neg_mat, Matrix.mul_assoc,
      weightFourCocycle_matT_mul _ (isGL2_mul isGL2_matJ h₂), weightFourCocycle_matJ_mul,
      weightFourCocycle_matT_mul _ isGL2_matJ, weightFourCocycle_matJ, add_zero, quadFormAct_mul]
    norm_num
  · have hM1 : M₁ = -matT (-M₁ 0 1) := by
      ext i j; simp only [Matrix.neg_apply]; fin_cases i <;> fin_cases j <;> simp [matT, ha, hd, hc]
    have hdet : M₁.det = 1 := by rw [det_fin_two_eq, ha, hd, hc]; norm_num
    rw [hdet, hM1, neg_mul, weightFourCocycle_neg_mat, weightFourCocycle_neg_mat,
      weightFourCocycle_matT_mul _ h₂]
    norm_num

/-- **Full $\mathrm{GL}_2(\mathbb{Z})$ $1$-cocycle law** for `NumberField.weightFourCocycle`:
for all $M_1, M_2 \in \mathrm{GL}_2(\mathbb{Z})$ and $Q \in \mathbb{Q}^3$,
$\psi_{\mathrm{GL}_2}(M_1 M_2, Q) = \psi_{\mathrm{GL}_2}(M_1, M_2 \cdot Q) +
  (\det M_1)\,\psi_{\mathrm{GL}_2}(M_2, Q)$. -/
theorem weightFourCocycle_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : IsGL2 M₁) (h₂ : IsGL2 M₂) (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle (M₁ * M₂) Q =
      weightFourCocycle M₁ (quadFormAct M₂ Q) + (M₁.det : ℚ) * weightFourCocycle M₂ Q := by
  suffices h : ∀ n : ℕ, ∀ M₁ : Matrix (Fin 2) (Fin 2) ℤ,
      (M₁ 1 0).natAbs = n → IsGL2 M₁ →
      weightFourCocycle (M₁ * M₂) Q =
        weightFourCocycle M₁ (quadFormAct M₂ Q) + (M₁.det : ℚ) * weightFourCocycle M₂ Q by
    exact h (M₁ 1 0).natAbs M₁ rfl h₁
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M₁ hn h₁
    by_cases hc0 : M₁ 1 0 = 0
    · exact weightFourCocycle_mul_of_c_zero h₁ h₂ hc0 Q
    · let q : ℤ := M₁ 0 0 / M₁ 1 0
      let M' : Matrix (Fin 2) (Fin 2) ℤ := matS * (matT (-q) * M₁)
      have hM' : IsGL2 M' := isGL2_mul isGL2_matS (isGL2_mul (isGL2_matT (-q)) h₁)
      have hM'_det : M'.det = M₁.det := by
        simp [M', Matrix.det_mul, det_matS, det_matT]
      have hM'10 : M' 1 0 = M₁ 0 0 % M₁ 1 0 := by
        have hmul : (matT (-q) * M₁) 0 0 = M₁ 0 0 - q * M₁ 1 0 := by
          rw [matMul_fin2]; simp [matT]; ring
        have hrem : M₁ 0 0 - q * M₁ 1 0 = M₁ 0 0 % M₁ 1 0 := by
          have := Int.mul_ediv_add_emod (M₁ 0 0) (M₁ 1 0)
          dsimp only [q]; linarith
        dsimp only [M']; rw [matMul_fin2]; simp [matS, hmul, hrem]
      have hlt : (M' 1 0).natAbs < n := by
        rw [hM'10, ← hn]
        have hmod_lt : M₁ 0 0 % M₁ 1 0 < (M₁ 1 0).natAbs := Int.emod_lt (M₁ 0 0) hc0
        have hmod_nn : 0 ≤ M₁ 0 0 % M₁ 1 0 := Int.emod_nonneg (M₁ 0 0) hc0
        omega
      have hrec : M₁ = -(matT q * (matS * M')) := by
        ext i j; dsimp only [M']; simp only [Matrix.neg_apply]
        simp only [matMul_fin2]
        fin_cases i <;> fin_cases j <;> simp [matS, matT]
      have hih := ih (M' 1 0).natAbs hlt M' rfl hM'
      have hSM' : IsGL2 (matS * M') := isGL2_mul isGL2_matS hM'
      have hM'2 : IsGL2 (M' * M₂) := isGL2_mul hM' h₂
      have hL : weightFourCocycle (M₁ * M₂) Q =
          weightFourCocycle (matT q) (quadFormAct (matS * M') (quadFormAct M₂ Q)) +
            weightFourCocycle matS (quadFormAct M' (quadFormAct M₂ Q)) +
            weightFourCocycle (M' * M₂) Q := by
        rw [hrec, neg_mul, weightFourCocycle_neg_mat, Matrix.mul_assoc, Matrix.mul_assoc,
          weightFourCocycle_matT_mul q (isGL2_mul isGL2_matS hM'2),
          weightFourCocycle_matS_mul hM'2, ← Matrix.mul_assoc matS M' M₂,
          quadFormAct_mul (matS * M') M₂ Q, quadFormAct_mul M' M₂ Q]
        ring
      have hR : weightFourCocycle M₁ (quadFormAct M₂ Q) =
          weightFourCocycle (matT q) (quadFormAct (matS * M') (quadFormAct M₂ Q)) +
            weightFourCocycle matS (quadFormAct M' (quadFormAct M₂ Q)) +
            weightFourCocycle M' (quadFormAct M₂ Q) := by
        rw [hrec, weightFourCocycle_neg_mat, weightFourCocycle_matT_mul q hSM',
          weightFourCocycle_matS_mul hM']
        ring
      rw [hL, hR, hih, hM'_det]
      ring

end SCocycleAndFull

/-! ### 4. Eigenform Conjugation, Norm-$-1$ Squaring, Lang Collapse, and Telescoping -/

section EigenformsAndTelescoping

lemma weightFourCocycle_invGL2 {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsGL2 M) (Q : ℚ × ℚ × ℚ) :
    weightFourCocycle (invGL2 M) (quadFormAct M Q) =
      -(M.det : ℚ) * weightFourCocycle M Q := by
  have h := weightFourCocycle_mul (isGL2_invGL2 hM) hM Q
  rw [invGL2_mul hM, weightFourCocycle_one, det_invGL2 hM] at h
  linarith

/-- Conjugation / basis-change invariance of `weightFourCocycle` on eigenforms: if
$M \cdot Q = (\det M) Q$ and $P \in \mathrm{GL}_2(\mathbb{Z})$, then
$\psi_{\mathrm{GL}_2}(P M P^{-1}, P \cdot Q) = (\det P)\,\psi_{\mathrm{GL}_2}(M, Q)$. -/
theorem weightFourCocycle_conj_of_eigen {M P : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsGL2 M) (hP : IsGL2 P) {Q : ℚ × ℚ × ℚ}
    (heig : quadFormAct M Q = ((M.det : ℚ) * Q.1, (M.det : ℚ) * Q.2.1, (M.det : ℚ) * Q.2.2)) :
    weightFourCocycle (P * M * invGL2 P) (quadFormAct P Q) =
      (P.det : ℚ) * weightFourCocycle M Q := by
  have h1 := weightFourCocycle_mul (isGL2_mul hP hM) (isGL2_invGL2 hP) (quadFormAct P Q)
  have h2 := weightFourCocycle_mul hP hM (quadFormAct (invGL2 P) (quadFormAct P Q))
  rw [← quadFormAct_mul, invGL2_mul hP, quadFormAct_one] at h1 h2
  rw [h2, heig, weightFourCocycle_smul, Matrix.det_mul, Int.cast_mul,
    weightFourCocycle_invGL2 hP Q] at h1
  rw [h1]
  rcases hP with h | h <;> rw [h] <;> norm_num

/-- Norm-$-1$ squaring identity: if $\det M = -1$ and $M \cdot Q = -Q$, then
$\psi_{\mathrm{GL}_2}(M^2, Q) = -2\,\psi_{\mathrm{GL}_2}(M, Q)$. -/
theorem weightFourCocycle_sq_of_det_neg_one {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : M.det = -1) {Q : ℚ × ℚ × ℚ}
    (heig : quadFormAct M Q = (-Q.1, -Q.2.1, -Q.2.2)) :
    weightFourCocycle (M * M) Q = -2 * weightFourCocycle M Q := by
  have hM : IsGL2 M := Or.inr hdet
  rw [weightFourCocycle_mul hM hM Q, heig, weightFourCocycle_neg_form, hdet]
  norm_num; ring

/-- Algebraic collapse of `weightFourCocycle M Q` on any eigenform $M \cdot Q = (\det M) Q$ with
$M_{1,0} \ne 0$ into H. Lang's Dedekind-sum bracket. -/
theorem weightFourCocycle_eigen_collapse {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsGL2 M) (hc : M 1 0 ≠ 0) {Q : ℚ × ℚ × ℚ}
    (heig : quadFormAct M Q = ((M.det : ℚ) * Q.1, (M.det : ℚ) * Q.2.1, (M.det : ℚ) * Q.2.2)) :
    let a := M 0 0
    let c := M 1 0
    let d := M 1 1
    weightFourCocycle M Q =
      -60 * (M.det : ℚ) * (Q.2.2 / (360 * (c : ℚ) ^ 3)) *
        (((a : ℚ) + (d : ℚ)) ^ 3 - 6 * ((a : ℚ) + (d : ℚ)) * (M.det : ℚ) -
          240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 1 3 a c +
          180 * (a : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 2 2 a c -
          240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 1 3 d c +
          180 * (d : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) *
            GaussSum.apostolCarlitzDedekindSum 2 2 d c) := by
  dsimp only
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  rcases Q with ⟨A, B, C⟩
  have hdetQ : (a : ℚ) * (d : ℚ) - (b : ℚ) * (c : ℚ) = (M.det : ℚ) := by
    exact_mod_cast (det_fin_two_eq M).symm
  have hdet_ne : (M.det : ℚ) ≠ 0 := by rcases hM with h | h <;> simp [h]
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hM00 : M 0 0 = a := rfl
  have hM01 : M 0 1 = b := rfl
  have hM10 : M 1 0 = c := rfl
  have hM11 : M 1 1 = d := rfl
  simp only [quadFormAct, hM00, hM01, hM10, hM11, Prod.mk.injEq] at heig
  obtain ⟨_, h2, h3⟩ := heig
  have hBc : B * (c : ℚ) = C * ((a : ℚ) - (d : ℚ)) := by
    have hcomb : (M.det : ℚ) * (B * (c : ℚ) - C * ((a : ℚ) - (d : ℚ))) = 0 := by
      linear_combination (a : ℚ) * h3 - ((c : ℚ) / 2) * h2 -
        (B * (c : ℚ) / 2 + C * (d : ℚ)) * hdetQ
    have := (mul_eq_zero.mp hcomb).resolve_left hdet_ne
    linarith
  have hAc : A * (c : ℚ) = -C * (b : ℚ) := by
    have hcomb : (c : ℚ) * (A * (c : ℚ) + C * (b : ℚ)) = 0 := by
      linear_combination h3 - (d : ℚ) * hBc - C * hdetQ
    have := (mul_eq_zero.mp hcomb).resolve_left hcQ
    linarith
  have hA_eq : A = -C * (b : ℚ) / (c : ℚ) := by field_simp [hcQ]; linarith [hAc]
  have hB_eq : B = C * ((a : ℚ) - (d : ℚ)) / (c : ℚ) := by field_simp [hcQ]; linarith [hBc]
  have hs22_swap : GaussSum.apostolCarlitzDedekindSum 2 2 d c =
      GaussSum.apostolCarlitzDedekindSum 2 2 a c := by
    have habs : (c.natAbs : ℤ) ∣ c := by
      rcases Int.natAbs_eq c with h | h
      · exact ⟨1, by linarith⟩
      · exact ⟨-1, by linarith⟩
    have hmod : a * d ≡ M.det [ZMOD (c.natAbs : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨u, hu⟩ := habs
      have hdetM : M.det = a * d - b * c := det_fin_two_eq M
      refine ⟨-b * u, ?_⟩
      linear_combination hdetM - b * hu
    have hcn : GaussSum.apostolCarlitzDedekindSum 2 2 d c =
        GaussSum.apostolCarlitzDedekindSum 2 2 d (c.natAbs : ℤ) := by
      rcases Int.natAbs_eq c with h | h
      · conv_lhs => rw [h]
      · conv_lhs => rw [h]
        rw [GaussSum.apostolCarlitzDedekindSum_neg_right]
    have hcn2 : GaussSum.apostolCarlitzDedekindSum 2 2 a c =
        GaussSum.apostolCarlitzDedekindSum 2 2 a (c.natAbs : ℤ) := by
      rcases Int.natAbs_eq c with h | h
      · conv_lhs => rw [h]
      · conv_lhs => rw [h]
        rw [GaussSum.apostolCarlitzDedekindSum_neg_right]
    rw [hcn, hcn2]
    rcases hM with h | h <;> rw [h] at hmod
    · exact (GaussSum.apostolCarlitzDedekindSum_swap_of_mul_modEq_one hmod).symm
    · have := GaussSum.apostolCarlitzDedekindSum_swap_of_mul_modEq_neg_one (i := 2) (j := 2) hmod
      simpa using this.symm
  unfold weightFourCocycle
  simp only [hM00, hM01, hM10, hM11, hc, ↓reduceIte, hs22_swap]
  rw [hA_eq, hB_eq, ← hdetQ]
  field_simp [hcQ]
  ring

/-- Shintani cone special value at $s = -1$ attached to a binary quadratic form $(A, B, C)$. -/
@[expose] def shintaniNegOne (Q : ℚ × ℚ × ℚ) : ℚ :=
  (Q.2.1 ^ 3 - 6 * Q.1 * Q.2.1 * Q.2.2) / (1440 * Q.1 ^ 2) +
    (Q.2.1 ^ 3 - 6 * Q.1 * Q.2.1 * Q.2.2) / (1440 * Q.2.2 ^ 2) + Q.2.1 / 144

/-- Coboundary potential $H(A, B, C) = -(B^3 - 6 A B C) / (12 C^2)$ telescoping the cone steps. -/
@[expose] def coboundaryH (Q : ℚ × ℚ × ℚ) : ℚ :=
  -(Q.2.1 ^ 3 - 6 * Q.1 * Q.2.1 * Q.2.2) / (12 * Q.2.2 ^ 2)

/-- Single-step telescoping identity for $E_n = \begin{pmatrix} n & -1 \\ 1 & 0 \end{pmatrix}$:
holds for all $n \in \mathbb{Z}$ and all $Q = (A, B, C)$ with $A \ne 0$ and $C \ne 0$. -/
theorem weightFourCocycle_matE_eq_shintani (n : ℤ) {Q : ℚ × ℚ × ℚ}
    (hA : Q.1 ≠ 0) (hC : Q.2.2 ≠ 0) :
    weightFourCocycle (matE n) Q =
      -120 * shintaniNegOne Q + coboundaryH (quadFormAct (matE n) Q) - coboundaryH Q := by
  rcases Q with ⟨A, B, C⟩
  unfold weightFourCocycle shintaniNegOne coboundaryH quadFormAct
  rw [det_matE]
  simp only [matE, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, ↓reduceIte,
    Int.cast_one, Int.cast_zero, Int.cast_neg, Int.sign_one, apostol_one_three_one_mod,
    apostol_two_two_one_mod]
  field_simp [hA, hC]
  ring

/-- Product of a finite list of cone-step matrices $E_{n_i}$. -/
@[expose] def listProdMatE (ns : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (ns.map matE).prod

lemma isGL2_listProdMatE (ns : List ℤ) : IsGL2 (listProdMatE ns) := by
  induction ns with
  | nil => exact isGL2_one
  | cons n rest ih =>
    simpa [listProdMatE] using isGL2_mul (isGL2_matE n) ih

/-- Recursive telescoping sum along any chain of cone-step matrices $E_{n_0}, \dots, E_{n_{L-1}}$
acting on forms $Q_L, Q_{L-1}, \dots, Q_0$ with $Q_i = E_{n_i} \cdot Q_{i+1}$. -/
lemma weightFourCocycle_listProdMatE_chain :
    ∀ (ns : List ℤ) (Qend : ℚ × ℚ × ℚ),
      (∀ k : ℕ, k ≤ ns.length →
        let Qk := quadFormAct (listProdMatE (ns.drop k)) Qend
        Qk.1 ≠ 0 ∧ Qk.2.2 ≠ 0) →
      weightFourCocycle (listProdMatE ns) Qend =
        -120 * ((List.finRange ns.length).map fun i ↦
            shintaniNegOne (quadFormAct (listProdMatE (ns.drop (i.1 + 1))) Qend)).sum +
          coboundaryH (quadFormAct (listProdMatE ns) Qend) - coboundaryH Qend
  | [], Qend, _ => by
    simp [listProdMatE, weightFourCocycle_one, quadFormAct_one]
  | n :: rest, Qend, hAC => by
    have hAC_rest : ∀ k : ℕ, k ≤ rest.length →
        let Qk := quadFormAct (listProdMatE (rest.drop k)) Qend
        Qk.1 ≠ 0 ∧ Qk.2.2 ≠ 0 := fun k hk ↦ by
      simpa using hAC (k + 1) (Nat.succ_le_succ hk)
    have hih := weightFourCocycle_listProdMatE_chain rest Qend hAC_rest
    have hQ1 := hAC 1 (Nat.succ_le_succ (Nat.zero_le _))
    simp only [List.drop_succ_cons, List.drop_zero] at hQ1
    have hprod : listProdMatE (n :: rest) = matE n * listProdMatE rest := rfl
    rw [hprod, weightFourCocycle_mul (isGL2_matE n) (isGL2_listProdMatE rest) Qend, det_matE,
      Int.cast_one, one_mul, weightFourCocycle_matE_eq_shintani n hQ1.1 hQ1.2, hih,
      ← quadFormAct_mul]
    have hsum :
        ((List.finRange (n :: rest).length).map fun i ↦
            shintaniNegOne (quadFormAct (listProdMatE ((n :: rest).drop (i.1 + 1))) Qend)).sum =
          shintaniNegOne (quadFormAct (listProdMatE rest) Qend) +
            ((List.finRange rest.length).map fun i ↦
              shintaniNegOne (quadFormAct (listProdMatE (rest.drop (i.1 + 1))) Qend)).sum := by
      rw [List.length_cons, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      rfl
    rw [hsum]
    ring

/-- **Closed-cycle telescoping theorem**: along any closed unimodular cone chain
$M_+ = E_{n_0} \cdots E_{n_{L-1}}$ fixing $Q_0$ ($M_+ \cdot Q_0 = Q_0$) with all intermediate
forms having nonzero outer coefficients,
$\psi_{\mathrm{GL}_2}(M_+, Q_0) = -120 \sum_{i=0}^{L-1} \mathrm{shintaniNegOne}(Q_{i+1})$. -/
theorem weightFourCocycle_listProdMatE_closed (ns : List ℤ) (Q₀ : ℚ × ℚ × ℚ)
    (hfix : quadFormAct (listProdMatE ns) Q₀ = Q₀)
    (hAC : ∀ k : ℕ, k ≤ ns.length →
      let Qk := quadFormAct (listProdMatE (ns.drop k)) Q₀
      Qk.1 ≠ 0 ∧ Qk.2.2 ≠ 0) :
    weightFourCocycle (listProdMatE ns) Q₀ =
      -120 * ((List.finRange ns.length).map fun i ↦
          shintaniNegOne (quadFormAct (listProdMatE (ns.drop (i.1 + 1))) Q₀)).sum := by
  have h := weightFourCocycle_listProdMatE_chain ns Q₀ hAC
  rw [hfix, add_sub_cancel_right] at h
  exact h

end EigenformsAndTelescoping

end NumberField
