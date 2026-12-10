module

public import PaperLib.NumberTheory.PartialDedekindZeta.Defs
public import PaperLib.NumberTheory.PartialDedekindZeta.WeightFourCocycle

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Ideal-Basis Quadratic Forms and Slope Fundamental Domains for Real Quadratic Fields

This module establishes the algebraic and geometric setup connecting ideals in a real quadratic
number field $K$ to sign quadrants in $\mathbb{R}^2$ via a real embedding $\iota : K \hookrightarrow
\mathbb{R}$ and its quadratic conjugate $\iota_2 = \iota \circ (\cdot)'$.

## Main definitions

- `NumberField.conjEmb`: the conjugate real embedding $\iota_2 = \iota \circ (\cdot)'$.
- `NumberField.idealBasisForm`: rational binary quadratic form
  $Q_b(x, y) = N_{K/\mathbb{Q}}(x r_1 + y r_2) / \mathrm{Nm}(\mathfrak{a})$ attached to a
  $\mathbb{Z}$-basis $b = (r_1, r_2)$ of a nonzero integral ideal $\mathfrak{a}$.
- `NumberField.basisTransform`: $\mathrm{GL}_2(\mathbb{Z})$ change of $\mathbb{Z}$-basis of an
  ideal in row convention.
- `NumberField.posFundUnit`: totally positive fundamental unit $\varepsilon_+$ ($\varepsilon$ if
  $N(\varepsilon) = 1$, $\varepsilon^2$ if $N(\varepsilon) = -1$).
- `NumberField.quadFD`: slope fundamental domain for the action of $\langle \varepsilon_+ \rangle$
  on a sign quadrant $Q_{\sigma_2}$.

## Main results

- `NumberField.quadFormAct_unitBasisMatrix`: eigenform identity
  $M_\varepsilon(b) \cdot Q_b = N_{\mathcal{O}_K/\mathbb{Z}}(\varepsilon)\, Q_b$.
- `NumberField.idealFiberEquivNegNorm`, `NumberField.idealFiberEquivPosNorm`: norm-preserving
  bijections between ideal fibers in an ideal class $A$ and fundamental-domain lattice points.
-/

public section

open scoped nonZeroDivisors NumberField

namespace NumberField

attribute [local instance] Classical.propDecidable

/-! ### 1. Conjugate Real Embedding, Ideal-Basis Form, and $\mathrm{GL}_2(\mathbb{Z})$ Covariance -/

section BasisTransform

variable {K : Type*} [Field K]

/-- Change of $\mathbb{Z}$-basis of an ideal $\mathfrak{a}$ by a unimodular matrix
$P \in \mathrm{GL}_2(\mathbb{Z})$ in row convention:
$(P \cdot b)_i = P_{i, 0} b_0 + P_{i, 1} b_1$. -/
noncomputable def basisTransform {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : IsGL2 P) : Module.Basis (Fin 2) ℤ 𝔞 := by
  let f : 𝔞 ≃ₗ[ℤ] 𝔞 :=
    { toFun := fun v ↦
        (P 0 0 * b.repr v 0 + P 1 0 * b.repr v 1) • b 0 +
          (P 0 1 * b.repr v 0 + P 1 1 * b.repr v 1) • b 1
      invFun := fun v ↦
        let Q := invGL2 P
        (Q 0 0 * b.repr v 0 + Q 1 0 * b.repr v 1) • b 0 +
          (Q 0 1 * b.repr v 0 + Q 1 1 * b.repr v 1) • b 1
      map_add' := fun u v ↦ by simp only [map_add, Finsupp.coe_add, Pi.add_apply]; module
      map_smul' := fun c v ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        module
      left_inv := fun v ↦ by
        have h00 : invGL2 P 0 0 * P 0 0 + invGL2 P 1 0 * P 0 1 = 1 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) (mul_invGL2 hP)
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
          linarith
        have h01 : invGL2 P 0 0 * P 1 0 + invGL2 P 1 0 * P 1 1 = 0 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) (mul_invGL2 hP)
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne, ne_eq,
            Fin.reduceEq, not_false_eq_true] at this
          linarith
        have h10 : invGL2 P 0 1 * P 0 0 + invGL2 P 1 1 * P 0 1 = 0 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) (mul_invGL2 hP)
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne, ne_eq,
            Fin.reduceEq, not_false_eq_true] at this
          linarith
        have h11 : invGL2 P 0 1 * P 1 0 + invGL2 P 1 1 * P 1 1 = 1 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) (mul_invGL2 hP)
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
          linarith
        apply b.repr.injective
        ext j
        simp only [map_add, map_smul, b.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        fin_cases j
        · simp only [Fin.zero_eta, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero, zero_add]
          linear_combination b.repr v 0 * h00 + b.repr v 1 * h01
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, mul_one, add_zero]
          linear_combination b.repr v 0 * h10 + b.repr v 1 * h11
      right_inv := fun v ↦ by
        have h00 : P 0 0 * invGL2 P 0 0 + P 1 0 * invGL2 P 0 1 = 1 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) (invGL2_mul hP)
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
          linarith
        have h01 : P 0 0 * invGL2 P 1 0 + P 1 0 * invGL2 P 1 1 = 0 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) (invGL2_mul hP)
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne, ne_eq,
            Fin.reduceEq, not_false_eq_true] at this
          linarith
        have h10 : P 0 1 * invGL2 P 0 0 + P 1 1 * invGL2 P 0 1 = 0 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) (invGL2_mul hP)
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne, ne_eq,
            Fin.reduceEq, not_false_eq_true] at this
          linarith
        have h11 : P 0 1 * invGL2 P 1 0 + P 1 1 * invGL2 P 1 1 = 1 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) (invGL2_mul hP)
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
          linarith
        apply b.repr.injective
        ext j
        simp only [map_add, map_smul, b.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        fin_cases j
        · simp only [Fin.zero_eta, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero, zero_add]
          linear_combination b.repr v 0 * h00 + b.repr v 1 * h01
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, mul_one, add_zero]
          linear_combination b.repr v 0 * h10 + b.repr v 1 * h11 }
  exact b.map f

lemma basisTransform_apply {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : IsGL2 P) (i : Fin 2) :
    basisTransform b P hP i = P i 0 • b 0 + P i 1 • b 1 := by
  fin_cases i <;> simp [basisTransform]

lemma basisTransform_one {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) (h1 : IsGL2 1) :
    basisTransform b 1 h1 = b := by
  apply DFunLike.coe_injective
  funext i
  fin_cases i <;> simp [basisTransform_apply]

lemma basisTransform_mul {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    {P Q : Matrix (Fin 2) (Fin 2) ℤ} (hP : IsGL2 P) (hQ : IsGL2 Q) :
    basisTransform (basisTransform b P hP) Q hQ = basisTransform b (Q * P) (isGL2_mul hQ hP) := by
  apply DFunLike.coe_injective
  funext i
  rw [basisTransform_apply, basisTransform_apply, basisTransform_apply, basisTransform_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  module

lemma basisTransform_eq_of_apply {𝔞 : Ideal (𝓞 K)}
    (b₁ b₂ : Module.Basis (Fin 2) ℤ 𝔞) (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : IsGL2 P)
    (h0 : b₂ 0 = P 0 0 • b₁ 0 + P 0 1 • b₁ 1) (h1 : b₂ 1 = P 1 0 • b₁ 0 + P 1 1 • b₁ 1) :
    b₂ = basisTransform b₁ P hP := by
  apply DFunLike.coe_injective
  funext i
  fin_cases i
  · rw [basisTransform_apply]; exact h0
  · rw [basisTransform_apply]; exact h1

lemma unitBasisMatrix_basisTransform {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : IsGL2 P) (ε : 𝓞 K) :
    unitBasisMatrix (basisTransform b P hP) ε = P * unitBasisMatrix b ε * invGL2 P := by
  have hcheck : ∀ i : Fin 2,
      (⟨ε * ((basisTransform b P hP i : 𝔞) : 𝓞 K),
          Ideal.mul_mem_left 𝔞 ε (basisTransform b P hP i).2⟩ : 𝔞) =
        (P * unitBasisMatrix b ε * invGL2 P) i 0 • basisTransform b P hP 0 +
          (P * unitBasisMatrix b ε * invGL2 P) i 1 • basisTransform b P hP 1 := by
    intro i
    apply Subtype.ext
    have hlhs : ((⟨ε * ((basisTransform b P hP i : 𝔞) : 𝓞 K),
          Ideal.mul_mem_left 𝔞 ε (basisTransform b P hP i).2⟩ : 𝔞) : 𝓞 K) =
        (P * unitBasisMatrix b ε) i 0 • ((b 0 : 𝔞) : 𝓞 K) +
          (P * unitBasisMatrix b ε) i 1 • ((b 1 : 𝔞) : 𝓞 K) := by
      rw [basisTransform_apply]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, mul_add, mul_smul_comm,
        mul_basis_zero_eq_unitBasisMatrix, mul_basis_one_eq_unitBasisMatrix,
        Matrix.mul_apply, Fin.sum_univ_two]
      module
    have hrhs : (((P * unitBasisMatrix b ε * invGL2 P) i 0 • basisTransform b P hP 0 +
          (P * unitBasisMatrix b ε * invGL2 P) i 1 • basisTransform b P hP 1 : 𝔞) : 𝓞 K) =
        ((P * unitBasisMatrix b ε * invGL2 P) * P) i 0 • ((b 0 : 𝔞) : 𝓞 K) +
          ((P * unitBasisMatrix b ε * invGL2 P) * P) i 1 • ((b 1 : 𝔞) : 𝓞 K) := by
      rw [basisTransform_apply, basisTransform_apply]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.mul_apply,
        Fin.sum_univ_two]
      module
    rw [hlhs, hrhs, Matrix.mul_assoc, invGL2_mul hP, Matrix.mul_one]
  ext i j
  rw [unitBasisMatrix_apply, hcheck i]
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  fin_cases j <;> simp

end BasisTransform

section IdealBasisForm

variable {K : Type*} [Field K] [NumberField K]

/-- Quadratic trace conjugation bundled as a ring homomorphism $K \to+* K$. -/
private noncomputable def quadraticTraceConjRingHom (hK : Module.finrank ℚ K = 2) : K →+* K where
  toFun := quadraticTraceConj K
  map_one' := quadraticTraceConj_one hK
  map_mul' := quadraticTraceConj_mul hK
  map_zero' := quadraticTraceConj_zero
  map_add' := quadraticTraceConj_add

/-- Second real embedding $\iota_2 = \iota \circ (\cdot)' : K \hookrightarrow \mathbb{R}$ obtained
by composing $\iota$ with intrinsic quadratic conjugation. -/
noncomputable def conjEmb (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) : K →+* ℝ :=
  ι.comp (quadraticTraceConjRingHom hK)

lemma conjEmb_apply (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (x : K) :
    conjEmb hK ι x = ι (quadraticTraceConj K x) := by
  rfl

lemma emb_mul_conjEmb (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (x : K) :
    ι x * conjEmb hK ι x = (Algebra.norm ℚ x : ℝ) := by
  change ι x * ι (quadraticTraceConj K x) = _
  rw [← map_mul, mul_quadraticTraceConj hK x]
  simp

lemma emb_add_conjEmb (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (x : K) :
    ι x + conjEmb hK ι x = (Algebra.trace ℚ K x : ℝ) := by
  change ι x + ι (quadraticTraceConj K x) = _
  rw [← map_add, add_quadraticTraceConj x]
  simp

lemma emb_quadraticTraceConj_ne_zero (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {x : K} (hx : x ≠ 0) : conjEmb hK ι x ≠ 0 :=
  (map_ne_zero_iff (conjEmb hK ι) (conjEmb hK ι).injective).mpr hx

variable (K) in
/-- Rational binary quadratic form attached to a $\mathbb{Z}$-basis $b = (r_1, r_2)$ of a nonzero
integral ideal $\mathfrak{a} \subseteq \mathcal{O}_K$:
$Q_b(x, y) = N_{K/\mathbb{Q}}(x r_1 + y r_2) / \mathrm{Nm}(\mathfrak{a})$. -/
@[expose] noncomputable def idealBasisForm (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) : ℚ × ℚ × ℚ :=
  let r₀ : K := (((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  let r₁ : K := (((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  let N : ℚ := (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ)
  (Algebra.norm ℚ r₀ / N,
   Algebra.trace ℚ K (r₀ * quadraticTraceConj K r₁) / N,
   Algebra.norm ℚ r₁ / N)

lemma ideal_absNorm_pos (𝔞 : (Ideal (𝓞 K))⁰) : 0 < Ideal.absNorm (𝔞 : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2))

lemma idealBasisForm_eval (hK : Module.finrank ℚ K = 2) (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (x y : ℤ) :
    let Q := idealBasisForm K 𝔞 b
    let α : 𝓞 K := x • ((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
      y • ((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)
    Algebra.norm ℚ (α : K) / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) =
      Q.1 * (x : ℚ) ^ 2 + Q.2.1 * (x : ℚ) * (y : ℚ) + Q.2.2 * (y : ℚ) ^ 2 := by
  dsimp only [idealBasisForm]
  set r₀ : K := (((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set r₁ : K := (((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set N : ℚ := (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (ideal_absNorm_pos 𝔞).ne'
  have hα : ((x • ((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
      y • ((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : 𝓞 K) : K) = (x : K) * r₀ + (y : K) * r₁ := by
    simp [r₀, r₁, zsmul_eq_mul]
  have hnorm : Algebra.norm ℚ ((x : K) * r₀ + (y : K) * r₁) =
      Algebra.norm ℚ r₀ * (x : ℚ) ^ 2 +
        Algebra.trace ℚ K (r₀ * quadraticTraceConj K r₁) * (x : ℚ) * (y : ℚ) +
        Algebra.norm ℚ r₁ * (y : ℚ) ^ 2 := by
    apply (algebraMap ℚ K).injective
    rw [← mul_quadraticTraceConj hK]
    have hx' : quadraticTraceConj K (x : K) = (x : K) := by
      simpa using quadraticTraceConj_algebraMap hK (x : ℚ)
    have hy' : quadraticTraceConj K (y : K) = (y : K) := by
      simpa using quadraticTraceConj_algebraMap hK (y : ℚ)
    have hconj : quadraticTraceConj K ((x : K) * r₀ + (y : K) * r₁) =
        (x : K) * quadraticTraceConj K r₀ + (y : K) * quadraticTraceConj K r₁ := by
      rw [quadraticTraceConj_add, quadraticTraceConj_mul hK, quadraticTraceConj_mul hK, hx', hy']
    have htr : r₀ * quadraticTraceConj K r₁ + quadraticTraceConj K r₀ * r₁ =
        algebraMap ℚ K (Algebra.trace ℚ K (r₀ * quadraticTraceConj K r₁)) := by
      rw [← add_quadraticTraceConj, quadraticTraceConj_mul hK, quadraticTraceConj_involutive hK]
    rw [hconj, RingHom.map_add, RingHom.map_add, RingHom.map_mul, RingHom.map_mul,
      RingHom.map_mul, RingHom.map_mul,
      ← mul_quadraticTraceConj hK r₀, ← mul_quadraticTraceConj hK r₁, ← htr]
    simp only [eq_ratCast, Rat.cast_pow, Rat.cast_intCast]
    ring
  rw [hα, hnorm]
  field_simp [hN]

lemma idealBasisForm_basisTransform (hK : Module.finrank ℚ K = 2) (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : IsGL2 P) :
    idealBasisForm K 𝔞 (basisTransform b P hP) = quadFormAct P (idealBasisForm K 𝔞 b) := by
  have h0 := idealBasisForm_eval hK 𝔞 b (P 0 0) (P 0 1)
  have h1 := idealBasisForm_eval hK 𝔞 b (P 1 0) (P 1 1)
  have h01 := idealBasisForm_eval hK 𝔞 b (P 0 0 + P 1 0) (P 0 1 + P 1 1)
  have hb0 : ((basisTransform b P hP 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) =
      P 0 0 • ((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
        P 0 1 • ((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := by
    rw [basisTransform_apply]; rfl
  have hb1 : ((basisTransform b P hP 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) =
      P 1 0 • ((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
        P 1 1 • ((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := by
    rw [basisTransform_apply]; rfl
  have hsum := idealBasisForm_eval hK 𝔞 (basisTransform b P hP) 1 1
  have hsum_eq : (1 : ℤ) • ((basisTransform b P hP 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
      (1 : ℤ) • ((basisTransform b P hP 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) =
      (P 0 0 + P 1 0) • ((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
        (P 0 1 + P 1 1) • ((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := by
    rw [one_zsmul, one_zsmul, hb0, hb1]; module
  rw [hsum_eq] at hsum
  dsimp only [idealBasisForm, quadFormAct] at h0 h1 h01 hsum ⊢
  rw [hb0, hb1]
  refine Prod.ext (by linarith) (Prod.ext ?_ (by linarith))
  simp only [Int.cast_one, one_pow, mul_one, Int.cast_add] at hsum h01
  rw [hb0, hb1] at hsum
  linear_combination h01 - hsum - h0 - h1

lemma quadraticBasisDelta_basisTransform {𝔞 : Ideal (𝓞 K)}
    (b : Module.Basis (Fin 2) ℤ 𝔞) (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : IsGL2 P) :
    quadraticBasisDelta K (basisTransform b P hP) = (P.det : K) * quadraticBasisDelta K b := by
  have h0 : (((basisTransform b P hP 0 : 𝔞) : 𝓞 K) : K) =
      (P 0 0 : K) * (((b 0 : 𝔞) : 𝓞 K) : K) + (P 0 1 : K) * (((b 1 : 𝔞) : 𝓞 K) : K) := by
    rw [basisTransform_apply]; simp [zsmul_eq_mul]
  have h1 : (((basisTransform b P hP 1 : 𝔞) : 𝓞 K) : K) =
      (P 1 0 : K) * (((b 0 : 𝔞) : 𝓞 K) : K) + (P 1 1 : K) * (((b 1 : 𝔞) : 𝓞 K) : K) := by
    rw [basisTransform_apply]; simp [zsmul_eq_mul]
  have hK : Module.finrank ℚ K = 2 := by
    have hb0 : ((b 0 : 𝔞) : 𝓞 K) ≠ 0 := Subtype.coe_ne_coe.mpr (b.ne_zero 0)
    have hcard : Module.finrank ℤ 𝔞 = 2 := by simp [Module.finrank_eq_card_basis b]
    have hle₁ : Module.finrank ℤ (𝓞 K) ≤ Module.finrank ℤ 𝔞 :=
      LinearMap.finrank_le_finrank_of_injective (f :=
        { toFun := fun y ↦ ⟨y * (b 0 : 𝓞 K), Ideal.mul_mem_left 𝔞 y (b 0).2⟩
          map_add' := fun _ _ ↦ Subtype.ext (add_mul _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (by simp [zsmul_eq_mul, mul_assoc]) })
        (fun _ _ h ↦ mul_right_cancel₀ hb0 (Subtype.ext_iff.mp h))
    have hle₂ : Module.finrank ℤ 𝔞 ≤ Module.finrank ℤ (𝓞 K) :=
      LinearMap.finrank_le_finrank_of_injective (f := (𝔞.restrictScalars ℤ).subtype)
        Subtype.val_injective
    rw [← RingOfIntegers.rank K, le_antisymm hle₁ hle₂, hcard]
  have hconjZ : ∀ n : ℤ, quadraticTraceConj K (n : K) = (n : K) := fun n ↦ by
    simpa using quadraticTraceConj_algebraMap hK (n : ℚ)
  rw [quadraticBasisDelta_def, quadraticBasisDelta_def, h0, h1, det_fin_two_eq]
  simp only [quadraticTraceConj_add, quadraticTraceConj_mul hK, hconjZ, Int.cast_sub, Int.cast_mul]
  ring

/-- Eigenform identity for the ideal-basis quadratic form under multiplication by any unit
$\varepsilon \in \mathcal{O}_K^\times$:
$M_\varepsilon(b) \cdot Q_b = N_{\mathcal{O}_K/\mathbb{Z}}(\varepsilon)\,Q_b$. -/
theorem quadFormAct_unitBasisMatrix (hK : Module.finrank ℚ K = 2) (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (ε : (𝓞 K)ˣ) :
    let Q := idealBasisForm K 𝔞 b
    let d : ℚ := (Algebra.norm ℤ (ε : 𝓞 K) : ℚ)
    quadFormAct (unitBasisMatrix b (ε : 𝓞 K)) Q = (d * Q.1, d * Q.2.1, d * Q.2.2) := by
  dsimp only
  have hdet : (unitBasisMatrix b (ε : 𝓞 K)).det = Algebra.norm ℤ (ε : 𝓞 K) :=
    det_unitBasisMatrix_eq_norm b (ε : 𝓞 K)
  have hP : IsGL2 (unitBasisMatrix b (ε : 𝓞 K)) := by
    rw [IsGL2, hdet]
    exact Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ))
  rw [← idealBasisForm_basisTransform hK 𝔞 b (unitBasisMatrix b (ε : 𝓞 K)) hP]
  have hb0 : (((basisTransform b (unitBasisMatrix b (ε : 𝓞 K)) hP 0 : (𝔞 : Ideal (𝓞 K))) :
      𝓞 K) : K) = ((ε : 𝓞 K) : K) * (((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    rw [basisTransform_apply]
    have h := mul_basis_zero_eq_unitBasisMatrix b (ε : 𝓞 K)
    simpa [Submodule.coe_add, Submodule.coe_smul_of_tower] using
      congrArg (algebraMap (𝓞 K) K) h.symm
  have hb1 : (((basisTransform b (unitBasisMatrix b (ε : 𝓞 K)) hP 1 : (𝔞 : Ideal (𝓞 K))) :
      𝓞 K) : K) = ((ε : 𝓞 K) : K) * (((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    rw [basisTransform_apply]
    have h := mul_basis_one_eq_unitBasisMatrix b (ε : 𝓞 K)
    simpa [Submodule.coe_add, Submodule.coe_smul_of_tower] using
      congrArg (algebraMap (𝓞 K) K) h.symm
  have hnorm_coe : Algebra.norm ℚ ((ε : 𝓞 K) : K) = (Algebra.norm ℤ (ε : 𝓞 K) : ℚ) :=
    (Algebra.coe_norm_int (ε : 𝓞 K)).symm
  have htr_mul : ∀ x y : K,
      Algebra.trace ℚ K (((ε : 𝓞 K) : K) * x * quadraticTraceConj K (((ε : 𝓞 K) : K) * y)) =
        (Algebra.norm ℤ (ε : 𝓞 K) : ℚ) * Algebra.trace ℚ K (x * quadraticTraceConj K y) := by
    intro x y
    rw [quadraticTraceConj_mul hK]
    have hre : ((ε : 𝓞 K) : K) * x * (quadraticTraceConj K ((ε : 𝓞 K) : K) *
        quadraticTraceConj K y) =
        ((Algebra.norm ℤ (ε : 𝓞 K) : ℚ) • (x * quadraticTraceConj K y)) := by
      rw [Algebra.smul_def, ← hnorm_coe, ← mul_quadraticTraceConj hK]
      ring
    rw [hre, LinearMap.map_smul, smul_eq_mul]
  dsimp only [idealBasisForm]
  rw [hb0, hb1, MonoidHom.map_mul, MonoidHom.map_mul, hnorm_coe, htr_mul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

end IdealBasisForm

/-! ### 2. Unit Group Structure, Slope Fundamental Domain, and Ideal-to-Quadrant Bijection -/

section UnitHelpers

variable {K : Type*} [Field K]

/-- Coercion of an integer power of a unit in $\mathcal{O}_K^\times$ into $K$. -/
lemma coe_unit_zpow (u : (𝓞 K)ˣ) (k : ℤ) :
    (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u : 𝓞 K) : K) ^ k := by
  have h : ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) (u ^ k) : Kˣ) : K) =
      ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u : Kˣ) : K) ^ k := by
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
  exact h

/-- Totally positive fundamental unit $\varepsilon_+ \in \mathcal{O}_K^\times$: $\varepsilon$ when
$N(\varepsilon) = 1$, and $\varepsilon^2$ when $N(\varepsilon) = -1$. -/
@[expose] noncomputable def posFundUnit (ε : (𝓞 K)ˣ) : (𝓞 K)ˣ :=
  if Algebra.norm ℤ (ε : 𝓞 K) = 1 then ε else ε * ε

lemma norm_posFundUnit (ε : (𝓞 K)ˣ) :
    Algebra.norm ℤ ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
  unfold posFundUnit
  rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h | h
  · simp [h]
  · simp [h]

lemma emb_posFundUnit_gt_one (ι : K →+* ℝ) {ε : (𝓞 K)ˣ}
    (hε : 1 < ι ((ε : 𝓞 K) : K)) :
    1 < ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) := by
  unfold posFundUnit
  split_ifs
  · exact hε
  · simp only [Units.val_mul, map_mul]
    nlinarith

lemma posFundUnit_inv (ε : (𝓞 K)ˣ) : posFundUnit ε⁻¹ = (posFundUnit ε)⁻¹ := by
  have hnorm_inv : Algebra.norm ℤ ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = Algebra.norm ℤ (ε : 𝓞 K) := by
    have hmul : Algebra.norm ℤ (ε : 𝓞 K) * Algebra.norm ℤ ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h | h <;>
      rw [h] at hmul ⊢ <;> linarith
  unfold posFundUnit
  rw [hnorm_inv]
  split_ifs
  · rfl
  · simp [mul_inv_rev]

end UnitHelpers

section UnitGroupAndFD

variable {K : Type*} [Field K] [NumberField K]

private lemma norm_unit_zpow (u : (𝓞 K)ˣ) (k : ℤ) :
    (Algebra.norm ℤ ((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : ℚ) =
      (Algebra.norm ℤ (u : 𝓞 K) : ℚ) ^ k := by
  have h : ((Units.map (Algebra.norm ℚ : K →* ℚ)
      (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) (u ^ k)) : ℚˣ) : ℚ) =
      ((Units.map (Algebra.norm ℚ : K →* ℚ)
        (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u) : ℚˣ) : ℚ) ^ k := by
    rw [map_zpow, map_zpow, Units.val_zpow_eq_zpow_val]
  simpa only [Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.coe_norm_int] using h

private lemma torsion_eq_one_or_neg_one (ι : K →+* ℝ) {u : (𝓞 K)ˣ}
    (hu : u ∈ NumberField.Units.torsion K) : u = 1 ∨ u = -1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion u).mp hu)
  have hreal : (ι ((u : 𝓞 K) : K)) ^ n = 1 := by
    have h1 : (((u ^ n : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by simp [hpow]
    simpa [map_pow] using congrArg ι h1
  have habs : |ι ((u : 𝓞 K) : K)| ^ n = 1 := by rw [← abs_pow, hreal, abs_one]
  have habs1 : |ι ((u : 𝓞 K) : K)| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn.ne').mp habs
  rcases eq_or_eq_neg_of_abs_eq habs1 with h | h
  · left
    exact Units.ext (RingOfIntegers.coe_injective (ι.injective (by simpa using h)))
  · right
    exact Units.ext (RingOfIntegers.coe_injective (ι.injective (by simpa using h)))

private lemma unit_eq_pm_zpow (ι : K →+* ℝ) {ε : (𝓞 K)ˣ}
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤) (u : (𝓞 K)ˣ) :
    ∃ k : ℤ, u = ε ^ k ∨ u = -(ε ^ k) := by
  have hmem : u ∈ Subgroup.closure {ε} ⊔ NumberField.Units.torsion K := by rw [hε]; trivial
  obtain ⟨a, ha, t, ht, rfl⟩ := Subgroup.mem_sup.mp hmem
  obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp ha
  rcases torsion_eq_one_or_neg_one ι ht with rfl | rfl
  · exact ⟨k, Or.inl (mul_one _)⟩
  · exact ⟨k, Or.inr (mul_neg_one _)⟩

private lemma existsUnique_zpow_le_lt {lam x : ℝ} (hlam : 1 < lam) (hx : 0 < x) :
    ∃! k : ℤ, lam ^ k ≤ x ∧ x < lam ^ (k + 1) := by
  have hlam0 : 0 < lam := by linarith
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  let k₀ : ℤ := ⌊Real.log x / Real.log lam⌋
  refine ⟨k₀, ⟨?_, ?_⟩, ?_⟩
  · have hle : (k₀ : ℝ) * Real.log lam ≤ Real.log x :=
      (le_div_iff₀ hlog).mp (Int.floor_le _)
    have hexp := Real.exp_le_exp.mpr hle
    rwa [Real.exp_log hx, ← Real.log_zpow, Real.exp_log (zpow_pos hlam0 _)] at hexp
  · have hlt : Real.log x < ((k₀ + 1 : ℤ) : ℝ) * Real.log lam := by
      push_cast
      exact (div_lt_iff₀ hlog).mp (Int.lt_floor_add_one _)
    have hexp := Real.exp_lt_exp.mpr hlt
    rwa [Real.exp_log hx, ← Real.log_zpow, Real.exp_log (zpow_pos hlam0 _)] at hexp
  · intro k ⟨h1, h2⟩
    have hlog1 : (k : ℝ) * Real.log lam ≤ Real.log x := by
      have := Real.log_le_log (zpow_pos hlam0 k) h1
      rwa [Real.log_zpow] at this
    have hlog2 : Real.log x < ((k + 1 : ℤ) : ℝ) * Real.log lam := by
      have := Real.log_lt_log hx h2
      rwa [Real.log_zpow] at this
    have hdiv1 : (k : ℝ) ≤ Real.log x / Real.log lam := (le_div_iff₀ hlog).mpr hlog1
    have hdiv2 : Real.log x / Real.log lam < (k : ℝ) + 1 := by
      rw [div_lt_iff₀ hlog]; simpa using hlog2
    exact (Int.floor_eq_iff.mpr ⟨hdiv1, hdiv2⟩).symm

lemma conjEmb_posFundUnit_pos (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) {ε : (𝓞 K)ˣ}
    (hε : 1 < ι ((ε : 𝓞 K) : K)) :
    0 < conjEmb hK ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) := by
  have hmul := emb_mul_conjEmb hK ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K)
  have hnorm : Algebra.norm ℚ (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [← Algebra.coe_norm_int, norm_posFundUnit, Int.cast_one]
  rw [hnorm, Rat.cast_one] at hmul
  have hpos := emb_posFundUnit_gt_one ι hε
  nlinarith

/-- Sign-quadrant membership predicate: $\iota(x) > 0$ and $\sigma_2 \iota_2(x) > 0$. -/
@[expose] def inQuad (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (σ₂ : ℤ) (x : K) : Prop :=
  0 < ι x ∧ 0 < (σ₂ : ℝ) * conjEmb hK ι x

/-- Quadrant slope $s_{\sigma_2}(x) = \sigma_2 \iota_2(x) / \iota(x) > 0$. -/
@[expose] noncomputable def quadSlope (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (σ₂ : ℤ)
    (x : K) : ℝ :=
  ((σ₂ : ℝ) * conjEmb hK ι x) / ι x

lemma quadSlope_pos {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ} {σ₂ : ℤ} {x : K}
    (hx : inQuad hK ι σ₂ x) : 0 < quadSlope hK ι σ₂ x :=
  div_pos hx.2 hx.1

lemma inQuad_mul_posFundUnit_zpow (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : 1 < ι ((ε : 𝓞 K) : K)) {σ₂ : ℤ} {x : K} (hx : inQuad hK ι σ₂ x)
    (k : ℤ) :
    inQuad hK ι σ₂ ((((posFundUnit ε ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) * x) := by
  have h1 : 0 < ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) := by
    linarith [emb_posFundUnit_gt_one ι hε]
  have h2 : 0 < conjEmb hK ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) :=
    conjEmb_posFundUnit_pos hK ι hε
  rw [coe_unit_zpow]
  refine ⟨?_, ?_⟩
  · rw [map_mul, map_zpow₀]; exact mul_pos (zpow_pos h1 k) hx.1
  · rw [map_mul, map_zpow₀, ← mul_assoc, mul_comm (σ₂ : ℝ), mul_assoc]
    exact mul_pos (zpow_pos h2 k) hx.2

lemma quadSlope_mul_posFundUnit_zpow (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : 1 < ι ((ε : 𝓞 K) : K)) (σ₂ : ℤ) (x : K) (k : ℤ) :
    quadSlope hK ι σ₂ ((((posFundUnit ε ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) * x) =
      (ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) ^ (-k) * quadSlope hK ι σ₂ x := by
  set e : ℝ := ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K)
  have he_pos : 0 < e := by linarith [emb_posFundUnit_gt_one ι hε]
  have he2 : conjEmb hK ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) = e⁻¹ := by
    have hmul := emb_mul_conjEmb hK ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K)
    have hnorm : Algebra.norm ℚ (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      rw [← Algebra.coe_norm_int, norm_posFundUnit, Int.cast_one]
    rw [hnorm, Rat.cast_one] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  unfold quadSlope
  rw [coe_unit_zpow, map_mul, map_mul, map_zpow₀, map_zpow₀, he2, inv_zpow, zpow_neg,
    show ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) = e from rfl,
    show (e ^ 2) ^ k = (e ^ k) ^ 2 by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast]]
  have hek : e ^ k ≠ 0 := (zpow_pos he_pos k).ne'
  field_simp [hek]

/-- Fundamental domain in quadrant $\sigma_2$ anchored at $w_0$:
$\{\alpha \in \mathfrak{a} \cap Q_{\sigma_2} : s(w_0) \le s(\alpha) < s(\varepsilon_+^{-1} w_0)\}$.
-/
abbrev quadFD (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (𝔞 : Ideal (𝓞 K)) (σ₂ : ℤ) (w₀ : 𝔞) : Type _ :=
  {x : 𝔞 // inQuad hK ι σ₂ ((x : 𝓞 K) : K) ∧
    quadSlope hK ι σ₂ ((w₀ : 𝓞 K) : K) ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K) ∧
    quadSlope hK ι σ₂ ((x : 𝓞 K) : K) <
      quadSlope hK ι σ₂ ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((w₀ : 𝓞 K) : K))}

lemma existsUnique_posFundUnit_mem_quadFD (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : 1 < ι ((ε : 𝓞 K) : K)) {𝔞 : Ideal (𝓞 K)} {σ₂ : ℤ} {w₀ : 𝔞}
    (hw₀ : inQuad hK ι σ₂ ((w₀ : 𝓞 K) : K)) {x : 𝔞} (hx : inQuad hK ι σ₂ ((x : 𝓞 K) : K)) :
    ∃! k : ℤ,
      let y : 𝔞 := ⟨((posFundUnit ε ^ k : (𝓞 K)ˣ) : 𝓞 K) * (x : 𝓞 K),
        Ideal.mul_mem_left 𝔞 _ x.2⟩
      inQuad hK ι σ₂ ((y : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ ((w₀ : 𝓞 K) : K) ≤ quadSlope hK ι σ₂ ((y : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ ((y : 𝓞 K) : K) <
          quadSlope hK ι σ₂ ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((w₀ : 𝓞 K) : K)) := by
  set lam : ℝ := ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2
  have hlam : 1 < lam := by
    have := emb_posFundUnit_gt_one ι hε; dsimp only [lam]; nlinarith
  have hs0 : 0 < quadSlope hK ι σ₂ ((w₀ : 𝓞 K) : K) := quadSlope_pos hw₀
  have hsx : 0 < quadSlope hK ι σ₂ ((x : 𝓞 K) : K) := quadSlope_pos hx
  have htop : quadSlope hK ι σ₂
      ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((w₀ : 𝓞 K) : K)) =
      lam * quadSlope hK ι σ₂ ((w₀ : 𝓞 K) : K) := by
    have hinv : (((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) =
        (((posFundUnit ε ^ (-1 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) : K) := by
      rw [posFundUnit_inv, zpow_neg_one]
    rw [hinv, quadSlope_mul_posFundUnit_zpow hK ι hε]
    simp [lam]
  obtain ⟨m, ⟨hm1, hm2⟩, hm_uniq⟩ := existsUnique_zpow_le_lt hlam (div_pos hsx hs0)
  refine ⟨m, ⟨inQuad_mul_posFundUnit_zpow hK ι hε hx m, ?_, ?_⟩, ?_⟩
  · simp only [map_mul, quadSlope_mul_posFundUnit_zpow hK ι hε, zpow_neg]
    have hpos : 0 < lam ^ m := zpow_pos (by linarith) m
    rw [← div_eq_inv_mul, le_div_iff₀ hpos]
    exact (le_div_iff₀ hs0).mp hm1 |> fun h ↦ by linarith
  · simp only [map_mul, quadSlope_mul_posFundUnit_zpow hK ι hε, zpow_neg, htop]
    have hpos : 0 < lam ^ m := zpow_pos (by linarith) m
    rw [← div_eq_inv_mul, div_lt_iff₀ hpos]
    have hlt := (div_lt_iff₀ hs0).mp hm2
    have hpow : lam ^ (m + 1) = lam * lam ^ m := by rw [zpow_add_one₀ (by linarith), mul_comm]
    rw [hpow] at hlt; linarith
  · intro k ⟨_, hk1, hk2⟩
    simp only [map_mul, quadSlope_mul_posFundUnit_zpow hK ι hε, zpow_neg, htop] at hk1 hk2
    have hpos : 0 < lam ^ k := zpow_pos (by linarith) k
    rw [← div_eq_inv_mul, le_div_iff₀ hpos] at hk1
    rw [← div_eq_inv_mul, div_lt_iff₀ hpos] at hk2
    have hpow : lam ^ (k + 1) = lam * lam ^ k := by rw [zpow_add_one₀ (by linarith), mul_comm]
    exact hm_uniq k ⟨(le_div_iff₀ hs0).mpr (by linarith),
      (div_lt_iff₀ hs0).mpr (by rw [hpow]; linarith)⟩

private lemma ideal_div_principal (𝔞 : (Ideal (𝓞 K))⁰) {α : (𝔞 : Ideal (𝓞 K))}
    (hα : (α : 𝓞 K) ≠ 0) :
    ∃! I : (Ideal (𝓞 K))⁰, (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(α : 𝓞 K)} := by
  have hle : Ideal.span {(α : 𝓞 K)} ≤ (𝔞 : Ideal (𝓞 K)) :=
    Submodule.span_singleton_le_iff_mem _ _ |>.mpr α.2
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hJ_ne : J ≠ ⊥ := by
    intro hbot; rw [hbot, Submodule.mul_bot] at hJ
    exact hα (Ideal.span_singleton_eq_bot.mp hJ)
  refine ⟨⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ_ne⟩, ?_, ?_⟩
  · dsimp only; rw [mul_comm, ← hJ]
  · intro I' hI'
    apply Subtype.ext
    have hmul : (𝔞 : Ideal (𝓞 K)) * (I' : Ideal (𝓞 K)) = (𝔞 : Ideal (𝓞 K)) * J := by
      rw [mul_comm, hI', ← hJ]
    have h𝔞_ne : (𝔞 : Ideal (𝓞 K)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
    exact mul_left_cancel₀ h𝔞_ne hmul

private lemma ideal_absNorm_of_mul_eq_span (𝔞 I : (Ideal (𝓞 K))⁰) {α : 𝓞 K}
    (hmul : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {α}) :
    Ideal.absNorm (I : Ideal (𝓞 K)) * Ideal.absNorm (𝔞 : Ideal (𝓞 K)) =
      (Algebra.norm ℤ α).natAbs := by
  rw [← map_mul, hmul, Ideal.absNorm_span_singleton]

private lemma classGroup_mk0_of_mul_eq_span {A : ClassGroup (𝓞 K)} (𝔞 I : (Ideal (𝓞 K))⁰)
    (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹) {α : 𝓞 K}
    (hmul : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {α}) :
    ClassGroup.mk0 I = A := by
  have hprod : ClassGroup.mk0 (I * 𝔞) = 1 := by
    rw [ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨α, by simpa using hmul⟩⟩
  rw [map_mul, h𝔞] at hprod
  exact eq_of_mul_inv_eq_one hprod

private lemma exists_gen_in_ideal_of_mk0_eq {A : ClassGroup (𝓞 K)} (𝔞 I : (Ideal (𝓞 K))⁰)
    (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹) (hI : ClassGroup.mk0 I = A) :
    ∃ α : (𝔞 : Ideal (𝓞 K)), (α : 𝓞 K) ≠ 0 ∧
      (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(α : 𝓞 K)} := by
  have hprod : ClassGroup.mk0 (I * 𝔞) = 1 := by rw [map_mul, hI, h𝔞, mul_inv_cancel]
  obtain ⟨⟨α, hα⟩⟩ := (ClassGroup.mk0_eq_one_iff _).mp hprod
  have hspan : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {α} := by
    simpa [Submodule.span_singleton_eq_span_singleton] using hα
  have hle : Ideal.span {α} ≤ (𝔞 : Ideal (𝓞 K)) := by
    have hmul : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) ≤ (𝔞 : Ideal (𝓞 K)) := Ideal.mul_le_right
    rwa [hspan] at hmul
  have hα_mem : α ∈ (𝔞 : Ideal (𝓞 K)) := hle (Ideal.subset_span (Set.mem_singleton α))
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hspan
    have hne : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) ≠ ⊥ :=
      mem_nonZeroDivisors_iff_ne_zero.mp (I * 𝔞).2
    exact hne hspan
  exact ⟨⟨α, hα_mem⟩, hα_ne, hspan⟩

/-- Norm-fiber ideal bijection when $N(\varepsilon) = -1$: ideals in class $A$ of norm $n$
biject with elements of the $(+, +)$-quadrant fundamental domain of norm
$n \cdot \mathrm{Nm}(\mathfrak{a})$. -/
noncomputable def idealFiberEquivNegNorm (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = -1)
    {A : ClassGroup (𝓞 K)} {𝔞 : (Ideal (𝓞 K))⁰} (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    {w₀ : (𝔞 : Ideal (𝓞 K))} (hw₀ : inQuad hK ι 1 ((w₀ : 𝓞 K) : K)) (n : ℕ) :
    {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧ Ideal.absNorm (I : Ideal (𝓞 K)) = n} ≃
      {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀ //
        (Algebra.norm ℤ ((x.1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
          n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} := by
  have hε₂_neg : conjEmb hK ι ((ε : 𝓞 K) : K) < 0 := by
    have hmul := emb_mul_conjEmb hK ι ((ε : 𝓞 K) : K)
    rw [← Algebra.coe_norm_int, hNε] at hmul
    norm_num at hmul
    nlinarith
  have hpos_unit : posFundUnit ε = ε * ε := by simp [posFundUnit, hNε]
  let toIdeal : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀ → (Ideal (𝓞 K))⁰ := fun x ↦
    Classical.choose (ideal_div_principal 𝔞 (α := x.1) (fun h0 ↦ by
      have := x.2.1.1; simp [h0] at this))
  have htoIdeal_spec : ∀ x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀,
      (toIdeal x : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(x.1 : 𝓞 K)} := fun x ↦
    (Classical.choose_spec (ideal_div_principal 𝔞 (α := x.1) (fun h0 ↦ by
      have := x.2.1.1; simp [h0] at this))).1
  refine (Equiv.ofBijective
    (fun x ↦ ⟨toIdeal x.1,
      classGroup_mk0_of_mul_eq_span 𝔞 (toIdeal x.1) h𝔞 (htoIdeal_spec x.1),
      Nat.eq_of_mul_eq_mul_right (ideal_absNorm_pos 𝔞)
        ((ideal_absNorm_of_mul_eq_span 𝔞 (toIdeal x.1) (htoIdeal_spec x.1)).trans x.2)⟩)
    ⟨?_, ?_⟩).symm
  · intro x₁ x₂ heq
    have hI : toIdeal x₁.1 = toIdeal x₂.1 := Subtype.ext_iff.mp heq
    have hspan : Ideal.span {(x₁.1.1 : 𝓞 K)} = Ideal.span {(x₂.1.1 : 𝓞 K)} := by
      rw [← htoIdeal_spec x₁.1, ← htoIdeal_spec x₂.1, hI]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
    obtain ⟨k, hk | hk⟩ := unit_eq_pm_zpow ι hε u
    · have hsign1 : 0 < ι ((u : 𝓞 K) : K) := by
        have h1 := x₁.1.2.1.1; have h2 := x₂.1.2.1.1
        have hmul : ι ((x₁.1.1 : 𝓞 K) : K) * ι ((u : 𝓞 K) : K) = ι ((x₂.1.1 : 𝓞 K) : K) := by
          simpa [map_mul] using congrArg (fun z : 𝓞 K ↦ ι (z : K)) hu
        nlinarith
      have hsign2 : 0 < conjEmb hK ι ((u : 𝓞 K) : K) := by
        have h1 := x₁.1.2.1.2; have h2 := x₂.1.2.1.2
        have hmul : conjEmb hK ι ((x₁.1.1 : 𝓞 K) : K) * conjEmb hK ι ((u : 𝓞 K) : K) =
            conjEmb hK ι ((x₂.1.1 : 𝓞 K) : K) := by
          simpa [map_mul] using congrArg (fun z : 𝓞 K ↦ conjEmb hK ι (z : K)) hu
        simp only [Int.cast_one, one_mul] at h1 h2
        nlinarith
      have hnorm_u : Algebra.norm ℤ (u : 𝓞 K) = 1 := by
        have hmul := emb_mul_conjEmb hK ι ((u : 𝓞 K) : K)
        rw [← Algebra.coe_norm_int] at hmul
        rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with h | h
        · exact h
        · rw [h] at hmul; norm_num at hmul; nlinarith
      have heven : Even k := by
        rw [hk] at hnorm_u
        have hpow : Algebra.norm ℤ ((ε ^ k : (𝓞 K)ˣ) : 𝓞 K) = (-1 : ℤ) ^ k.natAbs := by
          have h1 : (Algebra.norm ℤ ((ε ^ k : (𝓞 K)ˣ) : 𝓞 K) : ℚ) = (-1 : ℚ) ^ k := by
            rw [norm_unit_zpow, hNε, Int.cast_neg, Int.cast_one]
          have h2 : ((-1 : ℚ) ^ k) = ((-1 : ℤ) ^ k.natAbs : ℚ) := by
            rcases Int.natAbs_eq k with h | h
            · conv_lhs => rw [h]
              rw [zpow_natCast]; norm_cast
            · conv_lhs => rw [h]
              rw [zpow_neg, zpow_natCast]
              rcases Nat.even_or_odd k.natAbs with he | ho
              · simp [he.neg_one_pow]
              · simp [ho.neg_one_pow]
          exact_mod_cast h1.trans h2
        rw [hpow] at hnorm_u
        rcases Nat.even_or_odd k.natAbs with he | ho
        · obtain ⟨r, hr⟩ := he
          rcases Int.natAbs_eq k with h | h
          · exact ⟨r, by omega⟩
          · exact ⟨-r, by omega⟩
        · rw [ho.neg_one_pow] at hnorm_u; omega
      obtain ⟨m, hm⟩ := heven
      have hu_eq : u = posFundUnit ε ^ m := by
        rw [hk, hm, hpos_unit, ← sq, ← zpow_natCast, ← zpow_mul]; congr 1; omega
      obtain ⟨k₀, _, huniq⟩ := existsUnique_posFundUnit_mem_quadFD hK ι hε_pos hw₀ x₁.1.2.1
      have hm0 : m = 0 := by
        have h1 : m = k₀ := huniq m (by
          have hy : ((posFundUnit ε ^ m : (𝓞 K)ˣ) : 𝓞 K) * (x₁.1.1 : 𝓞 K) = (x₂.1.1 : 𝓞 K) := by
            rw [← hu_eq, mul_comm]; exact hu
          simpa only [hy] using x₂.1.2)
        have h0 : 0 = k₀ := huniq 0 (by
          have hy : ((posFundUnit ε ^ (0 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) * (x₁.1.1 : 𝓞 K) =
              (x₁.1.1 : 𝓞 K) := by
            simp
          simpa only [hy] using x₁.1.2)
        exact h1.trans h0.symm
      rw [hm0, zpow_zero] at hu_eq
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      simpa [hu_eq] using hu
    · have h1 := x₁.1.2.1.1; have h2 := x₂.1.2.1.1
      have hmul : ι ((x₁.1.1 : 𝓞 K) : K) * ι ((u : 𝓞 K) : K) = ι ((x₂.1.1 : 𝓞 K) : K) := by
        simpa [map_mul] using congrArg (fun z : 𝓞 K ↦ ι (z : K)) hu
      have hu_neg : ι ((u : 𝓞 K) : K) < 0 := by
        rw [hk]
        have hcoe : (((-(ε ^ k) : (𝓞 K)ˣ) : 𝓞 K) : K) = -(((ε : 𝓞 K) : K) ^ k) := by
          rw [← coe_unit_zpow]; push_cast; rfl
        rw [hcoe, map_neg, map_zpow₀]
        have hpos : 0 < ι ((ε : 𝓞 K) : K) ^ k := zpow_pos (by linarith) k
        linarith
      nlinarith
  · intro ⟨I, hIA, hIn⟩
    obtain ⟨α, hα_ne, hspan⟩ := exists_gen_in_ideal_of_mk0_eq 𝔞 I h𝔞 hIA
    have hα_emb_ne : ι ((α : 𝓞 K) : K) ≠ 0 :=
      (map_ne_zero_iff ι ι.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hα_ne)
    obtain ⟨β, hβ_pos, hβ_span⟩ : ∃ β : (𝔞 : Ideal (𝓞 K)),
        0 < ι ((β : 𝓞 K) : K) ∧
          (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(β : 𝓞 K)} := by
      rcases lt_or_gt_of_ne hα_emb_ne with hlt | hgt
      · refine ⟨-α, by simp [hlt], ?_⟩
        simpa [Ideal.span_singleton_neg] using hspan
      · exact ⟨α, hgt, hspan⟩
    have hβ₂_ne : conjEmb hK ι ((β : 𝓞 K) : K) ≠ 0 :=
      emb_quadraticTraceConj_ne_zero hK ι (RingOfIntegers.coe_ne_zero_iff.mpr fun h0 ↦ by
        simp [h0] at hβ_pos)
    obtain ⟨γ, hγ_quad, hγ_span⟩ : ∃ γ : (𝔞 : Ideal (𝓞 K)),
        inQuad hK ι 1 ((γ : 𝓞 K) : K) ∧
          (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(γ : 𝓞 K)} := by
      rcases lt_or_gt_of_ne hβ₂_ne with hlt | hgt
      · refine ⟨⟨(ε : 𝓞 K) * (β : 𝓞 K), Ideal.mul_mem_left _ _ β.2⟩, ⟨?_, ?_⟩, ?_⟩
        · simp only [map_mul]; exact mul_pos (by linarith) hβ_pos
        · simp only [Int.cast_one, one_mul, map_mul]; nlinarith
        · rw [hβ_span]
          exact (Ideal.span_singleton_mul_left_unit ε.isUnit (β : 𝓞 K)).symm
      · exact ⟨β, ⟨hβ_pos, by simpa using hgt⟩, hβ_span⟩
    obtain ⟨k, hk, _⟩ := existsUnique_posFundUnit_mem_quadFD hK ι hε_pos hw₀ hγ_quad
    let x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀ :=
      ⟨⟨((posFundUnit ε ^ k : (𝓞 K)ˣ) : 𝓞 K) * (γ : 𝓞 K), Ideal.mul_mem_left _ _ γ.2⟩, hk⟩
    have hx_span : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(x.1 : 𝓞 K)} := by
      rw [hγ_span]
      exact (Ideal.span_singleton_mul_left_unit (posFundUnit ε ^ k).isUnit (γ : 𝓞 K)).symm
    have hx_norm : (Algebra.norm ℤ ((x.1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
        n * Ideal.absNorm (𝔞 : Ideal (𝓞 K)) := by
      rw [← hIn, ← ideal_absNorm_of_mul_eq_span 𝔞 I hx_span]
    refine ⟨⟨x, hx_norm⟩, ?_⟩
    apply Subtype.ext
    have huniq := (Classical.choose_spec (ideal_div_principal 𝔞 (α := x.1) (fun h0 ↦ by
      have := x.2.1.1; simp [h0] at this))).2
    exact (huniq I hx_span).symm

private noncomputable def quadFDToIdeal {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {ε : (𝓞 K)ˣ} (𝔞 : (Ideal (𝓞 K))⁰) {σ₂ : ℤ} {u₀ : (𝔞 : Ideal (𝓞 K))}
    (x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ u₀) : (Ideal (𝓞 K))⁰ :=
  Classical.choose (ideal_div_principal 𝔞 (α := x.1) (fun h0 ↦ by
    have := x.2.1.1; simp [h0] at this))

private lemma quadFDToIdeal_spec {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {ε : (𝓞 K)ˣ} (𝔞 : (Ideal (𝓞 K))⁰) {σ₂ : ℤ} {u₀ : (𝔞 : Ideal (𝓞 K))}
    (x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ u₀) :
    (quadFDToIdeal 𝔞 x : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(x.1 : 𝓞 K)} :=
  (Classical.choose_spec (ideal_div_principal 𝔞 (α := x.1) (fun h0 ↦ by
    have := x.2.1.1; simp [h0] at this))).1

private lemma quadFDToIdeal_eq_of_mul_eq_span {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {ε : (𝓞 K)ˣ} (𝔞 : (Ideal (𝓞 K))⁰) {σ₂ : ℤ} {u₀ : (𝔞 : Ideal (𝓞 K))}
    (x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ u₀) (I : (Ideal (𝓞 K))⁰)
    (hspan : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(x.1 : 𝓞 K)}) :
    quadFDToIdeal 𝔞 x = I :=
  ((Classical.choose_spec (ideal_div_principal 𝔞 (α := x.1) (fun h0 ↦ by
    have := x.2.1.1; simp [h0] at this))).2 I hspan).symm

private lemma quadFDToIdeal_inj_posNorm (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = 1)
    (𝔞 : (Ideal (𝓞 K))⁰) {σ₂ : ℤ} {u₀ : (𝔞 : Ideal (𝓞 K))}
    (hu₀ : inQuad hK ι σ₂ ((u₀ : 𝓞 K) : K))
    (x₁ x₂ : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ u₀)
    (hI : quadFDToIdeal 𝔞 x₁ = quadFDToIdeal 𝔞 x₂) : x₁ = x₂ := by
  have hpos_unit : posFundUnit ε = ε := by simp [posFundUnit, hNε]
  have hspan : Ideal.span {(x₁.1 : 𝓞 K)} = Ideal.span {(x₂.1 : 𝓞 K)} := by
    rw [← quadFDToIdeal_spec 𝔞 x₁, ← quadFDToIdeal_spec 𝔞 x₂, hI]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  obtain ⟨k, hk | hk⟩ := unit_eq_pm_zpow ι hε u
  · have hu_eq : u = posFundUnit ε ^ k := by rw [hk, hpos_unit]
    obtain ⟨k₀, _, huniq⟩ := existsUnique_posFundUnit_mem_quadFD hK ι hε_pos hu₀ x₁.2.1
    have hk0 : k = 0 := by
      have h1 : k = k₀ := huniq k (by
        have hy : ((posFundUnit ε ^ k : (𝓞 K)ˣ) : 𝓞 K) * (x₁.1 : 𝓞 K) = (x₂.1 : 𝓞 K) := by
          rw [← hu_eq, mul_comm]; exact hu
        simpa only [hy] using x₂.2)
      have h0 : 0 = k₀ := huniq 0 (by
        have hy : ((posFundUnit ε ^ (0 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) * (x₁.1 : 𝓞 K) = (x₁.1 : 𝓞 K) := by
          simp
        simpa only [hy] using x₁.2)
      exact h1.trans h0.symm
    rw [hk0, zpow_zero] at hu_eq
    apply Subtype.ext; apply Subtype.ext
    simpa [hu_eq] using hu
  · have h1 := x₁.2.1.1; have h2 := x₂.2.1.1
    have hmul : ι ((x₁.1 : 𝓞 K) : K) * ι ((u : 𝓞 K) : K) = ι ((x₂.1 : 𝓞 K) : K) := by
      simpa [map_mul] using congrArg (fun z : 𝓞 K ↦ ι (z : K)) hu
    have hu_neg : ι ((u : 𝓞 K) : K) < 0 := by
      rw [hk]
      have hcoe : (((-(ε ^ k) : (𝓞 K)ˣ) : 𝓞 K) : K) = -(((ε : 𝓞 K) : K) ^ k) := by
        rw [← coe_unit_zpow]; push_cast; rfl
      rw [hcoe, map_neg, map_zpow₀]
      have hpos : 0 < ι ((ε : 𝓞 K) : K) ^ k := zpow_pos (by linarith) k
      linarith
    nlinarith

private lemma quadFDToIdeal_disj_posNorm (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hNε : Algebra.norm ℤ (ε : 𝓞 K) = 1) (𝔞 : (Ideal (𝓞 K))⁰)
    {w₀ v₀ : (𝔞 : Ideal (𝓞 K))}
    (x₁ : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀)
    (x₂ : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) (-1) v₀) :
    quadFDToIdeal 𝔞 x₁ ≠ quadFDToIdeal 𝔞 x₂ := by
  intro hI
  have hspan : Ideal.span {(x₁.1 : 𝓞 K)} = Ideal.span {(x₂.1 : 𝓞 K)} := by
    rw [← quadFDToIdeal_spec 𝔞 x₁, ← quadFDToIdeal_spec 𝔞 x₂, hI]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hnorm_u : Algebra.norm ℤ (u : 𝓞 K) = 1 := by
    obtain ⟨k, hk | hk⟩ := unit_eq_pm_zpow ι hε u
    · rw [hk]
      have h1 : (Algebra.norm ℤ ((ε ^ k : (𝓞 K)ˣ) : 𝓞 K) : ℚ) = 1 := by
        rw [norm_unit_zpow, hNε, Int.cast_one, one_zpow]
      exact_mod_cast h1
    · rw [hk]
      have hneg_norm : Algebra.norm ℤ ((-1 : 𝓞 K)) = 1 := by
        have hmul := emb_mul_conjEmb hK ι (((-1 : 𝓞 K) : K))
        rw [← Algebra.coe_norm_int, Rat.cast_intCast] at hmul
        simp only [map_neg, map_one, neg_mul_neg, one_mul] at hmul
        exact_mod_cast hmul.symm
      have h1 : ((-(ε ^ k) : (𝓞 K)ˣ) : 𝓞 K) = (-1 : 𝓞 K) * ((ε ^ k : (𝓞 K)ˣ) : 𝓞 K) := by
        simp
      rw [h1, map_mul, hneg_norm, one_mul]
      have h2 : (Algebra.norm ℤ ((ε ^ k : (𝓞 K)ˣ) : 𝓞 K) : ℚ) = 1 := by
        rw [norm_unit_zpow, hNε, Int.cast_one, one_zpow]
      exact_mod_cast h2
  have hN1 : 0 < (Algebra.norm ℚ ((x₁.1 : 𝓞 K) : K) : ℝ) := by
    rw [← emb_mul_conjEmb hK ι]; have h1 := x₁.2.1.1; have h2 := x₁.2.1.2
    simp only [Int.cast_one, one_mul] at h2; exact mul_pos h1 h2
  have hN2 : (Algebra.norm ℚ ((x₂.1 : 𝓞 K) : K) : ℝ) < 0 := by
    rw [← emb_mul_conjEmb hK ι]; have h1 := x₂.2.1.1; have h2 := x₂.2.1.2
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_pos] at h2
    nlinarith
  have hNeq : Algebra.norm ℚ ((x₁.1 : 𝓞 K) : K) = Algebra.norm ℚ ((x₂.1 : 𝓞 K) : K) := by
    have := congrArg (fun z : 𝓞 K ↦ Algebra.norm ℤ z) hu
    rw [map_mul, hnorm_u, mul_one] at this
    rw [← Algebra.coe_norm_int, ← Algebra.coe_norm_int, this]
  rw [hNeq] at hN1; linarith

/-- Norm-fiber ideal bijection when $N(\varepsilon) = +1$: ideals in class $A$ of norm $n$ biject
with the disjoint union of the $(+, +)$ and $(+, -)$ fundamental domains of norm
$n \cdot \mathrm{Nm}(\mathfrak{a})$. -/
noncomputable def idealFiberEquivPosNorm (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = 1)
    {A : ClassGroup (𝓞 K)} {𝔞 : (Ideal (𝓞 K))⁰} (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    {w₀ : (𝔞 : Ideal (𝓞 K))} (hw₀ : inQuad hK ι 1 ((w₀ : 𝓞 K) : K))
    {v₀ : (𝔞 : Ideal (𝓞 K))} (hv₀ : inQuad hK ι (-1) ((v₀ : 𝓞 K) : K)) (n : ℕ) :
    {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧ Ideal.absNorm (I : Ideal (𝓞 K)) = n} ≃
      {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀ //
        (Algebra.norm ℤ ((x.1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
          n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} ⊕
      {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) (-1) v₀ //
        (Algebra.norm ℤ ((x.1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
          n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} := by
  let fwd :
      ({x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀ //
        (Algebra.norm ℤ ((x.1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
          n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} ⊕
      {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) (-1) v₀ //
        (Algebra.norm ℤ ((x.1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
          n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))}) →
      {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧ Ideal.absNorm (I : Ideal (𝓞 K)) = n} :=
    Sum.elim
      (fun x ↦ ⟨quadFDToIdeal 𝔞 x.1,
        classGroup_mk0_of_mul_eq_span 𝔞 (quadFDToIdeal 𝔞 x.1) h𝔞 (quadFDToIdeal_spec 𝔞 x.1),
        Nat.eq_of_mul_eq_mul_right (ideal_absNorm_pos 𝔞)
          ((ideal_absNorm_of_mul_eq_span 𝔞 (quadFDToIdeal 𝔞 x.1)
            (quadFDToIdeal_spec 𝔞 x.1)).trans x.2)⟩)
      (fun x ↦ ⟨quadFDToIdeal 𝔞 x.1,
        classGroup_mk0_of_mul_eq_span 𝔞 (quadFDToIdeal 𝔞 x.1) h𝔞 (quadFDToIdeal_spec 𝔞 x.1),
        Nat.eq_of_mul_eq_mul_right (ideal_absNorm_pos 𝔞)
          ((ideal_absNorm_of_mul_eq_span 𝔞 (quadFDToIdeal 𝔞 x.1)
            (quadFDToIdeal_spec 𝔞 x.1)).trans x.2)⟩)
  refine (Equiv.ofBijective fwd ⟨?_, ?_⟩).symm
  · intro s₁ s₂ heq
    rcases s₁ with x₁ | x₁ <;> rcases s₂ with x₂ | x₂
    · exact congrArg Sum.inl (Subtype.ext
        (quadFDToIdeal_inj_posNorm hK ι hε hε_pos hNε 𝔞 hw₀ x₁.1 x₂.1 (Subtype.ext_iff.mp heq)))
    · exact absurd (Subtype.ext_iff.mp heq) (quadFDToIdeal_disj_posNorm hK ι hε hNε 𝔞 x₁.1 x₂.1)
    · exact absurd (Subtype.ext_iff.mp heq).symm
        (quadFDToIdeal_disj_posNorm hK ι hε hNε 𝔞 x₂.1 x₁.1)
    · exact congrArg Sum.inr (Subtype.ext
        (quadFDToIdeal_inj_posNorm hK ι hε hε_pos hNε 𝔞 hv₀ x₁.1 x₂.1 (Subtype.ext_iff.mp heq)))
  · intro ⟨I, hIA, hIn⟩
    obtain ⟨α, hα_ne, hspan⟩ := exists_gen_in_ideal_of_mk0_eq 𝔞 I h𝔞 hIA
    have hα_emb_ne : ι ((α : 𝓞 K) : K) ≠ 0 :=
      (map_ne_zero_iff ι ι.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hα_ne)
    obtain ⟨β, hβ_pos, hβ_span⟩ : ∃ β : (𝔞 : Ideal (𝓞 K)),
        0 < ι ((β : 𝓞 K) : K) ∧
          (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(β : 𝓞 K)} := by
      rcases lt_or_gt_of_ne hα_emb_ne with hlt | hgt
      · refine ⟨-α, by simp [hlt], ?_⟩; simpa [Ideal.span_singleton_neg] using hspan
      · exact ⟨α, hgt, hspan⟩
    have hβ₂_ne : conjEmb hK ι ((β : 𝓞 K) : K) ≠ 0 :=
      emb_quadraticTraceConj_ne_zero hK ι (RingOfIntegers.coe_ne_zero_iff.mpr fun h0 ↦ by
        simp [h0] at hβ_pos)
    rcases lt_or_gt_of_ne hβ₂_ne with hlt | hgt
    · have hquad : inQuad hK ι (-1) ((β : 𝓞 K) : K) := ⟨hβ_pos, by norm_num; linarith⟩
      obtain ⟨k, hk, _⟩ := existsUnique_posFundUnit_mem_quadFD hK ι hε_pos hv₀ hquad
      let x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) (-1) v₀ :=
        ⟨⟨((posFundUnit ε ^ k : (𝓞 K)ˣ) : 𝓞 K) * (β : 𝓞 K), Ideal.mul_mem_left _ _ β.2⟩, hk⟩
      have hx_span : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(x.1 : 𝓞 K)} := by
        rw [hβ_span]
        exact (Ideal.span_singleton_mul_left_unit (posFundUnit ε ^ k).isUnit (β : 𝓞 K)).symm
      have hx_norm : (Algebra.norm ℤ ((x.1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
          n * Ideal.absNorm (𝔞 : Ideal (𝓞 K)) := by
        rw [← hIn, ← ideal_absNorm_of_mul_eq_span 𝔞 I hx_span]
      refine ⟨Sum.inr ⟨x, hx_norm⟩, Subtype.ext ?_⟩
      exact quadFDToIdeal_eq_of_mul_eq_span 𝔞 x I hx_span
    · have hquad : inQuad hK ι 1 ((β : 𝓞 K) : K) := ⟨hβ_pos, by norm_num; linarith⟩
      obtain ⟨k, hk, _⟩ := existsUnique_posFundUnit_mem_quadFD hK ι hε_pos hw₀ hquad
      let x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀ :=
        ⟨⟨((posFundUnit ε ^ k : (𝓞 K)ˣ) : 𝓞 K) * (β : 𝓞 K), Ideal.mul_mem_left _ _ β.2⟩, hk⟩
      have hx_span : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(x.1 : 𝓞 K)} := by
        rw [hβ_span]
        exact (Ideal.span_singleton_mul_left_unit (posFundUnit ε ^ k).isUnit (β : 𝓞 K)).symm
      have hx_norm : (Algebra.norm ℤ ((x.1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
          n * Ideal.absNorm (𝔞 : Ideal (𝓞 K)) := by
        rw [← hIn, ← ideal_absNorm_of_mul_eq_span 𝔞 I hx_span]
      refine ⟨Sum.inl ⟨x, hx_norm⟩, Subtype.ext ?_⟩
      exact quadFDToIdeal_eq_of_mul_eq_span 𝔞 x I hx_span

end UnitGroupAndFD

end NumberField
