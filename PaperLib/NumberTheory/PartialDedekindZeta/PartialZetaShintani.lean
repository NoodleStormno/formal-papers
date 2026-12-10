module

public import PaperLib.NumberTheory.PartialDedekindZeta.ShintaniConeCycle

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import PaperLib.NumberTheory.ZetaValue.ShintaniConeSeries
import PaperLib.NumberTheory.ZetaValue.ShintaniConeZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

/-!
# Shintani Analytic Continuation and Cocycle Evaluation of Partial Dedekind Zeta Values

This module evaluates the partial Dedekind zeta value $\zeta_K(-1, A)$ of an ideal class
$A \in \mathrm{Cl}(\mathcal{O}_K)$ of a real quadratic field $K$ in terms of the weight-$4$
Eisenstein $1$-cocycle `NumberField.weightFourCocycle` evaluated on the fundamental-unit
multiplication matrix `NumberField.unitBasisMatrix` and the ideal-basis quadratic form
`NumberField.idealBasisForm`.

Using the unimodular cone cycle constructed in
`PaperLib.NumberTheory.PartialDedekindZeta.ShintaniConeCycle`, we match the Dirichlet series of
`NumberField.partialDedekindZetaC K A s` with a finite sum of shifted Shintani cone zeta functions
on $\mathrm{Re}(s) > 1$, analytically continue across `PaperLib.NumberTheory.shintaniDomain` to
$s = -1$, and telescope the resulting finite cone sum through
`NumberField.weightFourCocycle_listProdMatE_closed`.

## Main results

- `NumberField.partialDedekindZetaC_neg_one_eq_cocycle`: evaluation of
  `NumberField.partialDedekindZetaC K A (-1)` via `NumberField.weightFourCocycle`.
-/

public section

open scoped nonZeroDivisors NumberField Topology

namespace NumberField

attribute [local instance] Classical.propDecidable

section AnalyticContinuationAndMain

variable {K : Type*} [Field K] [NumberField K]

private lemma quadBasis_cone_eval (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {𝔞 : (Ideal (𝓞 K))⁰} {σ₂ : ℤ} (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    (v : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (hv : IsQuadBasis hK ι σ₂ v) (p q : ℕ) :
    let Q := idealBasisForm K 𝔞 v
    let A : ℝ := (σ₂ : ℝ) * (Q.1 : ℝ)
    let α : ℝ := ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
    let β : ℝ := conjEmb hK ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
    let pt : 𝓞 K := ((p + 1 : ℕ) : ℤ) • ((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
      (q : ℤ) • ((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)
    0 < A ∧ 0 < α ∧ 0 < β ∧
      ((Algebra.norm ℤ pt).natAbs : ℝ) / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) =
        A * ((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α) * (((p + 1 : ℕ) : ℝ) + (q : ℝ) * β)) := by
  dsimp only
  have hN_pos : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast ideal_absNorm_pos 𝔞
  have hA_eq : (σ₂ : ℝ) * ((idealBasisForm K 𝔞 v).1 : ℝ) =
      ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
        ((σ₂ : ℝ) * conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
      (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
    dsimp only [idealBasisForm]
    rw [Rat.cast_div, Rat.cast_natCast, ← emb_mul_conjEmb hK ι]; ring
  have hA_pos : 0 < (σ₂ : ℝ) * ((idealBasisForm K 𝔞 v).1 : ℝ) := by
    rw [hA_eq]; exact div_pos (mul_pos hv.1.1 hv.1.2) hN_pos
  have hα_pos : 0 < ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := div_pos hv.2.1.1 hv.1.1
  have hβ_pos : 0 < conjEmb hK ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    have h := div_pos hv.2.1.2 hv.1.2
    have hσ0 : (σ₂ : ℝ) ≠ 0 := by rcases hσ₂ with rfl | rfl <;> norm_num
    simpa [mul_div_mul_left _ _ hσ0] using h
  refine ⟨hA_pos, hα_pos, hβ_pos, ?_⟩
  set pt : 𝓞 K := ((p + 1 : ℕ) : ℤ) • ((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
    (q : ℤ) • ((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)
  have hpt1 : ι (pt : K) = ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
      (((p + 1 : ℕ) : ℝ) + (q : ℝ) * (ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
        ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K))) := by
    simp only [pt, map_add, zsmul_eq_mul, map_mul, Int.cast_natCast, map_natCast]
    field_simp [hv.1.1.ne']
  have hpt2 : (σ₂ : ℝ) * conjEmb hK ι (pt : K) =
      ((σ₂ : ℝ) * conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) *
      (((p + 1 : ℕ) : ℝ) + (q : ℝ) * (conjEmb hK ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
        conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K))) := by
    have hc0 : conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) ≠ 0 := fun h0 ↦ by
      have := hv.1.2; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
    simp only [pt, map_add, zsmul_eq_mul, map_mul, Int.cast_natCast, map_natCast]
    field_simp [hc0]
  have hnorm_prod : (σ₂ : ℝ) * (Algebra.norm ℤ pt : ℝ) =
      ι (pt : K) * ((σ₂ : ℝ) * conjEmb hK ι (pt : K)) := by
    have hmul := emb_mul_conjEmb hK ι (pt : K)
    rw [← Algebra.coe_norm_int, Rat.cast_intCast] at hmul
    rw [← hmul]; ring
  have hnorm_pos : 0 < (σ₂ : ℝ) * (Algebra.norm ℤ pt : ℝ) := by
    have h1 : 0 < ι (pt : K) := by rw [hpt1]; exact mul_pos hv.1.1 (by positivity)
    have h2 : 0 < (σ₂ : ℝ) * conjEmb hK ι (pt : K) := by
      rw [hpt2]; exact mul_pos hv.1.2 (by positivity)
    rw [hnorm_prod]; exact mul_pos h1 h2
  have habs : ((Algebra.norm ℤ pt).natAbs : ℝ) = (σ₂ : ℝ) * (Algebra.norm ℤ pt : ℝ) := by
    have hcast : ((Algebra.norm ℤ pt).natAbs : ℝ) = |(Algebra.norm ℤ pt : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hcast]
    rcases hσ₂ with rfl | rfl
    · rw [Int.cast_one, one_mul] at hnorm_pos ⊢; exact abs_of_pos hnorm_pos
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hnorm_pos ⊢
      exact abs_of_neg (by linarith)
  rw [habs, hnorm_prod, hpt1, hpt2, hA_eq]
  field_simp [hN_pos.ne']

private lemma shintaniConeZeta_neg_one_quadBasis (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {𝔞 : (Ideal (𝓞 K))⁰} {σ₂ : ℤ} (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    (v : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (hv : IsQuadBasis hK ι σ₂ v) :
    let Q := idealBasisForm K 𝔞 v
    let Qpos : ℚ × ℚ × ℚ := ((σ₂ : ℚ) * Q.1, (σ₂ : ℚ) * Q.2.1, (σ₂ : ℚ) * Q.2.2)
    let α : ℝ := ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
    let β : ℝ := conjEmb hK ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
    ((Qpos.1 : ℚ) : ℂ) * PaperLib.NumberTheory.shintaniConeZeta α β (-1) =
      (shintaniNegOne Qpos : ℂ) := by
  dsimp only
  obtain ⟨hA_pos, hα_pos, hβ_pos, _⟩ := quadBasis_cone_eval hK ι hσ₂ v hv 0 0
  rw [PaperLib.NumberTheory.shintaniConeZeta_neg_one hα_pos hβ_pos]
  set r₀ : K := (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set r₁ : K := (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set α : ℝ := ι r₁ / ι r₀
  set β : ℝ := conjEmb hK ι r₁ / conjEmb hK ι r₀
  set Q := idealBasisForm K 𝔞 v
  set Qpos : ℚ × ℚ × ℚ := ((σ₂ : ℚ) * Q.1, (σ₂ : ℚ) * Q.2.1, (σ₂ : ℚ) * Q.2.2)
  have hN_ne : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ideal_absNorm_pos 𝔞).ne'
  have hσ_ne : (σ₂ : ℝ) ≠ 0 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have h1_ne : ι r₀ ≠ 0 := hv.1.1.ne'
  have h2_ne : conjEmb hK ι r₀ ≠ 0 := fun h0 ↦ by
    have := hv.1.2; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hA_ne : (Qpos.1 : ℝ) ≠ 0 := by
    have : (Qpos.1 : ℝ) = (σ₂ : ℝ) * (Q.1 : ℝ) := by simp [Qpos]
    rw [this]; exact hA_pos.ne'
  have hC_pos : 0 < (Qpos.2.2 : ℝ) := by
    have hC_eq : (Qpos.2.2 : ℝ) = ι r₁ * ((σ₂ : ℝ) * conjEmb hK ι r₁) /
        (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
      simp only [Qpos, Q, idealBasisForm, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div,
        Rat.cast_natCast]
      rw [show (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) = r₁ from rfl,
        ← emb_mul_conjEmb hK ι r₁]
      ring
    rw [hC_eq]
    exact div_pos (mul_pos hv.2.1.1 hv.2.1.2) (by exact_mod_cast ideal_absNorm_pos 𝔞)
  have hC_ne : (Qpos.2.2 : ℝ) ≠ 0 := hC_pos.ne'
  have hsum : α + β = (Qpos.2.1 : ℝ) / (Qpos.1 : ℝ) := by
    have htr : (Algebra.trace ℚ K (r₀ * quadraticTraceConj K r₁) : ℝ) =
        ι r₀ * conjEmb hK ι r₁ + conjEmb hK ι r₀ * ι r₁ := by
      rw [← emb_add_conjEmb hK ι]
      rw [conjEmb_apply hK ι, quadraticTraceConj_mul hK, quadraticTraceConj_involutive hK,
        map_mul, map_mul]
      simp only [← conjEmb_apply hK ι]
    have hnr0 : (Algebra.norm ℚ r₀ : ℝ) = ι r₀ * conjEmb hK ι r₀ :=
      (emb_mul_conjEmb hK ι r₀).symm
    dsimp only [α, β, Qpos, Q, idealBasisForm]
    simp only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_natCast]
    rw [show (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) = r₀ from rfl,
      show (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) = r₁ from rfl, htr, hnr0]
    field_simp [h1_ne, h2_ne, hN_ne, hσ_ne]
    ring
  have hprod : α * β = (Qpos.2.2 : ℝ) / (Qpos.1 : ℝ) := by
    have hnr0 : (Algebra.norm ℚ r₀ : ℝ) = ι r₀ * conjEmb hK ι r₀ :=
      (emb_mul_conjEmb hK ι r₀).symm
    have hnr1 : (Algebra.norm ℚ r₁ : ℝ) = ι r₁ * conjEmb hK ι r₁ :=
      (emb_mul_conjEmb hK ι r₁).symm
    dsimp only [α, β, Qpos, Q, idealBasisForm]
    simp only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_natCast]
    rw [show (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) = r₀ from rfl,
      show (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) = r₁ from rfl, hnr0, hnr1]
    field_simp [h1_ne, h2_ne, hN_ne, hσ_ne]
  have hreal :
      (Qpos.1 : ℝ) * (((α + β) ^ 3 - 6 * (α + β) * α * β) / 1440 +
        ((α + β) ^ 3 - 6 * (α + β) * α * β) / (1440 * α ^ 2 * β ^ 2) + (α + β) / 144) =
      (shintaniNegOne Qpos : ℝ) := by
    rw [show 6 * (α + β) * α * β = 6 * (α + β) * (α * β) by ring,
      show 1440 * α ^ 2 * β ^ 2 = 1440 * (α * β) ^ 2 by ring, hsum, hprod]
    unfold shintaniNegOne
    push_cast
    field_simp [hA_ne, hC_ne]
  have hcast : ((Qpos.1 : ℚ) : ℂ) = ((Qpos.1 : ℝ) : ℂ) := by norm_cast
  have hcast2 : (shintaniNegOne Qpos : ℂ) = ((shintaniNegOne Qpos : ℝ) : ℂ) := by norm_cast
  rw [hcast, ← Complex.ofReal_mul, hreal, hcast2]

/-- General Shintani analytic continuation bridge: given a finite family of positively-oriented
quadrant ideal bases `(σ_i, v_i)` whose cones partition the norm-$n$ ideal fiber of class $A$ for
every $n \ge 1$, the partial Dedekind zeta value at $s = -1$ equals the sum of
`shintaniNegOne` over the family. -/
private lemma partialDedekindZetaC_neg_one_of_cone_partition
    (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (A : ClassGroup (𝓞 K)) (𝔞 : (Ideal (𝓞 K))⁰)
    {ι_idx : Type*} [Fintype ι_idx]
    (σ : ι_idx → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (v : ι_idx → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)))
    (hv : ∀ i, IsQuadBasis hK ι (σ i) (v i))
    (hbij : ∀ n : ℕ, 0 < n →
      Nonempty ({I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧
          Ideal.absNorm (I : Ideal (𝓞 K)) = n} ≃
        {x : ι_idx × (ℕ × ℕ) //
          (Algebra.norm ℤ
            (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
              (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
            n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))})) :
    partialDedekindZetaC K A (-1) =
      ((∑ i : ι_idx,
          let Q := idealBasisForm K 𝔞 (v i)
          shintaniNegOne ((σ i : ℚ) * Q.1, (σ i : ℚ) * Q.2.1, (σ i : ℚ) * Q.2.2) : ℚ) : ℂ) := by
  let Qpos : ι_idx → ℚ × ℚ × ℚ := fun i ↦
    let Q := idealBasisForm K 𝔞 (v i)
    ((σ i : ℚ) * Q.1, (σ i : ℚ) * Q.2.1, (σ i : ℚ) * Q.2.2)
  let α : ι_idx → ℝ := fun i ↦
    ι (((v i 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      ι (((v i 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  let β : ι_idx → ℝ := fun i ↦
    conjEmb hK ι (((v i 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      conjEmb hK ι (((v i 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  let F : ℂ → ℂ := fun s ↦
    ∑ i : ι_idx, (((Qpos i).1 : ℚ) : ℂ) ^ (-s) *
      PaperLib.NumberTheory.shintaniConeZeta (α i) (β i) s
  have hpos : ∀ i : ι_idx, 0 < ((Qpos i).1 : ℝ) ∧ 0 < α i ∧ 0 < β i := fun i ↦ by
    obtain ⟨hA, hα, hβ, _⟩ := quadBasis_cone_eval hK ι (hσ i) (v i) (hv i) 0 0
    exact ⟨by simpa [Qpos] using hA, hα, hβ⟩
  have heq_gt_one : ∀ σr : ℝ, 1 < σr → partialDedekindZetaC K A (σr : ℂ) = F (σr : ℂ) := by
    intro σr hσr
    let coeff : ℕ → ℕ := fun n ↦
      ((TauCeti.normFiber K n).filter (fun I ↦ ClassGroup.mk0 I = A)).card
    have hcoeff_eq : ∀ n : ℕ,
        TauCeti.normCoeff K
            (TauCeti.LFunctions.rayClassCoeff (TauCeti.GlobalNumberFields.Modulus.one K)
              (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A)) n = (coeff n : ℂ) := by
      intro n
      rw [TauCeti.normCoeff_eq_sum_normFiber]
      simp_rw [rayClassCoeff_one_apply]
      rw [Finset.sum_boole]
    have hlhs_series : partialDedekindZetaC K A (σr : ℂ) =
        ((∑' n : ℕ, if n = 0 then (0 : ℝ) else (coeff n : ℝ) * (n : ℝ) ^ (-σr) : ℝ) : ℂ) := by
      rw [partialDedekindZetaC_eq_LSeries A (by simpa using hσr), LSeries, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, hcoeff_eq, Complex.ofReal_mul]
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg,
          div_eq_mul_inv]
        norm_cast
    let term : ι_idx → ℕ → ℕ → ℝ := fun i p q ↦
      ((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α i) * (((p + 1 : ℕ) : ℝ) + (q : ℝ) * β i)) ^ (-σr)
    have hrhs_series : F (σr : ℂ) =
        ((∑ i : ι_idx, ((Qpos i).1 : ℝ) ^ (-σr) * ∑' p : ℕ, ∑' q : ℕ, term i p q : ℝ) : ℂ) := by
      dsimp only [F]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨hA, hα, hβ⟩ := hpos i
      rw [PaperLib.NumberTheory.shintaniConeZeta_eq_tsum_of_real_gt_one hα hβ hσr,
        Complex.ofReal_mul, show (((Qpos i).1 : ℚ) : ℂ) = (((Qpos i).1 : ℝ) : ℂ) by norm_cast,
        Complex.ofReal_cpow hA.le, Complex.ofReal_neg]
    rw [hlhs_series, hrhs_series]
    congr 1
    let lhsTerm : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (coeff n : ℝ) * (n : ℝ) ^ (-σr)
    have hlhs_nn : ∀ n, 0 ≤ lhsTerm n := fun n ↦ by
      dsimp only [lhsTerm]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hlhs_sum : Summable lhsTerm := by
      have hdom : Summable fun n : ℕ ↦
          if n = 0 then (0 : ℝ) else (TauCeti.dedekindZetaCoeff K n : ℝ) * (n : ℝ) ^ (-σr) := by
        have hsumC : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) (σr : ℂ) :=
          (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by simpa using hσr)
        refine hsumC.norm.congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ↓reduceIte, Complex.norm_natCast, Complex.ofReal_re,
            Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      refine Summable.of_nonneg_of_le hlhs_nn (fun n ↦ ?_) hdom
      dsimp only [lhsTerm]
      split_ifs with hn
      · exact le_rfl
      · refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have hle : coeff n ≤ TauCeti.dedekindZetaCoeff K n := by
          dsimp only [coeff]
          rw [← TauCeti.card_normFiber_eq_dedekindZetaCoeff K hn]
          exact Finset.card_filter_le _ _
        exact_mod_cast hle
    let g : (ι_idx × (ℕ × ℕ)) → ℕ := fun x ↦
      (Algebra.norm ℤ
        (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
          (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs /
      Ideal.absNorm (𝔞 : Ideal (𝓞 K))
    have hdiv_exact : ∀ x : ι_idx × (ℕ × ℕ),
        Ideal.absNorm (𝔞 : Ideal (𝓞 K)) ∣
          (Algebra.norm ℤ
            (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
              (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs := by
      intro x
      let pt : (𝔞 : Ideal (𝓞 K)) :=
        ((x.2.1 + 1 : ℕ) : ℤ) • v x.1 0 + (x.2.2 : ℤ) • v x.1 1
      have hle : Ideal.span {(pt : 𝓞 K)} ≤ (𝔞 : Ideal (𝓞 K)) :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr pt.2
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
      have habs : Ideal.absNorm (𝔞 : Ideal (𝓞 K)) * Ideal.absNorm J =
          (Algebra.norm ℤ (pt : 𝓞 K)).natAbs := by
        rw [← map_mul, ← hJ, Ideal.absNorm_span_singleton]
      exact ⟨Ideal.absNorm J, by simpa [pt] using habs.symm⟩
    have hg_pos : ∀ x : ι_idx × (ℕ × ℕ), 0 < g x := by
      intro x
      obtain ⟨hA, hα, hβ, hev⟩ := quadBasis_cone_eval hK ι (hσ x.1) (v x.1) (hv x.1) x.2.1 x.2.2
      have hmul : g x * Ideal.absNorm (𝔞 : Ideal (𝓞 K)) =
          (Algebra.norm ℤ
            (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
              (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs :=
        Nat.div_mul_cancel (hdiv_exact x)
      have hposR : 0 < ((g x : ℕ) : ℝ) := by
        have hNpos : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
          exact_mod_cast ideal_absNorm_pos 𝔞
        have hcast : (g x : ℝ) = ((Algebra.norm ℤ
            (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
              (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs : ℝ) /
            (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
          have hmulR := congrArg (fun m : ℕ ↦ (m : ℝ)) hmul
          rw [Nat.cast_mul] at hmulR
          field_simp [hNpos.ne']; linarith
        rw [hcast, hev]; positivity
      exact_mod_cast hposR
    have hg_rpow : ∀ x : ι_idx × (ℕ × ℕ),
        (g x : ℝ) ^ (-σr) = ((Qpos x.1).1 : ℝ) ^ (-σr) * term x.1 x.2.1 x.2.2 := by
      intro x
      obtain ⟨hA, hα, hβ, hev⟩ := quadBasis_cone_eval hK ι (hσ x.1) (v x.1) (hv x.1) x.2.1 x.2.2
      have hmul : g x * Ideal.absNorm (𝔞 : Ideal (𝓞 K)) =
          (Algebra.norm ℤ
            (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
              (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs :=
        Nat.div_mul_cancel (hdiv_exact x)
      have hNpos : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
        exact_mod_cast ideal_absNorm_pos 𝔞
      have hcast : (g x : ℝ) = ((Algebra.norm ℤ
          (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
            (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs : ℝ) /
          (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
        have hmulR := congrArg (fun m : ℕ ↦ (m : ℝ)) hmul
        rw [Nat.cast_mul] at hmulR
        field_simp [hNpos.ne']; linarith
      rw [hcast, hev, Real.mul_rpow hA.le (by positivity)]
      simp only [Qpos, term, α, β, Rat.cast_mul, Rat.cast_intCast]
    have henn_eq :
        (∑' n : ℕ, ENNReal.ofReal (lhsTerm n)) =
          ∑ i : ι_idx, ENNReal.ofReal (((Qpos i).1 : ℝ) ^ (-σr)) *
            ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term i p q) := by
      have hfib :=
        tsum_fiberwise (fun x : ι_idx × (ℕ × ℕ) ↦ ENNReal.ofReal ((g x : ℝ) ^ (-σr))) g
      have hlhs_fib :
          ∑' n : ℕ, ∑' x : {x : ι_idx × (ℕ × ℕ) // g x = n}, ENNReal.ofReal ((g x.1 : ℝ) ^ (-σr)) =
          ∑' n : ℕ, ENNReal.ofReal (lhsTerm n) := by
        refine tsum_congr fun n ↦ ?_
        by_cases hn : n = 0
        · subst hn
          let _ : IsEmpty {x : ι_idx × (ℕ × ℕ) // g x = 0} := ⟨fun x ↦ (hg_pos x.1).ne' x.2⟩
          simp [lhsTerm]
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          obtain ⟨e₁⟩ := hbij n hn_pos
          let F_n := (TauCeti.normFiber K n).filter (fun I ↦ ClassGroup.mk0 I = A)
          let e₀ : ↑F_n ≃ {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) = n} :=
            { toFun := fun I ↦ ⟨I.1, (Finset.mem_filter.mp I.2).2,
                ((TauCeti.mem_normFiber K).mp (Finset.mem_filter.mp I.2).1)⟩
              invFun := fun I ↦ ⟨I.1, Finset.mem_filter.mpr
                ⟨(TauCeti.mem_normFiber K).mpr I.2.2, I.2.1⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          let e₂ : {x : ι_idx × (ℕ × ℕ) //
              (Algebra.norm ℤ
                (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                  (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
                n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} ≃
              {x : ι_idx × (ℕ × ℕ) // g x = n} :=
            { toFun := fun x ↦ ⟨x.1, by
                dsimp only [g]; rw [x.2, Nat.mul_div_cancel _ (ideal_absNorm_pos 𝔞)]⟩
              invFun := fun ⟨y, hy⟩ ↦ ⟨y, by
                rw [← hy]; exact (Nat.div_mul_cancel (hdiv_exact y)).symm⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          let e := (e₀.trans e₁).trans e₂
          have hconst :
              ∑' x : {x : ι_idx × (ℕ × ℕ) // g x = n}, ENNReal.ofReal ((g x.1 : ℝ) ^ (-σr)) =
              ∑' _ : ↑F_n, ENNReal.ofReal ((n : ℝ) ^ (-σr)) := by
            rw [← e.tsum_eq]; exact tsum_congr fun y ↦ by rw [(e y).2]
          rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            nsmul_eq_mul]
          simp only [lhsTerm, hn, ↓reduceIte, coeff, F_n]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      have hrhs_fib :
          ∑' x : ι_idx × (ℕ × ℕ), ENNReal.ofReal ((g x : ℝ) ^ (-σr)) =
          ∑ i : ι_idx, ENNReal.ofReal (((Qpos i).1 : ℝ) ^ (-σr)) *
            ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term i p q) := by
        rw [tsum_prod', tsum_fintype]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tsum_prod', ← ENNReal.tsum_mul_left]
        refine tsum_congr fun p ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun q ↦ ?_
        rw [hg_rpow (i, (p, q)), ENNReal.ofReal_mul (Real.rpow_nonneg (hpos i).1.le _)]
      exact hlhs_fib.symm.trans (hfib.trans hrhs_fib)
    have hlhs_enn :
        ENNReal.ofReal (∑' n : ℕ, lhsTerm n) = ∑' n : ℕ, ENNReal.ofReal (lhsTerm n) :=
      ENNReal.ofReal_tsum_of_nonneg hlhs_nn hlhs_sum
    have hrhs_ne_top :
        ∑ i : ι_idx, ENNReal.ofReal (((Qpos i).1 : ℝ) ^ (-σr)) *
          ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term i p q) ≠ ⊤ := by
      rw [← henn_eq, ← hlhs_enn]; exact ENNReal.ofReal_ne_top
    have hterm_nn : ∀ i p q, 0 ≤ term i p q := fun i p q ↦ by
      obtain ⟨_, hα, hβ⟩ := hpos i; exact Real.rpow_nonneg (by positivity) _
    have hrhs_enn :
        ENNReal.ofReal (∑ i : ι_idx, ((Qpos i).1 : ℝ) ^ (-σr) * ∑' p : ℕ, ∑' q : ℕ, term i p q) =
        ∑ i : ι_idx, ENNReal.ofReal (((Qpos i).1 : ℝ) ^ (-σr)) *
          ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term i p q) := by
      have hi_ne_top : ∀ i : ι_idx, ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term i p q) ≠ ⊤ :=
        fun i htop ↦ by
          have hmul_ne := ne_top_of_le_ne_top hrhs_ne_top
            (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
          have hA_pos : (0 : ℝ) < ((Qpos i).1 : ℝ) ^ (-σr) := Real.rpow_pos_of_pos (hpos i).1 _
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA_pos).ne'] at hmul_ne
          exact hmul_ne rfl
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
        mul_nonneg (Real.rpow_nonneg (hpos i).1.le _)
          (tsum_nonneg fun p ↦ tsum_nonneg fun q ↦ hterm_nn i p q))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hpos i).1.le _)]
      congr 1
      have hq_enn : ∀ p : ℕ,
          ENNReal.ofReal (∑' q : ℕ, term i p q) = ∑' q : ℕ, ENNReal.ofReal (term i p q) :=
        fun p ↦ by
          have hp_ne : ∑' q : ℕ, ENNReal.ofReal (term i p q) ≠ ⊤ :=
            ne_top_of_le_ne_top (hi_ne_top i)
              (le_tsum (fun p' ↦ ∑' q : ℕ, ENNReal.ofReal (term i p' q)) p)
          have hsum_q : Summable (term i p) :=
            (ENNReal.summable_toReal hp_ne).congr fun q ↦ ENNReal.toReal_ofReal (hterm_nn i p q)
          exact ENNReal.ofReal_tsum_of_nonneg (hterm_nn i p) hsum_q
      have hp_ne2 : ∑' p : ℕ, ENNReal.ofReal (∑' q : ℕ, term i p q) ≠ ⊤ := by
        simpa only [hq_enn] using hi_ne_top i
      have hsum_p : Summable fun p : ℕ ↦ ∑' q : ℕ, term i p q :=
        (ENNReal.summable_toReal hp_ne2).congr fun p ↦
          ENNReal.toReal_ofReal (tsum_nonneg fun q ↦ hterm_nn i p q)
      rw [ENNReal.ofReal_tsum_of_nonneg (fun p ↦ tsum_nonneg fun q ↦ hterm_nn i p q) hsum_p]
      exact tsum_congr hq_enn
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hlhs_nn) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (hpos i).1.le _)
        (tsum_nonneg fun p ↦ tsum_nonneg fun q ↦ hterm_nn i p q))).mp
      (hlhs_enn.trans (henn_eq.trans hrhs_enn.symm))
  let Ω : Set ℂ := {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)}
  have hζ_an : AnalyticOnNhd ℂ (partialDedekindZetaC K A) Ω :=
    (analyticOnNhd_partialDedekindZetaC_compl_one A).mono fun _ hs ↦ hs.2.1
  have hF_an : AnalyticOnNhd ℂ F Ω := by
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun i _ ↦ ?_
    obtain ⟨hA, hα, hβ⟩ := hpos i
    have hAC : (((Qpos i).1 : ℚ) : ℂ) ≠ 0 := by
      have hR : ((Qpos i).1 : ℝ) ≠ 0 := hA.ne'
      intro h0
      have : ((Qpos i).1 : ℚ) = 0 := by exact_mod_cast h0
      simp [this] at hR
    have hpow_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ (((Qpos i).1 : ℚ) : ℂ) ^ (-s)) Ω := by
      have heq : (fun s : ℂ ↦ (((Qpos i).1 : ℚ) : ℂ) ^ (-s)) =
          fun s : ℂ ↦ Complex.exp (Complex.log (((Qpos i).1 : ℚ) : ℂ) * (-s)) := by
        ext s; exact Complex.cpow_def_of_ne_zero hAC (-s)
      rw [heq]; intro s _; exact (analyticAt_const.mul analyticAt_id.neg).cexp
    exact hpow_an.mul (PaperLib.NumberTheory.analyticOnNhd_shintaniConeZeta hα hβ)
  have hfreq : ∃ᶠ z in nhdsWithin (2 : ℂ) {(2 : ℂ)}ᶜ, partialDedekindZetaC K A z = F z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let σr : ℝ := 2 + δ / 2
    have hmem : (σr : ℂ) ∈ U := hball ⟨by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : (σr : ℂ) - 2 = ((δ / 2 : ℝ) : ℂ) := by push_cast [σr]; ring
      rw [hsub, Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ δ / 2)]
      linarith, fun h ↦ by
      have := congrArg Complex.re h; simp [σr] at this; linarith⟩
    exact ⟨(σr : ℂ), hmem, heq_gt_one σr (by dsimp only [σr]; linarith)⟩
  have heq_neg1 : partialDedekindZetaC K A (-1) = F (-1) :=
    hζ_an.eqOn_of_preconnected_of_frequently_eq hF_an
      PaperLib.NumberTheory.isPreconnected_shintaniDomain
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ hfreq
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [heq_neg1]
  dsimp only [F]
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_neg, Complex.cpow_one]
  exact shintaniConeZeta_neg_one_quadBasis hK ι (hσ i) (v i) (hv i)

private lemma sum_shintaniNegOne_cycle (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ}
    (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)))
    {σ₂ : ℤ} (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    {P₀ : Matrix (Fin 2) (Fin 2) ℤ} (hP₀ : IsGL2 P₀) {ns : List ℤ}
    (hns_pos : 0 < ns.length)
    (hquad : ∀ k : ℕ, k < ns.length →
      IsQuadBasis hK ι σ₂
        (basisTransform (basisTransform b P₀ hP₀) (invGL2 (listProdMatE (ns.take k)))
          (isGL2_invGL2 (isGL2_listProdMatE (ns.take k)))))
    (hclose : unitBasisMatrix (basisTransform b P₀ hP₀) ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) =
      listProdMatE ns) :
    let w := basisTransform b P₀ hP₀
    let bAt : Fin ns.length → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun i ↦
      basisTransform w (invGL2 (listProdMatE (ns.take i.1)))
        (isGL2_invGL2 (isGL2_listProdMatE (ns.take i.1)))
    let sgnδ : ℚ := if 0 < ι (quadraticBasisDelta K b) then 1 else -1
    (∑ i : Fin ns.length,
        let Q := idealBasisForm K 𝔞 (bAt i)
        shintaniNegOne ((σ₂ : ℚ) * Q.1, (σ₂ : ℚ) * Q.2.1, (σ₂ : ℚ) * Q.2.2)) =
      -(1 / 120 : ℚ) * sgnδ *
        weightFourCocycle (unitBasisMatrix b ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K))
          (idealBasisForm K 𝔞 b) := by
  dsimp only
  let w := basisTransform b P₀ hP₀
  let bAt : ℕ → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun k ↦
    basisTransform w (invGL2 (listProdMatE (ns.take k)))
      (isGL2_invGL2 (isGL2_listProdMatE (ns.take k)))
  let Q₀_raw := idealBasisForm K 𝔞 w
  let Q₀ : ℚ × ℚ × ℚ := ((σ₂ : ℚ) * Q₀_raw.1, (σ₂ : ℚ) * Q₀_raw.2.1, (σ₂ : ℚ) * Q₀_raw.2.2)
  have hQ₀_fix : quadFormAct (listProdMatE ns) Q₀ = Q₀ := by
    rw [← hclose]
    have heig := quadFormAct_unitBasisMatrix hK 𝔞 w (posFundUnit ε)
    rw [norm_posFundUnit, Int.cast_one] at heig
    dsimp only [Q₀, Q₀_raw]
    rw [quadFormAct_smul, heig]
    simp
  have hdrop_eq : ∀ k : ℕ, k ≤ ns.length →
      let Qk := idealBasisForm K 𝔞 (bAt k)
      ((σ₂ : ℚ) * Qk.1, (σ₂ : ℚ) * Qk.2.1, (σ₂ : ℚ) * Qk.2.2) =
        quadFormAct (listProdMatE (ns.drop k)) Q₀ := by
    intro k hk
    have hsplit : listProdMatE ns = listProdMatE (ns.take k) * listProdMatE (ns.drop k) := by
      have : ns = ns.take k ++ ns.drop k := (List.take_append_drop k ns).symm
      conv_lhs => rw [this]
      exact listProdMatE_append (ns.take k) (ns.drop k)
    have hinv_drop : invGL2 (listProdMatE (ns.take k)) * listProdMatE ns =
        listProdMatE (ns.drop k) := by
      rw [hsplit, ← Matrix.mul_assoc, invGL2_mul (isGL2_listProdMatE _), Matrix.one_mul]
    dsimp only [bAt, Q₀, Q₀_raw]
    rw [idealBasisForm_basisTransform hK 𝔞 w, ← quadFormAct_smul]
    calc quadFormAct (invGL2 (listProdMatE (ns.take k))) Q₀
        = quadFormAct (invGL2 (listProdMatE (ns.take k))) (quadFormAct (listProdMatE ns) Q₀) := by
          rw [hQ₀_fix]
      _ = quadFormAct (listProdMatE (ns.drop k)) Q₀ := by
          rw [← quadFormAct_mul, hinv_drop]
  have hAC : ∀ k : ℕ, k ≤ ns.length →
      let Qk := quadFormAct (listProdMatE (ns.drop k)) Q₀
      Qk.1 ≠ 0 ∧ Qk.2.2 ≠ 0 := by
    intro k hk
    by_cases hlt : k < ns.length
    · rw [← hdrop_eq k hk]
      have hA_pos := (quadBasis_cone_eval hK ι hσ₂ (bAt k) (hquad k hlt) 0 0).1
      have hC_pos : 0 < (σ₂ : ℝ) * ((idealBasisForm K 𝔞 (bAt k)).2.2 : ℝ) := by
        have hv := hquad k hlt
        have hC_eq : (σ₂ : ℝ) * ((idealBasisForm K 𝔞 (bAt k)).2.2 : ℝ) =
            ι (((bAt k 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
              ((σ₂ : ℝ) * conjEmb hK ι (((bAt k 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
            (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
          dsimp only [idealBasisForm]
          rw [Rat.cast_div, Rat.cast_natCast, ← emb_mul_conjEmb hK ι]; ring
        rw [hC_eq]
        exact div_pos (mul_pos hv.2.1.1 hv.2.1.2) (by exact_mod_cast ideal_absNorm_pos 𝔞)
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · have : ((σ₂ : ℚ) * (idealBasisForm K 𝔞 (bAt k)).1 : ℝ) = 0 := by exact_mod_cast h0
        push_cast at this; linarith
      · have : ((σ₂ : ℚ) * (idealBasisForm K 𝔞 (bAt k)).2.2 : ℝ) = 0 := by exact_mod_cast h0
        push_cast at this; linarith
    · have hk_eq : k = ns.length := by omega
      subst hk_eq
      have h0 : quadFormAct (listProdMatE (ns.drop ns.length)) Q₀ = Q₀ := by
        simp [listProdMatE, quadFormAct_one]
      rw [h0]
      have hdrop0 := hdrop_eq 0 (Nat.zero_le _)
      simp only [List.drop_zero, hQ₀_fix] at hdrop0
      rw [← hdrop0]
      have hA_pos := (quadBasis_cone_eval hK ι hσ₂ (bAt 0) (hquad 0 hns_pos) 0 0).1
      have hC_pos : 0 < (σ₂ : ℝ) * ((idealBasisForm K 𝔞 (bAt 0)).2.2 : ℝ) := by
        have hv := hquad 0 hns_pos
        have hC_eq : (σ₂ : ℝ) * ((idealBasisForm K 𝔞 (bAt 0)).2.2 : ℝ) =
            ι (((bAt 0 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
              ((σ₂ : ℝ) * conjEmb hK ι (((bAt 0 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
            (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
          dsimp only [idealBasisForm]
          rw [Rat.cast_div, Rat.cast_natCast, ← emb_mul_conjEmb hK ι]; ring
        rw [hC_eq]
        exact div_pos (mul_pos hv.2.1.1 hv.2.1.2) (by exact_mod_cast ideal_absNorm_pos 𝔞)
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · have : ((σ₂ : ℚ) * (idealBasisForm K 𝔞 (bAt 0)).1 : ℝ) = 0 := by exact_mod_cast h0
        push_cast at this; linarith
      · have : ((σ₂ : ℚ) * (idealBasisForm K 𝔞 (bAt 0)).2.2 : ℝ) = 0 := by exact_mod_cast h0
        push_cast at this; linarith
  have htel := weightFourCocycle_listProdMatE_closed ns Q₀ hQ₀_fix hAC
  have hsum_eq :
      (∑ i : Fin ns.length,
          let Q := idealBasisForm K 𝔞 (bAt i.1)
          shintaniNegOne ((σ₂ : ℚ) * Q.1, (σ₂ : ℚ) * Q.2.1, (σ₂ : ℚ) * Q.2.2)) =
      ((List.finRange ns.length).map fun i ↦
          shintaniNegOne (quadFormAct (listProdMatE (ns.drop (i.1 + 1))) Q₀)).sum := by
    rw [← Fin.sum_univ_def]
    let e : Fin ns.length ≃ Fin ns.length :=
      { toFun := fun i ↦ if h : i.1 + 1 < ns.length then ⟨i.1 + 1, h⟩ else ⟨0, hns_pos⟩
        invFun := fun i ↦ if h : i.1 = 0 then ⟨ns.length - 1, Nat.sub_lt hns_pos Nat.one_pos⟩
          else ⟨i.1 - 1, by omega⟩
        left_inv := fun ⟨i, hi⟩ ↦ by
          apply Fin.ext; dsimp only
          by_cases h : i + 1 < ns.length
          · simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel]
          · simp only [h, ↓reduceDIte]; omega
        right_inv := fun ⟨i, hi⟩ ↦ by
          apply Fin.ext; dsimp only
          by_cases h : i = 0
          · simp only [h, ↓reduceDIte]
            have hnot : ¬ (ns.length - 1 + 1 < ns.length) := by omega
            simp [hnot]
          · simp only [h, ↓reduceDIte]
            have hlt : i - 1 + 1 < ns.length := by omega
            simp only [hlt, ↓reduceDIte]; omega }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk]
    by_cases h : i + 1 < ns.length
    · simp only [h, ↓reduceDIte]
      rw [hdrop_eq (i + 1) h.le]
    · simp only [h, ↓reduceDIte]
      have hi_eq : i + 1 = ns.length := by omega
      rw [hi_eq, List.drop_length, show listProdMatE [] = 1 by rfl, quadFormAct_one]
      have h0 := hdrop_eq 0 (Nat.zero_le _)
      simp only [List.drop_zero, hQ₀_fix] at h0
      rw [h0]
  have hcoc : weightFourCocycle (listProdMatE ns) Q₀ =
      (if 0 < ι (quadraticBasisDelta K b) then (1 : ℚ) else -1) *
        weightFourCocycle (unitBasisMatrix b ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K))
          (idealBasisForm K 𝔞 b) := by
    have hM_conj : listProdMatE ns =
        P₀ * unitBasisMatrix b ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) * invGL2 P₀ := by
      rw [← hclose, unitBasisMatrix_basisTransform]
    have hQ₀_act : Q₀ = ((σ₂ : ℚ) * (quadFormAct P₀ (idealBasisForm K 𝔞 b)).1,
        (σ₂ : ℚ) * (quadFormAct P₀ (idealBasisForm K 𝔞 b)).2.1,
        (σ₂ : ℚ) * (quadFormAct P₀ (idealBasisForm K 𝔞 b)).2.2) := by
      dsimp only [Q₀, Q₀_raw, w]
      rw [idealBasisForm_basisTransform hK 𝔞 b P₀ hP₀]
    have hM_gl2 : IsGL2 (unitBasisMatrix b ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K)) := by
      rw [IsGL2, det_unitBasisMatrix_eq_norm, norm_posFundUnit]; exact Or.inl rfl
    have heig : quadFormAct (unitBasisMatrix b ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K))
        (idealBasisForm K 𝔞 b) =
        ((unitBasisMatrix b ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K)).det * (idealBasisForm K 𝔞 b).1,
         (unitBasisMatrix b ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K)).det * (idealBasisForm K 𝔞 b).2.1,
         (unitBasisMatrix b ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K)).det *
           (idealBasisForm K 𝔞 b).2.2) := by
      rw [det_unitBasisMatrix_eq_norm]
      exact quadFormAct_unitBasisMatrix hK 𝔞 b (posFundUnit ε)
    rw [hM_conj, hQ₀_act, weightFourCocycle_smul,
      weightFourCocycle_conj_of_eigen hM_gl2 hP₀ heig]
    have hP₀_sgn : (σ₂ : ℚ) * (P₀.det : ℚ) =
        if 0 < ι (quadraticBasisDelta K b) then 1 else -1 := by
      have hδw := (hquad 0 hns_pos).2.2
      rw [basisTransform_take_zero (basisTransform b P₀ hP₀) ns, quadraticBasisDelta_basisTransform,
        map_mul, map_intCast] at hδw
      rcases hσ₂ with rfl | rfl <;> rcases hP₀ with hdet | hdet <;>
        split_ifs with hpos <;> simp only [hdet, Int.cast_one, Int.cast_neg] at hδw ⊢ <;>
        first
        | (norm_num; done)
        | (exfalso; nlinarith)
    rw [← mul_assoc, hP₀_sgn]
  rw [hsum_eq]
  linarith [htel, hcoc]

/-- **Partial Dedekind zeta evaluation via the weight-$4$ Eisenstein $1$-cocycle**: for every real
quadratic field $K$, real embedding $\iota : K \hookrightarrow \mathbb{R}$, fundamental unit
$\varepsilon$ with $\iota(\varepsilon) > 1$, ideal class $A \in \mathrm{Cl}(\mathcal{O}_K)$,
nonzero integral ideal $\mathfrak{a} \in A^{-1}$, and ordered $\mathbb{Z}$-basis $b$ of
$\mathfrak{a}$,
$$\zeta_K(-1, A) = -\frac{\mathrm{sign}(\iota(\delta(b)))}{60\,N(\varepsilon)}
  \,\psi_{\mathrm{GL}_2}\bigl(M_\varepsilon(b),\, Q_b\bigr).$$ -/
theorem partialDedekindZetaC_neg_one_eq_cocycle
    (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K))
    (A : ClassGroup (𝓞 K)) (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    let sgnδ : ℚ := if 0 < ι (quadraticBasisDelta K b) then 1 else -1
    partialDedekindZetaC K A (-1) =
      ((-(1 / (60 * (Algebra.norm ℤ (ε : 𝓞 K) : ℚ))) * sgnδ *
        weightFourCocycle (unitBasisMatrix b (ε : 𝓞 K)) (idealBasisForm K 𝔞 b) : ℚ) : ℂ) := by
  dsimp only
  rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with hNε | hNε
  · obtain ⟨P₁, hP₁, ns₁, hns₁_pos, hquad₁, hclose₁⟩ :=
      exists_quadConeCycle hK ι hε_pos 𝔞 b (σ₂ := 1) (Or.inl rfl)
    obtain ⟨P₂, hP₂, ns₂, hns₂_pos, hquad₂, hclose₂⟩ :=
      exists_quadConeCycle hK ι hε_pos 𝔞 b (σ₂ := -1) (Or.inr rfl)
    let w₁ := basisTransform b P₁ hP₁
    let w₂ := basisTransform b P₂ hP₂
    let bAt₁ : Fin ns₁.length → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun i ↦
      basisTransform w₁ (invGL2 (listProdMatE (ns₁.take i.1)))
        (isGL2_invGL2 (isGL2_listProdMatE (ns₁.take i.1)))
    let bAt₂ : Fin ns₂.length → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun i ↦
      basisTransform w₂ (invGL2 (listProdMatE (ns₂.take i.1)))
        (isGL2_invGL2 (isGL2_listProdMatE (ns₂.take i.1)))
    let idx := Fin ns₁.length ⊕ Fin ns₂.length
    let σ : idx → ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    let v : idx → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := Sum.elim bAt₁ bAt₂
    have hσ : ∀ i : idx, σ i = 1 ∨ σ i = -1 := fun i ↦ by cases i <;> simp [σ]
    have hv : ∀ i : idx, IsQuadBasis hK ι (σ i) (v i) := fun i ↦ by
      cases i with
      | inl i => exact hquad₁ i.1 i.2
      | inr i => exact hquad₂ i.1 i.2
    have hw₁_quad : inQuad hK ι 1 (((w₁ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
      have h0 := hquad₁ 0 hns₁_pos
      rw [basisTransform_take_zero w₁ ns₁] at h0; exact h0.1
    have hw₂_quad : inQuad hK ι (-1) (((w₂ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
      have h0 := hquad₂ 0 hns₂_pos
      rw [basisTransform_take_zero w₂ ns₂] at h0; exact h0.1
    have hpart := partialDedekindZetaC_neg_one_of_cone_partition hK ι A 𝔞 σ hσ v hv (fun n _ ↦ by
      let eI := idealFiberEquivPosNorm hK ι hε hε_pos hNε h𝔞 hw₁_quad hw₂_quad n
      let e₁ := quadFDEquivCones hK ι b hP₁ hns₁_pos hquad₁ hclose₁
      let e₂ := quadFDEquivCones hK ι b hP₂ hns₂_pos hquad₂ hclose₂
      refine ⟨eI.trans ?_⟩
      have he₁_coe : ∀ ipq : Fin ns₁.length × (ℕ × ℕ),
          ((e₁ ipq).1 : 𝓞 K) =
            ((ipq.2.1 + 1 : ℕ) : ℤ) • ((bAt₁ ipq.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
              (ipq.2.2 : ℤ) • ((bAt₁ ipq.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := fun ipq ↦
        quadFDEquivCones_apply hK ι b hP₁ hns₁_pos hquad₁ hclose₁ ipq
      have he₂_coe : ∀ ipq : Fin ns₂.length × (ℕ × ℕ),
          ((e₂ ipq).1 : 𝓞 K) =
            ((ipq.2.1 + 1 : ℕ) : ℤ) • ((bAt₂ ipq.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
              (ipq.2.2 : ℤ) • ((bAt₂ ipq.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := fun ipq ↦
        quadFDEquivCones_apply hK ι b hP₂ hns₂_pos hquad₂ hclose₂ ipq
      let eS₁ :
          {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 (w₁ 0) //
            (Algebra.norm ℤ ((x.1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
              n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} ≃
          {x : Fin ns₁.length × (ℕ × ℕ) //
            (Algebra.norm ℤ
              (((x.2.1 + 1 : ℕ) : ℤ) • ((bAt₁ x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                (x.2.2 : ℤ) • ((bAt₁ x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
              n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} :=
        Equiv.subtypeEquiv e₁.symm fun x ↦ by
          have h := he₁_coe (e₁.symm x)
          rw [e₁.apply_symm_apply] at h
          rw [h]
      let eS₂ :
          {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) (-1) (w₂ 0) //
            (Algebra.norm ℤ ((x.1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
              n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} ≃
          {x : Fin ns₂.length × (ℕ × ℕ) //
            (Algebra.norm ℤ
              (((x.2.1 + 1 : ℕ) : ℤ) • ((bAt₂ x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                (x.2.2 : ℤ) • ((bAt₂ x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
              n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} :=
        Equiv.subtypeEquiv e₂.symm fun x ↦ by
          have h := he₂_coe (e₂.symm x)
          rw [e₂.apply_symm_apply] at h
          rw [h]
      let eSum :
          ({x : Fin ns₁.length × (ℕ × ℕ) //
              (Algebra.norm ℤ
                (((x.2.1 + 1 : ℕ) : ℤ) • ((bAt₁ x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                  (x.2.2 : ℤ) • ((bAt₁ x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
                n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} ⊕
            {x : Fin ns₂.length × (ℕ × ℕ) //
              (Algebra.norm ℤ
                (((x.2.1 + 1 : ℕ) : ℤ) • ((bAt₂ x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                  (x.2.2 : ℤ) • ((bAt₂ x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
                n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))}) ≃
          {x : idx × (ℕ × ℕ) //
            (Algebra.norm ℤ
              (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
              n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} :=
        { toFun := Sum.elim (fun x ↦ ⟨(Sum.inl x.1.1, x.1.2), x.2⟩)
            (fun x ↦ ⟨(Sum.inr x.1.1, x.1.2), x.2⟩)
          invFun := fun ⟨⟨s, pq⟩, hx⟩ ↦ match s, hx with
            | Sum.inl i, hx => Sum.inl ⟨(i, pq), hx⟩
            | Sum.inr i, hx => Sum.inr ⟨(i, pq), hx⟩
          left_inv := fun s ↦ by cases s <;> rfl
          right_inv := fun ⟨⟨s, pq⟩, hx⟩ ↦ by cases s <;> rfl }
      exact (Equiv.sumCongr eS₁ eS₂).trans eSum)
    rw [hpart, Fintype.sum_sum_type]
    have hsum₁ := sum_shintaniNegOne_cycle hK ι 𝔞 b (Or.inl rfl) hP₁ hns₁_pos hquad₁ hclose₁
    have hsum₂ := sum_shintaniNegOne_cycle hK ι 𝔞 b (Or.inr rfl) hP₂ hns₂_pos hquad₂ hclose₂
    have hpos_eq : posFundUnit ε = ε := by simp [posFundUnit, hNε]
    simp only [σ, v, Sum.elim_inl, Sum.elim_inr, hpos_eq] at hsum₁ hsum₂ ⊢
    rw [hsum₁, hsum₂, hNε]
    congr 1; split_ifs <;> ring
  · obtain ⟨P₁, hP₁, ns₁, hns₁_pos, hquad₁, hclose₁⟩ :=
      exists_quadConeCycle hK ι hε_pos 𝔞 b (σ₂ := 1) (Or.inl rfl)
    let w₁ := basisTransform b P₁ hP₁
    let bAt₁ : Fin ns₁.length → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun i ↦
      basisTransform w₁ (invGL2 (listProdMatE (ns₁.take i.1)))
        (isGL2_invGL2 (isGL2_listProdMatE (ns₁.take i.1)))
    have hw₁_quad : inQuad hK ι 1 (((w₁ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
      have h0 := hquad₁ 0 hns₁_pos
      rw [basisTransform_take_zero w₁ ns₁] at h0; exact h0.1
    have hpart := partialDedekindZetaC_neg_one_of_cone_partition hK ι A 𝔞
      (fun _ : Fin ns₁.length ↦ (1 : ℤ)) (fun _ ↦ Or.inl rfl) bAt₁
      (fun i ↦ hquad₁ i.1 i.2) (fun n _ ↦ by
        let eI := idealFiberEquivNegNorm hK ι hε hε_pos hNε h𝔞 hw₁_quad n
        let e₁ := quadFDEquivCones hK ι b hP₁ hns₁_pos hquad₁ hclose₁
        exact ⟨eI.trans (Equiv.subtypeEquiv e₁.symm fun x ↦ by
          have h := quadFDEquivCones_apply hK ι b hP₁ hns₁_pos hquad₁ hclose₁ (e₁.symm x)
          rw [e₁.apply_symm_apply] at h
          rw [h])⟩)
    rw [hpart]
    have hsum₁ := sum_shintaniNegOne_cycle hK ι 𝔞 b (Or.inl rfl) hP₁ hns₁_pos hquad₁ hclose₁
    have hpos_eq : posFundUnit ε = ε * ε := by simp [posFundUnit, hNε]
    rw [hpos_eq, Units.val_mul, unitBasisMatrix_mul] at hsum₁
    have hdetM : (unitBasisMatrix b (ε : 𝓞 K)).det = -1 := by
      rw [det_unitBasisMatrix_eq_norm, hNε]
    have heig := quadFormAct_unitBasisMatrix hK 𝔞 b ε
    rw [hNε] at heig
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at heig
    rw [weightFourCocycle_sq_of_det_neg_one hdetM heig] at hsum₁
    rw [hsum₁, hNε]
    congr 1; split_ifs <;> ring

end AnalyticContinuationAndMain

end NumberField
