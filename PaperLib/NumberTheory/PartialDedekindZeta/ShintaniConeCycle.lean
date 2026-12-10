module

public import PaperLib.NumberTheory.PartialDedekindZeta.QuadraticFundamentalDomain

import Mathlib.Data.Int.GCD

/-!
# Unimodular Shintani Cone Cycles in Real Quadratic Sign Quadrants

This module constructs, for every real quadratic field $K$, real embedding
$\iota : K \hookrightarrow \mathbb{R}$, fundamental unit $\varepsilon$ with
$\iota(\varepsilon) > 1$, nonzero integral ideal $\mathfrak{a} \subseteq \mathcal{O}_K$, and
sign quadrant $\sigma_2 \in \{1, -1\}$, a finite closed cycle of positively-oriented unimodular
$\mathbb{Z}$-bases of $\mathfrak{a}$ partitioning the slope fundamental domain `NumberField.quadFD`
into half-open two-dimensional Shintani cones.

Rather than invoking reduced-form continued-fraction periodicity, the cycle is produced directly by
a terminating Euclidean subdivision on coprime integer coordinates.

## Main definitions

- `NumberField.IsQuadBasis`: predicate for a positively-oriented $\mathbb{Z}$-basis of an ideal
  lying inside sign quadrant $\sigma_2$.
- `NumberField.coneSectorEquiv`: bijection between $\mathbb{N} \times \mathbb{N}$ and the half-open
  cone $\{ \alpha \in \mathfrak{a} \cap Q_{\sigma_2} : s(v_0) \le s(\alpha) < s(v_1) \}$.
- `NumberField.quadFDEquivCones`: bijection partitioning `NumberField.quadFD` into the $L$
  half-open unimodular cones of a closed cycle.

## Main results

- `NumberField.exists_quadConeCycle`: existence of an initial basis transform $P_0 \in
  \mathrm{GL}_2(\mathbb{Z})$ and a nonempty step list `ns : List ℤ` closing the fundamental-unit
  multiplication matrix $M_{\varepsilon_+}(P_0 \cdot b) = \prod_i E_{n_i}$.
-/

public section

open scoped nonZeroDivisors NumberField

namespace NumberField

attribute [local instance] Classical.propDecidable

section Helpers

lemma det_listProdMatE (ns : List ℤ) : (listProdMatE ns).det = 1 := by
  induction ns with
  | nil => exact Matrix.det_one
  | cons a l ih =>
    have h : listProdMatE (a :: l) = matE a * listProdMatE l := rfl
    rw [h, Matrix.det_mul, det_matE, ih, one_mul]

lemma listProdMatE_append (l₁ l₂ : List ℤ) :
    listProdMatE (l₁ ++ l₂) = listProdMatE l₁ * listProdMatE l₂ := by
  simp [listProdMatE]

lemma invGL2_matE (n : ℤ) : invGL2 (matE n) = ![![0, 1], ![-1, n]] := by
  rw [invGL2, det_matE]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matE]

lemma invGL2_listProdMatE_nil : invGL2 (listProdMatE []) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [listProdMatE, invGL2]

lemma basisTransform_take_zero {K : Type*} [Field K] {𝔞 : Ideal (𝓞 K)}
    (w : Module.Basis (Fin 2) ℤ 𝔞) (ns : List ℤ) :
    basisTransform w (invGL2 (listProdMatE (ns.take 0)))
      (isGL2_invGL2 (isGL2_listProdMatE (ns.take 0))) = w := by
  have h1 : invGL2 (listProdMatE (ns.take 0)) = 1 := invGL2_listProdMatE_nil
  have htr : basisTransform w (invGL2 (listProdMatE (ns.take 0)))
      (isGL2_invGL2 (isGL2_listProdMatE (ns.take 0))) =
      basisTransform w 1 isGL2_one := by
    congr 1
  rw [htr, basisTransform_one]

end Helpers

section ConeSubdivision

variable {K : Type*} [Field K] [NumberField K]

/-- Predicate for a positively-oriented $\mathbb{Z}$-basis $v = (v_0, v_1)$ of an ideal
$\mathfrak{a}$ lying in quadrant $\sigma_2$. -/
@[expose] def IsQuadBasis (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (σ₂ : ℤ)
    {𝔞 : Ideal (𝓞 K)} (v : Module.Basis (Fin 2) ℤ 𝔞) : Prop :=
  inQuad hK ι σ₂ (((v 0 : 𝔞) : 𝓞 K) : K) ∧
    inQuad hK ι σ₂ (((v 1 : 𝔞) : 𝓞 K) : K) ∧
    0 < (σ₂ : ℝ) * ι (quadraticBasisDelta K v)

private lemma isQuadBasis_delta_eq (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (σ₂ : ℤ) {𝔞 : Ideal (𝓞 K)} (v : Module.Basis (Fin 2) ℤ 𝔞) :
    (σ₂ : ℝ) * ι (quadraticBasisDelta K v) =
      ι (((v 0 : 𝔞) : 𝓞 K) : K) * ((σ₂ : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) -
        ((σ₂ : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) * ι (((v 1 : 𝔞) : 𝓞 K) : K) := by
  rw [quadraticBasisDelta_def, map_sub, map_mul, map_mul]
  simp only [← conjEmb_apply hK ι]
  ring

lemma quadSlope_lt_of_isQuadBasis {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {σ₂ : ℤ} {𝔞 : Ideal (𝓞 K)} {v : Module.Basis (Fin 2) ℤ 𝔞}
    (hv : IsQuadBasis hK ι σ₂ v) :
    quadSlope hK ι σ₂ (((v 0 : 𝔞) : 𝓞 K) : K) <
      quadSlope hK ι σ₂ (((v 1 : 𝔞) : 𝓞 K) : K) := by
  have h1 := hv.1.1; have h2 := hv.2.1.1; have hδ := hv.2.2
  rw [isQuadBasis_delta_eq hK ι σ₂ v] at hδ
  unfold quadSlope
  rw [div_lt_div_iff₀ h1 h2]
  linarith

/-- Half-open cone bijection: for any positively-oriented $\mathbb{Z}$-basis $v$ of $\mathfrak{a}$
in quadrant $\sigma_2$, $(p, q) \mapsto (p + 1) v_0 + q v_1$ bijects $\mathbb{N} \times \mathbb{N}$
onto $\{\alpha \in \mathfrak{a} \cap Q_{\sigma_2} : s(v_0) \le s(\alpha) < s(v_1)\}$. -/
noncomputable def coneSectorEquiv (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (σ₂ : ℤ) {𝔞 : Ideal (𝓞 K)} (v : Module.Basis (Fin 2) ℤ 𝔞) (hv : IsQuadBasis hK ι σ₂ v) :
    (ℕ × ℕ) ≃ {x : 𝔞 // inQuad hK ι σ₂ ((x : 𝓞 K) : K) ∧
      quadSlope hK ι σ₂ (((v 0 : 𝔞) : 𝓞 K) : K) ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K) ∧
      quadSlope hK ι σ₂ ((x : 𝓞 K) : K) < quadSlope hK ι σ₂ (((v 1 : 𝔞) : 𝓞 K) : K)} := by
  have hv0_1 := hv.1.1; have hv0_2 := hv.1.2
  have hv1_1 := hv.2.1.1; have hv1_2 := hv.2.1.2
  have hδ : 0 < ι (((v 0 : 𝔞) : 𝓞 K) : K) * ((σ₂ : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) -
      ((σ₂ : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) * ι (((v 1 : 𝔞) : 𝓞 K) : K) := by
    rw [← isQuadBasis_delta_eq hK ι σ₂ v]
    exact hv.2.2
  let toPt : ℕ × ℕ → 𝔞 := fun pq ↦ ((pq.1 + 1 : ℕ) : ℤ) • v 0 + (pq.2 : ℤ) • v 1
  have hmem : ∀ pq : ℕ × ℕ,
      inQuad hK ι σ₂ ((toPt pq : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ (((v 0 : 𝔞) : 𝓞 K) : K) ≤ quadSlope hK ι σ₂ ((toPt pq : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ ((toPt pq : 𝓞 K) : K) < quadSlope hK ι σ₂ (((v 1 : 𝔞) : 𝓞 K) : K) := by
    intro ⟨p, q⟩
    have hp : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have h1 : ι ((toPt (p, q) : 𝓞 K) : K) =
        ((p + 1 : ℕ) : ℝ) * ι (((v 0 : 𝔞) : 𝓞 K) : K) +
          (q : ℝ) * ι (((v 1 : 𝔞) : 𝓞 K) : K) := by
      simp [toPt, zsmul_eq_mul]
    have h2 : (σ₂ : ℝ) * conjEmb hK ι ((toPt (p, q) : 𝓞 K) : K) =
        ((p + 1 : ℕ) : ℝ) * ((σ₂ : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) +
          (q : ℝ) * ((σ₂ : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) := by
      simp only [toPt, Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul,
        Int.cast_natCast, map_add, map_mul, map_natCast]; ring
    have hpos1 : 0 < ι ((toPt (p, q) : 𝓞 K) : K) := by rw [h1]; nlinarith
    have hpos2 : 0 < (σ₂ : ℝ) * conjEmb hK ι ((toPt (p, q) : 𝓞 K) : K) := by rw [h2]; nlinarith
    refine ⟨⟨hpos1, hpos2⟩, ?_, ?_⟩
    · unfold quadSlope
      rw [div_le_div_iff₀ hv0_1 hpos1, h1, h2]
      nlinarith
    · unfold quadSlope
      rw [div_lt_div_iff₀ hpos1 hv1_1, h1, h2]
      nlinarith
  refine Equiv.ofBijective (fun pq ↦ ⟨toPt pq, hmem pq⟩) ⟨?_, ?_⟩
  · intro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
    have hpt : toPt (p₁, q₁) = toPt (p₂, q₂) := Subtype.ext_iff.mp heq
    have h0 := congrArg (fun z : 𝔞 ↦ v.repr z 0) hpt
    have h1 := congrArg (fun z : 𝔞 ↦ v.repr z 1) hpt
    simp only [toPt, map_add, map_smul, v.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact Prod.ext (by omega) (by omega)
  · intro ⟨x, hx_quad, hlo, hhi⟩
    set a := v.repr x 0
    set b := v.repr x 1
    have hx_eq : x = a • v 0 + b • v 1 := by
      have h := (v.sum_repr x).symm
      rwa [Fin.sum_univ_two] at h
    have hx1 : ι ((x : 𝓞 K) : K) =
        (a : ℝ) * ι (((v 0 : 𝔞) : 𝓞 K) : K) + (b : ℝ) * ι (((v 1 : 𝔞) : 𝓞 K) : K) := by
      conv_lhs => rw [hx_eq]
      simp [zsmul_eq_mul]
    have hx2 : (σ₂ : ℝ) * conjEmb hK ι ((x : 𝓞 K) : K) =
        (a : ℝ) * ((σ₂ : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) +
          (b : ℝ) * ((σ₂ : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) := by
      conv_lhs => rw [hx_eq]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul, map_add, map_mul,
        map_intCast]; ring
    unfold quadSlope at hlo hhi
    rw [div_le_div_iff₀ hv0_1 hx_quad.1, hx1, hx2] at hlo
    rw [div_lt_div_iff₀ hx_quad.1 hv1_1, hx1, hx2] at hhi
    have ha_pos : (0 : ℝ) < (a : ℝ) := by
      have : (0 : ℝ) < (a : ℝ) * (ι (((v 0 : 𝔞) : 𝓞 K) : K) *
          ((σ₂ : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) -
          ((σ₂ : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) * ι (((v 1 : 𝔞) : 𝓞 K) : K)) := by
        linarith
      nlinarith
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := by
      have : (0 : ℝ) ≤ (b : ℝ) * (ι (((v 0 : 𝔞) : 𝓞 K) : K) *
          ((σ₂ : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) -
          ((σ₂ : ℝ) * conjEmb hK ι (((v 0 : 𝔞) : 𝓞 K) : K)) * ι (((v 1 : 𝔞) : 𝓞 K) : K)) := by
        linarith
      nlinarith
    have haZ : 1 ≤ a := by
      have : (0 : ℤ) < a := by exact_mod_cast ha_pos
      omega
    have hbZ : 0 ≤ b := by exact_mod_cast hb_nn
    refine ⟨((a - 1).toNat, b.toNat), Subtype.ext ?_⟩
    dsimp only [toPt]
    have ha_cast : (((a - 1).toNat + 1 : ℕ) : ℤ) = a := by omega
    have hb_cast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hbZ
    rw [ha_cast, hb_cast, ← hx_eq]

/-- Deterministic nonzero witness inside $\mathfrak{a} \cap Q_{\sigma_2}$ for
$\sigma_2 \in \{1, -1\}$. -/
private lemma exists_mem_inQuad (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)))
    {σ₂ : ℤ} (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    ∃ w : (𝔞 : Ideal (𝓞 K)), inQuad hK ι σ₂ ((w : 𝓞 K) : K) := by
  have hN_pos : 0 < Ideal.absNorm (𝔞 : Ideal (𝓞 K)) := ideal_absNorm_pos 𝔞
  have hN_mem : ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℕ) : 𝓞 K) ∈ (𝔞 : Ideal (𝓞 K)) :=
    Ideal.absNorm_mem (𝔞 : Ideal (𝓞 K))
  rcases hσ₂ with rfl | rfl
  · refine ⟨⟨(Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : 𝓞 K), hN_mem⟩, ?_, ?_⟩
    · simp only [map_natCast]; exact_mod_cast hN_pos
    · simp only [Int.cast_one, one_mul, map_natCast]; exact_mod_cast hN_pos
  · let r₀ : 𝓞 K := (b 0 : (𝔞 : Ideal (𝓞 K)))
    let r₁ : 𝓞 K := (b 1 : (𝔞 : Ideal (𝓞 K)))
    let δ₀ : 𝓞 K := r₀ * (Algebra.trace ℤ (𝓞 K) r₁ - r₁) - (Algebra.trace ℤ (𝓞 K) r₀ - r₀) * r₁
    have hδ_coe : (δ₀ : K) = quadraticBasisDelta K b := by
      have htr : ∀ x : 𝓞 K, (((Algebra.trace ℤ (𝓞 K) x - x : 𝓞 K) : K)) =
          quadraticTraceConj K (x : K) := fun x ↦ by
        have hsub : (((Algebra.trace ℤ (𝓞 K) x - x : 𝓞 K) : K)) =
            (Algebra.trace ℤ (𝓞 K) x : K) - (x : K) := by
          push_cast; rfl
        rw [quadraticTraceConj_def, hsub, ← Algebra.coe_trace_int]
        simp
      simp only [δ₀, quadraticBasisDelta_def, map_sub, map_mul, htr]; rfl
    have hδ_ne : ι (δ₀ : K) ≠ 0 := by rw [hδ_coe]; exact map_quadraticBasisDelta_ne_zero b ι
    have hδ_conj : conjEmb hK ι (δ₀ : K) = -ι (δ₀ : K) := by
      rw [conjEmb_apply hK ι, hδ_coe, quadraticTraceConj_quadraticBasisDelta, map_neg]
    rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
    · refine ⟨⟨-(Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : 𝓞 K) * δ₀,
          Ideal.mul_mem_right _ _ (Submodule.neg_mem _ hN_mem)⟩, ?_, ?_⟩
      · simp only [map_mul, map_neg, map_natCast]
        have hNR : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hN_pos
        nlinarith
      · simp only [Int.cast_neg, Int.cast_one, map_mul, map_neg, map_natCast, hδ_conj]
        have hNR : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hN_pos
        nlinarith
    · refine ⟨⟨(Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : 𝓞 K) * δ₀,
          Ideal.mul_mem_right _ _ hN_mem⟩, ?_, ?_⟩
      · simp only [map_mul, map_natCast]
        have hNR : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hN_pos
        nlinarith
      · simp only [Int.cast_neg, Int.cast_one, map_mul, map_natCast, hδ_conj]
        have hNR : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hN_pos
        nlinarith

/-- Construction of an initial positively-oriented $\mathbb{Z}$-basis $w = (w_0, w_1)$ of
$\mathfrak{a}$ inside quadrant $\sigma_2$ with $s(w_0) < s(w_1) < s(\varepsilon_+^{-1} w_0)$. -/
private lemma exists_start_quadBasis (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε_pos : 1 < ι ((ε : 𝓞 K) : K))
    (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)))
    {σ₂ : ℤ} (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : IsGL2 P),
      let w := basisTransform b P hP
      IsQuadBasis hK ι σ₂ w ∧
        quadSlope hK ι σ₂ (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) <
          quadSlope hK ι σ₂
            ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) *
              (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) := by
  obtain ⟨w_raw, hw_raw⟩ := exists_mem_inQuad hK ι 𝔞 b hσ₂
  set p := b.repr w_raw 0
  set q := b.repr w_raw 1
  have hraw_eq : w_raw = p • b 0 + q • b 1 := by
    have h := (b.sum_repr w_raw).symm
    rwa [Fin.sum_univ_two] at h
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : w_raw = 0 := by rw [hraw_eq, h.1, h.2]; simp
    have := hw_raw.1; simp [h0] at this
  set g : ℕ := Int.gcd p q
  have hg_pos : 0 < g := by
    rcases hpq_ne with hp | hq
    · exact Nat.pos_of_ne_zero (fun h0 ↦ hp ((Int.gcd_eq_zero_iff.mp h0).1))
    · exact Nat.pos_of_ne_zero (fun h0 ↦ hq ((Int.gcd_eq_zero_iff.mp h0).2))
  set p' : ℤ := p / (g : ℤ)
  set q' : ℤ := q / (g : ℤ)
  have hp_eq : p = (g : ℤ) * p' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)).symm
  have hq_eq : q = (g : ℤ) * q' := (Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)).symm
  have hcop : Int.gcd p' q' = 1 := by
    have hmul : Int.gcd p q = g * Int.gcd p' q' := by
      rw [hp_eq, hq_eq, Int.gcd_mul_left, Int.natAbs_natCast]
    have : g * 1 = g * Int.gcd p' q' := by simpa [g] using hmul
    exact (Nat.mul_left_cancel hg_pos this).symm
  have hbez := Int.gcd_eq_gcd_ab p' q'
  rw [hcop, Nat.cast_one] at hbez
  let r : ℤ := -(Int.gcdB p' q')
  let s : ℤ := Int.gcdA p' q'
  let P₀ : Matrix (Fin 2) (Fin 2) ℤ := ![![p', q'], ![r, s]]
  have hP₀_det : P₀.det = 1 := by
    rw [det_fin_two_eq]; simp [P₀, r, s]; linarith
  have hP₀ : IsGL2 P₀ := Or.inl hP₀_det
  let v₀ := basisTransform b P₀ hP₀
  have hv₀_0_scale : ((g : ℤ) • v₀ 0) = w_raw := by
    rw [basisTransform_apply, hraw_eq, hp_eq, hq_eq]
    simp only [P₀, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, ← mul_smul]
  have hv₀_0_quad : inQuad hK ι σ₂ (((v₀ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have h1 : (g : ℝ) * ι (((v₀ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
        ι ((w_raw : 𝓞 K) : K) := by
      simpa [zsmul_eq_mul] using
        congrArg (fun z : (𝔞 : Ideal (𝓞 K)) ↦ ι ((z : 𝓞 K) : K)) hv₀_0_scale
    have h2 : (g : ℝ) * ((σ₂ : ℝ) * conjEmb hK ι (((v₀ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) =
        (σ₂ : ℝ) * conjEmb hK ι ((w_raw : 𝓞 K) : K) := by
      have h := congrArg (fun z : (𝔞 : Ideal (𝓞 K)) ↦ conjEmb hK ι ((z : 𝓞 K) : K)) hv₀_0_scale
      simp only [Submodule.coe_smul_of_tower, zsmul_eq_mul, map_mul, Int.cast_natCast,
        map_natCast] at h
      linarith [congrArg ((σ₂ : ℝ) * ·) h]
    exact ⟨by nlinarith [hw_raw.1], by nlinarith [hw_raw.2]⟩
  have hδ_ne : (σ₂ : ℝ) * ι (quadraticBasisDelta K v₀) ≠ 0 := by
    refine mul_ne_zero ?_ (map_quadraticBasisDelta_ne_zero v₀ ι)
    rcases hσ₂ with rfl | rfl <;> norm_num
  let P₁ : Matrix (Fin 2) (Fin 2) ℤ :=
    if 0 < (σ₂ : ℝ) * ι (quadraticBasisDelta K v₀) then P₀ else matJ * P₀
  have hP₁ : IsGL2 P₁ := by
    dsimp only [P₁]; split_ifs
    · exact hP₀
    · exact isGL2_mul isGL2_matJ hP₀
  let v₁ := basisTransform b P₁ hP₁
  have hv₁_0 : v₁ 0 = v₀ 0 := by
    dsimp only [v₁, P₁]
    split_ifs
    · rfl
    · rw [← basisTransform_mul b hP₀ isGL2_matJ, basisTransform_apply]
      simp [matJ, v₀]
  have hv₁_δ : 0 < (σ₂ : ℝ) * ι (quadraticBasisDelta K v₁) := by
    dsimp only [v₁, P₁]
    split_ifs with hpos
    · exact hpos
    · rw [← basisTransform_mul b hP₀ isGL2_matJ, quadraticBasisDelta_basisTransform, det_matJ]
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul, map_neg, mul_neg, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp hpos) hδ_ne
  set u0_1 : ℝ := ι (((v₁ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set u0_2 : ℝ := (σ₂ : ℝ) * conjEmb hK ι (((v₁ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set u1_1 : ℝ := ι (((v₁ 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set u1_2 : ℝ := (σ₂ : ℝ) * conjEmb hK ι (((v₁ 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  have hu0_quad : inQuad hK ι σ₂ (((v₁ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    rw [hv₁_0]; exact hv₀_0_quad
  have hu0_1 : 0 < u0_1 := hu0_quad.1
  have hu0_2 : 0 < u0_2 := hu0_quad.2
  have hlam : 1 < ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 := by
    have := emb_posFundUnit_gt_one ι hε_pos; nlinarith
  set gap : ℝ := (ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 - 1) * u0_2
  have hgap : 0 < gap := mul_pos (by linarith) hu0_2
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max (-u1_1 / u0_1) (-u1_2 / u0_2))
    ((u1_2 - ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 * (u0_2 / u0_1) * u1_1) / gap))
  have hk1 : -u1_1 / u0_1 < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : -u1_2 / u0_2 < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk3 :
      (u1_2 - ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 * (u0_2 / u0_1) * u1_1) / gap <
      (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  let S_k : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![(k : ℤ), 1]]
  have hSk : IsGL2 S_k := Or.inl (by rw [det_fin_two_eq]; simp [S_k])
  refine ⟨S_k * P₁, isGL2_mul hSk hP₁, ?_, ?_⟩
  · rw [← basisTransform_mul b hP₁ hSk]
    have hw0 : basisTransform v₁ S_k hSk 0 = v₁ 0 := by rw [basisTransform_apply]; simp [S_k]
    have hw1 : basisTransform v₁ S_k hSk 1 = (k : ℤ) • v₁ 0 + v₁ 1 := by
      rw [basisTransform_apply]; simp [S_k]
    have h1_1 : ι (((basisTransform v₁ S_k hSk 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
        (k : ℝ) * u0_1 + u1_1 := by
      rw [hw1]; simp [u0_1, u1_1]
    have h1_2 : (σ₂ : ℝ) * conjEmb hK ι
        (((basisTransform v₁ S_k hSk 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
        (k : ℝ) * u0_2 + u1_2 := by
      rw [hw1]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul, map_add, map_mul,
        Int.cast_natCast, map_natCast, u0_2, u1_2]; ring
    have hdetSk : S_k.det = 1 := by rw [det_fin_two_eq]; simp [S_k]
    refine ⟨by rw [hw0]; exact hu0_quad, ⟨?_, ?_⟩, ?_⟩
    · rw [h1_1]; have := (div_lt_iff₀ hu0_1).mp hk1; linarith
    · rw [h1_2]; have := (div_lt_iff₀ hu0_2).mp hk2; linarith
    · rw [quadraticBasisDelta_basisTransform, hdetSk, Int.cast_one, one_mul]; exact hv₁_δ
  · rw [← basisTransform_mul b hP₁ hSk]
    have hw0 : basisTransform v₁ S_k hSk 0 = v₁ 0 := by rw [basisTransform_apply]; simp [S_k]
    have hw1 : basisTransform v₁ S_k hSk 1 = (k : ℤ) • v₁ 0 + v₁ 1 := by
      rw [basisTransform_apply]; simp [S_k]
    have h1_1 : ι (((basisTransform v₁ S_k hSk 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
        (k : ℝ) * u0_1 + u1_1 := by
      rw [hw1]; simp [u0_1, u1_1]
    have h1_2 : (σ₂ : ℝ) * conjEmb hK ι
        (((basisTransform v₁ S_k hSk 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
        (k : ℝ) * u0_2 + u1_2 := by
      rw [hw1]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul, map_add, map_mul,
        Int.cast_natCast, map_natCast, u0_2, u1_2]; ring
    have hpos1 : 0 < (k : ℝ) * u0_1 + u1_1 := by have := (div_lt_iff₀ hu0_1).mp hk1; linarith
    have htop : quadSlope hK ι σ₂
        ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) *
          (((basisTransform v₁ S_k hSk 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) =
        ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 * (u0_2 / u0_1) := by
      have hinv : (((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) =
          (((posFundUnit ε ^ (-1 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) : K) := by
        rw [posFundUnit_inv, zpow_neg_one]
      rw [hw0, hinv, quadSlope_mul_posFundUnit_zpow hK ι hε_pos]
      simp [quadSlope, u0_1, u0_2]
    rw [htop]
    unfold quadSlope
    rw [h1_1, h1_2, div_lt_iff₀ hpos1]
    have h3 := (div_lt_iff₀ hgap).mp hk3
    have hmul : (k : ℝ) * (ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 * (u0_2 / u0_1) * u0_1) =
        (k : ℝ) * (ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 * u0_2) := by
      field_simp [hu0_1.ne']
    dsimp only [gap] at h3
    nlinarith [h3, hmul]

/-- **Euclidean unimodular cone subdivision**: given a positively-oriented $\mathbb{Z}$-basis
$v = (v_0, v_1)$ of $\mathfrak{a}$ in quadrant $\sigma_2$ and a target vector
$z = (-x) v_0 + y v_1 \in \mathfrak{a} \cap Q_{\sigma_2}$ with $x \in \mathbb{N}$, $x \ge 1$, and
$\gcd(x, y) = 1$, there exists a finite list of cone-step integers `ns : List ℤ` stepping from
$v$ via $E_{n_i}^{-1}$ so that every intermediate basis lies in $Q_{\sigma_2}$ and the final
basis has second vector equal to $z$. -/
private lemma exists_euclidean_cone_chain (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (σ₂ : ℤ) {𝔞 : Ideal (𝓞 K)} :
    ∀ (x : ℕ), 0 < x →
      ∀ (v : Module.Basis (Fin 2) ℤ 𝔞) (y : ℤ) (z : 𝔞),
        IsQuadBasis hK ι σ₂ v →
        inQuad hK ι σ₂ ((z : 𝓞 K) : K) →
        z = (-(x : ℤ)) • v 0 + y • v 1 →
        Int.gcd (x : ℤ) y = 1 →
        ∃ ns : List ℤ,
          let M := invGL2 (listProdMatE ns)
          let vend := basisTransform v M (isGL2_invGL2 (isGL2_listProdMatE ns))
          vend 1 = z ∧
            ∀ k : ℕ, k ≤ ns.length →
              IsQuadBasis hK ι σ₂
                (basisTransform v (invGL2 (listProdMatE (ns.take k)))
                  (isGL2_invGL2 (isGL2_listProdMatE (ns.take k)))) := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx v y z hv hz hz_eq hcop
    have hy_pos : 0 < y := by
      have h1 : ι ((z : 𝓞 K) : K) = -(x : ℝ) * ι (((v 0 : 𝔞) : 𝓞 K) : K) +
          (y : ℝ) * ι (((v 1 : 𝔞) : 𝓞 K) : K) := by
        rw [hz_eq]; simp [zsmul_eq_mul]
      have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      have hyR : (0 : ℝ) < (y : ℝ) := by nlinarith [hz.1, hv.1.1, hv.2.1.1]
      exact_mod_cast hyR
    let n : ℤ := (y + (x : ℤ) - 1) / (x : ℤ)
    have hxZ : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hx
    have hn_lo : y ≤ n * (x : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod (y + (x : ℤ) - 1) (x : ℤ)
      have hmod_lt := Int.emod_lt_of_pos (y + (x : ℤ) - 1) hxZ
      dsimp only [n]; linarith
    have hn_hi : n * (x : ℤ) < y + (x : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod (y + (x : ℤ) - 1) (x : ℤ)
      have hmod_nn := Int.emod_nonneg (y + (x : ℤ) - 1) hxZ.ne'
      dsimp only [n]; linarith
    let x' : ℤ := n * (x : ℤ) - y
    have hx'_nn : 0 ≤ x' := by omega
    have hx'_lt : x' < (x : ℤ) := by omega
    let Einv := invGL2 (matE n)
    have hEinv : IsGL2 Einv := isGL2_invGL2 (isGL2_matE n)
    let v' := basisTransform v Einv hEinv
    have hv'0 : v' 0 = v 1 := by
      rw [basisTransform_apply]; dsimp only [Einv]; rw [invGL2_matE]; simp
    have hv'1 : v' 1 = (-1 : ℤ) • v 0 + n • v 1 := by
      rw [basisTransform_apply]; dsimp only [Einv]; rw [invGL2_matE]; simp
    have hscale : (x : ℤ) • v' 1 = x' • v 1 + z := by
      rw [hv'1, hz_eq]; dsimp only [x']; module
    have hv'1_quad : inQuad hK ι σ₂ (((v' 1 : 𝔞) : 𝓞 K) : K) := by
      have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      have hx'R : (0 : ℝ) ≤ (x' : ℝ) := by exact_mod_cast hx'_nn
      have h1 : (x : ℝ) * ι (((v' 1 : 𝔞) : 𝓞 K) : K) =
          (x' : ℝ) * ι (((v 1 : 𝔞) : 𝓞 K) : K) + ι ((z : 𝓞 K) : K) := by
        simpa [zsmul_eq_mul] using congrArg (fun u : 𝔞 ↦ ι ((u : 𝓞 K) : K)) hscale
      have h2 : (x : ℝ) * ((σ₂ : ℝ) * conjEmb hK ι (((v' 1 : 𝔞) : 𝓞 K) : K)) =
          (x' : ℝ) * ((σ₂ : ℝ) * conjEmb hK ι (((v 1 : 𝔞) : 𝓞 K) : K)) +
            (σ₂ : ℝ) * conjEmb hK ι ((z : 𝓞 K) : K) := by
        have h := congrArg (fun u : 𝔞 ↦ conjEmb hK ι ((u : 𝓞 K) : K)) hscale
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul, map_add, map_mul,
          map_intCast, Int.cast_natCast, map_natCast] at h
        linarith [congrArg ((σ₂ : ℝ) * ·) h]
      exact ⟨by nlinarith [hv.2.1.1, hz.1], by nlinarith [hv.2.1.2, hz.2]⟩
    have hv'_quad : IsQuadBasis hK ι σ₂ v' := by
      refine ⟨by rw [hv'0]; exact hv.2.1, hv'1_quad, ?_⟩
      rw [quadraticBasisDelta_basisTransform, det_invGL2 (isGL2_matE n), det_matE, Int.cast_one,
        one_mul]
      exact hv.2.2
    by_cases hx'0 : x' = 0
    · have hx1 : x = 1 := by
        have hdvd : (x : ℤ) ∣ y := ⟨n, by linarith⟩
        have hdvd1 : x ∣ Int.gcd (x : ℤ) y := Int.dvd_gcd dvd_rfl hdvd
        rw [hcop] at hdvd1
        exact Nat.eq_one_of_dvd_one hdvd1
      have hz_v'1 : v' 1 = z := by
        have h1 : (1 : ℤ) • v' 1 = z := by simpa [hx1, hx'0] using hscale
        simpa using h1
      refine ⟨[n], ?_, ?_⟩
      · have hprod : listProdMatE [n] = matE n := by simp [listProdMatE]
        have htr : basisTransform v (invGL2 (listProdMatE [n]))
            (isGL2_invGL2 (isGL2_listProdMatE [n])) = v' := by
          dsimp only [v', Einv]; congr 1; rw [hprod]
        rw [htr]; exact hz_v'1
      · intro k hk
        have hk_cases : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk_cases with rfl | rfl
        · rwa [basisTransform_take_zero v [n]]
        · have hprod : listProdMatE ([n].take 1) = matE n := by simp [listProdMatE]
          have htr : basisTransform v (invGL2 (listProdMatE ([n].take 1)))
              (isGL2_invGL2 (isGL2_listProdMatE ([n].take 1))) = v' := by
            dsimp only [v', Einv]; congr 1; rw [hprod]
          rw [htr]; exact hv'_quad
    · have hx'_pos : 0 < x'.toNat := by omega
      have hx'_lt_x : x'.toNat < x := by omega
      have hz_eq' : z = (-(x'.toNat : ℤ)) • v' 0 + (x : ℤ) • v' 1 := by
        have hx'c : (x'.toNat : ℤ) = x' := Int.toNat_of_nonneg hx'_nn
        rw [hx'c, hv'0, hv'1, hz_eq]; dsimp only [x']; module
      have hcop' : Int.gcd (x'.toNat : ℤ) (x : ℤ) = 1 := by
        have hx'c : (x'.toNat : ℤ) = x' := Int.toNat_of_nonneg hx'_nn
        rw [hx'c]
        obtain ⟨u, w_c, huw⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
        exact Int.isCoprime_iff_gcd_eq_one.mp ⟨-w_c, u + w_c * n, by dsimp only [x']; linarith⟩
      obtain ⟨rest, hrest_end, hrest_quad⟩ :=
        ih x'.toNat hx'_lt_x hx'_pos v' (x : ℤ) z hv'_quad hz hz_eq' hcop'
      have hinv_cons : ∀ l : List ℤ,
          invGL2 (listProdMatE (n :: l)) = invGL2 (listProdMatE l) * Einv := fun l ↦ by
        have hL := isGL2_listProdMatE l
        have hE := isGL2_matE n
        have hmul : (matE n * listProdMatE l) * (invGL2 (listProdMatE l) * Einv) = 1 := by
          calc (matE n * listProdMatE l) * (invGL2 (listProdMatE l) * Einv)
              = matE n * ((listProdMatE l * invGL2 (listProdMatE l)) * Einv) := by
                simp only [Matrix.mul_assoc]
            _ = matE n * Einv := by rw [mul_invGL2 hL, Matrix.one_mul]
            _ = 1 := mul_invGL2 hE
        have hprod : listProdMatE (n :: l) = matE n * listProdMatE l := rfl
        have hinv_eq : invGL2 (listProdMatE (n :: l)) =
            invGL2 (listProdMatE (n :: l)) *
              ((matE n * listProdMatE l) * (invGL2 (listProdMatE l) * Einv)) := by
          rw [hmul, Matrix.mul_one]
        rw [hinv_eq, ← Matrix.mul_assoc, ← hprod, invGL2_mul (isGL2_listProdMatE (n :: l)),
          Matrix.one_mul]
      refine ⟨n :: rest, ?_, ?_⟩
      · have htr : basisTransform v (invGL2 (listProdMatE (n :: rest)))
            (isGL2_invGL2 (isGL2_listProdMatE (n :: rest))) =
            basisTransform v' (invGL2 (listProdMatE rest))
              (isGL2_invGL2 (isGL2_listProdMatE rest)) := by
          dsimp only [v']
          rw [basisTransform_mul]
          congr 1
          exact hinv_cons rest
        rw [htr]
        exact hrest_end
      · intro k hk
        cases k with
        | zero =>
          rwa [basisTransform_take_zero v (n :: rest)]
        | succ k =>
          have hk' : k ≤ rest.length := Nat.le_of_succ_le_succ hk
          have htr : basisTransform v (invGL2 (listProdMatE ((n :: rest).take (k + 1))))
              (isGL2_invGL2 (isGL2_listProdMatE ((n :: rest).take (k + 1)))) =
              basisTransform v' (invGL2 (listProdMatE (rest.take k)))
                (isGL2_invGL2 (isGL2_listProdMatE (rest.take k))) := by
            dsimp only [v']
            rw [basisTransform_mul]
            congr 1
            simpa only [List.take_succ_cons] using hinv_cons (rest.take k)
          rw [htr]
          exact hrest_quad k hk'

/-- Existence of a closed unimodular Shintani cone cycle in quadrant $\sigma_2$ for
$(\mathfrak{a}, \varepsilon_+)$. -/
theorem exists_quadConeCycle (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε_pos : 1 < ι ((ε : 𝓞 K) : K))
    (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)))
    {σ₂ : ℤ} (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    ∃ (P₀ : Matrix (Fin 2) (Fin 2) ℤ) (hP₀ : IsGL2 P₀) (ns : List ℤ),
      0 < ns.length ∧
      (∀ k : ℕ, k < ns.length →
        IsQuadBasis hK ι σ₂
          (basisTransform (basisTransform b P₀ hP₀) (invGL2 (listProdMatE (ns.take k)))
            (isGL2_invGL2 (isGL2_listProdMatE (ns.take k))))) ∧
      unitBasisMatrix (basisTransform b P₀ hP₀) ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) =
        listProdMatE ns := by
  obtain ⟨P₀, hP₀, hw_quad, hw_slope⟩ := exists_start_quadBasis hK ι hε_pos 𝔞 b hσ₂
  let w := basisTransform b P₀ hP₀
  let εi : (𝓞 K)ˣ := posFundUnit ε⁻¹
  have hεi_eq : εi = (posFundUnit ε)⁻¹ := posFundUnit_inv ε
  let z : (𝔞 : Ideal (𝓞 K)) := ⟨(εi : 𝓞 K) * (w 0 : 𝓞 K), Ideal.mul_mem_left _ _ (w 0).2⟩
  have hz_quad : inQuad hK ι σ₂ ((z : 𝓞 K) : K) := by
    have hcoe : ((z : 𝓞 K) : K) =
        (((posFundUnit ε ^ (-1 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) : K) *
          (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
      simp [z, εi, hεi_eq]
    rw [hcoe]
    exact inQuad_mul_posFundUnit_zpow hK ι hε_pos hw_quad.1 (-1)
  let M_inv := unitBasisMatrix w (εi : 𝓞 K)
  have hMinv_det : M_inv.det = 1 := by
    rw [det_unitBasisMatrix_eq_norm, norm_posFundUnit]
  have hMinv_gl2 : IsGL2 M_inv := Or.inl hMinv_det
  have hz_eq : z = M_inv 0 0 • w 0 + M_inv 0 1 • w 1 := by
    apply Subtype.ext
    simpa [z, M_inv] using mul_basis_zero_eq_unitBasisMatrix w (εi : 𝓞 K)
  have hδ : 0 < ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
        ((σ₂ : ℝ) * conjEmb hK ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) -
      ((σ₂ : ℝ) * conjEmb hK ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) *
        ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    rw [← isQuadBasis_delta_eq hK ι σ₂ w]
    exact hw_quad.2.2
  have hM00_neg : M_inv 0 0 < 0 := by
    have hz1 : ι ((z : 𝓞 K) : K) =
        (M_inv 0 0 : ℝ) * ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) +
          (M_inv 0 1 : ℝ) * ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
      rw [hz_eq]; simp [zsmul_eq_mul]
    have hz2 : (σ₂ : ℝ) * conjEmb hK ι ((z : 𝓞 K) : K) =
        (M_inv 0 0 : ℝ) * ((σ₂ : ℝ) * conjEmb hK ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) +
          (M_inv 0 1 : ℝ) * ((σ₂ : ℝ) * conjEmb hK ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) := by
      rw [hz_eq]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul, map_add, map_mul,
        map_intCast]; ring
    have hlt := hw_slope
    unfold quadSlope at hlt
    have hz_coe : ((z : 𝓞 K) : K) = (((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) *
        (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by simp [z, εi]
    rw [← hz_coe, div_lt_div_iff₀ hw_quad.2.1.1 hz_quad.1, hz1, hz2] at hlt
    have hmul : (M_inv 0 0 : ℝ) * (ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
        ((σ₂ : ℝ) * conjEmb hK ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) -
        ((σ₂ : ℝ) * conjEmb hK ι (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) *
          ι (((w 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) < 0 := by linarith
    have hR : (M_inv 0 0 : ℝ) < 0 := by nlinarith
    exact_mod_cast hR
  let x : ℕ := (-M_inv 0 0).toNat
  have hx_pos : 0 < x := by omega
  have hx_eq : -(x : ℤ) = M_inv 0 0 := by omega
  have hcop : Int.gcd (x : ℤ) (M_inv 0 1) = 1 := by
    have hdetZ := det_fin_two_eq M_inv
    rw [hMinv_det] at hdetZ
    have hiscop : IsCoprime (x : ℤ) (M_inv 0 1) :=
      ⟨-M_inv 1 1, -M_inv 1 0, by linear_combination -hdetZ + M_inv 1 1 * hx_eq⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp hiscop
  obtain ⟨ns₀, hns₀_end, hns₀_quad⟩ :=
    exists_euclidean_cone_chain hK ι σ₂ x hx_pos w (M_inv 0 1) z hw_quad hz_quad
      (by rwa [hx_eq]) hcop
  let P_end := invGL2 (listProdMatE ns₀)
  have hP_end : IsGL2 P_end := isGL2_invGL2 (isGL2_listProdMatE ns₀)
  have hP_end_det : P_end.det = 1 := by
    rw [det_invGL2 (isGL2_listProdMatE ns₀), det_listProdMatE]
  let B := M_inv * invGL2 P_end
  have hB_det : B.det = 1 := by
    rw [Matrix.det_mul, hMinv_det, det_invGL2 hP_end, hP_end_det, one_mul]
  have hB_gl2 : IsGL2 B := Or.inl hB_det
  have hMinv_eq : M_inv = B * P_end := by
    dsimp only [B]; rw [Matrix.mul_assoc, invGL2_mul hP_end, Matrix.mul_one]
  have hB_row0 : B 0 0 = 0 ∧ B 0 1 = 1 := by
    have htr : basisTransform w M_inv hMinv_gl2 0 =
        basisTransform (basisTransform w P_end hP_end) B hB_gl2 0 := by
      have hbasis : basisTransform w M_inv hMinv_gl2 =
          basisTransform (basisTransform w P_end hP_end) B hB_gl2 := by
        rw [basisTransform_mul w hP_end hB_gl2]
        simp only [hMinv_eq]
      exact congrArg (· 0) hbasis
    have hlhs : basisTransform w M_inv hMinv_gl2 0 = z := by
      rw [basisTransform_apply w M_inv hMinv_gl2 0, ← hz_eq]
    have hrhs : basisTransform (basisTransform w P_end hP_end) B hB_gl2 0 =
        B 0 0 • basisTransform w P_end hP_end 0 + B 0 1 • basisTransform w P_end hP_end 1 :=
      basisTransform_apply _ _ _ 0
    have hpend1 : basisTransform w P_end hP_end 1 = z := hns₀_end
    rw [hlhs, hrhs, ← hpend1] at htr
    have h0 := congrArg (fun u ↦ (basisTransform w P_end hP_end).repr u 0) htr
    have h1 := congrArg (fun u ↦ (basisTransform w P_end hP_end).repr u 1) htr
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact ⟨h0.symm, h1.symm⟩
  have hB10 : B 1 0 = -1 := by
    have := det_fin_two_eq B
    rw [hB_det, hB_row0.1, hB_row0.2] at this; linarith
  let n_last : ℤ := B 1 1
  have hB_eq : B = invGL2 (matE n_last) := by
    rw [invGL2_matE]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hB_row0.1, hB_row0.2, hB10, n_last]
  let ns := ns₀ ++ [n_last]
  have hns_prod : listProdMatE ns = listProdMatE ns₀ * matE n_last := by
    simp [ns, listProdMatE]
  have hclose : unitBasisMatrix w ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) = listProdMatE ns := by
    have hprod_one : unitBasisMatrix w ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) * M_inv = 1 := by
      dsimp only [M_inv]
      rw [← unitBasisMatrix_mul, ← Units.val_mul, hεi_eq, mul_inv_cancel, Units.val_one,
        unitBasisMatrix_one]
    have hMinv_list : listProdMatE ns * M_inv = 1 := by
      rw [hns_prod, hMinv_eq, hB_eq]
      calc (listProdMatE ns₀ * matE n_last) * (invGL2 (matE n_last) * P_end)
          = listProdMatE ns₀ * ((matE n_last * invGL2 (matE n_last)) * P_end) := by
            simp only [Matrix.mul_assoc]
        _ = listProdMatE ns₀ * P_end := by rw [mul_invGL2 (isGL2_matE n_last), Matrix.one_mul]
        _ = 1 := mul_invGL2 (isGL2_listProdMatE ns₀)
    calc unitBasisMatrix w ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K)
        = (unitBasisMatrix w ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) * M_inv) * invGL2 M_inv := by
          rw [Matrix.mul_assoc, mul_invGL2 hMinv_gl2, Matrix.mul_one]
      _ = (listProdMatE ns * M_inv) * invGL2 M_inv := by rw [hprod_one, hMinv_list]
      _ = listProdMatE ns := by rw [Matrix.mul_assoc, mul_invGL2 hMinv_gl2, Matrix.mul_one]
  refine ⟨P₀, hP₀, ns, by simp [ns], ?_, hclose⟩
  intro k hk
  have hkle : k ≤ ns₀.length := by simp [ns] at hk; omega
  have htake : ns.take k = ns₀.take k := by
    simp [ns, List.take_append_of_le_length hkle]
  rw [htake]
  exact hns₀_quad k hkle

/-- Partition of the quadrant fundamental domain `quadFD` into the $L$ unimodular Shintani cones
of a closed cycle `ns`. -/
noncomputable def quadFDEquivCones (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ}
    {𝔞 : (Ideal (𝓞 K))⁰} (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)))
    {σ₂ : ℤ} {P₀ : Matrix (Fin 2) (Fin 2) ℤ} (hP₀ : IsGL2 P₀) {ns : List ℤ}
    (hns_pos : 0 < ns.length)
    (hquad : ∀ k : ℕ, k < ns.length →
      IsQuadBasis hK ι σ₂
        (basisTransform (basisTransform b P₀ hP₀) (invGL2 (listProdMatE (ns.take k)))
          (isGL2_invGL2 (isGL2_listProdMatE (ns.take k)))))
    (hclose : unitBasisMatrix (basisTransform b P₀ hP₀) ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) =
      listProdMatE ns) :
    let w := basisTransform b P₀ hP₀
    (Fin ns.length × (ℕ × ℕ)) ≃ quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ (w 0) := by
  dsimp only
  let w := basisTransform b P₀ hP₀
  let bAt : ℕ → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun k ↦
    basisTransform w (invGL2 (listProdMatE (ns.take k)))
      (isGL2_invGL2 (isGL2_listProdMatE (ns.take k)))
  have hbAt_zero : bAt 0 = w := basisTransform_take_zero w ns
  have hbAt_step : ∀ k : ℕ, k < ns.length → bAt (k + 1) 0 = bAt k 1 := by
    intro k hk
    have htake : ns.take (k + 1) = ns.take k ++ [ns[k]] := List.take_succ_eq_append_getElem hk
    have hprod : listProdMatE (ns.take (k + 1)) = listProdMatE (ns.take k) * matE ns[k] := by
      rw [htake, listProdMatE_append]; simp [listProdMatE]
    have hinv : invGL2 (listProdMatE (ns.take (k + 1))) =
        invGL2 (matE ns[k]) * invGL2 (listProdMatE (ns.take k)) := by
      have hL := isGL2_listProdMatE (ns.take k)
      have hE := isGL2_matE ns[k]
      have hmul : listProdMatE (ns.take (k + 1)) *
          (invGL2 (matE ns[k]) * invGL2 (listProdMatE (ns.take k))) = 1 := by
        rw [hprod]
        calc (listProdMatE (ns.take k) * matE ns[k]) *
              (invGL2 (matE ns[k]) * invGL2 (listProdMatE (ns.take k)))
            = listProdMatE (ns.take k) *
                ((matE ns[k] * invGL2 (matE ns[k])) * invGL2 (listProdMatE (ns.take k))) := by
              simp only [Matrix.mul_assoc]
          _ = listProdMatE (ns.take k) * invGL2 (listProdMatE (ns.take k)) := by
              rw [mul_invGL2 hE, Matrix.one_mul]
          _ = 1 := mul_invGL2 hL
      calc invGL2 (listProdMatE (ns.take (k + 1)))
          = invGL2 (listProdMatE (ns.take (k + 1))) *
              (listProdMatE (ns.take (k + 1)) *
                (invGL2 (matE ns[k]) * invGL2 (listProdMatE (ns.take k)))) := by
            rw [hmul, Matrix.mul_one]
        _ = invGL2 (matE ns[k]) * invGL2 (listProdMatE (ns.take k)) := by
            rw [← Matrix.mul_assoc, invGL2_mul (isGL2_listProdMatE _), Matrix.one_mul]
    have htr : bAt (k + 1) = basisTransform (bAt k) (invGL2 (matE ns[k]))
        (isGL2_invGL2 (isGL2_matE ns[k])) := by
      dsimp only [bAt]
      rw [basisTransform_mul w]
      congr 1
    rw [htr, basisTransform_apply, invGL2_matE]
    simp
  have hbAt_endK : (((bAt ns.length 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
      (((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    have hbAt_end : ((bAt ns.length 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) =
        ((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := by
      have hinv_eq : invGL2 (listProdMatE ns) =
          unitBasisMatrix w ((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
        have h1 : listProdMatE ns *
            unitBasisMatrix w ((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
          rw [← hclose, ← unitBasisMatrix_mul, ← Units.val_mul, posFundUnit_inv, mul_inv_cancel,
            Units.val_one, unitBasisMatrix_one]
        calc invGL2 (listProdMatE ns)
            = invGL2 (listProdMatE ns) *
                (listProdMatE ns * unitBasisMatrix w ((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) := by
              rw [h1, Matrix.mul_one]
          _ = unitBasisMatrix w ((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
              rw [← Matrix.mul_assoc, invGL2_mul (isGL2_listProdMatE ns), Matrix.one_mul]
      dsimp only [bAt]
      rw [List.take_length, basisTransform_apply, hinv_eq]
      exact (mul_basis_zero_eq_unitBasisMatrix w ((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K)).symm
    rw [hbAt_end]; push_cast; rfl
  let sl : ℕ → ℝ := fun k ↦ quadSlope hK ι σ₂ (((bAt k 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  have hsl_step : ∀ k : ℕ, k < ns.length → sl k < sl (k + 1) := by
    intro k hk
    dsimp only [sl]
    rw [hbAt_step k hk]
    exact quadSlope_lt_of_isQuadBasis (hquad k hk)
  have hsl_mono : ∀ i j : ℕ, i ≤ j → j ≤ ns.length → sl i ≤ sl j := by
    intro i j hij hj
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      rw [hi0]
    | succ j ih =>
      by_cases h : i = j + 1
      · rw [h]
      · exact le_trans (ih (by omega) (by omega)) (hsl_step j (by omega)).le
  have hto : ∀ ipq : Fin ns.length × (ℕ × ℕ),
      let pt := (coneSectorEquiv hK ι σ₂ (bAt ipq.1.1) (hquad ipq.1.1 ipq.1.2) ipq.2).1
      inQuad hK ι σ₂ ((pt : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) ≤
          quadSlope hK ι σ₂ ((pt : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ ((pt : 𝓞 K) : K) <
          quadSlope hK ι σ₂
            ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) *
              (((w 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) := by
    intro ⟨⟨i, hi⟩, pq⟩
    have hsec := (coneSectorEquiv hK ι σ₂ (bAt i) (hquad i hi) pq).2
    refine ⟨hsec.1, ?_, ?_⟩
    · have h0 := hsl_mono 0 i (Nat.zero_le i) hi.le
      dsimp only [sl] at h0; rw [hbAt_zero] at h0
      exact le_trans h0 hsec.2.1
    · have h1 := hsl_mono (i + 1) ns.length hi le_rfl
      dsimp only [sl] at h1
      rw [hbAt_step i hi, hbAt_endK] at h1
      exact lt_of_lt_of_le hsec.2.2 h1
  refine Equiv.ofBijective
    (fun ipq ↦ ⟨(coneSectorEquiv hK ι σ₂ (bAt ipq.1.1) (hquad ipq.1.1 ipq.1.2) ipq.2).1, hto ipq⟩)
    ⟨?_, ?_⟩
  · intro ⟨⟨i₁, hi₁⟩, pq₁⟩ ⟨⟨i₂, hi₂⟩, pq₂⟩ heq
    have hpt : (coneSectorEquiv hK ι σ₂ (bAt i₁) (hquad i₁ hi₁) pq₁).1 =
        (coneSectorEquiv hK ι σ₂ (bAt i₂) (hquad i₂ hi₂) pq₂).1 := Subtype.ext_iff.mp heq
    have hsec1 := (coneSectorEquiv hK ι σ₂ (bAt i₁) (hquad i₁ hi₁) pq₁).2
    have hsec2 := (coneSectorEquiv hK ι σ₂ (bAt i₂) (hquad i₂ hi₂) pq₂).2
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | he | hgt
      · have hle := hsl_mono (i₁ + 1) i₂ hlt hi₂.le
        dsimp only [sl] at hle; rw [hbAt_step i₁ hi₁] at hle
        rw [hpt] at hsec1; linarith [hsec1.2.2, hsec2.2.1]
      · exact he
      · have hle := hsl_mono (i₂ + 1) i₁ hgt hi₁.le
        dsimp only [sl] at hle; rw [hbAt_step i₂ hi₂] at hle
        rw [hpt] at hsec1; linarith [hsec2.2.2, hsec1.2.1]
    subst hi_eq
    have hpq : pq₁ = pq₂ :=
      (coneSectorEquiv hK ι σ₂ (bAt i₁) (hquad i₁ hi₁)).injective (Subtype.ext hpt)
    exact Prod.ext rfl hpq
  · intro ⟨x, hx_quad, hlo, hhi⟩
    have hlo' : sl 0 ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K) := by
      dsimp only [sl]; rw [hbAt_zero]; exact hlo
    have hhi' : quadSlope hK ι σ₂ ((x : 𝓞 K) : K) < sl ns.length := by
      dsimp only [sl]; rw [hbAt_endK]; exact hhi
    have hex : ∃ i : ℕ, i < ns.length ∧
        sl i ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ ((x : 𝓞 K) : K) < sl (i + 1) := by
      let S := (Finset.range ns.length).filter
        (fun i ↦ sl i ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K))
      have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hns_pos, hlo'⟩⟩
      let i := S.max' hne
      have hi_mem := Finset.mem_filter.mp (S.max'_mem hne)
      have hi_lt : i < ns.length := Finset.mem_range.mp hi_mem.1
      refine ⟨i, hi_lt, hi_mem.2, ?_⟩
      by_contra hnot
      push Not at hnot
      by_cases hlast : i + 1 = ns.length
      · rw [hlast] at hnot; linarith
      · have hmem' : i + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
        have := S.le_max' (i + 1) hmem'
        omega
    obtain ⟨i, hi, h1, h2⟩ := hex
    dsimp only [sl] at h1 h2
    rw [hbAt_step i hi] at h2
    let y : {u : (𝔞 : Ideal (𝓞 K)) // inQuad hK ι σ₂ ((u : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ (((bAt i 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) ≤
          quadSlope hK ι σ₂ ((u : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ ((u : 𝓞 K) : K) <
          quadSlope hK ι σ₂ (((bAt i 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)} :=
      ⟨x, hx_quad, h1, h2⟩
    refine ⟨(⟨i, hi⟩, (coneSectorEquiv hK ι σ₂ (bAt i) (hquad i hi)).symm y), ?_⟩
    apply Subtype.ext
    simp [y]

lemma quadFDEquivCones_apply (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} {𝔞 : (Ideal (𝓞 K))⁰} (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)))
    {σ₂ : ℤ} {P₀ : Matrix (Fin 2) (Fin 2) ℤ} (hP₀ : IsGL2 P₀) {ns : List ℤ}
    (hns_pos : 0 < ns.length)
    (hquad : ∀ k : ℕ, k < ns.length →
      IsQuadBasis hK ι σ₂
        (basisTransform (basisTransform b P₀ hP₀) (invGL2 (listProdMatE (ns.take k)))
          (isGL2_invGL2 (isGL2_listProdMatE (ns.take k)))))
    (hclose : unitBasisMatrix (basisTransform b P₀ hP₀) ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) =
      listProdMatE ns)
    (ipq : Fin ns.length × (ℕ × ℕ)) :
    ((quadFDEquivCones hK ι b hP₀ hns_pos hquad hclose ipq).1 : 𝓞 K) =
      ((ipq.2.1 + 1 : ℕ) : ℤ) •
          ((basisTransform (basisTransform b P₀ hP₀) (invGL2 (listProdMatE (ns.take ipq.1.1)))
            (isGL2_invGL2 (isGL2_listProdMatE (ns.take ipq.1.1))) 0 :
              (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
        (ipq.2.2 : ℤ) •
          ((basisTransform (basisTransform b P₀ hP₀) (invGL2 (listProdMatE (ns.take ipq.1.1)))
            (isGL2_invGL2 (isGL2_listProdMatE (ns.take ipq.1.1))) 1 :
              (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := by
  rfl

end ConeSubdivision

end NumberField
