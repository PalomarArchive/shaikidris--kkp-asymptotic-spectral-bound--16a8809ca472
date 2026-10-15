module
public import GramEstimates
public import Mathlib.Analysis.CStarAlgebra.Matrix
@[expose] public section

/-!
# Variational perturbation of the padded positive-two energy

A bound on the quadratic form of the actual difference matrix controls the
square root of the selected positive spectral energy. The proof uses the full
positive spectral lift and applies in dimensions zero and one as well.
This supplies the perturbation step needed by spectral hub separation.
-/

namespace KKPAsymptotic
open Matrix WithLp
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B E X : Matrix V V ℝ}

/-- A unit-vector Rayleigh bound controls pairing against every PSD matrix by its trace. -/
theorem inner_le_trace_of_unit_rayleigh (hX : X.PosSemidef) (δ : ℝ)
    (hform : ∀ x : V → ℝ, x ⬝ᵥ x = 1 → x ⬝ᵥ E *ᵥ x ≤ δ) :
    BN.inner E X ≤ δ * X.trace := by
  let hH := hX.isHermitian
  have hspec : X = ∑ i, hH.eigenvalues i •
      vecMulVec (hH.eigenvectorBasis i : V → ℝ) (hH.eigenvectorBasis i : V → ℝ) := by
    simpa [IsHermitian.eigenvectorUnitary_col_eq] using BN.isHermitian_eq_sum_smul_vecMulVec hH
  conv_lhs => rw [hspec]
  rw [BN.inner_sum]
  simp_rw [BN.GramAux.inner_smul_vecMulVec']
  calc
    _ ≤ ∑ i, hH.eigenvalues i * δ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        (hform _ (BN.GramAux.eigenvectorBasis_dotProduct_self hH i)) (hX.eigenvalues_nonneg i)
    _ = _ := by
      have ht : X.trace = ∑ i, hH.eigenvalues i := by simpa using hH.trace_eq_sum_eigenvalues
      rw [← Finset.sum_mul, ← ht, mul_comm]

/-- A one-sided form bound on `A-B` gives the exact rank-two square-root perturbation estimate. -/
theorem sqrt_positiveTwo_le_of_rayleigh (hA : A.IsHermitian) (hB : B.IsHermitian)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hform : ∀ x : V → ℝ, x ⬝ᵥ x = 1 → x ⬝ᵥ (A - B) *ᵥ x ≤ δ) :
    Real.sqrt (BN.F hA) ≤ Real.sqrt (BN.F hB) + Real.sqrt 2 * δ := by
  let Z := spectralLift hA firstTwoIndices
  have hZ : Z.PosSemidef := spectralLift_posSemidef hA firstTwoIndices
  have hr : Z.rank ≤ 2 := (spectralLift_rank_le hA firstTwoIndices).trans firstTwoIndices_card_le
  have hmass : BN.inner Z Z = BN.F hA := firstTwo_spectralLift_inner hA
  have hpair : BN.inner A Z = BN.F hA := by
    rw [spectralLift_inner_original hA firstTwoIndices]
    exact hmass
  have hdiff := inner_le_trace_of_unit_rayleigh hZ δ hform
  have hsub : BN.inner (A - B) Z = BN.inner A Z - BN.inner B Z := by
    simp [BN.inner, transpose_sub, sub_mul, trace_sub]
  rw [hsub, hpair] at hdiff
  have hBpair := BN.GramAux.variational_lemma hB hZ hr
  rw [hmass] at hBpair
  have htrace := rankTwo_trace_sq_le_two_inner hZ hr
  rw [hmass] at htrace
  have ht : 0 ≤ Z.trace := hZ.trace_nonneg
  have hFA := BN.F_nonneg hA
  have hs := Real.sqrt_nonneg (BN.F hA)
  have hs2 := Real.sq_sqrt hFA
  have htwo := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have htwoN := Real.sqrt_nonneg (2 : ℝ)
  have htr : Z.trace ≤ Real.sqrt 2 * Real.sqrt (BN.F hA) := by
    apply (sq_le_sq₀ ht (mul_nonneg htwoN hs)).mp
    rw [mul_pow, htwo, hs2]
    exact htrace
  have hδtr := mul_le_mul_of_nonneg_left htr hδ
  by_cases hzero : BN.F hA = 0
  · simp only [hzero, Real.sqrt_zero]
    positivity
  · have hpos : 0 < Real.sqrt (BN.F hA) := Real.sqrt_pos.mpr (lt_of_le_of_ne hFA (Ne.symm hzero))
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith

/-- On a bounded energy range the squared statistic has a linear perturbation bound. -/
theorem positiveTwo_le_of_rayleigh (hA : A.IsHermitian) (hB : B.IsHermitian)
    (δ R : ℝ) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hAbound : BN.F hA ≤ R ^ 2) (hBbound : BN.F hB ≤ R ^ 2)
    (hform : ∀ x : V → ℝ, x ⬝ᵥ x = 1 → x ⬝ᵥ (A - B) *ᵥ x ≤ δ) :
    BN.F hA ≤ BN.F hB + 2 * Real.sqrt 2 * R * δ := by
  have h := sqrt_positiveTwo_le_of_rayleigh hA hB δ hδ hform
  have ha := Real.sqrt_nonneg (BN.F hA)
  have hb := Real.sqrt_nonneg (BN.F hB)
  have ha2 := Real.sq_sqrt (BN.F_nonneg hA)
  have hb2 := Real.sq_sqrt (BN.F_nonneg hB)
  have har : Real.sqrt (BN.F hA) ≤ R := (Real.sqrt_le_left hR).mpr hAbound
  have hbr : Real.sqrt (BN.F hB) ≤ R := (Real.sqrt_le_left hR).mpr hBbound
  have htwo := Real.sqrt_nonneg (2 : ℝ)
  by_cases hab : Real.sqrt (BN.F hB) ≤ Real.sqrt (BN.F hA)
  · have hprod := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr h) (add_nonneg ha hb)
    have hprod' := mul_le_mul_of_nonneg_left (add_le_add har hbr) (mul_nonneg htwo hδ)
    nlinarith
  · have hBA : BN.F hA ≤ BN.F hB := by nlinarith
    exact hBA.trans (le_add_of_nonneg_right (by positivity))

open scoped Matrix.Norms.L2Operator

/-- The matrix norm here is the Euclidean operator norm. -/
theorem unit_rayleigh_le_opNorm (E : Matrix V V ℝ) (x : V → ℝ) (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ E *ᵥ x ≤ ‖E‖ := by
  let z : EuclideanSpace ℝ V := toLp 2 x
  have hnorm : ‖z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [dotProduct, pow_two, z] using hx
  have hq : (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) E).rayleighQuotient z = x ⬝ᵥ E *ᵥ x := by
    simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      hnorm, EuclideanSpace.inner_eq_star_dotProduct, z]
  have h := (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) E).rayleighQuotient_le_norm z
  rw [hq, Matrix.l2_opNorm_toEuclideanCLM] at h
  exact (le_abs_self _).trans h

/-- Square-root spectral perturbation in the Euclidean operator norm, with zero padding. -/
theorem sqrt_positiveTwo_le_opNorm (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Real.sqrt (BN.F hA) ≤ Real.sqrt (BN.F hB) + Real.sqrt 2 * ‖A - B‖ :=
  sqrt_positiveTwo_le_of_rayleigh hA hB ‖A - B‖ (norm_nonneg _)
    (fun x hx => unit_rayleigh_le_opNorm (A - B) x hx)

/-- Linear operator-norm perturbation for the squared positive-two statistic on a bounded range. -/
theorem positiveTwo_le_opNorm (hA : A.IsHermitian) (hB : B.IsHermitian)
    (R : ℝ) (hR : 0 ≤ R) (hAbound : BN.F hA ≤ R ^ 2) (hBbound : BN.F hB ≤ R ^ 2) :
    BN.F hA ≤ BN.F hB + 2 * Real.sqrt 2 * R * ‖A - B‖ :=
  positiveTwo_le_of_rayleigh hA hB ‖A - B‖ R (norm_nonneg _) hR hAbound hBbound
    (fun x hx => unit_rayleigh_le_opNorm (A - B) x hx)

end KKPAsymptotic
