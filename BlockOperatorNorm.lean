module
public import SingularTruncation
@[expose] public section

/-! # Euclidean operator norms of hub block matrices -/

namespace KKPAsymptotic
open Matrix WithLp
open scoped Classical Matrix.Norms.L2Operator
variable {H R : Type*} [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]

omit [DecidableEq H] [DecidableEq R] in
/-- The squared Euclidean norm splits over two coordinate blocks. -/
theorem euclidean_sum_norm_sq (x : EuclideanSpace ℝ (H ⊕ R)) :
    ‖x‖ ^ 2 = ‖toLp 2 (fun i : H => x (Sum.inl i))‖ ^ 2 +
      ‖toLp 2 (fun j : R => x (Sum.inr j))‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]

/-- A diagonal block matrix has norm bounded by any common bound on its two blocks. -/
theorem diagonalBlock_norm_le (A : Matrix H H ℝ) (D : Matrix R R ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hA : ‖A‖ ≤ c) (hD : ‖D‖ ≤ c) :
    ‖fromBlocks A 0 0 D‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  let xH : EuclideanSpace ℝ H := toLp 2 (fun i => x (.inl i))
  let xR : EuclideanSpace ℝ R := toLp 2 (fun j => x (.inr j))
  have hleft : ‖toLp 2 (A *ᵥ xH)‖ ≤ c * ‖xH‖ :=
    (Matrix.l2_opNorm_mulVec A xH).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hright : ‖toLp 2 (D *ᵥ xR)‖ ≤ c * ‖xR‖ :=
    (Matrix.l2_opNorm_mulVec D xR).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hsplit := euclidean_sum_norm_sq x
  have hout : ‖Matrix.toEuclideanCLM (n := H ⊕ R) (𝕜 := ℝ) (fromBlocks A 0 0 D) x‖ ^ 2 =
      ‖toLp 2 (A *ᵥ xH)‖ ^ 2 + ‖toLp 2 (D *ᵥ xR)‖ ^ 2 := by
    rw [euclidean_sum_norm_sq]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr,
      xH, xR]
    rfl
  have hl2 := pow_le_pow_left₀ (norm_nonneg _) hleft 2
  have hr2 := pow_le_pow_left₀ (norm_nonneg _) hright 2
  change ‖Matrix.toEuclideanCLM (n := H ⊕ R) (𝕜 := ℝ) (fromBlocks A 0 0 D) x‖ ≤ _
  have htarget : ‖Matrix.toEuclideanCLM (n := H ⊕ R) (𝕜 := ℝ) (fromBlocks A 0 0 D) x‖ ^ 2 ≤
      (c * ‖x‖) ^ 2 := by
    rw [hout, mul_pow]
    dsimp only [xH, xR] at hl2 hr2
    rw [mul_pow] at hl2 hr2
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp htarget

/-- An off-diagonal block matrix has norm bounded by a common bound on its blocks. -/
theorem offDiagonalBlock_norm_le (B : Matrix H R ℝ) (C : Matrix R H ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hB : ‖B‖ ≤ c) (hC : ‖C‖ ≤ c) :
    ‖fromBlocks 0 B C 0‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  let xH : EuclideanSpace ℝ H := toLp 2 (fun i => x (.inl i))
  let xR : EuclideanSpace ℝ R := toLp 2 (fun j => x (.inr j))
  have hleft : ‖toLp 2 (B *ᵥ xR)‖ ≤ c * ‖xR‖ :=
    (Matrix.l2_opNorm_mulVec B xR).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hright : ‖toLp 2 (C *ᵥ xH)‖ ≤ c * ‖xH‖ :=
    (Matrix.l2_opNorm_mulVec C xH).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  have hsplit := euclidean_sum_norm_sq x
  have hout : ‖Matrix.toEuclideanCLM (n := H ⊕ R) (𝕜 := ℝ) (fromBlocks 0 B C 0) x‖ ^ 2 =
      ‖toLp 2 (B *ᵥ xR)‖ ^ 2 + ‖toLp 2 (C *ᵥ xH)‖ ^ 2 := by
    rw [euclidean_sum_norm_sq]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr,
      xH, xR]
    rfl
  have hl2 := pow_le_pow_left₀ (norm_nonneg _) hleft 2
  have hr2 := pow_le_pow_left₀ (norm_nonneg _) hright 2
  change ‖Matrix.toEuclideanCLM (n := H ⊕ R) (𝕜 := ℝ) (fromBlocks 0 B C 0) x‖ ≤ _
  have htarget : ‖Matrix.toEuclideanCLM (n := H ⊕ R) (𝕜 := ℝ) (fromBlocks 0 B C 0) x‖ ^ 2 ≤
      (c * ‖x‖) ^ 2 := by
    rw [hout, mul_pow]
    dsimp only [xH, xR] at hl2 hr2
    rw [mul_pow] at hl2 hr2
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp htarget

/-- A signed bipartite block has no norm loss from adjoining its transpose. -/
theorem bipartiteBlock_norm_le (B : Matrix H R ℝ) :
    ‖fromBlocks 0 B Bᵀ 0‖ ≤ ‖B‖ := by
  apply offDiagonalBlock_norm_le B Bᵀ (norm_nonneg _) le_rfl
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.l2_opNorm_conjTranspose B).le

/-- Deleting both couplings to a projected subspace costs at most twice one coupling norm. -/
theorem compression_difference_norm_le (D : Matrix R R ℝ) (hD : D.IsHermitian)
    (P : Matrix R R ℝ) (hPt : Pᵀ = P) (hQ : ‖1 - P‖ ≤ 1) :
    ‖D - (1 - P) * D * (1 - P)‖ ≤ 2 * ‖D * P‖ := by
  have hid : D - (1 - P) * D * (1 - P) = D * P + P * D * (1 - P) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hPD : ‖P * D‖ = ‖D * P‖ := by
    have ht : (D * P)ᴴ = P * D := by
      rw [conjTranspose_mul, hD.eq]
      simp only [conjTranspose_eq_transpose_of_trivial, hPt]
    rw [← ht, Matrix.l2_opNorm_conjTranspose]
  rw [hid]
  calc
    _ ≤ ‖D * P‖ + ‖P * D * (1 - P)‖ := norm_add_le _ _
    _ ≤ ‖D * P‖ + ‖P * D‖ * ‖1 - P‖ := add_le_add le_rfl (norm_mul_le _ _)
    _ ≤ ‖D * P‖ + ‖P * D‖ * 1 := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    _ = _ := by rw [hPD]; ring

/-- The truncation approximation costs one crossing error and two residual coupling errors. -/
theorem rightCut_block_difference_norm_le (A : Matrix H H ℝ) (B : Matrix H R ℝ)
    (D : Matrix R R ℝ) (hD : D.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (hDB : ‖D * Bᵀ‖ ≤ a ^ 2) :
    ‖fromBlocks A B Bᵀ D -
      (fromBlocks 0 (B * rightCutProjection B a) (B * rightCutProjection B a)ᵀ 0 +
        fromBlocks 0 0 0 ((1 - rightCutProjection B a) * D * (1 - rightCutProjection B a)))‖ ≤
      ‖A‖ + 3 * a := by
  let P := rightCutProjection B a
  let E := B - B * P
  let T := D - (1 - P) * D * (1 - P)
  have herr := rightCut_errors_nonneg B D ha hDB
  have hE : ‖E‖ ≤ a := herr.1
  have hT : ‖T‖ ≤ 2 * a :=
    (compression_difference_norm_le D hD P (rightCutProjection_transpose B a)
      (rightCutComplement_norm_le B a)).trans (mul_le_mul_of_nonneg_left herr.2 (by norm_num))
  have hid : fromBlocks A B Bᵀ D -
      (fromBlocks 0 (B * P) (B * P)ᵀ 0 + fromBlocks 0 0 0 ((1 - P) * D * (1 - P))) =
      (fromBlocks A 0 0 (0 : Matrix R R ℝ) + fromBlocks 0 E Eᵀ 0) +
        fromBlocks (0 : Matrix H H ℝ) 0 0 T := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [E, T, fromBlocks, Matrix.transpose_apply]
  change ‖fromBlocks A B Bᵀ D -
    (fromBlocks 0 (B * P) (B * P)ᵀ 0 + fromBlocks 0 0 0 ((1 - P) * D * (1 - P)))‖ ≤ _
  rw [hid]
  have hA0 : ‖fromBlocks A 0 0 (0 : Matrix R R ℝ)‖ ≤ ‖A‖ :=
    diagonalBlock_norm_le A 0 (norm_nonneg _) le_rfl (by simp)
  have hT0 : ‖fromBlocks (0 : Matrix H H ℝ) 0 0 T‖ ≤ 2 * a :=
    diagonalBlock_norm_le 0 T (by positivity) (by simp; positivity) hT
  calc
    _ ≤ ‖fromBlocks A 0 0 (0 : Matrix R R ℝ) + fromBlocks 0 E Eᵀ 0‖ +
        ‖fromBlocks (0 : Matrix H H ℝ) 0 0 T‖ := norm_add_le _ _
    _ ≤ (‖fromBlocks A 0 0 (0 : Matrix R R ℝ)‖ + ‖fromBlocks 0 E Eᵀ 0‖) +
        ‖fromBlocks (0 : Matrix H H ℝ) 0 0 T‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖A‖ + a) + 2 * a := add_le_add
      (add_le_add hA0 ((bipartiteBlock_norm_le E).trans hE)) hT0
    _ = _ := by ring

end KKPAsymptotic
