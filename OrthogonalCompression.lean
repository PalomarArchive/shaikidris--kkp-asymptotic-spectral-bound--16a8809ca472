module
public import SpectralPerturbation
@[expose] public section

/-!
# Orthogonal compression of the positive-two energy

Symmetric idempotent matrices act as orthogonal projections. Their two-sided
compression contracts Frobenius mass, and the variational characterization
then bounds the actual padded positive-two energy by the original energy.
-/

namespace KKPAsymptotic
open Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A X Y P : Matrix V V ℝ}

omit [DecidableEq V] in
theorem inner_self_nonneg (X : Matrix V V ℝ) : 0 ≤ BN.inner X X := by
  rw [BN.inner_self]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq V] in
theorem inner_sub_left (X Y Z : Matrix V V ℝ) :
    BN.inner (X - Y) Z = BN.inner X Z - BN.inner Y Z := by
  simp [BN.inner, transpose_sub, sub_mul, trace_sub]

omit [DecidableEq V] in
theorem inner_sub_right (X Y Z : Matrix V V ℝ) :
    BN.inner X (Y - Z) = BN.inner X Y - BN.inner X Z := by
  simp [BN.inner, mul_sub, trace_sub]

omit [DecidableEq V] in
theorem inner_transpose_self (X : Matrix V V ℝ) : BN.inner Xᵀ Xᵀ = BN.inner X X := by
  simp only [BN.inner_self, transpose_apply]
  exact Finset.sum_comm

omit [DecidableEq V] in
/-- An orthogonal projection is self-adjoint and idempotent for Frobenius pairing. -/
theorem inner_projection_left (hPt : Pᵀ = P) (hP2 : P * P = P) (X : Matrix V V ℝ) :
    BN.inner (P * X) (P * X) = BN.inner X (P * X) := by
  simp only [BN.inner, transpose_mul, hPt, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P P X, hP2]

omit [DecidableEq V] in
/-- Left multiplication by an orthogonal projection contracts Frobenius mass. -/
theorem inner_projection_left_le (hPt : Pᵀ = P) (hP2 : P * P = P) (X : Matrix V V ℝ) :
    BN.inner (P * X) (P * X) ≤ BN.inner X X := by
  have hn := inner_self_nonneg (X - P * X)
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    BN.inner_comm (P * X) X, ← inner_projection_left hPt hP2 X] at hn
  linarith

omit [DecidableEq V] in
/-- Right multiplication by an orthogonal projection contracts Frobenius mass. -/
theorem inner_projection_right_le (hPt : Pᵀ = P) (hP2 : P * P = P) (X : Matrix V V ℝ) :
    BN.inner (X * P) (X * P) ≤ BN.inner X X := by
  calc
    _ = BN.inner (X * P)ᵀ (X * P)ᵀ := (inner_transpose_self _).symm
    _ = BN.inner (P * Xᵀ) (P * Xᵀ) := by rw [transpose_mul, hPt]
    _ ≤ BN.inner Xᵀ Xᵀ := inner_projection_left_le hPt hP2 Xᵀ
    _ = _ := inner_transpose_self X

omit [DecidableEq V] in
/-- Two-sided orthogonal compression contracts Frobenius mass. -/
theorem inner_compression_le (hPt : Pᵀ = P) (hP2 : P * P = P) (X : Matrix V V ℝ) :
    BN.inner (P * X * P) (P * X * P) ≤ BN.inner X X :=
  (inner_projection_right_le hPt hP2 (P * X)).trans (inner_projection_left_le hPt hP2 X)

omit [DecidableEq V] in
theorem inner_compression_pairing (hPt : Pᵀ = P) (A X : Matrix V V ℝ) :
    BN.inner (P * A * P) X = BN.inner A (P * X * P) := by
  simp only [BN.inner, transpose_mul, hPt, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm P (Aᵀ * (P * X))]
  simp only [Matrix.mul_assoc]

omit [DecidableEq V] in
/-- Compression by a symmetric matrix preserves Hermitian symmetry. -/
theorem isHermitian_compression (hA : A.IsHermitian) (P : Matrix V V ℝ) (hPt : Pᵀ = P) :
    (P * A * P).IsHermitian := by
  have hstar : Pᴴ = P := by simpa using hPt
  simpa only [hstar] using Matrix.isHermitian_mul_mul_conjTranspose P hA

/-- The actual padded positive-two spectral energy decreases under orthogonal compression. -/
theorem positiveTwo_compression_le (hA : A.IsHermitian) (P : Matrix V V ℝ)
    (hPt : Pᵀ = P) (hP2 : P * P = P) :
    BN.F (isHermitian_compression hA P hPt) ≤ BN.F hA := by
  let hC := isHermitian_compression hA P hPt
  let Z := spectralLift hC firstTwoIndices
  let T := P * Z * P
  let S := BN.F hC
  have hZ : Z.PosSemidef := spectralLift_posSemidef hC firstTwoIndices
  have hstar : Pᴴ = P := by simpa using hPt
  have hT : T.PosSemidef := by simpa only [hstar] using hZ.mul_mul_conjTranspose_same P
  have hr : T.rank ≤ 2 :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
      ((spectralLift_rank_le hC firstTwoIndices).trans firstTwoIndices_card_le))
  have hmass : BN.inner Z Z = S := firstTwo_spectralLift_inner hC
  have hnorm : BN.inner T T ≤ S := (inner_compression_le hPt hP2 Z).trans_eq hmass
  have hpair : BN.inner A T = S := by
    rw [← inner_compression_pairing hPt A Z, spectralLift_inner_original hC firstTwoIndices]
    exact hmass
  have hv := BN.GramAux.variational_lemma hA hT hr
  rw [hpair] at hv
  have hS : 0 ≤ S := BN.F_nonneg hC
  have hFA := BN.F_nonneg hA
  have hbound : S ≤ Real.sqrt (BN.F hA) * Real.sqrt S :=
    hv.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) (Real.sqrt_nonneg _))
  have hsq := pow_le_pow_left₀ hS hbound 2
  rw [mul_pow, Real.sq_sqrt hFA, Real.sq_sqrt hS] at hsq
  change S ≤ _
  nlinarith

end KKPAsymptotic
