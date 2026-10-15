module
public import OrthogonalCompression
@[expose] public section

/-!
# Orthogonal support splitting of the positive-two energy

The hub bipartite block and the residual compression act on orthogonal
subspaces. Their combined positive-two energy is at most the sum of their
separate positive-two energies, proved variationally with the same PSD lift.
-/

namespace KKPAsymptotic
open Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B P : Matrix V V ℝ}

omit [Fintype V] in
theorem projection_complement_transpose (hPt : Pᵀ = P) : (1 - P)ᵀ = 1 - P := by simp [hPt]

theorem projection_complement_mul (hP2 : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  simp [sub_mul, mul_sub, hP2]

/-- The two projected row components split the full original Frobenius mass. -/
theorem inner_projection_split (hPt : Pᵀ = P) (hP2 : P * P = P) (X : Matrix V V ℝ) :
    BN.inner (P * X) (P * X) + BN.inner ((1 - P) * X) ((1 - P) * X) = BN.inner X X := by
  rw [inner_projection_left hPt hP2 X,
    inner_projection_left (projection_complement_transpose hPt) (projection_complement_mul hP2) X]
  simp only [sub_mul, one_mul, inner_sub_right]
  ring

/-- The two diagonal compression masses together do not exceed the original mass. -/
theorem inner_diagonal_compressions_le (hPt : Pᵀ = P) (hP2 : P * P = P) (X : Matrix V V ℝ) :
    BN.inner (P * X * P) (P * X * P) +
      BN.inner ((1 - P) * X * (1 - P)) ((1 - P) * X * (1 - P)) ≤ BN.inner X X := by
  have hP := inner_projection_right_le hPt hP2 (P * X)
  have hQ := inner_projection_right_le
    (projection_complement_transpose hPt) (projection_complement_mul hP2) ((1 - P) * X)
  exact (add_le_add hP hQ).trans_eq (inner_projection_split hPt hP2 X)

/-- Positive-two energy is subadditive for actual Hermitian matrices with orthogonal supports. -/
theorem positiveTwo_orthogonal_supports_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (P : Matrix V V ℝ) (hPt : Pᵀ = P) (hP2 : P * P = P)
    (hAsupport : P * A * P = A) (hBsupport : (1 - P) * B * (1 - P) = B) :
    BN.F (hA.add hB) ≤ BN.F hA + BN.F hB := by
  let hC := hA.add hB
  let Z := spectralLift hC firstTwoIndices
  let T := P * Z * P
  let U := (1 - P) * Z * (1 - P)
  let S := BN.F hC
  have hZ : Z.PosSemidef := spectralLift_posSemidef hC firstTwoIndices
  have hrZ : Z.rank ≤ 2 := (spectralLift_rank_le hC firstTwoIndices).trans firstTwoIndices_card_le
  have hmass : BN.inner Z Z = S := firstTwo_spectralLift_inner hC
  have hpair : BN.inner (A + B) Z = S := by
    rw [spectralLift_inner_original hC firstTwoIndices]
    exact hmass
  have hPstar : Pᴴ = P := by simpa using hPt
  have hQt := projection_complement_transpose hPt
  have hT : T.PosSemidef := by simpa only [hPstar] using hZ.mul_mul_conjTranspose_same P
  have hU : U.PosSemidef := by
    have hh := hZ.mul_mul_conjTranspose_same (1 - P)
    rw [conjTranspose_sub, conjTranspose_one, hPstar] at hh
    exact hh
  have hrT : T.rank ≤ 2 :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hrZ)
  have hrU : U.rank ≤ 2 :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hrZ)
  have hpA : BN.inner A Z = BN.inner A T := by
    calc
      _ = BN.inner (P * A * P) Z := congrArg (fun X => BN.inner X Z) hAsupport.symm
      _ = _ := inner_compression_pairing hPt A Z
  have hpB : BN.inner B Z = BN.inner B U := by
    calc
      _ = BN.inner ((1 - P) * B * (1 - P)) Z := congrArg (fun X => BN.inner X Z) hBsupport.symm
      _ = _ := inner_compression_pairing hQt B Z
  have ha := BN.GramAux.variational_lemma hA hT hrT
  have hb := BN.GramAux.variational_lemma hB hU hrU
  rw [BN.inner_add_left, hpA, hpB] at hpair
  have hsum : S ≤ Real.sqrt (BN.F hA) * Real.sqrt (BN.inner T T) +
      Real.sqrt (BN.F hB) * Real.sqrt (BN.inner U U) := by linarith
  have hnorm : BN.inner T T + BN.inner U U ≤ S :=
    (inner_diagonal_compressions_le hPt hP2 Z).trans_eq hmass
  have hFA := BN.F_nonneg hA
  have hFB := BN.F_nonneg hB
  have hS : 0 ≤ S := BN.F_nonneg hC
  have ht := inner_self_nonneg T
  have hu := inner_self_nonneg U
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2))
    ![Real.sqrt (BN.F hA), Real.sqrt (BN.F hB)]
    ![Real.sqrt (BN.inner T T), Real.sqrt (BN.inner U U)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.sq_sqrt hFA, Real.sq_sqrt hFB, Real.sq_sqrt ht, Real.sq_sqrt hu] at hcs
  have hsquare := pow_le_pow_left₀ hS hsum 2
  have hproduct := mul_le_mul_of_nonneg_left hnorm (add_nonneg hFA hFB)
  have hfinal : S ^ 2 ≤ (BN.F hA + BN.F hB) * S := hsquare.trans (hcs.trans hproduct)
  change S ≤ _
  nlinarith

end KKPAsymptotic
