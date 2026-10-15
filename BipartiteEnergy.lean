module
public import SpectralPerturbation
@[expose] public section

/-!
# Positive spectral energy of a signed bipartite block

The block retained by singular truncation can have signed entries. Its two
largest positive eigenvalues have squared sum at most the squared Frobenius
mass of the rectangular block. The argument uses PSD reflection and the
actual selected spectral lift, without assuming entrywise nonnegativity.
-/

namespace KKPAsymptotic
open Matrix
open scoped Classical
variable {H R : Type*} [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]

/-- Frobenius pairing of two real PSD matrices is nonnegative. -/
theorem inner_nonneg_of_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : Matrix V V ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ BN.inner Y X := by
  have h := inner_le_trace_of_unit_rayleigh (E := -Y) hX 0 (fun x _ => by
    have hn := hY.dotProduct_mulVec_nonneg x
    simpa [Matrix.mulVec, dotProduct] using (neg_nonpos.mpr hn))
  simpa [BN.inner, transpose_neg, neg_mul, trace_neg] using h

/-- The squared cross-block mass of a PSD matrix is at most a quarter of its total mass. -/
theorem four_cross_sq_le_inner {X : Matrix (H ⊕ R) (H ⊕ R) ℝ} (hX : X.PosSemidef) :
    4 * (∑ i : H, ∑ j : R, X (Sum.inl i) (Sum.inr j) ^ 2) ≤ BN.inner X X := by
  let J : Matrix (H ⊕ R) (H ⊕ R) ℝ := diagonal (Sum.elim (fun _ => 1) (fun _ => -1))
  have hJ : Jᴴ = J := by simp [J]
  have hreflection : (J * X * J).PosSemidef := by
    simpa only [hJ] using hX.mul_mul_conjTranspose_same J
  have hinner := inner_nonneg_of_posSemidef hX hreflection
  have hsym (i : H) (j : R) : X (Sum.inr j) (Sum.inl i) = X (Sum.inl i) (Sum.inr j) :=
    (isHermitian_iff_isSymm.mp hX.isHermitian).apply _ _
  have hcross : (∑ j : R, ∑ i : H, X (Sum.inr j) (Sum.inl i) ^ 2) =
      ∑ i : H, ∑ j : R, X (Sum.inl i) (Sum.inr j) ^ 2 := by
    simp_rw [hsym]
    exact Finset.sum_comm
  have hreflect : BN.inner (J * X * J) X =
      (∑ i : H, ∑ j : H, X (Sum.inl i) (Sum.inl j) ^ 2) +
      (∑ i : R, ∑ j : R, X (Sum.inr i) (Sum.inr j) ^ 2) -
      2 * (∑ i : H, ∑ j : R, X (Sum.inl i) (Sum.inr j) ^ 2) := by
    simp only [BN.inner_eq_sum, Fintype.sum_sum_type, J, diagonal_mul, mul_diagonal,
      Sum.elim_inl, Sum.elim_inr, one_mul, mul_one, mul_neg_one,
      neg_mul, ← pow_two, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hcross]
    ring
  have hmass : BN.inner X X =
      (∑ i : H, ∑ j : H, X (Sum.inl i) (Sum.inl j) ^ 2) +
      (∑ i : R, ∑ j : R, X (Sum.inr i) (Sum.inr j) ^ 2) +
      2 * (∑ i : H, ∑ j : R, X (Sum.inl i) (Sum.inr j) ^ 2) := by
    simp only [BN.inner_self, Fintype.sum_sum_type, Finset.sum_add_distrib]
    rw [hcross]
    ring
  rw [hreflect] at hinner
  rw [hmass]
  linarith

omit [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R] in
/-- A signed rectangular block defines a Hermitian bipartite matrix. -/
theorem isHermitian_bipartiteBlock (B : Matrix H R ℝ) :
    (Matrix.fromBlocks 0 B Bᵀ 0).IsHermitian := by
  apply isHermitian_iff_isSymm.mpr
  apply Matrix.IsSymm.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

/-- The spectral energy of the retained signed bipartite block is bounded by its edge mass. -/
theorem positiveTwo_bipartiteBlock_le (B : Matrix H R ℝ) :
    BN.F (isHermitian_bipartiteBlock B) ≤ ∑ i : H, ∑ j : R, B i j ^ 2 := by
  let C := Matrix.fromBlocks 0 B Bᵀ 0
  let hC := isHermitian_bipartiteBlock B
  let Z := spectralLift hC firstTwoIndices
  let S := BN.F hC
  have hZ : Z.PosSemidef := spectralLift_posSemidef hC firstTwoIndices
  have hmass : BN.inner Z Z = S := firstTwo_spectralLift_inner hC
  have hpair : BN.inner C Z = S := by
    rw [spectralLift_inner_original hC firstTwoIndices]
    exact hmass
  have hsym (i : H) (j : R) : Z (Sum.inr j) (Sum.inl i) = Z (Sum.inl i) (Sum.inr j) :=
    (isHermitian_iff_isSymm.mp hZ.isHermitian).apply _ _
  have hpair' : BN.inner C Z = 2 * ∑ i : H, ∑ j : R, B i j * Z (Sum.inl i) (Sum.inr j) := by
    simp only [BN.inner_eq_sum, C, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, transpose_apply, hsym]
    rw [show (∑ j : R, ∑ i : H, B i j * Z (Sum.inl i) (Sum.inr j)) =
        ∑ i : H, ∑ j : R, B i j * Z (Sum.inl i) (Sum.inr j) from Finset.sum_comm]
    ring
  have hcs : (∑ i : H, ∑ j : R, B i j * Z (Sum.inl i) (Sum.inr j)) ^ 2 ≤
      (∑ i : H, ∑ j : R, B i j ^ 2) *
        ∑ i : H, ∑ j : R, Z (Sum.inl i) (Sum.inr j) ^ 2 := by
    simpa only [Fintype.sum_prod_type] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (H × R))
        (fun p => B p.1 p.2) (fun p => Z (Sum.inl p.1) (Sum.inr p.2))
  have hcross := four_cross_sq_le_inner hZ
  rw [hmass] at hcross
  have hq : 0 ≤ ∑ i : H, ∑ j : R, B i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod := mul_le_mul_of_nonneg_left hcross hq
  have hS : 0 ≤ S := BN.F_nonneg hC
  rw [hpair'] at hpair
  change S ≤ _
  nlinarith

end KKPAsymptotic
