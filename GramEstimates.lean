module
public import GramInput
public import LowDegreeTransfer
@[expose] public section

/-!
# Rank-two Gram estimates for weighted deletion

These estimates supply the trace normalization and entrywise loss bounds for
the flat Gram step. They hold for actual positive semidefinite matrices;
weighted clique deletion itself is a separate combinatorial obligation.
-/

namespace KKPAsymptotic
open Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rank at most two bounds the squared trace by twice the Frobenius mass. -/
theorem rankTwo_trace_sq_le_two_inner {X : Matrix V V ℝ} (hX : X.PosSemidef)
    (hr : X.rank ≤ 2) : X.trace ^ 2 ≤ 2 * BN.inner X X := by
  by_cases hnt : Nontrivial V
  · letI := hnt
    obtain ⟨u, v, a, b, hb, hba, hu, hv, huv, hx⟩ := BN.GramAux.exists_rankTwo_writing hX hr
    have hut : (vecMulVec u u).trace = 1 := by
      simpa [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct] using hu
    have hvt : (vecMulVec v v).trace = 1 := by
      simpa [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct] using hv
    rw [hx, BN.GramAux.inner_self_rankTwo hu hv huv]
    simp only [trace_add, trace_smul, hut, hvt, smul_eq_mul, mul_one]
    nlinarith [sq_nonneg (a - b)]
  · letI : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    by_cases hn : Nonempty V
    · letI := hn
      letI : Unique V := ⟨⟨Classical.arbitrary V⟩, fun i => Subsingleton.elim i _⟩
      simp only [Matrix.trace, Matrix.diag_apply, BN.inner_self, Fintype.sum_unique]
      nlinarith [sq_nonneg (X default default)]
    · letI : IsEmpty V := not_nonempty_iff.mp hn
      simp [Matrix.trace, BN.inner_self]

/-- The entrywise Cauchy–Schwarz bound for a rank-two PSD Gram matrix. -/
theorem rankTwo_entry_sq_le_diag_mul {X : Matrix V V ℝ} (hX : X.PosSemidef)
    (hr : X.rank ≤ 2) (i j : V) : X i j ^ 2 ≤ X i i * X j j := by
  by_cases hnt : Nontrivial V
  · letI := hnt
    obtain ⟨u, v, a, b, hb, hba, hu, hv, huv, hx⟩ := BN.GramAux.exists_rankTwo_writing hX hr
    rw [hx]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have ha := hb.trans hba
    nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u i * v j - v i * u j))]
  · letI : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim j i]
    simp [pow_two]

theorem rankTwo_positive_entry_sq_le_diag_mul {X : Matrix V V ℝ} (hX : X.PosSemidef)
    (hr : X.rank ≤ 2) (i j : V) : (max (X i j) 0) ^ 2 ≤ X i i * X j j := by
  by_cases he : 0 ≤ X i j
  · simpa [max_eq_left he] using rankTwo_entry_sq_le_diag_mul hX hr i j
  · simpa [max_eq_right (le_of_not_ge he)] using
      mul_nonneg (hX.diag_nonneg (i := i)) (hX.diag_nonneg (i := j))

/-- The full positive spectral lift of a PSD matrix is the matrix itself. -/
theorem spectralLift_univ_eq_of_posSemidef {X : Matrix V V ℝ} (hX : X.PosSemidef) :
    spectralLift hX.isHermitian Finset.univ = X := by
  have hd : diagonal (spectralCutWeight hX.isHermitian Finset.univ) =
      diagonal hX.isHermitian.eigenvalues := by
    congr 1
    funext i
    simp [spectralCutWeight, max_eq_left (hX.eigenvalues_nonneg i)]
  rw [spectralLift, hd]
  simpa [Function.comp_def] using hX.isHermitian.spectral_theorem.symm

/-- Positive Frobenius mass makes trace normalization legitimate. -/
theorem trace_pos_of_inner_pos {X : Matrix V V ℝ} (hX : X.PosSemidef)
    (hm : 0 < BN.inner X X) : 0 < X.trace := by
  have ht : 0 ≤ X.trace := Finset.sum_nonneg fun i _ => hX.diag_nonneg (i := i)
  have hlo : BN.inner X X ≤ X.trace ^ 2 := by
    have h := spectralLift_inner_le_trace_sq hX.isHermitian Finset.univ
    simpa only [spectralLift_univ_eq_of_posSemidef hX] using h
  nlinarith

end KKPAsymptotic
