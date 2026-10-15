module
public import SingularTruncation
public import BlockOperatorNorm
public import Mathlib.Combinatorics.SimpleGraph.Copy
@[expose] public section

/-!
# Spectral separation of hub and residual coordinates

This module transports the singular truncation to actual block matrices.
The residual energy is the padded positive-two statistic; no positivity or
dimension assumptions are imposed on the retained rectangular block.
-/

namespace KKPAsymptotic
open Matrix
open scoped Classical Matrix.Norms.L2Operator
variable {H R : Type*} [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]

omit [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R] in
/-- A symmetric two-block matrix is Hermitian. -/
theorem isHermitian_fullBlock {A : Matrix H H ℝ} {D : Matrix R R ℝ}
    (hA : A.IsHermitian) (B : Matrix H R ℝ) (hD : D.IsHermitian) :
    (fromBlocks A B Bᵀ D).IsHermitian := by
  apply isHermitian_iff_isSymm.mpr
  apply Matrix.IsSymm.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact (isHermitian_iff_isSymm.mp hA).apply _ _
  · rfl
  · rfl
  · exact (isHermitian_iff_isSymm.mp hD).apply _ _

omit [DecidableEq H] [DecidableEq R] in
/-- The full matrix mass retains both copies of the crossing mass. -/
theorem inner_fullBlock (A : Matrix H H ℝ) (B : Matrix H R ℝ) (D : Matrix R R ℝ) :
    BN.inner (fromBlocks A B Bᵀ D) (fromBlocks A B Bᵀ D) =
      BN.inner A A + 2 * (∑ i : H, ∑ j : R, B i j ^ 2) + BN.inner D D := by
  simp only [BN.inner_self, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    transpose_apply, Finset.sum_add_distrib]
  rw [show (∑ j : R, ∑ i : H, B i j ^ 2) =
    ∑ i : H, ∑ j : R, B i j ^ 2 from Finset.sum_comm]
  ring

omit [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R] in
/-- Zero padding a Hermitian residual block gives a Hermitian matrix. -/
theorem isHermitian_residualBlock {D : Matrix R R ℝ} (hD : D.IsHermitian) :
    (fromBlocks (0 : Matrix H H ℝ) 0 0 D).IsHermitian := by
  apply isHermitian_iff_isSymm.mpr
  apply Matrix.IsSymm.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;> simp only [fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply]
  exact (isHermitian_iff_isSymm.mp hD).apply _ _

/-- Adding isolated coordinates cannot increase the residual positive-two energy. -/
theorem positiveTwo_residualBlock_le {D : Matrix R R ℝ} (hD : D.IsHermitian) :
    BN.F (isHermitian_residualBlock (H := H) hD) ≤ BN.F hD := by
  let C := fromBlocks (0 : Matrix H H ℝ) 0 0 D
  let hC := isHermitian_residualBlock (H := H) hD
  let Z := spectralLift hC firstTwoIndices
  let T := Z.submatrix Sum.inr Sum.inr
  let S := BN.F hC
  have hZ : Z.PosSemidef := spectralLift_posSemidef hC firstTwoIndices
  have hT : T.PosSemidef := hZ.submatrix Sum.inr
  have hr : T.rank ≤ 2 := (rank_submatrix_le _ _ _).trans
    ((spectralLift_rank_le hC firstTwoIndices).trans firstTwoIndices_card_le)
  have hmass : BN.inner Z Z = S := firstTwo_spectralLift_inner hC
  have hnorm : BN.inner T T ≤ S := by
    rw [← hmass, BN.inner_self, BN.inner_self]
    simp only [Fintype.sum_sum_type, Matrix.submatrix_apply, T,
      Finset.sum_add_distrib]
    have h1 : 0 ≤ ∑ i : H, ∑ j : H, Z (.inl i) (.inl j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i : H, ∑ j : R, Z (.inl i) (.inr j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : 0 ≤ ∑ i : R, ∑ j : H, Z (.inr i) (.inl j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hpair : BN.inner D T = S := by
    have hp : BN.inner C Z = S := by
      rw [spectralLift_inner_original hC firstTwoIndices]
      exact hmass
    simpa only [BN.inner_eq_sum, C, T, Fintype.sum_sum_type,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, Matrix.submatrix_apply] using hp
  have hv := BN.GramAux.variational_lemma hD hT hr
  rw [hpair] at hv
  have hS := BN.F_nonneg hC
  have hF := BN.F_nonneg hD
  have hb : S ≤ Real.sqrt (BN.F hD) * Real.sqrt S :=
    hv.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) (Real.sqrt_nonneg _))
  have hs := pow_le_pow_left₀ hS hb 2
  rw [mul_pow, Real.sq_sqrt hF, Real.sq_sqrt hS] at hs
  change S ≤ _
  nlinarith

/-- The retained bipartite part and the residual compression have orthogonal supports. -/
theorem positiveTwo_separatedBlock_le (B : Matrix H R ℝ) {D : Matrix R R ℝ}
    (hD : D.IsHermitian) (P : Matrix R R ℝ) (hPt : Pᵀ = P) (hP2 : P * P = P) :
    BN.F ((isHermitian_bipartiteBlock (B * P)).add
      (isHermitian_residualBlock (H := H)
        (isHermitian_compression hD (1 - P) (projection_complement_transpose hPt)))) ≤
      (∑ i : H, ∑ j : R, (B * P) i j ^ 2) + BN.F hD := by
  let J := fromBlocks (1 : Matrix H H ℝ) 0 0 P
  let C := fromBlocks 0 (B * P) (B * P)ᵀ 0
  let E := fromBlocks (0 : Matrix H H ℝ) 0 0 ((1 - P) * D * (1 - P))
  have hJt : Jᵀ = J := by simp [J, fromBlocks_transpose, hPt]
  have hJ2 : J * J = J := by simp [J, fromBlocks_multiply, hP2]
  have hCs : J * C * J = C := by
    simp only [J, C, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, transpose_mul, hPt,
      Matrix.mul_assoc, hP2]
    rw [← Matrix.mul_assoc P P Bᵀ, hP2]
  have hEs : (1 - J) * E * (1 - J) = E := by
    have hcomp : (1 : Matrix (H ⊕ R) (H ⊕ R) ℝ) - J = fromBlocks 0 0 0 (1 - P) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply]
    rw [hcomp]
    simp only [E, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add,
      add_zero, Matrix.mul_assoc]
    congr 1
    calc
      _ = ((1 - P) * (1 - P)) * D * ((1 - P) * (1 - P)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by simp only [projection_complement_mul hP2, Matrix.mul_assoc]
  have hs := positiveTwo_orthogonal_supports_le (isHermitian_bipartiteBlock (B * P))
    (isHermitian_residualBlock (H := H)
      (isHermitian_compression hD (1 - P) (projection_complement_transpose hPt))) J hJt hJ2 hCs hEs
  have hres := (positiveTwo_residualBlock_le (H := H)
    (isHermitian_compression hD (1 - P) (projection_complement_transpose hPt))).trans
      (positiveTwo_compression_le hD (1 - P)
        (projection_complement_transpose hPt) (projection_complement_mul hP2))
  exact hs.trans (add_le_add (positiveTwo_bipartiteBlock_le (B * P)) hres)

/-- Singular truncation retains at most the crossing mass plus the original residual energy. -/
theorem positiveTwo_rightCutBlock_le (B : Matrix H R ℝ) {D : Matrix R R ℝ}
    (hD : D.IsHermitian) (a : ℝ) :
    BN.F ((isHermitian_bipartiteBlock (B * rightCutProjection B a)).add
      (isHermitian_residualBlock (H := H)
        (isHermitian_compression hD (1 - rightCutProjection B a)
          (projection_complement_transpose (rightCutProjection_transpose B a))))) ≤
      (∑ i : H, ∑ j : R, B i j ^ 2) + BN.F hD :=
  (positiveTwo_separatedBlock_le B hD _ (rightCutProjection_transpose B a)
    (rightCutProjection_mul B a)).trans (add_le_add (rightCut_mass_le B a) le_rfl)

/-- Spectral separation for a symmetric block matrix with a concrete mass budget.
The projection and all retained-block estimates are constructed internally. -/
theorem positiveTwo_block_separation {A : Matrix H H ℝ} (hA : A.IsHermitian)
    (B : Matrix H R ℝ) {D : Matrix R R ℝ} (hD : D.IsHermitian)
    {m a : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hDB : ‖D * Bᵀ‖ ≤ a ^ 2)
    (hmass : BN.inner (fromBlocks A B Bᵀ D) (fromBlocks A B Bᵀ D) ≤ 2 * m) :
    BN.F (isHermitian_fullBlock hA B hD) ≤
      (∑ i : H, ∑ j : R, B i j ^ 2) + BN.F hD +
        4 * Real.sqrt 2 * Real.sqrt m * (‖A‖ + 3 * a) := by
  let P := rightCutProjection B a
  let hC := (isHermitian_bipartiteBlock (B * P)).add
    (isHermitian_residualBlock (H := H)
      (isHermitian_compression hD (1 - P)
        (projection_complement_transpose (rightCutProjection_transpose B a))))
  have hCmass : BN.F hC ≤ (∑ i : H, ∑ j : R, B i j ^ 2) + BN.F hD :=
    positiveTwo_rightCutBlock_le B hD a
  have hsum : (∑ i : H, ∑ j : R, B i j ^ 2) + BN.F hD ≤ 2 * m := by
    have hfull := inner_fullBlock A B D
    have hnonneg := inner_self_nonneg A
    have hBmass : 0 ≤ ∑ i : H, ∑ j : R, B i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hDmass := positiveTwo_le_inner hD
    linarith
  have hR : 0 ≤ 2 * Real.sqrt m := by positivity
  have hR2 : 2 * m ≤ (2 * Real.sqrt m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm]
    nlinarith
  have hAbound : BN.F (isHermitian_fullBlock hA B hD) ≤ (2 * Real.sqrt m) ^ 2 :=
    ((positiveTwo_le_inner (isHermitian_fullBlock hA B hD)).trans hmass).trans hR2
  have hCbound : BN.F hC ≤ (2 * Real.sqrt m) ^ 2 := (hCmass.trans hsum).trans hR2
  have hpert := positiveTwo_le_opNorm (isHermitian_fullBlock hA B hD) hC
    (2 * Real.sqrt m) hR hAbound hCbound
  have hnorm := rightCut_block_difference_norm_le A B D hD ha hDB
  have hcoeff : 0 ≤ 2 * Real.sqrt 2 * (2 * Real.sqrt m) := by positivity
  have herr := mul_le_mul_of_nonneg_left hnorm hcoeff
  change BN.F (isHermitian_fullBlock hA B hD) ≤ _
  have hcombine := add_le_add hCmass herr
  apply hpert.trans
  calc
    _ ≤ (∑ i : H, ∑ j : R, B i j ^ 2) + BN.F hD +
        (2 * Real.sqrt 2 * (2 * Real.sqrt m)) * (‖A‖ + 3 * a) := hcombine
    _ = _ := by ring

omit [Fintype H] [DecidableEq H] [DecidableEq R] in
/-- Multiplication by a crossing block with entries in `[0,1]` is controlled by residual degrees. -/
theorem adjacency_crossProduct_entry_le (G : SimpleGraph R) [DecidableRel G.Adj]
    (B : Matrix H R ℝ) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) (j : R) (i : H) :
    0 ≤ (G.adjMatrix ℝ * Bᵀ) j i ∧
      (G.adjMatrix ℝ * Bᵀ) j i ≤ (G.degree j : ℝ) := by
  rw [Matrix.mul_apply]
  constructor
  · apply Finset.sum_nonneg
    intro k _
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp only [one_mul, zero_mul, transpose_apply, le_refl]
    exact (hB i k).1
  · have hdeg : (G.degree j : ℝ) = ∑ k : R, if G.Adj j k then (1 : ℝ) else 0 := by
      exact_mod_cast G.degree_eq_sum_if_adj j
    rw [hdeg]
    apply Finset.sum_le_sum
    intro k _
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp only [one_mul, zero_mul, transpose_apply, le_refl]
    exact (hB i k).2

omit [DecidableEq R] in
/-- The actual residual graph supplies the load-bearing product estimate for singular separation. -/
theorem adjacency_crossProduct_norm_sq_le (G : SimpleGraph R) [DecidableRel G.Adj]
    (B : Matrix H R ℝ) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) :
    ‖G.adjMatrix ℝ * Bᵀ‖ ^ 2 ≤
      2 * (Fintype.card H : ℝ) * (G.maxDegree : ℝ) * (G.edgeFinset.card : ℝ) := by
  have hs : ∑ j : R, (G.degree j : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  calc
    _ ≤ ∑ j : R, ∑ i : H, (G.adjMatrix ℝ * Bᵀ) j i ^ 2 := rectangular_opNorm_sq_le _
    _ ≤ ∑ j : R, ∑ _i : H, (G.degree j : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (adjacency_crossProduct_entry_le G B hB j i).1
        (adjacency_crossProduct_entry_le G B hB j i).2 2
    _ = (Fintype.card H : ℝ) * ∑ j : R, (G.degree j : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (Fintype.card H : ℝ) * ∑ j : R, (G.maxDegree : ℝ) * (G.degree j : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      have hd : (G.degree j : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree j
      nlinarith [show (0 : ℝ) ≤ G.degree j by positivity]
    _ = _ := by rw [← Finset.mul_sum, hs]; ring

/-- The hub adjacency norm is bounded by the number of hub vertices. -/
theorem adjacency_opNorm_le_card (G : SimpleGraph H) [DecidableRel G.Adj] :
    ‖G.adjMatrix ℝ‖ ≤ (Fintype.card H : ℝ) := by
  have hb : ∑ i : H, ∑ j : H, (G.adjMatrix ℝ) i j ^ 2 ≤ (Fintype.card H : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _i : H, ∑ _j : H, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [SimpleGraph.adjMatrix_apply]
        split_ifs <;> norm_num
      _ = _ := by simp [pow_two]
  have hn := (rectangular_opNorm_sq_le (G.adjMatrix ℝ)).trans hb
  nlinarith [norm_nonneg (G.adjMatrix ℝ), show (0 : ℝ) ≤ Fintype.card H by positivity]

/-- Hub separation on actual sum coordinates, before rescaling the fourth root.
The zero residual degree case is included by the zero-cutoff construction. -/
theorem graph_sum_hub_separation_raw (G : SimpleGraph (H ⊕ R)) [DecidableRel G.Adj] :
    let D := G.comap (Sum.inr : R → H ⊕ R)
    let B := (G.adjMatrix ℝ).submatrix Sum.inl Sum.inr
    let m := (G.edgeFinset.card : ℝ)
    BN.F (G.isHermitian_adjMatrix ℝ) ≤
      (∑ i : H, ∑ j : R, B i j ^ 2) + BN.F (D.isHermitian_adjMatrix ℝ) +
        4 * Real.sqrt 2 * Real.sqrt m * ((Fintype.card H : ℝ) +
          3 * Real.sqrt (Real.sqrt (2 * (Fintype.card H : ℝ) * (D.maxDegree : ℝ) * m))) := by
  classical
  let J := G.comap (Sum.inl : H → H ⊕ R)
  let D := G.comap (Sum.inr : R → H ⊕ R)
  let B := (G.adjMatrix ℝ).submatrix Sum.inl Sum.inr
  let m := (G.edgeFinset.card : ℝ)
  let W := 2 * (Fintype.card H : ℝ) * (D.maxDegree : ℝ) * m
  let a := Real.sqrt (Real.sqrt W)
  have hm : 0 ≤ m := by positivity
  have hW : 0 ≤ W := by positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hblock : fromBlocks (J.adjMatrix ℝ) B Bᵀ (D.adjMatrix ℝ) = G.adjMatrix ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · exact (isHermitian_iff_isSymm.mp (G.isHermitian_adjMatrix ℝ)).apply _ _
    · rfl
  have hmass : BN.inner (fromBlocks (J.adjMatrix ℝ) B Bᵀ (D.adjMatrix ℝ))
      (fromBlocks (J.adjMatrix ℝ) B Bᵀ (D.adjMatrix ℝ)) = 2 * m := by
    rw [hblock]
    exact BN.inner_adjMatrix_self G
  have hBm : 0 ≤ ∑ i : H, ∑ j : R, B i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDm : (D.edgeFinset.card : ℝ) ≤ m := by
    rw [inner_fullBlock, BN.inner_adjMatrix_self, BN.inner_adjMatrix_self] at hmass
    have hJm : 0 ≤ (J.edgeFinset.card : ℝ) := by positivity
    linarith
  have hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1 := by
    intro i j
    change 0 ≤ (G.adjMatrix ℝ) (.inl i) (.inr j) ∧
      (G.adjMatrix ℝ) (.inl i) (.inr j) ≤ 1
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hDBsq : ‖D.adjMatrix ℝ * Bᵀ‖ ^ 2 ≤ W :=
    (adjacency_crossProduct_norm_sq_le D B hB).trans
      (mul_le_mul_of_nonneg_left hDm (by positivity))
  have hDB : ‖D.adjMatrix ℝ * Bᵀ‖ ≤ a ^ 2 := by
    have hs := Real.sq_sqrt hW
    have ha2 : a ^ 2 = Real.sqrt W := Real.sq_sqrt (Real.sqrt_nonneg W)
    rw [ha2]
    nlinarith [norm_nonneg (D.adjMatrix ℝ * Bᵀ), Real.sqrt_nonneg W]
  have hsep := positiveTwo_block_separation (J.isHermitian_adjMatrix ℝ) B
    (D.isHermitian_adjMatrix ℝ) hm ha hDB hmass.le
  have hcoeff : 0 ≤ 4 * Real.sqrt 2 * Real.sqrt m := by positivity
  have hnorm := add_le_add (adjacency_opNorm_le_card J) (le_refl (3 * a))
  have herr := mul_le_mul_of_nonneg_left hnorm hcoeff
  have hsep' : BN.F (G.isHermitian_adjMatrix ℝ) ≤
      (∑ i : H, ∑ j : R, B i j ^ 2) + BN.F (D.isHermitian_adjMatrix ℝ) +
        4 * Real.sqrt 2 * Real.sqrt m * (‖J.adjMatrix ℝ‖ + 3 * a) := by
    simpa only [hblock] using hsep
  exact hsep'.trans (add_le_add le_rfl herr)

end KKPAsymptotic
