module
public import PositiveTwoLift
@[expose] public section

/-!
# Low-degree transfer from a flat Gram estimate

The spectral lift and its ordered energy are concrete. The only estimate
assumed here is the flat Gram bound, to be supplied by weighted clique removal
and the proved rank-two Gram theorem. This module does not assume a graph
spectral bound or prove the full uniform degree-penalized target.
-/

namespace KKPAsymptotic
open Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge Cauchy–Schwarz applied to the actual spectral lift, counting each edge twice. -/
theorem adjacency_spectralLift_cauchy_schwarz (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) :
    BN.inner (spectralLift (G.isHermitian_adjMatrix ℝ) s)
        (spectralLift (G.isHermitian_adjMatrix ℝ) s) ^ 2 ≤
      2 * (G.edgeFinset.card : ℝ) *
        ∑ i, ∑ j, G.adjMatrix ℝ i j *
          (max (spectralLift (G.isHermitian_adjMatrix ℝ) s i j) 0) ^ 2 := by
  let A := G.adjMatrix ℝ
  let Z := spectralLift (G.isHermitian_adjMatrix ℝ) s
  have haa (i j : V) : A i j * A i j = A i j := by
    by_cases h : G.Adj i j <;> simp [A, SimpleGraph.adjMatrix_apply, h]
  have han (i j : V) : 0 ≤ A i j := by
    by_cases h : G.Adj i j <;> simp [A, SimpleGraph.adjMatrix_apply, h]
  have hfg (i j : V) : A i j * (A i j * max (Z i j) 0) = A i j * max (Z i j) 0 := by
    rw [← mul_assoc, haa]
  have hg (i j : V) : (A i j * max (Z i j) 0) ^ 2 = A i j * (max (Z i j) 0) ^ 2 := by
    rw [mul_pow, pow_two (A i j), haa]
  have hm : (∑ i, ∑ j, A i j ^ 2) = 2 * (G.edgeFinset.card : ℝ) := by
    simpa only [BN.inner_self] using BN.inner_adjMatrix_self G
  have hc : (∑ i, ∑ j, A i j * (A i j * max (Z i j) 0)) ^ 2 ≤
      (∑ i, ∑ j, A i j ^ 2) * ∑ i, ∑ j, (A i j * max (Z i j) 0) ^ 2 := by
    simpa only [Fintype.sum_prod_type] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
        (fun p => A p.1 p.2) (fun p => A p.1 p.2 * max (Z p.1 p.2) 0)
  simp_rw [hfg, hg, hm] at hc
  have hnn : 0 ≤ BN.inner A Z := by
    rw [spectralLift_inner_original (G.isHermitian_adjMatrix ℝ) s, spectralLift_inner_self]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : BN.inner A Z ≤ ∑ i, ∑ j, A i j * max (Z i j) 0 := by
    rw [BN.inner_eq_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le_max_left _ _) (han i j)
  have hs : BN.inner A Z ^ 2 ≤ (∑ i, ∑ j, A i j * max (Z i j) 0) ^ 2 := by
    nlinarith
  rw [spectralLift_inner_original (G.isHermitian_adjMatrix ℝ) s] at hs
  exact hs.trans hc

/-- The finite flat-Gram interface needed by the low-degree argument. -/
noncomputable def FlatGramControl (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ ε η : ℝ) : Prop :=
  ∀ X : Matrix V V ℝ, X.PosSemidef → X.rank ≤ 2 → 0 < BN.inner X X →
    (∀ v, X v v / X.trace ≤ η) →
    (∑ i, ∑ j, G.adjMatrix ℝ i j * (max (X i j) 0) ^ 2) ≤ (κ + ε) * BN.inner X X

/-- Quantitative low-degree transfer with the explicit threshold `η² m`. -/
theorem lowDegree_of_flatGram (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ ε η : ℝ) (hκ : 1 / 2 ≤ κ) (hε : 0 ≤ ε) (hη : 0 < η)
    (hflat : FlatGramControl G κ ε η)
    (hdegree : (G.maxDegree : ℝ) ≤ η ^ 2 * (G.edgeFinset.card : ℝ)) :
    BN.F (G.isHermitian_adjMatrix ℝ) ≤ 2 * (κ + ε) * (G.edgeFinset.card : ℝ) := by
  let Z := spectralLift (G.isHermitian_adjMatrix ℝ) firstTwoIndices
  let S := BN.inner Z Z
  have henergy : S = BN.F (G.isHermitian_adjMatrix ℝ) := firstTwo_spectralLift_inner _
  have hm : 0 ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  by_cases hsmall : S ≤ (G.edgeFinset.card : ℝ)
  · rw [← henergy]
    exact hsmall.trans (by nlinarith)
  · have hlarge : (G.edgeFinset.card : ℝ) < S := lt_of_not_ge hsmall
    have hS : 0 < S := hm.trans_lt hlarge
    have hdiag : ∀ v, Z v v / Z.trace ≤ η := by
      intro v
      apply (adjacency_spectralLift_flatness G firstTwoIndices hS v).trans
      apply (Real.sqrt_le_left hη.le).mpr
      apply (div_le_iff₀ hS).mpr
      exact hdegree.trans (mul_le_mul_of_nonneg_left hlarge.le (sq_nonneg η))
    have hgram := hflat Z (spectralLift_posSemidef _ _)
      ((spectralLift_rank_le _ _).trans firstTwoIndices_card_le) hS hdiag
    have hcs := adjacency_spectralLift_cauchy_schwarz G firstTwoIndices
    have hmul : S * S ≤ (2 * (κ + ε) * (G.edgeFinset.card : ℝ)) * S := by
      calc
        S * S = S ^ 2 := (pow_two S).symm
        _ ≤ 2 * (G.edgeFinset.card : ℝ) *
            ∑ i, ∑ j, G.adjMatrix ℝ i j * (max (Z i j) 0) ^ 2 := hcs
        _ ≤ 2 * (G.edgeFinset.card : ℝ) * ((κ + ε) * S) :=
          mul_le_mul_of_nonneg_left hgram (by positivity)
        _ = _ := by ring
    rw [← henergy]
    exact (mul_le_mul_iff_left₀ hS).mp hmul

end KKPAsymptotic
