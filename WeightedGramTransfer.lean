module
public import GramEstimates
@[expose] public section

/-!
# Flat Gram control from weighted clique deletion

The deletion cost here is an ordered sum. A bound of `ε/2` therefore
corresponds to the manuscript's unordered cost `ε/4`. The argument proves
the matrix transfer using the checked BN Gram theorem. Deriving weighted
clique deletion from ordinary removal is still a separate proof obligation.
-/

namespace KKPAsymptotic
open Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted deletion for flat probability vectors, with an ordered deletion cost. -/
noncomputable def WeightedCliqueDeletion (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (δ η : ℝ) : Prop :=
  ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, p i ≤ η) →
    ∃ H : SimpleGraph V, H ≤ G ∧ H.CliqueFree (r + 1) ∧
      (∑ i, ∑ j, if G.Adj i j ∧ ¬H.Adj i j then p i * p j else 0) ≤ δ

theorem turanFactor_le_of_cliqueFree (H : SimpleGraph V) [Nonempty V]
    (r : ℕ) (hr : 2 ≤ r) (hfree : H.CliqueFree (r + 1)) :
    BN.turanFactor H ≤ 1 - 1 / (r : ℝ) := by
  have hn : H.cliqueNum ≤ r := by
    by_contra h
    have hc : r + 1 ≤ H.cliqueNum := by omega
    obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
    exact (SimpleGraph.CliqueFree.mono hc hfree) s hs
  have hp : 0 < (H.cliqueNum : ℝ) := by
    have h := BN.SimpleGraph.one_le_cliqueNum H
    exact_mod_cast (by omega : 0 < H.cliqueNum)
  unfold BN.turanFactor
  exact sub_le_sub_left (one_div_le_one_div_of_le hp (by exact_mod_cast hn)) 1

/-- The ordered positive Gram sum lost by deleting edges is bounded by diagonal products. -/
theorem positiveGram_deletion_loss (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hHG : H ≤ G) {X : Matrix V V ℝ}
    (hX : X.PosSemidef) (hr : X.rank ≤ 2) :
    (∑ i, ∑ j, G.adjMatrix ℝ i j * (max (X i j) 0) ^ 2) -
        (∑ i, ∑ j, H.adjMatrix ℝ i j * (max (X i j) 0) ^ 2) ≤
      ∑ i, ∑ j, if G.Adj i j ∧ ¬H.Adj i j then X i i * X j j else 0 := by
  have hpoint (i j : V) :
      G.adjMatrix ℝ i j * (max (X i j) 0) ^ 2 -
          H.adjMatrix ℝ i j * (max (X i j) 0) ^ 2 ≤
        if G.Adj i j ∧ ¬H.Adj i j then X i i * X j j else 0 := by
    by_cases hg : G.Adj i j
    · by_cases hh : H.Adj i j
      · simp [SimpleGraph.adjMatrix_apply, hg, hh]
      · simpa [SimpleGraph.adjMatrix_apply, hg, hh] using
          rankTwo_positive_entry_sq_le_diag_mul hX hr i j
    · have hh : ¬H.Adj i j := fun h => hg (hHG h)
      simp [SimpleGraph.adjMatrix_apply, hg, hh]
  calc
    _ = ∑ i, ∑ j, (G.adjMatrix ℝ i j * (max (X i j) 0) ^ 2 -
        H.adjMatrix ℝ i j * (max (X i j) 0) ^ 2) := by
      simp only [Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j

/-- The flat Gram lemma, with its explicit constant, from the combinatorial deletion interface. -/
theorem flatGram_of_weightedCliqueDeletion (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 2 ≤ r) (ε η : ℝ) (hε : 0 ≤ ε)
    (hdelete : WeightedCliqueDeletion G r (ε / 2) η) :
    FlatGramControl G (1 - 1 / (r : ℝ)) ε η := by
  intro X hX hRank hMass hFlat
  by_cases hn : Nonempty V
  · haveI := hn
    have ht := trace_pos_of_inner_pos hX hMass
    let p : V → ℝ := fun i => X i i / X.trace
    have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hX.diag_nonneg (i := i)) ht.le
    have hsum : (∑ i, p i) = 1 := by
      change (∑ i, X i i / X.trace) = 1
      rw [← Finset.sum_div]
      change X.trace / X.trace = 1
      exact div_self ht.ne'
    obtain ⟨H, hHG, hFree, hCost⟩ := hdelete p hp hsum hFlat
    letI : DecidableRel H.Adj := Classical.decRel _
    have hnormalize :
        (∑ i, ∑ j, if G.Adj i j ∧ ¬H.Adj i j then X i i * X j j else 0) =
          X.trace ^ 2 * ∑ i, ∑ j, if G.Adj i j ∧ ¬H.Adj i j then p i * p j else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : G.Adj i j ∧ ¬H.Adj i j
      · simp only [ite_eq_left he, p]
        field_simp [ht.ne']
      · simp [he]
    have hLoss := positiveGram_deletion_loss G H hHG hX hRank
    rw [hnormalize] at hLoss
    have hCostBound : X.trace ^ 2 *
        (∑ i, ∑ j, if G.Adj i j ∧ ¬H.Adj i j then p i * p j else 0) ≤ ε * BN.inner X X := by
      calc
        _ ≤ X.trace ^ 2 * (ε / 2) := mul_le_mul_of_nonneg_left hCost (sq_nonneg _)
        _ ≤ (2 * BN.inner X X) * (ε / 2) :=
          mul_le_mul_of_nonneg_right (rankTwo_trace_sq_le_two_inner hX hRank) (by positivity)
        _ = _ := by ring
    have hGramRaw : (∑ i, ∑ j, H.adjMatrix ℝ i j * (max (X i j) 0) ^ 2) ≤
        BN.turanFactor H * BN.inner X X := by
      simpa only [BN.posPart_apply] using BN.gram_le (G := H) hX hRank
    have hGram : (∑ i, ∑ j, H.adjMatrix ℝ i j * (max (X i j) 0) ^ 2) ≤
        (1 - 1 / (r : ℝ)) * BN.inner X X := by
      exact hGramRaw.trans
        (mul_le_mul_of_nonneg_right (turanFactor_le_of_cliqueFree H r hr hFree) hMass.le)
    nlinarith [hLoss.trans hCostBound]
  · haveI : IsEmpty V := not_nonempty_iff.mp hn
    simp [BN.inner_self] at hMass

end KKPAsymptotic
