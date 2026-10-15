module
public import WeightedGramTransfer
public import Mathlib.Combinatorics.SimpleGraph.Copy
@[expose] public section

/-!
# The weighted-removal frontier and its low-degree consumer

Weighted removal is an unproved proposition here. The theorem below proves
the uniform quantitative low-degree consequence from that combinatorial
proposition. It introduces no axiom and does not assert that ordinary clique
removal has yet supplied the weighted proposition.
-/

namespace KKPAsymptotic
open scoped Classical

/-- The exact flat-probability weighted clique-deletion statement, with ordered costs. -/
noncomputable def WeightedRemovalStatement {k : ℕ} (F : SimpleGraph (Fin k)) (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      F.Free G → WeightedCliqueDeletion G r δ η

/-- The uniform low-degree estimate, conditional only on weighted clique deletion. -/
theorem uniform_lowDegree_of_weightedRemoval {k : ℕ} (F : SimpleGraph (Fin k))
    (r : ℕ) (hr : 2 ≤ r) (hWeighted : WeightedRemovalStatement F r) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        F.Free G → (G.maxDegree : ℝ) ≤ δ * (G.edgeFinset.card : ℝ) →
          BN.F (G.isHermitian_adjMatrix ℝ) ≤
            2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) + ε * (G.edgeFinset.card : ℝ) := by
  intro ε hε
  obtain ⟨η, hη, hDelete⟩ := hWeighted (ε / 4) (by positivity)
  refine ⟨η ^ 2, sq_pos_of_pos hη, ?_⟩
  intro n G _ hFree hDegree
  have hκ : (1 / 2 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
    have hR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hInv : (1 / (r : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hR
    linarith
  have hFlat : FlatGramControl G (1 - 1 / (r : ℝ)) (ε / 2) η :=
    flatGram_of_weightedCliqueDeletion G r hr (ε / 2) η (by positivity)
      (by simpa only [div_div, mul_comm, show (2 : ℝ) * 2 = 4 by norm_num] using hDelete n G hFree)
  have h := lowDegree_of_flatGram G (1 - 1 / (r : ℝ)) (ε / 2) η
    hκ (by positivity) hη hFlat hDegree
  nlinarith

end KKPAsymptotic
