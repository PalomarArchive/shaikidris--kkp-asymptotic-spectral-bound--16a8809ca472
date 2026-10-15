module
public import BN.Spectral.Gram
@[expose] public section

/-!
# The planar Gram input for the uniform asymptotic target

This module proves the exact Gram inequality appearing as an external input
in the asymptotic Challenge, using the pinned BN development. It does not
prove the uniform asymptotic graph bound.
-/

namespace KKPAsymptotic
open Matrix
open scoped Classical

/-- The positive-part Gram inequality for every finite graph and PSD matrix of rank at most two. -/
theorem rankTwoGramInput :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ X : Matrix (Fin n) (Fin n) ℝ,
      X.PosSemidef → X.rank ≤ 2 →
      (∑ i, ∑ j, G.adjMatrix ℝ i j * (max (X i j) 0) ^ 2) ≤
        (1 - 1 / (G.cliqueNum : ℝ)) * (∑ i, ∑ j, X i j ^ 2) := by
  intro n G X hX hr
  simpa only [BN.posPart_apply, BN.turanFactor, BN.inner_self] using
    BN.gram_le (G := G) hX hr

end KKPAsymptotic
