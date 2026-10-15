module
public import KKP117
public import KKP117.Definitions
@[expose] public section

/-!
# Proof of the sharp asymptotic forbidden-subgraph bound

The selected theorems use the checked ordinary clique-removal proof, weighted
deletion, the BN rank-two Gram inequality, the cutoff-free spectral lift, hub
separation and the uniform residual assembly. The public spectral definition
is the literal padded positive-two statistic used by that proof.
-/

namespace KKP117
universe u v

theorem positiveTwoEnergy_eq {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    positiveTwoEnergy G = BN.F (G.isHermitian_adjMatrix ℝ) := rfl

/-- The strengthened uniform form of KKP Conjecture 1.17. For each fixed finite
forbidden graph F of chromatic number r+1≥3 and every positive ε, there is an edge
threshold M such that every finite F-free graph G with m≥M satisfies
F₂(A_G)≤2(1−1/r)m−(2(1−1/r)−1)Δ(G)+εm. The threshold is independent of G
and its number of vertices. Forbidden copies need not be induced. -/
theorem strengthened_asymptotic {W : Type u} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (r : ℕ) (hr : 2 ≤ r)
    (hF : F.chromaticNumber = (r + 1 : ℕ)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (V : Type v) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], F.Free G → M ≤ G.edgeFinset.card →
        positiveTwoEnergy G ≤
          2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) -
            (2 * (1 - 1 / (r : ℝ)) - 1) * (G.maxDegree : ℝ) +
            ε * (G.edgeFinset.card : ℝ) := by
  simpa only [positiveTwoEnergy_eq] using
    KKPAsymptotic.strengthened_asymptotic.{u, v} F r hr hF

/-- Agreement with the original ordered-eigenvalue formulation. In an eventual
edge range depending only on F and ε, every finite F-free G has at least two
vertices, its positive-two energy equals λ₁(G)²+λ₂(G)² for the decreasingly
ordered adjacency eigenvalues, and that ordered expression satisfies the same
sharp maximum-degree bound. Disconnected graphs are included. -/
theorem strengthened_ordered_asymptotic {W : Type u} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (r : ℕ) (hr : 2 ≤ r)
    (hF : F.chromaticNumber = (r + 1 : ℕ)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (V : Type v) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], F.Free G → M ≤ G.edgeFinset.card →
        ∃ hn : 1 < Fintype.card V,
          positiveTwoEnergy G =
            (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, Nat.lt_trans Nat.zero_lt_one hn⟩ ^ 2 +
              (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, hn⟩ ^ 2 ∧
          (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, Nat.lt_trans Nat.zero_lt_one hn⟩ ^ 2 +
              (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, hn⟩ ^ 2 ≤
            2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) -
              (2 * (1 - 1 / (r : ℝ)) - 1) * (G.maxDegree : ℝ) +
              ε * (G.edgeFinset.card : ℝ) := by
  simpa only [positiveTwoEnergy_eq] using
    KKPAsymptotic.strengthened_ordered_asymptotic.{u, v} F r hr hF

end KKP117
