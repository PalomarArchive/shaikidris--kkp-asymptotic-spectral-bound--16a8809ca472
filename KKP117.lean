module
public import WeightedDeletionProducer
public import GraphHubSeparationProducer
@[expose] public section

/-!
# The uniform degree-penalized KKP theorem

For every fixed forbidden finite graph of chromatic number r+1 at least three,
the padded positive-two adjacency energy has the sharp maximum-degree penalty
and an error uniform in the target graph. The proof discharges both ordinary
clique removal and spectral hub separation by their checked producers.
Disconnected graphs and missing positive eigenvalues are included.
-/

namespace KKPAsymptotic
open scoped Classical
universe u v

/-- The full strengthened asymptotic theorem for a forbidden graph indexed by `Fin k`.
There are no removal, Gram, or asymptotic-bound hypotheses. -/
theorem strengthened_asymptotic_fin {k : ℕ} (F : SimpleGraph (Fin k))
    (r : ℕ) (hr : 2 ≤ r) (hF : F.chromaticNumber = (r + 1 : ℕ)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], F.Free G → M ≤ G.edgeFinset.card →
        BN.F (G.isHermitian_adjMatrix ℝ) ≤
          2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) -
            (2 * (1 - 1 / (r : ℝ)) - 1) * (G.maxDegree : ℝ) +
            ε * (G.edgeFinset.card : ℝ) :=
  asymptotic_degree_penalty_of_weightedRemoval_and_separation F r hr
    (uniform_weightedRemoval F hr hF) graphHubSeparation

/-- Full uniform strengthened KKP Conjecture 1.17 for arbitrary finite forbidden and
target vertex types. The edge threshold depends only on the forbidden graph and error. -/
theorem strengthened_asymptotic {W : Type u} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (r : ℕ) (hr : 2 ≤ r)
    (hF : F.chromaticNumber = (r + 1 : ℕ)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (V : Type v) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], F.Free G → M ≤ G.edgeFinset.card →
        BN.F (G.isHermitian_adjMatrix ℝ) ≤
          2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) -
            (2 * (1 - 1 / (r : ℝ)) - 1) * (G.maxDegree : ℝ) +
            ε * (G.edgeFinset.card : ℝ) := by
  let J := F.overFin rfl
  let e : F ≃g J := F.overFinIso rfl
  have hJ : J.chromaticNumber = (r + 1 : ℕ) :=
    (SimpleGraph.chromaticNumber_congr e).symm.trans hF
  intro ε hε
  obtain ⟨M, hM⟩ := strengthened_asymptotic_fin.{v} J r hr hJ ε hε
  refine ⟨M, ?_⟩
  intro V _ _ G _ hfree hm
  exact hM V G ((SimpleGraph.free_congr_left e).mp hfree) hm

/-- In the same asymptotic range, the original ordered eigenvalue expression exists,
agrees with the padded positive-two statistic, and satisfies the sharp bound. -/
theorem strengthened_ordered_asymptotic {W : Type u} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (r : ℕ) (hr : 2 ≤ r)
    (hF : F.chromaticNumber = (r + 1 : ℕ)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (V : Type v) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], F.Free G → M ≤ G.edgeFinset.card →
        ∃ hn : 1 < Fintype.card V,
          BN.F (G.isHermitian_adjMatrix ℝ) =
            (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩ ^ 2 +
              (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, hn⟩ ^ 2 ∧
          (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩ ^ 2 +
              (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, hn⟩ ^ 2 ≤
            2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) -
              (2 * (1 - 1 / (r : ℝ)) - 1) * (G.maxDegree : ℝ) +
              ε * (G.edgeFinset.card : ℝ) := by
  intro ε hε
  obtain ⟨M, hM⟩ := strengthened_asymptotic.{u, v} F r hr hF ε hε
  refine ⟨max M ((Fintype.card W).choose 2 + 1), ?_⟩
  intro V _ _ G _ hfree hm
  have hm' : (Fintype.card W).choose 2 < G.edgeFinset.card := by omega
  obtain ⟨hn, heq⟩ := positiveTwo_eq_ordered_of_free_of_many_edges F G hfree hm'
  exact ⟨hn, heq, heq ▸ hM V G hfree (by omega)⟩

end KKPAsymptotic
