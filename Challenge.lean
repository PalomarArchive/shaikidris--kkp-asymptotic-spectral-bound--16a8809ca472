module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
@[expose] public section

/-!
# A sharp asymptotic spectral bound for forbidden subgraphs

Fix a finite graph F of chromatic number r+1≥3 and put κ=1−1/r. For every
ε>0, all F-free graphs with sufficiently many edges satisfy
F₂(A_G)≤2κe(G)−(2κ−1)Δ(G)+εe(G). Here F₂ is the sum of the squares of the
two largest positive adjacency eigenvalues, with missing terms padded by zero.
The graphs need not be connected. The second theorem identifies this statistic
with the original two ordered eigenvalue squares in the same eventual range.

The imported Mathlib notions are reproduced verbatim, with pinned source
locations and attribution, in `MATHLIB_DEFINITIONS.md` at the repository root.
-/

namespace KKP117
universe u v

/-- The squares of the two largest positive adjacency eigenvalues, with algebraic
multiplicity and zero padding. Mathlib orders eigenvalues decreasingly; indices
zero and one therefore denote the first and second largest values. -/
noncomputable def positiveTwoEnergy {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if h0 : 0 < Fintype.card V then
    let t0 := (max ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, h0⟩) 0) ^ 2
    if h1 : 1 < Fintype.card V then
      t0 + (max ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, h1⟩) 0) ^ 2
    else t0
  else 0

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
  sorry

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
  sorry

end KKP117
