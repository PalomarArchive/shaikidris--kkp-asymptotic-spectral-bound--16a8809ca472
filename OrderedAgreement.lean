module
public import BN.Spectral.Interlace
public import Mathlib.Combinatorics.SimpleGraph.Copy
@[expose] public section

/-!
# Agreement with the two algebraically ordered eigenvalues

An `F`-free complete graph has fewer vertices than `F`. Consequently, more
than `choose (card F) 2` edges force noncompleteness, without a connectedness
assumption. The checked nonedge interlacing theorem then removes the positive
parts from the first two eigenvalues. No removal or asymptotic estimate is
assumed in this agreement result.
-/

namespace KKPAsymptotic
open scoped Classical
variable {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The edge threshold excludes complete forbidden-free graphs. -/
theorem ne_top_of_free_of_many_edges (F : SimpleGraph W) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : F.Free G)
    (hm : (Fintype.card W).choose 2 < G.edgeFinset.card) : G ≠ ⊤ := by
  intro htop
  have hn : Fintype.card W ≤ Fintype.card V := by
    by_contra h
    have hc := Nat.choose_le_choose 2 (Nat.le_of_lt (lt_of_not_ge h))
    have he := G.card_edgeFinset_le_card_choose_two
    omega
  have hcopy : SimpleGraph.IsContained F (⊤ : SimpleGraph V) :=
    SimpleGraph.isContained_top_iff.mpr (Function.Embedding.nonempty_of_card_le hn)
  exact hfree (htop ▸ hcopy)

omit [DecidableEq V] in
/-- The same threshold guarantees the two ordered eigenvalues exist. -/
theorem two_le_card_of_many_edges (_F : SimpleGraph W) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : (Fintype.card W).choose 2 < G.edgeFinset.card) :
    2 ≤ Fintype.card V := by
  by_contra h
  have hz := Nat.choose_eq_zero_of_lt (lt_of_not_ge h)
  have he := G.card_edgeFinset_le_card_choose_two
  omega

/-- Above an explicit edge threshold, the second algebraically ordered eigenvalue is nonnegative. -/
theorem second_eigenvalue_nonneg_of_free_of_many_edges
    (F : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : F.Free G) (hm : (Fintype.card W).choose 2 < G.edgeFinset.card) :
    ∃ hn : 1 < Fintype.card V,
      0 ≤ (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, hn⟩ := by
  have hn : 1 < Fintype.card V := two_le_card_of_many_edges F G hm
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  refine ⟨hn, ?_⟩
  exact BN.lambda2_nonneg G (ne_top_of_free_of_many_edges F G hfree hm)

/-- The padded positive-two statistic agrees with the original ordered-eigenvalue expression
for every forbidden-free graph above the explicit threshold. Disconnected graphs are included. -/
theorem positiveTwo_eq_ordered_of_free_of_many_edges
    (F : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : F.Free G) (hm : (Fintype.card W).choose 2 < G.edgeFinset.card) :
    ∃ hn : 1 < Fintype.card V,
      BN.F (G.isHermitian_adjMatrix ℝ) =
        (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩ ^ 2 +
        (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, hn⟩ ^ 2 := by
  have hn : 1 < Fintype.card V := two_le_card_of_many_edges F G hm
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  refine ⟨hn, ?_⟩
  exact BN.F_adjMatrix_eq G (ne_top_of_free_of_many_edges F G hfree hm)

end KKPAsymptotic
