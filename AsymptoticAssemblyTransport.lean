module
public import PositiveTwoLift
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
@[expose] public section

/-!
# Exact transports for the graph hub decomposition

The padded positive-two statistic is unchanged by reindexing. The crossing
adjacency block has squared Frobenius mass equal to the unordered crossing
edge count.
-/

namespace KKPAsymptotic
open Matrix
open scoped Classical
universe u v

/-- A list expression for the positive-two statistic with zero padding. -/
theorem positiveTwo_eq_firstTwoList {U : Type u} [Fintype U] [DecidableEq U]
    {C : Matrix U U ℝ} (hC : C.IsHermitian) : BN.F hC =
        (max ((List.ofFn hC.eigenvalues₀)[0]?.getD 0) 0) ^ 2 +
          (max ((List.ofFn hC.eigenvalues₀)[1]?.getD 0) 0) ^ 2 := by
  unfold BN.F
  split_ifs with h0 h1
  · simp [h0, h1]
  · simp [h0, h1]
  · have h1 : ¬1 < Fintype.card U := by omega
    simp [h0, h1]

/-- The positive-two energy depends only on the characteristic polynomial, even when the
two matrices have different finite index types. -/
theorem positiveTwo_eq_of_charpoly {V : Type u} {W : Type v}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) :
    BN.F hA = BN.F hB := by
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀,
      ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  rw [positiveTwo_eq_firstTwoList hA, positiveTwo_eq_firstTwoList hB, hlist]

/-- Reindexing preserves the padded statistic, without nonempty or dimension assumptions. -/
theorem positiveTwo_reindex {V : Type u} {W : Type v}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (e : V ≃ W)
    (hB : (Matrix.reindex e e A).IsHermitian) :
    BN.F hB = BN.F hA := by
  exact positiveTwo_eq_of_charpoly hB hA (Matrix.charpoly_reindex e A)

/-- Isomorphic graphs have exactly the same positive-two adjacency energy. -/
theorem positiveTwo_eq_of_graphIso {V : Type u} {W : Type v}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (e : G ≃g J) :
    BN.F (G.isHermitian_adjMatrix ℝ) = BN.F (J.isHermitian_adjMatrix ℝ) := by
  have he : J.adjMatrix ℝ = Matrix.reindex e.toEquiv e.toEquiv (G.adjMatrix ℝ) := by
    ext v w
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    have h : J.Adj v w ↔ G.Adj (e.symm v) (e.symm w) := by
      simpa using (e.map_adj_iff (v := e.symm v) (w := e.symm w))
    simp only [h]
    rfl
  apply positiveTwo_eq_of_charpoly
  rw [he, Matrix.charpoly_reindex]

/-- The rectangular crossing adjacency block counts every unordered crossing edge once. -/
theorem crossing_block_mass {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    (∑ i : {v // v ∈ H}, ∑ j : {v // v ∉ H},
      (G.adjMatrix ℝ i.val j.val) ^ 2) =
        ((G.between H Hᶜ).edgeFinset.card : ℝ) := by
  classical
  let J := G.between H Hᶜ
  let e := Equiv.sumCompl (fun v : V => v ∈ H)
  have hsplit (f : V → ℝ) :
      (∑ v, f v) = (∑ v : {v // v ∈ H}, f v.val) +
        ∑ v : {v // v ∉ H}, f v.val := by
    rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
    rfl
  have hHH (i j : {v // v ∈ H}) : (J.adjMatrix ℝ i.val j.val) ^ 2 = 0 := by
    simp [J, SimpleGraph.adjMatrix_apply, SimpleGraph.between_adj]
  have hRR (i j : {v // v ∉ H}) : (J.adjMatrix ℝ i.val j.val) ^ 2 = 0 := by
    simp [J, SimpleGraph.adjMatrix_apply, SimpleGraph.between_adj, i.property, j.property]
  have hHR (i : {v // v ∈ H}) (j : {v // v ∉ H}) :
      (J.adjMatrix ℝ i.val j.val) ^ 2 = (G.adjMatrix ℝ i.val j.val) ^ 2 := by
    simp [J, SimpleGraph.adjMatrix_apply, SimpleGraph.between_adj, j.property]
  have hRH (j : {v // v ∉ H}) (i : {v // v ∈ H}) :
      (J.adjMatrix ℝ j.val i.val) ^ 2 = (G.adjMatrix ℝ i.val j.val) ^ 2 := by
    simp [J, SimpleGraph.adjMatrix_apply, SimpleGraph.between_adj, j.property,
      SimpleGraph.adj_comm]
  have hm := BN.inner_adjMatrix_self J
  rw [BN.inner_self, hsplit] at hm
  simp_rw [hsplit, hHH, hRR, hHR, hRH, Finset.sum_add_distrib] at hm
  simp only [Finset.sum_const_zero, zero_add, add_zero] at hm
  have hswap : (∑ j : {v // v ∉ H}, ∑ i : {v // v ∈ H},
      (G.adjMatrix ℝ i.val j.val) ^ 2) =
        ∑ i : {v // v ∈ H}, ∑ j : {v // v ∉ H},
          (G.adjMatrix ℝ i.val j.val) ^ 2 := Finset.sum_comm
  rw [hswap] at hm
  dsimp only [J] at hm
  linarith

end KKPAsymptotic
