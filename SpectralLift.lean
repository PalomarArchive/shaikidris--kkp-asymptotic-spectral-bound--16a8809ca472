module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import BN.Basic.Inner
@[expose] public section

/-!
# Positive spectral truncation and square domination

A selected positive spectral lift uses the original orthonormal eigenbasis,
retaining the positive part of each selected eigenvalue. Its square is bounded
by the square of the original Hermitian matrix in the positive semidefinite
order. For graph adjacency matrices this yields the degree-diagonal bound
used in the low-degree transfer argument.
-/

namespace KKPAsymptotic
open Matrix Unitary
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ}

/-- Positive eigenvalue weights on an arbitrary selected set of eigenbasis indices. -/
noncomputable def spectralCutWeight (hA : A.IsHermitian) (s : Finset V) (i : V) : ℝ :=
  if i ∈ s then max (hA.eigenvalues i) 0 else 0

/-- The actual spectral lift, in the original adjacency coordinates. -/
noncomputable def spectralLift (hA : A.IsHermitian) (s : Finset V) : Matrix V V ℝ :=
  conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
    (diagonal (spectralCutWeight hA s))

theorem spectralCutWeight_nonneg (hA : A.IsHermitian) (s : Finset V) (i : V) :
    0 ≤ spectralCutWeight hA s i := by
  unfold spectralCutWeight
  split_ifs <;> positivity

theorem spectralCutWeight_sq_le (hA : A.IsHermitian) (s : Finset V) (i : V) :
    spectralCutWeight hA s i ^ 2 ≤ hA.eigenvalues i ^ 2 := by
  by_cases hs : i ∈ s
  · by_cases hEig : 0 ≤ hA.eigenvalues i
    · simp [spectralCutWeight, hs, max_eq_left hEig]
    · simpa [spectralCutWeight, hs, max_eq_right (le_of_not_ge hEig)] using
        sq_nonneg (hA.eigenvalues i)
  · simpa [spectralCutWeight, hs] using sq_nonneg (hA.eigenvalues i)

theorem spectralLift_posSemidef (hA : A.IsHermitian) (s : Finset V) :
    (spectralLift hA s).PosSemidef := by
  have hd : (diagonal (spectralCutWeight hA s)).PosSemidef :=
    PosSemidef.diagonal (spectralCutWeight_nonneg hA s)
  simpa only [spectralLift, conjStarAlgAut_apply, Unitary.coe_star,
    Matrix.star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix V V ℝ)

/-- Removing eigenmodes and clipping negative eigenvalues cannot increase the matrix square. -/
theorem spectralLift_square_domination (hA : A.IsHermitian) (s : Finset V) :
    (A * A - spectralLift hA s * spectralLift hA s).PosSemidef := by
  let φ := conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
  have hspec : A = φ (diagonal hA.eigenvalues) := by
    simpa [φ, Function.comp_def] using hA.spectral_theorem
  have hsq : A * A = φ (diagonal (fun i => hA.eigenvalues i ^ 2)) := by
    calc
      A * A = φ (diagonal hA.eigenvalues) * φ (diagonal hA.eigenvalues) :=
        congrArg₂ (· * ·) hspec hspec
      _ = φ (diagonal hA.eigenvalues * diagonal hA.eigenvalues) := (map_mul φ _ _).symm
      _ = φ (diagonal (fun i => hA.eigenvalues i ^ 2)) := by
        simp only [diagonal_mul_diagonal, pow_two]
  have hzsq : spectralLift hA s * spectralLift hA s =
      φ (diagonal (fun i => spectralCutWeight hA s i ^ 2)) := by
    change φ (diagonal _) * φ (diagonal _) = _
    rw [← map_mul, diagonal_mul_diagonal]
    simp only [pow_two]
  have hdiff : A * A - spectralLift hA s * spectralLift hA s =
      φ (diagonal (fun i => hA.eigenvalues i ^ 2 - spectralCutWeight hA s i ^ 2)) := by
    rw [hsq, hzsq, ← map_sub, ← diagonal_sub]
  rw [hdiff]
  have hd : (diagonal (fun i => hA.eigenvalues i ^ 2 -
      spectralCutWeight hA s i ^ 2)).PosSemidef :=
    PosSemidef.diagonal (fun i => sub_nonneg.mpr (spectralCutWeight_sq_le hA s i))
  simpa only [φ, conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix V V ℝ)

/-- The lift has no more nonzero eigenmodes than the chosen set. -/
theorem spectralLift_rank_le (hA : A.IsHermitian) (s : Finset V) :
    (spectralLift hA s).rank ≤ s.card := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let D : Matrix V V ℝ := diagonal (spectralCutWeight hA s)
  have hd : D.rank ≤ s.card := by
    rw [show D = diagonal (spectralCutWeight hA s) from rfl, rank_diagonal]
    rw [Fintype.card_subtype]
    apply Finset.card_le_card
    intro i hi
    have hn : spectralCutWeight hA s i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hs
    exact hn (by simp [spectralCutWeight, hs])
  change (U * D * (star hA.eigenvectorUnitary : Matrix V V ℝ)).rank ≤ _
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hd)

omit [DecidableEq V] in
/-- A diagonal square is one nonnegative summand of the square's diagonal. -/
theorem hermitian_diagonal_sq_le_square {X : Matrix V V ℝ} (hX : X.IsHermitian) (v : V) :
    X v v ^ 2 ≤ (X * X) v v := by
  have hs : ∀ j, X j v = X v j := fun j => by simpa using hX.apply v j
  have hsum : X v v * X v v ≤ ∑ j, X v j * X j v := by
    exact Finset.single_le_sum (f := fun j => X v j * X j v)
      (fun j _ => by rw [hs j]; exact mul_self_nonneg _) (Finset.mem_univ v)
  simpa only [pow_two, Matrix.mul_apply] using hsum

/-- The lift's squared diagonal is bounded by the original matrix square's diagonal. -/
theorem spectralLift_diagonal_sq_le (hA : A.IsHermitian) (s : Finset V) (v : V) :
    spectralLift hA s v v ^ 2 ≤ (A * A) v v := by
  have hd := (spectralLift_square_domination hA s).diag_nonneg (i := v)
  have hbound : (spectralLift hA s * spectralLift hA s) v v ≤ (A * A) v v := by
    simpa only [Matrix.sub_apply, sub_nonneg] using hd
  exact (hermitian_diagonal_sq_le_square (spectralLift_posSemidef hA s).isHermitian v).trans hbound

/-- For a graph, the spectral lift's diagonal square is bounded by the actual vertex degree. -/
theorem adjacency_spectralLift_diagonal_sq_le_degree (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) (v : V) :
    spectralLift (G.isHermitian_adjMatrix ℝ) s v v ^ 2 ≤ (G.degree v : ℝ) := by
  simpa only [G.adjMatrix_mul_self_apply_self] using
    spectralLift_diagonal_sq_le (G.isHermitian_adjMatrix ℝ) s v

theorem spectralConjugate_trace (hA : A.IsHermitian) (d : V → ℝ) :
    (conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary (diagonal d)).trace = ∑ i, d i := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]

theorem spectralLift_trace (hA : A.IsHermitian) (s : Finset V) :
    (spectralLift hA s).trace = ∑ i, spectralCutWeight hA s i :=
  spectralConjugate_trace hA _

/-- The Frobenius mass is exactly the squared mass of the selected positive eigenvalues. -/
theorem spectralLift_inner_self (hA : A.IsHermitian) (s : Finset V) :
    BN.inner (spectralLift hA s) (spectralLift hA s) =
      ∑ i, spectralCutWeight hA s i ^ 2 := by
  have ht := (isHermitian_iff_isSymm.mp (spectralLift_posSemidef hA s).isHermitian).eq
  rw [BN.inner, ht]
  change (conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary (diagonal _) *
    conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary (diagonal _)).trace = _
  rw [← map_mul, diagonal_mul_diagonal]
  simpa only [pow_two] using spectralConjugate_trace hA
    (fun i => spectralCutWeight hA s i * spectralCutWeight hA s i)

/-- The adjacency pairing realizes the lift's full Frobenius mass without a cutoff. -/
theorem spectralLift_inner_original (hA : A.IsHermitian) (s : Finset V) :
    BN.inner A (spectralLift hA s) = BN.inner (spectralLift hA s) (spectralLift hA s) := by
  have ht := (isHermitian_iff_isSymm.mp hA).eq
  have hspec : A = conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
      (diagonal hA.eigenvalues) := by simpa [Function.comp_def] using hA.spectral_theorem
  rw [BN.inner, ht]
  conv_lhs => arg 1; lhs; rw [hspec]
  change (conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary (diagonal _) *
    conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary (diagonal _)).trace = _
  rw [← map_mul, diagonal_mul_diagonal, spectralConjugate_trace, spectralLift_inner_self]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : i ∈ s
  · by_cases he : 0 ≤ hA.eigenvalues i
    · simp [spectralCutWeight, hs, max_eq_left he, pow_two]
    · simp [spectralCutWeight, hs, max_eq_right (le_of_not_ge he)]
  · simp [spectralCutWeight, hs]

/-- The selected positive spectral energy is at most the original Frobenius energy. -/
theorem spectralLift_inner_le_original (hA : A.IsHermitian) (s : Finset V) :
    BN.inner (spectralLift hA s) (spectralLift hA s) ≤ BN.inner A A := by
  have hpos := spectralLift_square_domination hA s
  have ht : 0 ≤ (A * A - spectralLift hA s * spectralLift hA s).trace :=
    Finset.sum_nonneg fun i _ => hpos.diag_nonneg (i := i)
  have hAt := (isHermitian_iff_isSymm.mp hA).eq
  have hZt := (isHermitian_iff_isSymm.mp (spectralLift_posSemidef hA s).isHermitian).eq
  rw [BN.inner, BN.inner, hAt, hZt]
  exact sub_nonneg.mp (by simpa only [Matrix.trace_sub] using ht)

/-- Nonnegative spectral weights give the lower trace–energy comparison. -/
theorem spectralLift_inner_le_trace_sq (hA : A.IsHermitian) (s : Finset V) :
    BN.inner (spectralLift hA s) (spectralLift hA s) ≤ (spectralLift hA s).trace ^ 2 := by
  rw [spectralLift_inner_self, spectralLift_trace]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => spectralCutWeight_nonneg hA s i)

/-- At most two selected modes give the upper trace–energy comparison. -/
theorem spectralLift_trace_sq_le_two_inner (hA : A.IsHermitian) (s : Finset V)
    (hs : s.card ≤ 2) :
    (spectralLift hA s).trace ^ 2 ≤ 2 * BN.inner (spectralLift hA s) (spectralLift hA s) := by
  have ht : ∑ i ∈ s, spectralCutWeight hA s i = ∑ i, spectralCutWeight hA s i :=
    Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => by simp [spectralCutWeight, hi])
  have he : ∑ i ∈ s, spectralCutWeight hA s i ^ 2 = ∑ i, spectralCutWeight hA s i ^ 2 :=
    Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => by simp [spectralCutWeight, hi])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (spectralCutWeight hA s)
  have hbound : (∑ i, spectralCutWeight hA s i) ^ 2 ≤
      (s.card : ℝ) * ∑ i, spectralCutWeight hA s i ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ht, he] using hcs
  rw [spectralLift_trace, spectralLift_inner_self]
  exact hbound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
    (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- The cutoff-free diagonal flatness estimate in terms of the actual graph degree and lift mass. -/
theorem adjacency_spectralLift_flatness (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V)
    (hS : 0 < BN.inner (spectralLift (G.isHermitian_adjMatrix ℝ) s)
      (spectralLift (G.isHermitian_adjMatrix ℝ) s)) (v : V) :
    spectralLift (G.isHermitian_adjMatrix ℝ) s v v /
        (spectralLift (G.isHermitian_adjMatrix ℝ) s).trace ≤
      Real.sqrt ((G.maxDegree : ℝ) /
        BN.inner (spectralLift (G.isHermitian_adjMatrix ℝ) s)
          (spectralLift (G.isHermitian_adjMatrix ℝ) s)) := by
  let Z := spectralLift (G.isHermitian_adjMatrix ℝ) s
  let S := BN.inner Z Z
  have htrace : 0 ≤ Z.trace := by
    rw [show Z = spectralLift (G.isHermitian_adjMatrix ℝ) s from rfl, spectralLift_trace]
    exact Finset.sum_nonneg fun i _ => spectralCutWeight_nonneg _ _ i
  have hmass : Real.sqrt S ≤ Z.trace :=
    (Real.sqrt_le_left htrace).mpr (spectralLift_inner_le_trace_sq _ _)
  have hsqrt : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have htpos : 0 < Z.trace := hsqrt.trans_le hmass
  have hv : Z v v ≤ Real.sqrt (G.maxDegree : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact (adjacency_spectralLift_diagonal_sq_le_degree G s v).trans
      (by exact_mod_cast G.degree_le_maxDegree v)
  change Z v v / Z.trace ≤ Real.sqrt ((G.maxDegree : ℝ) / S)
  rw [Real.sqrt_div (Nat.cast_nonneg _) S]
  apply (div_le_div_iff₀ htpos hsqrt).mpr
  exact (mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg S)).trans
    (mul_le_mul_of_nonneg_left hmass (Real.sqrt_nonneg _))

end KKPAsymptotic
