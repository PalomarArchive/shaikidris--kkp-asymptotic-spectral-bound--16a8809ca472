module
public import SpectralLift
public import BN.Basic.Spectrum
@[expose] public section

/-!
# The lift of the two largest positive ordered eigenvalues

The selection pads missing dimensions by zero. Its Frobenius mass is exactly
the existing ordered spectral statistic `BN.F`, including empty and singleton
index types. This connects the matrix estimates to the original graph statistic.
-/

namespace KKPAsymptotic
open Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ}

/-- Eigenbasis indices corresponding to the first two sorted eigenvalues, when present. -/
noncomputable def firstTwoIndices : Finset V :=
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  if h0 : 0 < Fintype.card V then
    if h1 : 1 < Fintype.card V then {e ⟨0, h0⟩, e ⟨1, h1⟩}
    else {e ⟨0, h0⟩}
  else ∅

theorem firstTwoIndices_card_le : (firstTwoIndices (V := V)).card ≤ 2 := by
  unfold firstTwoIndices
  split_ifs
  · exact Finset.card_le_two
  · simp
  · simp

theorem spectralLift_inner_eq_sum_selected (hA : A.IsHermitian) (s : Finset V) :
    BN.inner (spectralLift hA s) (spectralLift hA s) =
      ∑ i ∈ s, (max (hA.eigenvalues i) 0) ^ 2 := by
  rw [spectralLift_inner_self]
  have he : ∑ i ∈ s, spectralCutWeight hA s i ^ 2 = ∑ i, spectralCutWeight hA s i ^ 2 :=
    Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => by simp [spectralCutWeight, hi])
  rw [← he]
  exact Finset.sum_congr rfl fun i hi => by simp [spectralCutWeight, hi]

/-- The actual selected lift realizes the padded ordered positive-two energy. -/
theorem firstTwo_spectralLift_inner (hA : A.IsHermitian) :
    BN.inner (spectralLift hA firstTwoIndices) (spectralLift hA firstTwoIndices) = BN.F hA := by
  rw [spectralLift_inner_eq_sum_selected]
  by_cases h0 : 0 < Fintype.card V
  · by_cases h1 : 1 < Fintype.card V
    · simp [firstTwoIndices, BN.F, h0, h1, Matrix.IsHermitian.eigenvalues]
    · simp [firstTwoIndices, BN.F, h0, h1, Matrix.IsHermitian.eigenvalues]
  · simp [firstTwoIndices, BN.F, h0]

/-- The padded statistic has the full Frobenius bound, even with no positive eigenvalues. -/
theorem positiveTwo_le_inner (hA : A.IsHermitian) : BN.F hA ≤ BN.inner A A := by
  rw [← firstTwo_spectralLift_inner]
  exact spectralLift_inner_le_original hA firstTwoIndices

/-- The unconditional residual bound used when the residual edge mass is small. -/
theorem positiveTwo_le_twice_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    BN.F (G.isHermitian_adjMatrix ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
  simpa only [BN.inner_adjMatrix_self] using positiveTwo_le_inner (G.isHermitian_adjMatrix ℝ)

end KKPAsymptotic
