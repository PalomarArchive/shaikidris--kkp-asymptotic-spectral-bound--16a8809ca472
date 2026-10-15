module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
@[expose] public section

/-! # The positive-two adjacency energy

This Mathlib-only definition is duplicated literally in the isolated Challenge;
the Comparator selects it to check identity across the two statement surfaces.
-/

namespace KKP117
universe u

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

end KKP117
