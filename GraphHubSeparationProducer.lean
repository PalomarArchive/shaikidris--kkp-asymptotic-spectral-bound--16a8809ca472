module
public import GraphHubSeparation
public import AsymptoticAssembly
public import AsymptoticAssemblyTransport
@[expose] public section

/-!
# The graph hub separation producer

The block theorem is transported along the exact partition of the vertex
type into hubs and their complement. This proves the graph separation
interface used in the uniform asymptotic assembly.
-/

namespace KKPAsymptotic
open scoped Classical
universe u

/-- The fourth root rescales exactly, including zero residual degree. -/
theorem sqrt_sqrt_mul_normalize {z m : ℝ} (hz : 0 ≤ z) (hm : 0 < m) :
    Real.sqrt (Real.sqrt (z * m)) =
      Real.sqrt m * Real.sqrt (Real.sqrt (z / m)) := by
  have hdiv : 0 ≤ z / m := div_nonneg hz hm.le
  have hinner : Real.sqrt (z * m) = m * Real.sqrt (z / m) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hm.le (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hz hm.le), Real.sq_sqrt hdiv]
    field_simp
  rw [hinner, Real.sqrt_mul hm.le]

/-- The separation interface is proved for every actual finite graph and every hub set.
Empty sides, disconnected graphs, zero residual degree, and missing positive eigenvalues
are covered by the block theorem and padded spectral statistic. -/
theorem graphHubSeparation : GraphHubSeparation.{u} := by
  classical
  intro V _ _ G _ H hm
  let e := Equiv.sumCompl (fun v : V => v ∈ H)
  let J := G.comap e
  let D := G.induce {v | v ∉ H}
  let m : ℝ := G.edgeFinset.card
  let h : ℝ := H.card
  let d : ℝ := D.maxDegree
  have hm0 : 0 < m := by dsimp [m]; exact_mod_cast hm
  have hJedge : J.edgeFinset.card = G.edgeFinset.card :=
    (SimpleGraph.Iso.comap e G).card_edgeFinset_eq
  have hJenergy : BN.F (J.isHermitian_adjMatrix ℝ) =
      BN.F (G.isHermitian_adjMatrix ℝ) :=
    positiveTwo_eq_of_graphIso J G (SimpleGraph.Iso.comap e G)
  let eD : J.comap (Sum.inr : {v : V // v ∉ H} →
      {v : V // v ∈ H} ⊕ {v : V // v ∉ H}) ≃g D :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by intro i j; rfl }
  have hDenergy := positiveTwo_eq_of_graphIso _ _ eD
  have hDdegree := eD.maxDegree_eq
  have hB : (∑ i : {v : V // v ∈ H}, ∑ j : {v : V // v ∉ H},
      ((J.adjMatrix ℝ).submatrix Sum.inl Sum.inr) i j ^ 2) =
        ((G.between H Hᶜ).edgeFinset.card : ℝ) := by
    have hpoint (i : {v : V // v ∈ H}) (j : {v : V // v ∉ H}) :
        ((J.adjMatrix ℝ).submatrix Sum.inl Sum.inr) i j = G.adjMatrix ℝ i.val j.val := rfl
    simp_rw [hpoint]
    exact crossing_block_mass G H
  have hraw := graph_sum_hub_separation_raw J
  dsimp only at hraw
  rw [hJenergy, hJedge, hDenergy, hDdegree, hB, Fintype.card_coe] at hraw
  have hscale : Real.sqrt (Real.sqrt (2 * h * d * m)) =
      Real.sqrt m * Real.sqrt (Real.sqrt (2 * h * d / m)) :=
    sqrt_sqrt_mul_normalize (by dsimp [h, d]; positivity) hm0
  have hrootpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  have herr : 4 * Real.sqrt 2 * Real.sqrt m *
      (h + 3 * Real.sqrt (Real.sqrt (2 * h * d * m))) =
        4 * Real.sqrt 2 * m *
          (3 * Real.sqrt (Real.sqrt (2 * h * d / m)) + h / Real.sqrt m) := by
    rw [hscale]
    field_simp [hrootpos.ne']
    rw [hsq]
    ring
  change BN.F (G.isHermitian_adjMatrix ℝ) ≤
    BN.F (D.isHermitian_adjMatrix ℝ) + ((G.between H Hᶜ).edgeFinset.card : ℝ) +
      4 * Real.sqrt 2 * m *
        (3 * Real.sqrt (Real.sqrt (2 * h * d / m)) + h / Real.sqrt m)
  change BN.F (G.isHermitian_adjMatrix ℝ) ≤
    ((G.between H Hᶜ).edgeFinset.card : ℝ) + BN.F (D.isHermitian_adjMatrix ℝ) +
      4 * Real.sqrt 2 * Real.sqrt m *
        (h + 3 * Real.sqrt (Real.sqrt (2 * h * d * m))) at hraw
  rw [herr, add_comm ((G.between H Hᶜ).edgeFinset.card : ℝ)] at hraw
  exact hraw

end KKPAsymptotic
