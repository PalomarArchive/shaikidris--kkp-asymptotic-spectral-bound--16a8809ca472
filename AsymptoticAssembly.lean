module
public import WeightedRemoval
public import HubSelection
public import OrderedAgreement
@[expose] public section

/-!
# Uniform assembly for the degree-penalized asymptotic estimate

The supporting results in this module keep the residual graph and the crossing
edges concrete. Weighted deletion and spectral hub separation are discharged
by their producer modules before the final theorem can be unconditional.
-/

namespace KKPAsymptotic
open scoped Classical
universe u

/-- Weighted clique deletion uniformly over all finite target vertex types. -/
noncomputable def FiniteWeightedRemovalStatement {k : ℕ}
    (F : SimpleGraph (Fin k)) (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      F.Free G → WeightedCliqueDeletion G r δ η

/-- The quantitative low-degree estimate over any finite target type. -/
theorem uniform_lowDegree_finite_of_weightedRemoval {k : ℕ}
    (F : SimpleGraph (Fin k)) (r : ℕ) (hr : 2 ≤ r)
    (hWeighted : FiniteWeightedRemovalStatement.{u} F r) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        F.Free G → (G.maxDegree : ℝ) ≤ δ * (G.edgeFinset.card : ℝ) →
          BN.F (G.isHermitian_adjMatrix ℝ) ≤
            2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) +
              ε * (G.edgeFinset.card : ℝ) := by
  intro ε hε
  obtain ⟨η, hη, hDelete⟩ := hWeighted (ε / 4) (by positivity)
  refine ⟨η ^ 2, sq_pos_of_pos hη, ?_⟩
  intro V _ _ G _ hFree hDegree
  have hκ : (1 / 2 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
    have hR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hInv : (1 / (r : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hR
    linarith
  have hFlat : FlatGramControl G (1 - 1 / (r : ℝ)) (ε / 2) η :=
    flatGram_of_weightedCliqueDeletion G r hr (ε / 2) η (by positivity)
      (by simpa only [div_div, mul_comm, show (2 : ℝ) * 2 = 4 by norm_num]
        using hDelete V G hFree)
  have h := lowDegree_of_flatGram G (1 - 1 / (r : ℝ)) (ε / 2) η
    hκ (by positivity) hη hFlat hDegree
  nlinarith

/-- Transfer the already proved finite-index hub choice to an arbitrary finite vertex type. -/
theorem uniform_hub_selection_finite (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      M ≤ G.edgeFinset.card →
      ∃ H : Finset V, 0 < H.card ∧
        (H.card : ℝ) ≤ ε * Real.sqrt (G.edgeFinset.card : ℝ) ∧
        (H.card : ℝ) * ((G.induce {v | v ∉ H}).maxDegree : ℝ) ≤
          ε * (G.edgeFinset.card : ℝ) ∧
        G.maxDegree + 1 ≤ (G.between H Hᶜ).edgeFinset.card + H.card := by
  classical
  obtain ⟨M, hM⟩ := uniform_hub_selection ε hε
  refine ⟨M, ?_⟩
  intro V _ _ G _ hm
  let J := G.overFin rfl
  let e : G ≃g J := G.overFinIso rfl
  have he : G.edgeFinset.card = J.edgeFinset.card := e.card_edgeFinset_eq
  obtain ⟨T, hT, hsize, hdegree, hcross⟩ := hM _ J (he ▸ hm)
  let H := T.map e.symm.toEquiv.toEmbedding
  have hmem (v : V) : v ∈ H ↔ e v ∈ T := by
    simp only [H, Finset.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hv
      exact ⟨e v, hv, e.symm_apply_apply v⟩
  have hcard : H.card = T.card := by
    dsimp [H]
    exact Finset.card_map _
  have hbij : Set.BijOn e {v | v ∉ H} {w | w ∉ T} := by
    refine ⟨fun v hv => ?_, e.injective.injOn, fun w hw => ?_⟩
    · simpa only [Set.mem_ofPred_eq, hmem] using hv
    · refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      simpa only [Set.mem_ofPred_eq, hmem, e.apply_symm_apply] using hw
  have hres : (G.induce {v | v ∉ H}).maxDegree =
      (J.induce {w | w ∉ T}).maxDegree := (e.induce hbij).maxDegree_eq
  let ecross : G.between H Hᶜ ≃g J.between T Tᶜ :=
    { e with
      map_rel_iff' := by
        intro v w
        change J.Adj (e v) (e w) ∧
          (e v ∈ T ∧ e w ∉ T ∨ e v ∉ T ∧ e w ∈ T) ↔
            G.Adj v w ∧ (v ∈ H ∧ w ∉ H ∨ v ∉ H ∧ w ∈ H)
        simp only [
          e.map_adj_iff, ← hmem]
    }
  have hcrossCard : (G.between H Hᶜ).edgeFinset.card =
      (J.between T Tᶜ).edgeFinset.card := ecross.card_edgeFinset_eq
  refine ⟨H, by simpa only [hcard] using hT, ?_, ?_, ?_⟩
  · simpa only [hcard, he] using hsize
  · simpa only [hcard, he, hres] using hdegree
  · simpa only [hcard, hcrossCard, e.maxDegree_eq] using hcross

/-- The residual induced edges and the crossing edges form disjoint subsets of the original
edge set. The internal hub edges can therefore be discarded with the correct sign. -/
theorem residual_add_crossing_edges_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    (G.induce {v | v ∉ H}).edgeFinset.card + (G.between H Hᶜ).edgeFinset.card ≤
      G.edgeFinset.card := by
  classical
  let R := G.edgeFinset ∩ Hᶜ.sym2
  have hcard : (G.induce {v | v ∉ H}).edgeFinset.card = R.card := by
    have h := congrArg Finset.card (G.map_edgeFinset_induce (s := {v | v ∉ H}))
    simpa only [Finset.card_map, Set.toFinset_ofPred, Finset.filter_not,
      Finset.filter_mem_eq_inter, Finset.univ_inter, R, Finset.compl_eq_univ_sdiff] using h
  have hdis : Disjoint R (G.between H Hᶜ).edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro a ha hc
    induction a using Sym2.inductionOn with
    | hf v w =>
      have hr : v ∉ H ∧ w ∉ H := by
        simpa [R] using (Finset.mem_inter.mp ha).2
      have hc' : G.Adj v w ∧ (v ∈ H ∧ w ∉ H ∨ v ∉ H ∧ w ∈ H) := by
        simpa [SimpleGraph.between_adj] using hc
      tauto
  rw [hcard, ← Finset.card_union_of_disjoint hdis]
  apply Finset.card_le_card
  exact Finset.union_subset Finset.inter_subset_left
    (SimpleGraph.edgeFinset_subset_edgeFinset.mpr SimpleGraph.between_le)

/-- Residual graphs of small edge mass use the total adjacency energy; the remaining residuals
have sufficiently small maximum degree relative to their own edge count. -/
theorem uniform_residual_estimate_of_weightedRemoval {k : ℕ}
    (F : SimpleGraph (Fin k)) (r : ℕ) (hr : 2 ≤ r)
    (hWeighted : FiniteWeightedRemovalStatement.{u} F r) (β : ℝ) (hβ : 0 < β) :
    ∃ t : ℝ, 0 < t ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (D : SimpleGraph V) [DecidableRel D.Adj] (m : ℝ),
      F.Free D → 0 ≤ m → (D.edgeFinset.card : ℝ) ≤ m →
      (D.maxDegree : ℝ) ≤ t * m →
      BN.F (D.isHermitian_adjMatrix ℝ) ≤
        2 * (1 - 1 / (r : ℝ)) * (D.edgeFinset.card : ℝ) + β * m := by
  obtain ⟨δ, hδ, hlow⟩ :=
    uniform_lowDegree_finite_of_weightedRemoval F r hr hWeighted β hβ
  refine ⟨δ * β, mul_pos hδ hβ, ?_⟩
  intro V _ _ D _ m hfree hm hedge hdegree
  have hκ : (1 / 2 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
    have hR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hInv : (1 / (r : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hR
    linarith
  by_cases hsmall : (D.edgeFinset.card : ℝ) ≤ β * m
  · have htrivial := positiveTwo_le_twice_edges D
    have hedge0 : 0 ≤ (D.edgeFinset.card : ℝ) := by positivity
    have hcoefficient := mul_le_mul_of_nonneg_right hκ hedge0
    nlinarith
  · have hlarge : β * m < (D.edgeFinset.card : ℝ) := lt_of_not_ge hsmall
    have hdegree' : (D.maxDegree : ℝ) ≤ δ * (D.edgeFinset.card : ℝ) := by
      calc
        _ ≤ δ * β * m := hdegree
        _ = δ * (β * m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlarge.le hδ.le
    have h := hlow V D hfree hdegree'
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hedge hβ.le))

/-- A positive hub tolerance simultaneously controls the fourth-root and linear errors. -/
theorem exists_hub_error_tolerance (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ ε ∧
      4 * Real.sqrt 2 * (3 * Real.sqrt (Real.sqrt (2 * t)) + t) ≤ ε := by
  let a := ε / (16 * (Real.sqrt 2 + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hroot : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have haeq : 16 * (Real.sqrt 2 + 1) * a = ε := by
    dsimp [a]
    field_simp
  let t := min a (a ^ 4 / 2)
  have ht : 0 < t := lt_min ha (by positivity)
  have hta : t ≤ a := min_le_left _ _
  have hpow : 2 * t ≤ a ^ 4 := by
    have := min_le_right a (a ^ 4 / 2)
    dsimp only [t] at *
    linarith
  have hroot1 : Real.sqrt (2 * t) ≤ a ^ 2 := by
    apply (Real.sqrt_le_left (sq_nonneg a)).mpr
    nlinarith [hpow]
  have hroot2 : Real.sqrt (Real.sqrt (2 * t)) ≤ a := by
    apply (Real.sqrt_le_left ha.le).mpr
    exact hroot1
  refine ⟨t, ht, ?_, ?_⟩
  · have hlarge : a ≤ ε := by nlinarith [haeq]
    exact hta.trans hlarge
  · calc
      _ ≤ 4 * Real.sqrt 2 * (3 * a + a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ε := by nlinarith [haeq]

/-- The exact finite-graph separation statement consumed by the final assembly. It concerns
the actual induced complement and actual unordered crossing edge count. -/
noncomputable def GraphHubSeparation : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V),
    0 < G.edgeFinset.card →
    BN.F (G.isHermitian_adjMatrix ℝ) ≤
      BN.F ((G.induce {v | v ∉ H}).isHermitian_adjMatrix ℝ) +
        ((G.between H Hᶜ).edgeFinset.card : ℝ) +
        4 * Real.sqrt 2 * (G.edgeFinset.card : ℝ) *
          (3 * Real.sqrt (Real.sqrt
            (2 * (H.card : ℝ) * ((G.induce {v | v ∉ H}).maxDegree : ℝ) /
              (G.edgeFinset.card : ℝ))) +
            (H.card : ℝ) / Real.sqrt (G.edgeFinset.card : ℝ))

/-- Full uniform epsilon--threshold assembly from the two independent, concrete producer
interfaces. This supporting theorem does not claim that either interface is assumed in the
eventual public KKP theorem. -/
theorem asymptotic_degree_penalty_of_weightedRemoval_and_separation {k : ℕ}
    (F : SimpleGraph (Fin k)) (r : ℕ) (hr : 2 ≤ r)
    (hWeighted : FiniteWeightedRemovalStatement.{u} F r)
    (hSeparation : GraphHubSeparation.{u}) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        F.Free G → M ≤ G.edgeFinset.card →
        BN.F (G.isHermitian_adjMatrix ℝ) ≤
          2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) -
            (2 * (1 - 1 / (r : ℝ)) - 1) * (G.maxDegree : ℝ) +
            ε * (G.edgeFinset.card : ℝ) := by
  intro ε hε
  let β := ε / 3
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨s, hs, hsε, hsError⟩ := exists_hub_error_tolerance β hβ
  obtain ⟨d, hd, hresidual⟩ :=
    uniform_residual_estimate_of_weightedRemoval F r hr hWeighted β hβ
  let t := min s d
  have ht : 0 < t := lt_min hs hd
  obtain ⟨M, hM⟩ := uniform_hub_selection_finite.{u} t ht
  refine ⟨max M 1, ?_⟩
  intro V _ _ G _ hfree hm
  have hmNat : 0 < G.edgeFinset.card := by omega
  have hmReal : 0 < (G.edgeFinset.card : ℝ) := by exact_mod_cast hmNat
  have hmOne : (1 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hmNat
  obtain ⟨H, hH, hsize, hdegree, hcross⟩ := hM V G (by omega)
  let D := G.induce {v | v ∉ H}
  let m : ℝ := G.edgeFinset.card
  let m' : ℝ := D.edgeFinset.card
  let q : ℝ := (G.between H Hᶜ).edgeFinset.card
  let κ : ℝ := 1 - 1 / (r : ℝ)
  let c : ℝ := 2 * κ - 1
  have hκlow : 1 / 2 ≤ κ := by
    have hR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hInv : (1 / (r : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hR
    dsimp [κ]
    linarith
  have hκhigh : κ ≤ 1 := by
    dsimp [κ]
    exact sub_le_self _ (by positivity)
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have hm0 : 0 ≤ m := hmReal.le
  have hmass : m' + q ≤ m := by
    dsimp [m', q, m, D]
    exact_mod_cast residual_add_crossing_edges_le G H
  have hmass' : m' ≤ m := le_trans (le_add_of_nonneg_right (by dsimp [q]; positivity)) hmass
  have hDfree : F.Free D := by
    intro hcopy
    exact hfree (hcopy.trans ⟨(SimpleGraph.Embedding.induce {v | v ∉ H}).toCopy⟩)
  have hHreal : (1 : ℝ) ≤ H.card := by exact_mod_cast hH
  have hDdegree : (D.maxDegree : ℝ) ≤ d * m := by
    calc
      _ ≤ (H.card : ℝ) * (D.maxDegree : ℝ) :=
        le_mul_of_one_le_left (by positivity) hHreal
      _ ≤ t * m := hdegree
      _ ≤ d * m := mul_le_mul_of_nonneg_right (min_le_right _ _) hm0
  have hD := hresidual _ D m hDfree hm0 hmass' hDdegree
  have hdenom : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmReal
  have hsize' : (H.card : ℝ) / Real.sqrt m ≤ s := by
    apply (div_le_iff₀ hdenom).mpr
    exact hsize.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hdenom.le)
  have hproduct : 2 * (H.card : ℝ) * (D.maxDegree : ℝ) / m ≤ 2 * s := by
    apply (div_le_iff₀ hmReal).mpr
    have h := hdegree.trans (mul_le_mul_of_nonneg_right (min_le_left s d) hm0)
    nlinarith
  have hroot : Real.sqrt (Real.sqrt
      (2 * (H.card : ℝ) * (D.maxDegree : ℝ) / m)) ≤
        Real.sqrt (Real.sqrt (2 * s)) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hproduct)
  have herror : 4 * Real.sqrt 2 * m *
      (3 * Real.sqrt (Real.sqrt
        (2 * (H.card : ℝ) * (D.maxDegree : ℝ) / m)) +
          (H.card : ℝ) / Real.sqrt m) ≤ β * m := by
    calc
      _ ≤ 4 * Real.sqrt 2 * m *
          (3 * Real.sqrt (Real.sqrt (2 * s)) + s) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (4 * Real.sqrt 2 *
          (3 * Real.sqrt (Real.sqrt (2 * s)) + s)) * m := by ring
      _ ≤ β * m := mul_le_mul_of_nonneg_right hsError hm0
  have hsep : BN.F (G.isHermitian_adjMatrix ℝ) ≤ BN.F (D.isHermitian_adjMatrix ℝ) +
      q + β * m := (hSeparation V G H hmNat).trans (add_le_add le_rfl herror)
  have hsqrt : Real.sqrt m ≤ m := by
    apply (Real.sqrt_le_left hm0).mpr
    nlinarith
  have hhub : (H.card : ℝ) ≤ β * m := by
    calc
      _ ≤ t * Real.sqrt m := hsize
      _ ≤ s * Real.sqrt m := mul_le_mul_of_nonneg_right (min_le_left _ _) hdenom.le
      _ ≤ β * Real.sqrt m := mul_le_mul_of_nonneg_right hsε hdenom.le
      _ ≤ β * m := mul_le_mul_of_nonneg_left hsqrt hβ.le
  have hcrossReal : (G.maxDegree : ℝ) + 1 ≤ q + (H.card : ℝ) := by
    dsimp only [q]
    exact_mod_cast hcross
  have hmassκ := mul_le_mul_of_nonneg_left hmass (by linarith : 0 ≤ 2 * κ)
  have hcrossc := mul_le_mul_of_nonneg_left hcrossReal hc
  have hhubc := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ (H.card : ℝ) by positivity)
  change BN.F (G.isHermitian_adjMatrix ℝ) ≤ 2 * κ * m - c * (G.maxDegree : ℝ) + ε * m
  dsimp only [D, m, m', q, κ, c] at hD hsep hmassκ hcrossc hhubc ⊢
  dsimp only [β] at *
  nlinarith

end KKPAsymptotic
