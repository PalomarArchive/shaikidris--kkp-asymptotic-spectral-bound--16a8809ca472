module
public import WeightedSelection
public import WeightedApproximation
public import HomBlowup
public import CliqueRemoval
@[expose] public section

/-!
# Weighted deletion from ordinary clique removal

The core implication supplies weighted removal from ordinary clique removal.
The final theorem discharges that premise using the checked regularity and
clique-counting proof.
-/

universe u
namespace KKPAsymptotic
open scoped Classical

/-- The flat clique-density threshold is uniform over all finite target types. -/
theorem uniform_small_clique_density_all_finite {r t : ℕ}
    (F : SimpleGraph (Fin t)) (hr : 2 ≤ r) (hF : F.chromaticNumber = (r + 1 : ℕ)) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : V → ℝ),
        F.Free G → (∀ w, 0 ≤ p w) → (∑ w, p w) = 1 → (∀ w, p w ≤ η) →
          homDensity (⊤ : SimpleGraph (Fin (r + 1))) G p ≤ δ := by
  intro δ hδ
  have hcolor : F.Colorable (r + 1) := SimpleGraph.chromaticNumber_le_iff_colorable.mp hF.le
  have hcard := F.chromaticNumber_le_card
  rw [hF] at hcard
  have hrt : r + 1 ≤ t := by simpa only [Fintype.card_fin, Nat.cast_le] using hcard
  have ht : 0 < t := by omega
  have htReal : 0 < (t : ℝ) := by exact_mod_cast ht
  let η := δ ^ (t ^ (r + 1)) / (t : ℝ) ^ 2
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro V _ _ G p hfree hp hsum hflat
  have hpower := clique_homDensity_pow_le_of_free F hcolor ht G hfree p hp hsum η hη.le hflat
  have hcancel : (t : ℝ) ^ 2 * η = δ ^ (t ^ (r + 1)) := by
    dsimp [η]
    exact mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos htReal))
  rw [hcancel] at hpower
  exact (pow_le_pow_iff_left₀ (homDensity_nonneg _ G p hp) hδ.le
    (Nat.pow_pos ht).ne').mp hpower

/-- The complete weighted-deletion conversion: integer blowups, independent representatives,
and approximation of arbitrary real probability vectors. The sole external premise here is
ordinary clique removal, with the threshold outside the finite-target quantifier. -/
theorem uniform_weightedRemoval_of_ordinary {r t : ℕ}
    (F : SimpleGraph (Fin t)) (hr : 2 ≤ r) (hF : F.chromaticNumber = (r + 1 : ℕ))
    (hOrdinary : OrdinaryHomCliqueRemoval.{u} (r + 1)) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], F.Free G → WeightedCliqueDeletion G r δ η := by
  classical
  intro δ hδ
  obtain ⟨θ, hθ, hOrd⟩ := hOrdinary (δ / 2) (by positivity)
  obtain ⟨η₀, hη₀, hDensity⟩ := uniform_small_clique_density_all_finite.{u} F hr hF θ hθ
  refine ⟨η₀ / 2, by positivity, ?_⟩
  intro V _ _ G _ hfree p hp hsum hflat
  have hn : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    simp at hsum
  have hnpos : (0 : ℝ) < Fintype.card V := by
    let _ := hn
    exact_mod_cast Fintype.card_pos
  let ρ : ℝ := min (η₀ / 2) (δ / (4 * (Fintype.card V : ℝ) ^ 2))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  obtain ⟨sizes, hspos, hSpos, hclose⟩ := exists_integer_probability_approximation p hp hsum hρ
  let S : ℕ := ∑ i, sizes i
  let q : V → ℝ := fun i => (sizes i : ℝ) / S
  have hSReal : (0 : ℝ) < S := by exact_mod_cast hSpos
  have hq : ∀ i, 0 ≤ q i := fun i => div_nonneg (Nat.cast_nonneg _) hSReal.le
  have hqsum : (∑ i, q i) = 1 := by
    dsimp [q]
    rw [← Finset.sum_div]
    have hcast : (∑ i, (sizes i : ℝ)) = (S : ℝ) := by simp [S]
    rw [hcast, div_self hSReal.ne']
  have hqflat (i : V) : q i ≤ η₀ := by
    have hi := (abs_lt.mp (hclose i)).1
    have hsmall : ρ ≤ η₀ / 2 := min_le_left _ _
    change -ρ < p i - q i at hi
    linarith [hflat i]
  have hsmall := hDensity V G q hfree hq hqsum hqflat
  let B : Type u := Σ i : V, Fin (sizes i)
  let GB : SimpleGraph B := G.comap (fun b => b.1)
  have hcard : Fintype.card B = S := by simp [B, S]
  have hBsmall : homDensity (⊤ : SimpleGraph (Fin (r + 1))) GB
      (fun _ => 1 / (Fintype.card B : ℝ)) ≤ θ := by
    rw [hcard]
    change homDensity (⊤ : SimpleGraph (Fin (r + 1)))
      (G.comap (fun b : Σ i, Fin (sizes i) => b.1)) (fun _ => 1 / (S : ℝ)) ≤ θ
    rw [homDensity_integer_target_blowup]
    exact hsmall
  obtain ⟨K, hKGB, hKfree, hKcost⟩ := hOrd B GB hBsmall
  obtain ⟨H, hHG, hHfree, hHcost⟩ :=
    integer_blowup_representative_selection G sizes hspos S K (r + 1) hKfree
  have hqcost : orderedDeletionCost G H q ≤ δ / 2 := by
    have hBcost : (∑ b, ∑ c, if (G.comap (fun b : Σ i, Fin (sizes i) => b.1)).Adj b c ∧
        ¬K.Adj b c then (1 / (S : ℝ)) * (1 / (S : ℝ)) else 0) ≤ δ / 2 := by
      simpa only [hcard, pow_two] using hKcost
    have h := hHcost.trans hBcost
    simpa only [orderedDeletionCost, q] using h
  have hperturb : orderedDeletionCost G H p ≤ orderedDeletionCost G H q +
      2 * (Fintype.card V : ℝ) ^ 2 * ρ :=
    orderedDeletionCost_le_of_close G H p q hp hq hsum hqsum (fun i => (hclose i).le)
  have herror : 2 * (Fintype.card V : ℝ) ^ 2 * ρ ≤ δ / 2 := by
    have hsmall : ρ ≤ δ / (4 * (Fintype.card V : ℝ) ^ 2) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Fintype.card V : ℝ) ^ 2)).mp hsmall
    nlinarith
  refine ⟨H, hHG, hHfree, ?_⟩
  have hfinal : orderedDeletionCost G H p ≤ δ := by linarith
  simpa only [orderedDeletionCost] using hfinal

/-- Uniform weighted clique deletion with ordinary clique removal discharged by the
checked regularity-and-counting proof. The flatness threshold is independent of the
finite target type, its number of vertices, and the real probability vector. -/
theorem uniform_weightedRemoval {r t : ℕ}
    (F : SimpleGraph (Fin t)) (hr : 2 ≤ r) (hF : F.chromaticNumber = (r + 1 : ℕ)) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], F.Free G → WeightedCliqueDeletion G r δ η :=
  uniform_weightedRemoval_of_ordinary F hr hF (ordinaryHomCliqueRemoval (r + 1) (by omega))

end KKPAsymptotic
