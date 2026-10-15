module
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section

/-!
# Dyadic selection of high-degree vertices

The finite degree-budget argument is the source of the uniform hub-size
choice in manuscript Lemma 5. The final graph statement retains a vertex of
maximum degree, as needed for the sharp degree penalty.
-/

namespace KKPAsymptotic
open scoped Classical

/-- Disjoint dyadic blocks charge at most twice the original degree mass. -/
theorem dyadic_sum_le (d : ℕ → ℕ) (hd : Antitone d) (L : ℕ) :
    (∑ j ∈ Finset.range (L + 1), 2 ^ j * d (2 ^ j)) ≤
      2 * ∑ i ∈ Finset.range (2 ^ L), d i := by
  induction L with
  | zero => simpa using (hd (show 0 ≤ 1 by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  | succ L ih =>
    have hblock : 2 ^ L * d (2 ^ (L + 1)) ≤
        ∑ i ∈ Finset.range (2 ^ L), d (2 ^ L + i) := by
      calc
        _ = ∑ _i ∈ Finset.range (2 ^ L), d (2 ^ (L + 1)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => hd (by
          have hi' := Finset.mem_range.mp hi
          simp only [pow_succ]
          omega)
    rw [show L.succ + 1 = (L + 1) + 1 by omega, Finset.sum_range_succ]
    have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by simp [pow_succ, mul_two]
    rw [hpow]
    conv_rhs => rw [Finset.sum_range_add]
    rw [hpow] at hblock
    nlinarith

/-- A minimizing dyadic cutoff has small size times its remaining degree. -/
theorem exists_dyadic_cutoff (d : ℕ → ℕ) (hd : Antitone d) (L : ℕ) :
    ∃ j ≤ L, (L + 1) * (2 ^ j * d (2 ^ j)) ≤
      2 * ∑ i ∈ Finset.range (2 ^ L), d i := by
  let S := ∑ j ∈ Finset.range (L + 1), 2 ^ j * d (2 ^ j)
  have hS := dyadic_sum_le d hd L
  suffices ∃ j ≤ L, (L + 1) * (2 ^ j * d (2 ^ j)) ≤ S by
    obtain ⟨j, hj, h⟩ := this
    exact ⟨j, hj, h.trans hS⟩
  by_contra h
  have hgt : ∀ j ∈ Finset.range (L + 1), S < (L + 1) * (2 ^ j * d (2 ^ j)) := by
    intro j hj
    exact lt_of_not_ge (fun hle => h ⟨j, by simpa using hj, hle⟩)
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hgt
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at hsum
  exact (lt_irrefl ((L + 1) * S)) hsum

/-- An actual graph admits dyadic hubs containing a maximum-degree vertex. The residual
maximum degree is the degree in the induced complement, not an independent scalar premise. -/
theorem exists_dyadic_hubs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : ℕ) (hn : 2 ^ L < n) :
    ∃ H : Finset (Fin n), 0 < H.card ∧ H.card ≤ 2 ^ L ∧
      (∃ v ∈ H, G.degree v = G.maxDegree) ∧
      (L + 1) * (H.card * (G.induce {v | v ∉ H}).maxDegree) ≤ 4 * G.edgeFinset.card := by
  classical
  let σ := Tuple.sort (α := OrderDual ℕ) (fun v : Fin n => G.degree v)
  have hs : Antitone (fun v : Fin n => G.degree (σ v)) := by
    exact Tuple.monotone_sort (α := OrderDual ℕ) (fun v : Fin n => G.degree v)
  let d : ℕ → ℕ := fun i => if hi : i < n then G.degree (σ ⟨i, hi⟩) else 0
  have hd : Antitone d := by
    intro i j hij
    by_cases hj : j < n
    · have hi : i < n := lt_of_le_of_lt hij hj
      simp only [d, dite_eq_left hi, dite_eq_left hj]
      exact hs (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
    · simp only [d, dite_eq_right hj]
      exact Nat.zero_le _
  have htotal : (∑ i ∈ Finset.range n, d i) = 2 * G.edgeFinset.card := by
    rw [← Fin.sum_univ_eq_sum_range]
    have he : (∑ i : Fin n, d i) = ∑ i : Fin n, G.degree (σ i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [d, i.isLt]
    rw [he, Equiv.sum_comp σ (fun v => G.degree v)]
    exact G.sum_degrees_eq_twice_card_edges
  obtain ⟨j, hj, hcut⟩ := exists_dyadic_cutoff d hd L
  have hmass : (∑ i ∈ Finset.range (2 ^ L), d i) ≤ 2 * G.edgeFinset.card := by
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn.le)
      (fun _ _ _ => Nat.zero_le _)
  let h := 2 ^ j
  have hpos : 0 < h := by dsimp [h]; positivity
  have hle : h ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hj
  have hlt : h < n := hle.trans_lt hn
  let f : Fin h → Fin n := fun i => σ (Fin.castLE hlt.le i)
  let H := Finset.univ.image f
  have hcard : H.card = h := by
    dsimp [H]
    have hf : Function.Injective f := σ.injective.comp (Fin.castLE_injective hlt.le)
    rw [Finset.card_image_of_injective _ hf]
    exact Fintype.card_fin h
  have hzero : σ ⟨0, by omega⟩ ∈ H := by
    exact Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, rfl⟩
  have hmax : G.degree (σ ⟨0, by omega⟩) = G.maxDegree := by
    apply Nat.le_antisymm (G.degree_le_maxDegree _)
    apply G.maxDegree_le_of_forall_degree_le
    intro v
    have hv := hs (show (⟨0, by omega⟩ : Fin n) ≤ σ.symm v from Nat.zero_le _)
    dsimp only at hv
    rw [σ.apply_symm_apply] at hv
    exact hv
  have hout (v : Fin n) (hv : v ∉ H) : h ≤ (σ.symm v).val := by
    by_contra hnot
    apply hv
    refine Finset.mem_image.mpr ⟨⟨(σ.symm v).val, by omega⟩, Finset.mem_univ _, ?_⟩
    exact σ.apply_symm_apply v
  have hres : (G.induce {v | v ∉ H}).maxDegree ≤ d h := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    have he : (G.induce {v | v ∉ H}).degree v ≤ G.degree v :=
      (SimpleGraph.Embedding.induce {v | v ∉ H}).toCopy.degree_le v
    apply he.trans
    have hs' := hs (show (⟨h, hlt⟩ : Fin n) ≤ σ.symm v.val from hout v.val v.property)
    dsimp only at hs'
    rw [σ.apply_symm_apply] at hs'
    simpa only [d, dite_eq_left hlt] using hs'
  refine ⟨H, by omega, by omega, ⟨_, hzero, hmax⟩, ?_⟩
  rw [hcard]
  exact (Nat.mul_le_mul_left (L + 1) (Nat.mul_le_mul_left h hres)).trans
    (hcut.trans (by nlinarith))

/-- Keeping a maximum-degree vertex among the hubs retains the exact unit correction
in the crossing-edge lower bound used for the degree penalty. -/
theorem maxDegree_add_one_le_crossing_add_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (hmax : ∃ v ∈ H, G.degree v = G.maxDegree) :
    G.maxDegree + 1 ≤ (G.between H Hᶜ).edgeFinset.card + H.card := by
  classical
  obtain ⟨v, hv, hdeg⟩ := hmax
  have hsub : G.neighborFinset v ⊆ (G.between H Hᶜ).neighborFinset v ∪ H.erase v := by
    intro w hw
    by_cases hwH : w ∈ H
    · apply Finset.mem_union_right
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, hwH⟩
    · apply Finset.mem_union_left
      have hw' := G.neighborFinset_subset_between_union hv hw
      exact (Finset.mem_union.mp hw').resolve_right hwH
  have hbound : G.degree v ≤ (G.between H Hᶜ).degree v + (H.card - 1) := by
    calc
      _ = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ = _ := by rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hv]
  have hcross : (G.between H Hᶜ).degree v ≤ (G.between H Hᶜ).edgeFinset.card :=
    SimpleGraph.degree_le_card_edgeFinset _ _
  have hpos : 0 < H.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-- The parameterized hub choice applies uniformly above an explicit edge threshold.
One may fix `L` from the error tolerance before choosing the final edge threshold. -/
theorem exists_dyadic_hubs_of_many_edges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (L : ℕ) (hm : (2 ^ L).choose 2 < G.edgeFinset.card) :
    ∃ H : Finset (Fin n), 0 < H.card ∧ H.card ≤ 2 ^ L ∧
      G.maxDegree + 1 ≤ (G.between H Hᶜ).edgeFinset.card + H.card ∧
      (L + 1) * (H.card * (G.induce {v | v ∉ H}).maxDegree) ≤ 4 * G.edgeFinset.card := by
  have hn : 2 ^ L < n := by
    by_contra h
    have hb := G.card_edgeFinset_le_card_choose_two
    have hc := Nat.choose_le_choose 2 (Nat.le_of_not_gt h)
    simp only [Fintype.card_fin] at hb
    omega
  obtain ⟨H, hpos, hsize, hmax, hres⟩ := exists_dyadic_hubs G L hn
  exact ⟨H, hpos, hsize, maxDegree_add_one_le_crossing_add_card G H hmax, hres⟩

/-- Uniform hub selection in exactly the two error scales consumed by spectral separation.
The edge threshold depends only on the error tolerance, and the sharp crossing bound is retained. -/
theorem uniform_hub_selection (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      M ≤ G.edgeFinset.card →
      ∃ H : Finset (Fin n), 0 < H.card ∧
        (H.card : ℝ) ≤ ε * Real.sqrt (G.edgeFinset.card : ℝ) ∧
        (H.card : ℝ) * ((G.induce {v | v ∉ H}).maxDegree : ℝ) ≤
          ε * (G.edgeFinset.card : ℝ) ∧
        G.maxDegree + 1 ≤ (G.between H Hᶜ).edgeFinset.card + H.card := by
  obtain ⟨L, hL⟩ := exists_nat_gt (4 / ε)
  have hL' : (4 : ℝ) ≤ ε * ((L : ℝ) + 1) := by
    have h := (div_lt_iff₀ hε).mp hL
    nlinarith
  obtain ⟨M, hM⟩ := exists_nat_ge ((((2 ^ L : ℕ) : ℝ) / ε) ^ 2)
  refine ⟨max ((2 ^ L).choose 2 + 1) M, ?_⟩
  intro n G _ hm
  have hthreshold : (2 ^ L).choose 2 < G.edgeFinset.card := by omega
  obtain ⟨H, hpos, hsize, hcross, hres⟩ := exists_dyadic_hubs_of_many_edges G L hthreshold
  have hmreal : (M : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hm)
  have hsquare : (((2 ^ L : ℕ) : ℝ) / ε) ^ 2 ≤ (G.edgeFinset.card : ℝ) := hM.trans hmreal
  have hsqrt : ((2 ^ L : ℕ) : ℝ) / ε ≤ Real.sqrt (G.edgeFinset.card : ℝ) := by
    have hn : 0 ≤ ((2 ^ L : ℕ) : ℝ) / ε := by positivity
    have hr := Real.sqrt_nonneg (G.edgeFinset.card : ℝ)
    have hsq := Real.sq_sqrt (show 0 ≤ (G.edgeFinset.card : ℝ) by positivity)
    nlinarith
  have hsmall : (H.card : ℝ) ≤ ε * Real.sqrt (G.edgeFinset.card : ℝ) := by
    calc
      _ ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hsize
      _ ≤ _ := by simpa only [mul_comm] using (div_le_iff₀ hε).mp hsqrt
  have hbudget : ((L : ℝ) + 1) *
      ((H.card : ℝ) * ((G.induce {v | v ∉ H}).maxDegree : ℝ)) ≤
        4 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hres
  have hdegree : (H.card : ℝ) * ((G.induce {v | v ∉ H}).maxDegree : ℝ) ≤
      ε * (G.edgeFinset.card : ℝ) := by
    apply (mul_le_mul_iff_right₀ (show 0 < (L : ℝ) + 1 by positivity)).mp
    calc
      _ ≤ 4 * (G.edgeFinset.card : ℝ) := by simpa only [mul_comm] using hbudget
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hL' (show 0 ≤ (G.edgeFinset.card : ℝ) by positivity)
        nlinarith
  exact ⟨H, hpos, hsmall, hdegree, hcross⟩

end KKPAsymptotic
