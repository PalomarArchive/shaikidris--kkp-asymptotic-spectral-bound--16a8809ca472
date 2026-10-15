module
public import WeightedRemoval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
@[expose] public section

/-!
# Positive integer approximations to finite probability vectors

Normalized positive integer class sizes approximate every finite real
probability vector. In particular, vertices of zero original weight cause
no support-selection problem in the blowup argument.
-/

namespace KKPAsymptotic
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ordered missing-edge mass in the original vertex law. -/
noncomputable def orderedDeletionCost (G H : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j ∧ ¬H.Adj i j then p i * p j else 0

omit [DecidableEq V] in
/-- A probability coordinate is at most one, including zero-weight vertices. -/
theorem probability_coordinate_le_one (p : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : (∑ i, p i) = 1) (i : V) : p i ≤ 1 := by
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)

omit [DecidableEq V] in
/-- A uniform coordinate perturbation controls every ordered edge-deletion cost. -/
theorem orderedDeletionCost_le_of_close (G H : SimpleGraph V) [DecidableRel G.Adj] (p q : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1)
    {ρ : ℝ} (hclose : ∀ i, |p i - q i| ≤ ρ) :
    orderedDeletionCost G H p ≤ orderedDeletionCost G H q +
      2 * (Fintype.card V : ℝ) ^ 2 * ρ := by
  have hρ : 0 ≤ ρ := by
    by_cases hn : Nonempty V
    · exact (abs_nonneg _).trans (hclose hn.some)
    · have : IsEmpty V := not_nonempty_iff.mp hn
      simp at hpsum
  have hpoint (i j : V) :
      (if G.Adj i j ∧ ¬H.Adj i j then p i * p j else 0) ≤
      (if G.Adj i j ∧ ¬H.Adj i j then q i * q j else 0) + 2 * ρ := by
    by_cases he : G.Adj i j ∧ ¬H.Adj i j
    · rw [ite_eq_left he, ite_eq_left he]
      have hi := (abs_le.mp (hclose i)).2
      have hj := (abs_le.mp (hclose j)).2
      have hpi := probability_coordinate_le_one p hp hpsum i
      have hqj := probability_coordinate_le_one q hq hqsum j
      have hfirst : (p i - q i) * q j ≤ ρ := by
        calc
          _ ≤ ρ * q j := mul_le_mul_of_nonneg_right hi (hq j)
          _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hqj hρ
          _ = ρ := mul_one _
      have hsecond : p i * (p j - q j) ≤ ρ := by
        calc
          _ ≤ p i * ρ := mul_le_mul_of_nonneg_left hj (hp i)
          _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hpi hρ
          _ = ρ := one_mul _
      nlinarith
    · rw [ite_eq_right he, ite_eq_right he]
      positivity
  calc
    _ ≤ ∑ i, ∑ j, ((if G.Adj i j ∧ ¬H.Adj i j then q i * q j else 0) + 2 * ρ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
    _ = _ := by simp [orderedDeletionCost, Finset.sum_add_distrib]; ring

omit [DecidableEq V] in
/-- Positive integer clone sizes, normalized by their total size, approximate every real
finite probability vector to any prescribed coordinate accuracy. -/
theorem exists_integer_probability_approximation (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ sizes : V → ℕ, (∀ i, 0 < sizes i) ∧
      0 < ∑ i, sizes i ∧
      (∀ i, |p i - (sizes i : ℝ) / (∑ j, sizes j : ℕ)| < ρ) := by
  classical
  have hn : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    simp at hsum
  let n : ℝ := Fintype.card V
  obtain ⟨L, hL⟩ := exists_nat_gt (max ((n + 1) / ρ) 0)
  have hLpos : (0 : ℝ) < L := (le_max_right _ _).trans_lt hL
  let sizes : V → ℕ := fun i => ⌊(L : ℝ) * p i⌋₊ + 1
  let S : ℕ := ∑ i, sizes i
  have hspos (i : V) : 0 < sizes i := by dsimp [sizes]; omega
  have hSpos : 0 < S := by
    obtain ⟨i⟩ := hn
    exact (hspos i).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  have hSReal : (0 : ℝ) < S := by exact_mod_cast hSpos
  have hslo (i : V) : (L : ℝ) * p i ≤ sizes i := by
    dsimp [sizes]
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one ((L : ℝ) * p i)).le
  have hshi (i : V) : (sizes i : ℝ) ≤ (L : ℝ) * p i + 1 := by
    dsimp [sizes]
    push_cast
    linarith [Nat.floor_le (mul_nonneg hLpos.le (hp i))]
  have hSL : (L : ℝ) ≤ S := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hslo i
    simpa [S, ← Finset.mul_sum, hsum] using h
  have hSU : (S : ℝ) ≤ L + n := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hshi i
    simpa [S, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, n] using h
  have hwidth : (n + 1) / (L : ℝ) < ρ := by
    apply (div_lt_iff₀ hLpos).mpr
    have hlarge : (n + 1) / ρ < (L : ℝ) := (le_max_left _ _).trans_lt hL
    have hh := (div_lt_iff₀ hρ).mp hlarge
    nlinarith
  refine ⟨sizes, hspos, hSpos, fun i => lt_of_le_of_lt ?_ hwidth⟩
  have hpi := probability_coordinate_le_one p hp hsum i
  have hiS : (S : ℝ) * p i - sizes i ≤ n := by
    nlinarith [hslo i, mul_nonneg (sub_nonneg.mpr hSL) (sub_nonneg.mpr hpi)]
  have hSi : (sizes i : ℝ) - (S : ℝ) * p i ≤ 1 := by
    nlinarith [hshi i, mul_nonneg (sub_nonneg.mpr hSL) (hp i)]
  have hdiff : p i - (sizes i : ℝ) / S = ((S : ℝ) * p i - sizes i) / S := by
    field_simp
  change |p i - (sizes i : ℝ) / S| ≤ _
  rw [hdiff]
  have hn0 : 0 ≤ n := by dsimp [n]; positivity
  apply abs_le.mpr
  constructor
  · rw [← neg_div]
    apply (div_le_div_iff₀ hLpos hSReal).mpr
    nlinarith [mul_nonneg hn0 hSReal.le, mul_le_mul_of_nonneg_right hSi hLpos.le]
  · apply (div_le_div_iff₀ hSReal hLpos).mpr
    nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hSL),
      mul_le_mul_of_nonneg_right hiS hLpos.le]

end KKPAsymptotic
