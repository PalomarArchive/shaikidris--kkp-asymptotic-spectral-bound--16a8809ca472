module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Logic.Equiv.Prod
@[expose] public section

/-!
# Weighted homomorphisms and their original product law

The source law independently samples each vertex image from the same
probability vector. Homomorphism and collision densities retain their
unnormalized event masses. No conditioned survivor law is treated as a new
independent product law. These are preliminary ingredients for weighted removal.
-/

namespace KKPAsymptotic
open scoped Classical
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- The original product weight of an assignment of source vertices to target vertices. -/
def assignmentMass (p : V → ℝ) (f : W → V) : ℝ := ∏ i, p (f i)

omit [DecidableEq W] [Fintype V] [DecidableEq V] in
theorem assignmentMass_nonneg (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (f : W → V) :
    0 ≤ assignmentMass p f := Finset.prod_nonneg fun i _ => hp (f i)

omit [DecidableEq V] in
/-- Exact normalization of the original source law, without conditioning. -/
theorem sum_assignmentMass (p : V → ℝ) (hsum : (∑ v, p v) = 1) :
    (∑ f : W → V, assignmentMass p f) = 1 := by
  calc
    _ = ∏ i : W, ∑ v : V, p v := (Fintype.prod_sum (fun (_ : W) (v : V) => p v)).symm
    _ = 1 := by simp [hsum]

omit [DecidableEq W] [Fintype V] [DecidableEq V] in
/-- Splitting source vertices into two parts preserves both original product factors. -/
theorem assignmentMass_sum {U : Type*} [Fintype U] (p : V → ℝ) (f : W ⊕ U → V) :
    assignmentMass p f = assignmentMass p (fun a => f (Sum.inl a)) *
      assignmentMass p (fun i => f (Sum.inr i)) := by
  simp [assignmentMass, Fintype.prod_sum_type]

/-- Edge preservation is the usual noninduced graph homomorphism condition. -/
def AdjacencyPreserving (F : SimpleGraph W) (G : SimpleGraph V) (f : W → V) : Prop :=
  ∀ ⦃i j⦄, F.Adj i j → G.Adj (f i) (f j)

noncomputable def homDensity (F : SimpleGraph W) (G : SimpleGraph V) (p : V → ℝ) : ℝ :=
  ∑ f : W → V, if AdjacencyPreserving F G f then assignmentMass p f else 0

noncomputable def collisionMass (p : V → ℝ) : ℝ :=
  ∑ f : W → V, if ¬Function.Injective f then assignmentMass p f else 0

omit [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
/-- An injective homomorphism is exactly a forbidden noninduced copy. -/
theorem not_injective_of_free (F : SimpleGraph W) (G : SimpleGraph V) (hFree : F.Free G)
    (f : W → V) (hf : AdjacencyPreserving F G f) : ¬Function.Injective f := by
  intro hinj
  let φ : F →g G := ⟨f, fun {_ _} h => hf h⟩
  exact hFree ⟨φ.toCopy hinj⟩

/-- In a forbidden-free graph, every homomorphism lies in the collision event of the source law. -/
theorem homDensity_le_collisionMass_of_free (F : SimpleGraph W) (G : SimpleGraph V)
    (hFree : F.Free G) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) :
    homDensity F G p ≤ collisionMass (W := W) p := by
  apply Finset.sum_le_sum
  intro f _
  by_cases hf : AdjacencyPreserving F G f
  · simp [hf, not_injective_of_free F G hFree f hf]
  · simp only [ite_eq_right hf]
    split_ifs <;> simp only [le_refl, assignmentMass_nonneg p hp f]

omit [DecidableEq V] in
/-- Homomorphism density is at most the total probability mass. -/
theorem homDensity_le_one (F : SimpleGraph W) (G : SimpleGraph V) (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : (∑ v, p v) = 1) : homDensity F G p ≤ 1 := by
  calc
    homDensity F G p ≤ ∑ f : W → V, assignmentMass p f := by
      apply Finset.sum_le_sum
      intro f _
      split_ifs <;> simp only [le_refl, assignmentMass_nonneg p hp f]
    _ = 1 := sum_assignmentMass p hsum

omit [Fintype V] [DecidableEq V] in
/-- Splitting one sampled coordinate leaves the original independent product on the others. -/
theorem assignmentMass_split (p : V → ℝ) (f : W → V) (i : W) :
    assignmentMass p f = p (f i) * assignmentMass p (fun j : {j : W // j ≠ i} => f j) := by
  unfold assignmentMass
  rw [← Finset.mul_prod_erase Finset.univ (fun j => p (f j)) (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_subtype _ (by simp [ne_comm]) _

/-- A collision of two distinct sampled coordinates has mass at most the largest vertex weight. -/
theorem pair_collisionMass_le (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hsum : (∑ v, p v) = 1) (η : ℝ) (hflat : ∀ v, p v ≤ η)
    (i j : W) (hji : j ≠ i) :
    (∑ f : W → V, if f i = f j then assignmentMass p f else 0) ≤ η := by
  let e := Equiv.funSplitAt i V
  calc
    _ = ∑ x : V × ({j : W // j ≠ i} → V),
        if x.1 = x.2 ⟨j, hji⟩ then p x.1 * assignmentMass p x.2 else 0 := by
      apply Fintype.sum_equiv e
      intro f
      simp only [e, Equiv.funSplitAt, Equiv.piSplitAt_apply]
      rw [assignmentMass_split p f i]
    _ = ∑ g : ({j : W // j ≠ i} → V), p (g ⟨j, hji⟩) * assignmentMass p g := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      simp
    _ ≤ ∑ g : ({j : W // j ≠ i} → V), η * assignmentMass p g := by
      apply Finset.sum_le_sum
      intro g _
      exact mul_le_mul_of_nonneg_right (hflat _) (assignmentMass_nonneg p hp g)
    _ = η := by rw [← Finset.mul_sum, sum_assignmentMass p hsum, mul_one]

/-- The union bound uses the source product law and counts ordered coordinate pairs. -/
theorem collisionMass_le_card_sq_mul (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hsum : (∑ v, p v) = 1) (η : ℝ) (hη : 0 ≤ η) (hflat : ∀ v, p v ≤ η) :
    collisionMass (W := W) p ≤ (Fintype.card W : ℝ) ^ 2 * η := by
  have hpoint (f : W → V) :
      (if ¬Function.Injective f then assignmentMass p f else 0) ≤
        ∑ i : W, ∑ j : W, if j ≠ i ∧ f i = f j then assignmentMass p f else 0 := by
    have hn : ∀ i j : W,
        0 ≤ (if j ≠ i ∧ f i = f j then assignmentMass p f else 0) := by
      intro i j
      split_ifs <;> simp only [le_refl, assignmentMass_nonneg p hp f]
    by_cases hf : ¬Function.Injective f
    · rw [ite_eq_left hf]
      have hex : ∃ i j, f i = f j ∧ i ≠ j := Function.not_injective_iff.mp hf
      obtain ⟨i, j, he, hne⟩ := hex
      calc
        _ = (if j ≠ i ∧ f i = f j then assignmentMass p f else 0) := by
          simp [hne.symm, he]
        _ ≤ ∑ j : W, if j ≠ i ∧ f i = f j then assignmentMass p f else 0 :=
          Finset.single_le_sum (fun j _ => hn i j) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ i)
    · rw [ite_eq_right hf]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j
  calc
    _ ≤ ∑ f : W → V, ∑ i : W, ∑ j : W,
        if j ≠ i ∧ f i = f j then assignmentMass p f else 0 :=
      Finset.sum_le_sum fun f _ => hpoint f
    _ = ∑ i : W, ∑ j : W, ∑ f : W → V,
        if j ≠ i ∧ f i = f j then assignmentMass p f else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑ _i : W, ∑ _j : W, η := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hji : j ≠ i
      · simpa [hji] using pair_collisionMass_le p hp hsum η hflat i j hji
      · simpa [hji] using hη
    _ = _ := by simp [pow_two, mul_assoc]

/-- Flat vertex weights make forbidden-free homomorphism density uniformly small. -/
theorem homDensity_le_card_sq_mul_of_free (F : SimpleGraph W) (G : SimpleGraph V)
    (hFree : F.Free G) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hsum : (∑ v, p v) = 1) (η : ℝ) (hη : 0 ≤ η) (hflat : ∀ v, p v ≤ η) :
    homDensity F G p ≤ (Fintype.card W : ℝ) ^ 2 * η :=
  (homDensity_le_collisionMass_of_free F G hFree p hp).trans
    (collisionMass_le_card_sq_mul p hp hsum η hη hflat)

end KKPAsymptotic
