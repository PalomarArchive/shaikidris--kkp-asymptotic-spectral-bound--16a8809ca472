module
public import HomDensity
public import Mathlib.Logic.Equiv.Set
@[expose] public section

/-!
# Restriction of weighted homomorphisms to a forbidden copy

Source relabeling preserves the homomorphism density. Restricting to an
injective source subgraph increases it: summing over the unused source
coordinates gives exactly one under the original product law. This supplies
the embedding comparison in manuscript Lemma 1.
-/

namespace KKPAsymptotic
open scoped Classical
variable {U W V : Type*} [Fintype U] [Fintype W] [Fintype V]
variable [DecidableEq U] [DecidableEq W] [DecidableEq V]

omit [Fintype U] [DecidableEq U] [DecidableEq V] in
theorem homDensity_nonneg (F : SimpleGraph W) (G : SimpleGraph V)
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) : 0 ≤ homDensity F G p := by
  classical
  exact Finset.sum_nonneg fun f _ => by
    split_ifs <;> simp only [le_refl, assignmentMass_nonneg p hp f]

omit [DecidableEq V] in
/-- An equivalence of source labels preserves the original weighted density. -/
theorem homDensity_comap_equiv (F : SimpleGraph W) (G : SimpleGraph V)
    (p : V → ℝ) (e : U ≃ W) : homDensity (F.comap e) G p = homDensity F G p := by
  classical
  unfold homDensity
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl V))
  intro f
  have hpres : AdjacencyPreserving (F.comap e) G f ↔
      AdjacencyPreserving F G (fun w => f (e.symm w)) := by
    constructor
    · intro h i j hij
      exact h (by simpa using hij)
    · intro h i j hij
      simpa using h hij
  have hmass : assignmentMass p f = assignmentMass p (fun w => f (e.symm w)) := by
    unfold assignmentMass
    exact Fintype.prod_equiv e _ _ (fun u => by simp)
  simp only [Equiv.arrowCongr, Equiv.coe_fn_mk, Function.comp_def,
    Equiv.refl_apply, hpres, hmass]
  congr 1

omit [DecidableEq V] in
/-- Forgetting one source summand integrates its independent assignment mass to one. -/
theorem homDensity_le_restrict_sum (F : SimpleGraph (W ⊕ U)) (G : SimpleGraph V)
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hsum : (∑ v, p v) = 1) :
    homDensity F G p ≤ homDensity (F.comap Sum.inl) G p := by
  classical
  calc
    _ = ∑ x : (W → V) × (U → V),
        if AdjacencyPreserving F G (Sum.elim x.1 x.2)
        then assignmentMass p (Sum.elim x.1 x.2) else 0 := by
      unfold homDensity
      apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow W U V)
      intro f
      exact congrArg
        (fun f => if AdjacencyPreserving F G f then assignmentMass p f else 0)
        ((Equiv.sumArrowEquivProdArrow W U V).symm_apply_apply f).symm
    _ ≤ ∑ x : (W → V) × (U → V),
        (if AdjacencyPreserving (F.comap Sum.inl) G x.1
        then assignmentMass p x.1 else 0) * assignmentMass p x.2 := by
      apply Finset.sum_le_sum
      intro x _
      rw [assignmentMass_sum]
      by_cases h : AdjacencyPreserving F G (Sum.elim x.1 x.2)
      · have hr : AdjacencyPreserving (F.comap Sum.inl) G x.1 :=
          fun {_ _} hij => h hij
        simp [h, hr]
      · simp only [ite_eq_right h]
        exact mul_nonneg (by split_ifs <;> simp [assignmentMass_nonneg p hp])
          (assignmentMass_nonneg p hp _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_assignmentMass p hsum, mul_one]
      rfl

omit [DecidableEq V] in
/-- An injective noninduced copy gives the density comparison used for forbidden graphs. -/
theorem homDensity_le_of_copy (F : SimpleGraph W) (J : SimpleGraph U)
    (G : SimpleGraph V) (c : F.Copy J) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hsum : (∑ v, p v) = 1) : homDensity J G p ≤ homDensity F G p := by
  classical
  let e : W ⊕ {u : U // u ∉ Set.range c} ≃ U :=
    (Equiv.sumCongr (Equiv.ofInjective c c.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range c))
  have he (w : W) : e (Sum.inl w) = c w := rfl
  have hres : F ≤ (J.comap e).comap Sum.inl := fun _ _ hij => by
    change J.Adj (e (Sum.inl _)) (e (Sum.inl _))
    simpa only [he, SimpleGraph.Copy.toHom_apply] using c.toHom.map_adj hij
  rw [← homDensity_comap_equiv J G p e]
  apply (homDensity_le_restrict_sum (J.comap e) G p hp hsum).trans
  unfold homDensity
  apply Finset.sum_le_sum
  intro f _
  by_cases h : AdjacencyPreserving ((J.comap e).comap Sum.inl) G f
  · have hf : AdjacencyPreserving F G f := fun {_ _} hij => h (hres hij)
    rw [ite_eq_left h, ite_eq_left hf]
  · simp only [ite_eq_right h]
    split_ifs <;> simp only [le_refl, assignmentMass_nonneg p hp f]

end KKPAsymptotic
