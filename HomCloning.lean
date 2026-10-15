module
public import HomDensity
public import HomRestriction
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
@[expose] public section

/-!
# Independent twins in a weighted homomorphism density

Cloning the distinguished vertex of a graph into independent twins raises
its conditional neighbor probability to the number of twins. Jensen's
inequality is applied to the original product law on the other vertices.
This is the cloning step of manuscript Lemma 1; it assumes no removal theorem.
-/

namespace KKPAsymptotic
open scoped Classical
variable {U T V : Type*} [Fintype U] [Fintype T] [Fintype V]
variable [DecidableEq U] [DecidableEq T] [DecidableEq V]

/-- Separate any distinguished source vertex from the remaining source vertices. -/
def splitVertex (u : U) : Unit ⊕ {i : U // i ≠ u} ≃ U where
  toFun := Sum.elim (fun _ => u) Subtype.val
  invFun i := if h : i = u then Sum.inl () else Sum.inr ⟨i, h⟩
  left_inv i := by
    cases i with
    | inl a => cases a; simp
    | inr i => simp [i.property]
  right_inv i := by
    by_cases h : i = u <;> simp [h]

/-- Replace the distinguished vertex by an independent set indexed by `T`. -/
def cloneVertex (F : SimpleGraph (Unit ⊕ U)) (T : Type*) : SimpleGraph (T ⊕ U) :=
  F.comap (Sum.elim (fun _ => Sum.inl ()) Sum.inr)

/-- Independent twins replacing an arbitrary vertex, with every other source vertex retained. -/
def cloneAt (F : SimpleGraph U) (u : U) (T : Type*) :
    SimpleGraph (T ⊕ {i : U // i ≠ u}) :=
  cloneVertex (F.comap (splitVertex u)) T

/-- The unchanged edges among the vertices other than the distinguished vertex. -/
def residualPreserving (F : SimpleGraph (Unit ⊕ U)) (G : SimpleGraph V)
    (g : U → V) : Prop :=
  ∀ ⦃i j⦄, F.Adj (Sum.inr i) (Sum.inr j) → G.Adj (g i) (g j)

/-- The adjacency requirements for one image of the distinguished vertex. -/
def neighborCompatible (F : SimpleGraph (Unit ⊕ U)) (G : SimpleGraph V)
    (g : U → V) (v : V) : Prop :=
  ∀ i, F.Adj (Sum.inl ()) (Sum.inr i) → G.Adj v (g i)

noncomputable def neighborMass (F : SimpleGraph (Unit ⊕ U)) (G : SimpleGraph V)
    (p : V → ℝ) (g : U → V) : ℝ :=
  ∑ v, if neighborCompatible F G g v then p v else 0

omit [Fintype U] [Fintype T] [Fintype V] [DecidableEq U] [DecidableEq T] [DecidableEq V] in
theorem cloneVertex_preserving_iff (F : SimpleGraph (Unit ⊕ U)) (G : SimpleGraph V)
    (f : T ⊕ U → V) :
    AdjacencyPreserving (cloneVertex F T) G f ↔
      residualPreserving F G (fun i => f (Sum.inr i)) ∧
        ∀ a : T, neighborCompatible F G (fun i => f (Sum.inr i)) (f (Sum.inl a)) := by
  constructor
  · intro h
    exact ⟨fun {_ _} hij => h hij, fun _ _ hij => h hij⟩
  · rintro ⟨hr, hn⟩ i j hij
    cases i with
    | inl a =>
      cases j with
      | inl b => exact False.elim (F.irrefl hij)
      | inr j => exact hn a j hij
    | inr i =>
      cases j with
      | inl b => exact (hn b i hij.symm).symm
      | inr j => exact hr hij

omit [DecidableEq V] in
/-- Repeated independent samples satisfy a single-vertex event with its probability to a power. -/
theorem independent_event_mass (p : V → ℝ) (P : V → Prop) :
    (∑ f : T → V, if ∀ a, P (f a) then assignmentMass p f else 0) =
      (∑ v, if P v then p v else 0) ^ Fintype.card T := by
  classical
  have hevent (f : T → V) :
      (if ∀ a, P (f a) then assignmentMass p f else 0) =
        ∏ a, if P (f a) then p (f a) else 0 := by
    by_cases h : ∀ a, P (f a)
    · simp [h, assignmentMass]
    · obtain ⟨a, ha⟩ := not_forall.mp h
      rw [ite_eq_right h]
      exact (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])).symm
  simp_rw [hevent]
  exact (Fintype.prod_sum (fun (_ : T) (v : V) => if P v then p v else 0)).symm.trans
    (by simp)

omit [DecidableEq V] in
/-- Exact factorization over the original residual assignment, before any conditioning. -/
theorem homDensity_cloneVertex (F : SimpleGraph (Unit ⊕ U)) (G : SimpleGraph V)
    (p : V → ℝ) :
    homDensity (cloneVertex F T) G p =
      ∑ g : U → V, assignmentMass p g *
        if residualPreserving F G g then neighborMass F G p g ^ Fintype.card T else 0 := by
  classical
  unfold homDensity
  calc
    _ = ∑ x : (T → V) × (U → V),
        if residualPreserving F G x.2 ∧ ∀ a, neighborCompatible F G x.2 (x.1 a)
        then assignmentMass p x.1 * assignmentMass p x.2 else 0 := by
      apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow T U V)
      intro f
      rw [cloneVertex_preserving_iff, assignmentMass_sum]
      simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Function.comp_def]
      congr 1
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : residualPreserving F G g
      · simp only [h, true_and, ite_eq_left]
        rw [show (∑ f : T → V, if ∀ a, neighborCompatible F G g (f a)
            then assignmentMass p f * assignmentMass p g else 0) =
            assignmentMass p g * ∑ f : T → V,
              if ∀ a, neighborCompatible F G g (f a) then assignmentMass p f else 0 by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro f _
          split_ifs <;> ring]
        rw [independent_event_mass]
        rfl
      · simp [h]

omit [DecidableEq V] in
/-- Cloning a vertex into nonempty independent twins gives the Jensen lower bound. -/
theorem homDensity_pow_le_cloneVertex (F : SimpleGraph (Unit ⊕ U)) (G : SimpleGraph V)
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hsum : (∑ v, p v) = 1)
    (hT : 0 < Fintype.card T) :
    homDensity F G p ^ Fintype.card T ≤ homDensity (cloneVertex F T) G p := by
  classical
  have hclone : cloneVertex F Unit = F := by
    ext i j
    cases i <;> cases j <;> rfl
  have hold := homDensity_cloneVertex (T := Unit) F G p
  rw [hclone] at hold
  simp only [Fintype.card_unit, pow_one] at hold
  conv_lhs => rw [hold]
  rw [homDensity_cloneVertex]
  have hnonneg (g : U → V) :
      0 ≤ (if residualPreserving F G g then neighborMass F G p g else 0) := by
    split_ifs
    · exact Finset.sum_nonneg fun v _ => by split_ifs <;> simp [hp]
    · exact le_rfl
  have hj := (convexOn_pow (𝕜 := ℝ) (Fintype.card T)).map_sum_le
    (t := Finset.univ) (w := assignmentMass p)
    (p := fun g : U → V => if residualPreserving F G g then neighborMass F G p g else 0)
    (fun g _ => assignmentMass_nonneg p hp g) (sum_assignmentMass p hsum)
    (fun g _ => hnonneg g)
  simpa only [smul_eq_mul, ite_pow, zero_pow hT.ne'] using hj

omit [DecidableEq V] in
/-- The cloning lower bound at any vertex of any finite source graph. -/
theorem homDensity_pow_le_cloneAt (F : SimpleGraph U) (u : U) (G : SimpleGraph V)
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hsum : (∑ v, p v) = 1)
    (hT : 0 < Fintype.card T) :
    homDensity F G p ^ Fintype.card T ≤ homDensity (cloneAt F u T) G p := by
  have h := homDensity_pow_le_cloneVertex (T := T) (F.comap (splitVertex u)) G p hp hsum hT
  rw [homDensity_comap_equiv] at h
  exact h

end KKPAsymptotic
